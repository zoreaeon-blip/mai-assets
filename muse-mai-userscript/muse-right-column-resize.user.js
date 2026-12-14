// ==UserScript==
// @name         Muse 右欄拉桿＋語音對講（マイ專用）
// @namespace    muse.rightcolumn.resize
// @version      10.0.88
// @description  按住 T 說話、放開送出。v10.0.67：毛玻璃改套在右欄最外層；去掉輸入框下方白條。
// @match        https://muse.ai/*
// @match        https://*.muse.ai/*
// @run-at       document-idle
// @grant        GM_xmlhttpRequest
// @grant        unsafeWindow
// @connect      cdn.jsdelivr.net
// ==/UserScript==

(function () {
  'use strict';

  /*
   * 語音只有一條狀態，禁止再並行第二套「點站內麥克風」：
   *   off → wake → dictate → sending → wait → play → cooldown → dictate
   * 辨識工作階段盡量不斷線；只有 onend、分頁隱藏、或「有開口卻久久沒結果」才重啟。
   * 每句 final 都 stop() 會把下一句吃掉，那是舊版最主要的丟字原因。
   */

  const WAKE_STORE = 'mai-wake-variants';
  const LANG_STORE = 'mai-recog-lang';
  const RELISTEN_STORE = 'mai-auto-relisten';
  const SILENCE_STORE = 'mai-silence-ms';
  const DEFAULT_WAKES = ['heyマイ', 'ヘイマイ', 'へいマイ', 'ヘマイ', 'へまい', 'ヘーマイ', 'heymai', 'heymye'];

  const pageWin = typeof unsafeWindow !== 'undefined' ? unsafeWindow : window;
  const SR = pageWin.SpeechRecognition || pageWin.webkitSpeechRecognition;

  const voice = {
    mode: 'off',
    want: false,
    rec: null,
    generation: 0,
    running: false,
    starting: false,
    startTimer: null,
    backoff: 280,
    sessionAt: 0,
    lastEventAt: 0,
    speechAt: 0,
    resultSinceSpeech: true,
    wakePrev: '',
    wakePrevAt: 0,
    wakePieces: [],
    buffer: '',
    interim: '',
    speaking: false,
    lastDictateEnd: '',
    dictateAt: 0,
    lastVoiceAt: 0,
    graceUntil: 0,
    lastPiece: '',
    lastPieceAt: 0,
    sendToken: 0,
    replyUntil: 0,
    replyArmAt: 0,
    replyGraceUntil: 0,
    navBaseAudio: 0,
    navBasePlayBtns: 0,
    lastNav: '',
    replyAudio: null,
    baselineSrc: new Set(),
    handledSrc: new Set(),
    pendingSrc: new Set(),
    baselineBtns: new WeakSet(),
    lastError: '',
    lastHeard: '',
    training: false,
    pttHeld: false,
    pttFlushTimer: null,
    trainingSamples: [],
    trainingTimer: null,
    lastTrain: { text: '', at: 0 },
  };

  let autoRelisten = localStorage.getItem(RELISTEN_STORE) !== '0';
  let silenceMs = clampSilence(localStorage.getItem(SILENCE_STORE));
  let wakeVariants = [];
  try { wakeVariants = JSON.parse(localStorage.getItem(WAKE_STORE) || '[]'); } catch (_) { wakeVariants = []; }

  function clampSilence(v) {
    const n = parseInt(v, 10);
    if (n === 1000 || n === 1500 || n === 2000 || n === 2200) return n;
    return 2000;
  }
  function esc(s) {
    return String(s).replace(/[&<>"']/g, (c) => ({
      '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;',
    }[c]));
  }
  function normalize(t) {
    return String(t || '').toLowerCase().replace(/[\s、。,.!！?？・ー\-]/g, '');
  }
  function escapeReg(s) {
    return String(s).replace(/[.*+?^${}()|[\]\\]/g, '\\$&');
  }
  function variants() {
    // 預設聽法永遠保留，錄製樣本是加分不是取代
    return [...new Set([...DEFAULT_WAKES, ...wakeVariants])];
  }
  function isWake(text) {
    const h = normalize(text);
    if (!h) return false;
    const tail = h.slice(-14);
    const listed = variants().some((v) => {
      const nv = normalize(v);
      if (!nv || nv.length < 2) return false;
      if (h === nv || h.endsWith(nv) || tail === nv || tail.endsWith(nv)) return true;
      return false;
    });
    if (listed) return true;
    // 寬鬆比對必須「hey 類緊貼マイ類」才算喚醒。舊版只要尾巴 14 字內同時出現
    // ヘ/へ/はい 任一與マイ/まい/前 任一就觸發，日常日語（部屋の前…）也會誤開對講。
    if (/(?:hey|ヘイ|へい|ヘー|へー|ヘ|へ|嘿)(?:マイ|まいい|まい|前|mai|麥|麦)/.test(tail)) return true;
    return /^(?:マイ|まい|mai)$/.test(h);
  }
  function stripWake(text) {
    let t = String(text || '');
    variants().forEach((v) => {
      if (!v) return;
      t = t.replace(new RegExp(escapeReg(v), 'ig'), ' ');
    });
    t = t.replace(/(?:hey|ヘイ|へい|ヘー|へー|はい|えい|ヘ|へ|嘿)\s*(?:マイ|まいい|まい|前|mai)/ig, ' ');
    return t.replace(/^[\s、。,.!！?？]+|[\s、。,.!！?？]+$/g, '').replace(/\s+/g, ' ').trim();
  }
  function joinPhrase(a, b) {
    if (!a) return b || '';
    if (!b) return a;
    if (/[A-Za-z0-9]$/.test(a) && /^[A-Za-z0-9]/.test(b)) return a + ' ' + b;
    return a + b;
  }

  // ---------- 輸入欄（沿用已在 Muse 上驗證過的評分：靠下、夠寬、有 placeholder 優先）----------
  function findComposer() {
    const list = [...document.querySelectorAll('textarea, [contenteditable="true"]')];
    let best = null;
    let bestScore = -1;
    list.forEach((el) => {
      if (!el.offsetParent) return;
      const r = el.getBoundingClientRect();
      if (r.bottom < window.innerHeight * 0.45 || r.width < 160 || r.height < 16) return;
      let score = r.bottom;
      if (el.getAttribute && el.getAttribute('placeholder')) score += 10000;
      if (score > bestScore) { bestScore = score; best = el; }
    });
    return best;
  }
  function labelOf(el) {
    return ((el.getAttribute('aria-label') || '') + ' ' + (el.title || '')).trim();
  }
  function findSendButton() {
    const composer = findComposer();
    const cr = composer ? composer.getBoundingClientRect() : null;
    const buttons = [...document.querySelectorAll('button')];
    const labeled = buttons.filter((b) => /送信|send/i.test(labelOf(b)) && !/設定|option/i.test(labelOf(b)));
    if (cr && labeled.length) {
      labeled.sort((a, b) => {
        const ar = a.getBoundingClientRect();
        const br = b.getBoundingClientRect();
        const da = Math.abs((ar.top + ar.height / 2) - (cr.top + cr.height / 2)) + Math.max(0, cr.right - ar.left);
        const db = Math.abs((br.top + br.height / 2) - (cr.top + cr.height / 2)) + Math.max(0, cr.right - br.left);
        return da - db;
      });
      return labeled[0];
    }
    return labeled[0] || null;
  }
  let lastWritten = '';
  function setComposerText(text) {
    const el = findComposer();
    if (!el) return false;
    el.focus();
    if (el.tagName === 'TEXTAREA' || el.tagName === 'INPUT') {
      const proto = el.tagName === 'TEXTAREA' ? HTMLTextAreaElement.prototype : HTMLInputElement.prototype;
      const desc = Object.getOwnPropertyDescriptor(proto, 'value');
      if (desc && desc.set) desc.set.call(el, text);
      else el.value = text;
      el.dispatchEvent(new InputEvent('input', { bubbles: true, data: text, inputType: 'insertText' }));
      lastWritten = text;
      return true;
    }
    if (el.isContentEditable) {
      const sel = document.getSelection();
      const range = document.createRange();
      range.selectNodeContents(el);
      sel.removeAllRanges();
      sel.addRange(range);
      const ok = document.execCommand('insertText', false, text);
      if (!ok) {
        el.textContent = text;
        el.dispatchEvent(new InputEvent('input', { bubbles: true, data: text, inputType: 'insertText' }));
      }
      lastWritten = text;
      return true;
    }
    return false;
  }
  function pressEnter() {
    const el = findComposer();
    if (!el) return;
    el.focus();
    el.dispatchEvent(new KeyboardEvent('keydown', {
      key: 'Enter', code: 'Enter', keyCode: 13, which: 13, bubbles: true, cancelable: true,
    }));
  }
  function findComposerMicButton() {
    const buttons = [...document.querySelectorAll('button')];
    const byLabel = buttons.find((b) => /音声入力|dictat/i.test(labelOf(b)) && !/オプション|options/i.test(labelOf(b)));
    if (byLabel) return byLabel;
    const composer = findComposer();
    if (!composer) return null;
    const send = findSendButton();
    const cr = composer.getBoundingClientRect();
    const sr = send ? send.getBoundingClientRect() : null;
    const candidates = buttons.filter((b) => {
      if (b === send) return false;
      const r = b.getBoundingClientRect();
      if (/送信|send|添付|attach|ファイル|オプション|options|設定/i.test(labelOf(b))) return false;
      if (r.width < 24 || r.width > 56 || Math.abs(r.width - r.height) > 12) return false;
      if (Math.abs((r.top + r.height / 2) - (cr.top + cr.height / 2)) > 70) return false;
      if (r.left < cr.left + cr.width * 0.45) return false;
      if (sr && r.left > sr.left - 4) return false;
      return true;
    });
    candidates.sort((a, b) => b.getBoundingClientRect().left - a.getBoundingClientRect().left);
    return candidates[0] || null;
  }

  // ---------- 狀態顯示 ----------
  function ensureMic() {
    let ind = document.getElementById('mai-mic-indicator');
    if (ind) return ind;
    if (!document.getElementById('mai-mic-style')) {
      const st = document.createElement('style');
      st.id = 'mai-mic-style';
      st.textContent = '@keyframes mai-mic-bounce{0%{transform:translateY(0) scale(1)}35%{transform:translateY(-3px) scale(1.05)}100%{transform:translateY(0) scale(1)}}' +
        '#mai-mic-indicator.mai-bounce{animation:mai-mic-bounce .45s ease}' +
        '#mai-caption{position:fixed;z-index:2147483646;left:50%;transform:translateX(-50%);bottom:88px;max-width:min(560px,92vw);' +
        'background:rgba(20,20,20,.88);color:#fff;border-radius:12px;padding:8px 12px;font-size:14px;line-height:1.45;' +
        'pointer-events:none;display:none;white-space:pre-wrap}';
      document.head.appendChild(st);
    }
    ind = document.createElement('div');
    ind.id = 'mai-mic-indicator';
    ind.style.cssText = 'position:fixed;left:14px;top:14px;z-index:2147483646;width:36px;height:36px;display:flex;align-items:center;justify-content:center;cursor:pointer;background:transparent;filter:drop-shadow(0 1px 2px rgba(0,0,0,.35));';
    ind.innerHTML = '<svg width="22" height="22" viewBox="0 0 24 24" fill="none" stroke="#9aa0a6" stroke-width="2.2" stroke-linecap="round" stroke-linejoin="round"><rect x="9" y="2" width="6" height="12" rx="3"/><path d="M5 10a7 7 0 0 0 14 0"/><line x1="12" y1="19" x2="12" y2="22"/></svg>';
    ind.addEventListener('click', (e) => {
      e.preventDefault();
      e.stopPropagation();
      /* 對講設定已取消（按住 T 發話） */
    });
    document.body.appendChild(ind);
    const cap = document.createElement('div');
    cap.id = 'mai-caption';
    document.body.appendChild(cap);
    return ind;
  }
  let fadedBtn = null;
  function positionMic() {
    const ind = document.getElementById('mai-mic-indicator');
    if (!ind) return;
    const btn = findComposerMicButton();
    if (fadedBtn && fadedBtn !== btn) fadedBtn.style.removeProperty('opacity');
    fadedBtn = btn;
    if (btn) {
      btn.style.setProperty('opacity', '0', 'important');
      const r = btn.getBoundingClientRect();
      const size = Math.max(32, r.width);
      ind.style.left = (r.left + r.width / 2 - size / 2) + 'px';
      ind.style.top = (r.top + r.height / 2 - size / 2) + 'px';
      ind.style.width = size + 'px';
      ind.style.height = size + 'px';
    } else {
      ind.style.left = '14px';
      ind.style.top = '14px';
      ind.style.width = '36px';
      ind.style.height = '36px';
    }
  }
  function setMic(color, title) {
    const ind = ensureMic();
    const svg = ind.querySelector('svg');
    const stroke = color === 'green' ? '#22b455' : color === 'orange' ? '#f08c00' : color === 'red' ? '#e03131' : color === 'blue' ? '#4dabf7' : '#9aa0a6';
    if (svg) svg.setAttribute('stroke', stroke);
    ind.title = title + '（按住 T 說話，Alt+M 開關）';
    positionMic();
  }
  function bounceMic() {
    const ind = document.getElementById('mai-mic-indicator');
    if (!ind) return;
    ind.classList.remove('mai-bounce');
    void ind.offsetWidth;
    ind.classList.add('mai-bounce');
  }
  function showCaption(text) {
    const cap = document.getElementById('mai-caption');
    if (!cap) return;
    if (!text) { cap.style.display = 'none'; cap.textContent = ''; return; }
    cap.style.display = 'block';
    cap.textContent = text;
  }

  function wakeTitle() {
    return '按住 T 說話，放開送出';
  }
  function goWake(note) {
    voice.mode = voice.want ? 'wake' : 'off';
    voice.buffer = '';
    voice.interim = '';
    voice.wakePrev = '';
    voice.wakePieces = [];
    voice.replaceOnFinal = false;
    voice.replyAudio = null;
    showCaption('');
    if (!voice.want) setMic('red', '聆聽已關閉（Alt+M 開啟）');
    else setMic('gray', note || wakeTitle());
  }
  function enterDictate(seed, replaceOnFinal) {
    voice.mode = 'dictate';
    voice.buffer = stripWake(seed || '');
    voice.interim = '';
    voice.dictateAt = Date.now();
    voice.lastVoiceAt = Date.now();
    voice.graceUntil = Date.now() + 1500;
    voice.replaceOnFinal = !!replaceOnFinal;
    voice.lastPiece = '';
    voice.wakePieces = [];
    showCaption(voice.buffer || '聽寫中…');
    setMic('green', '聽寫中，停一下就送出（Esc 取消）');
  }
  function cancelToWake(note) {
    if (lastWritten && findComposer()) {
      const el = findComposer();
      const cur = ('value' in el ? el.value : el.textContent) || '';
      if (cur.trim() === lastWritten.trim()) setComposerText('');
    }
    goWake(note);
  }

  // ---------- 辨識工作階段 ----------
  function scheduleStart(delay) {
    if (voice.startTimer || !voice.want || document.hidden) return;
    voice.startTimer = setTimeout(() => {
      voice.startTimer = null;
      ensureRecog();
    }, delay);
  }
  function ensureRecog() {
    if (!SR) { setMic('red', '此瀏覽器不支援語音辨識，請用 Chrome'); voice.want = false; return; }
    if (!voice.want || voice.running || voice.starting || document.hidden) return;
    const gen = ++voice.generation;
    const r = new SR();
    voice.rec = r;
    r.lang = localStorage.getItem(LANG_STORE) === 'en-US' ? 'en-US' : 'ja-JP';
    r.continuous = true;
    r.interimResults = true;
    r.maxAlternatives = 5;
    r.onstart = () => {
      if (gen !== voice.generation) return;
      voice.running = true;
      voice.starting = false;
      voice.backoff = 280;
      voice.sessionAt = Date.now();
      voice.lastEventAt = Date.now();
      voice.resultSinceSpeech = true;
      if (voice.training) setMic('green', '錄製樣本中，說一句、停一下');
      else if (voice.mode === 'dictate') setMic('green', '聽寫中，停一下就送出（Esc 取消）');
      else if (voice.mode === 'off') voice.mode = 'wake';
      if (voice.mode === 'wake') setMic('gray', wakeTitle());
    };
    r.onresult = (e) => {
      if (gen !== voice.generation) return;
      voice.lastEventAt = Date.now();
      voice.resultSinceSpeech = true;
      voice.backoff = 280;
      handleResult(e);
    };
    r.onspeechstart = () => {
      if (gen !== voice.generation) return;
      voice.speechAt = Date.now();
      voice.resultSinceSpeech = false;
      voice.lastEventAt = Date.now();
      voice.speaking = true;
      // 正在說話就重置靜默計時：辨識結果有時會遲到，不能因為結果沒來就切斷長句
      if (voice.mode === 'dictate') voice.lastVoiceAt = Date.now();
      bounceMic();
    };
    r.onspeechend = () => {
      if (gen !== voice.generation) return;
      voice.lastEventAt = Date.now();
      voice.speaking = false;
      // 停頓從說完那一刻起算，給滿 silenceMs，不被前面的結果間隔吃掉
      if (voice.mode === 'dictate') voice.lastVoiceAt = Date.now();
    };
    r.onerror = (e) => {
      if (gen !== voice.generation) return;
      voice.lastError = e.error || '';
      voice.lastEventAt = Date.now();
      if (voice.mode === 'dictate') voice.lastDictateEnd = 'error:' + (e.error || 'unknown');
      if (e.error === 'not-allowed' || e.error === 'service-not-allowed') {
        voice.want = false;
        voice.mode = 'off';
        setMic('red', '麥克風未授權。允許後按 Alt+M');
      } else if (e.error === 'network' || e.error === 'audio-capture') {
        setMic('orange', '辨識中斷（' + e.error + '），重連中');
      }
    };
    r.onend = () => {
      if (r === voice.rec) {
        voice.running = false;
        voice.starting = false;
        voice.speaking = false;
      }
      if (gen !== voice.generation) return;
      if (!voice.want || document.hidden || voice.mode !== 'dictate') return;
      scheduleStart(voice.backoff);
      voice.backoff = Math.min(1600, voice.backoff + 160);
    };
    voice.starting = true;
    voice.lastError = '';
    try { r.start(); }
    catch (err) {
      voice.starting = false;
      voice.lastError = String(err && err.message || err);
      scheduleStart(400);
    }
  }
  function recycle(reason) {
    voice.lastError = reason;
    const r = voice.rec;
    if (!r) { scheduleStart(200); return; }
    try { r.abort(); } catch (_) {}
    // onend 若不觸發，running 會卡住沒人重啟；主動排程，generation 會擋掉舊工作階段
    voice.running = false;
    voice.starting = false;
    voice.speaking = false;
    scheduleStart(500);
  }
  function startVoice() {
    if (!SR) { setMic('red', '此瀏覽器不支援語音辨識，請用 Chrome'); return; }
    voice.want = true;
    voice.mode = 'wake';
    setMic('gray', wakeTitle());
  }
  function stopVoice() {
    voice.want = false;
    voice.training = false;
    voice.mode = 'off';
    if (voice.startTimer) { clearTimeout(voice.startTimer); voice.startTimer = null; }
    try { if (voice.rec) voice.rec.abort(); } catch (_) {}
    showCaption('');
    setMic('red', '聆聽已關閉（Alt+M 開啟）');
  }

  function handleResult(e) {
    let finalText = '';
    let interimText = '';
    for (let i = e.resultIndex; i < e.results.length; i++) {
      const alts = [...e.results[i]].map((a) => a.transcript);
      const pick = alts.find((t) => /[a-zA-Z]{2,}/.test(t)) || alts[0] || '';
      if (e.results[i].isFinal) finalText += pick;
      else interimText += pick;
    }
    finalText = finalText.trim();
    interimText = interimText.trim();
    const heard = finalText || interimText;
    if (heard) {
      voice.lastHeard = heard.slice(-40);
      bounceMic();
    }
    if (voice.training) {
      const statusEl = document.getElementById('mai-wake-status');
      if (heard && statusEl) statusEl.textContent = '聽到：' + heard;
      if (finalText) { pushTrainingSample(finalText); recycle('training-cycle'); }
      else if (interimText) {
        if (voice.trainingTimer) clearTimeout(voice.trainingTimer);
        const snapshot = interimText;
        voice.trainingTimer = setTimeout(() => {
          if (voice.training) { pushTrainingSample(snapshot); recycle('training-cycle'); }
        }, 1200);
      }
      return;
    }
    // 播放中與冷卻中丟棄結果，避免喇叭回灌被送出去
    if (voice.mode === 'play' || voice.mode === 'cooldown' || voice.mode === 'sending') return;
    if (voice.mode === 'wait') return; // 等語音時不聽寫，按 T 才說話
    if (voice.mode !== 'dictate') return;
    // interim 不是只拿來顯示：長句常常整段還沒 final，畫面看得到、buffer 卻是空的。
    // 必須把 interim 存下來，否則 8 秒空等判定會把對講關掉，靜默送出也會把這段丟掉。
    const interimPiece = interimText
      ? (Date.now() < voice.graceUntil || voice.replaceOnFinal ? stripWake(interimText) : interimText)
      : '';
    if (voice.replaceOnFinal && !finalText) {
      voice.interim = interimPiece;
      voice.lastVoiceAt = Date.now();
      showCaption(interimPiece || '聽寫中…');
      return;
    }
    if (finalText) {
      if (voice.replaceOnFinal) {
        voice.replaceOnFinal = false;
        voice.buffer = stripWake(finalText);
      } else {
        let piece = finalText;
        if (Date.now() < voice.graceUntil) piece = stripWake(piece);
        if (piece && !(piece === voice.lastPiece && Date.now() - voice.lastPieceAt < 1200)) {
          voice.buffer = joinPhrase(voice.buffer, piece);
          voice.lastPiece = piece;
          voice.lastPieceAt = Date.now();
        }
      }
      voice.interim = interimPiece;
      // final 到了代表這段說完了；speechend 若漏掉，也不要讓 speaking 卡住拖慢送出。
      // 之後若繼續說，interim 結果會持續重置靜默計時，不會被切。
      if (!interimPiece) voice.speaking = false;
      voice.lastVoiceAt = Date.now();
      showCaption(joinPhrase(voice.buffer, voice.interim));
    } else if (interimText) {
      voice.interim = interimPiece;
      voice.lastVoiceAt = Date.now();
      showCaption(joinPhrase(voice.buffer, voice.interim));
    }
  }

  function pushTrainingSample(text) {
    const t = String(text || '').trim();
    if (!t || voice.trainingSamples.length >= 10) return;
    if (t === voice.lastTrain.text && Date.now() - voice.lastTrain.at < 1500) return;
    voice.lastTrain = { text: t, at: Date.now() };
    voice.trainingSamples.push(t);
    const listEl = document.getElementById('mai-wake-list');
    if (listEl) listEl.innerHTML = voice.trainingSamples.map((s) => '<li>' + esc(s) + '</li>').join('');
    const statusEl = document.getElementById('mai-wake-status');
    if (statusEl) statusEl.textContent = '已收下第 ' + voice.trainingSamples.length + ' 個：' + t;
    if (voice.trainingSamples.length >= 10) {
      voice.training = false;
      const startBtn = document.getElementById('mai-wake-start');
      if (startBtn) startBtn.textContent = '錄滿十遍，按儲存';
    }
  }

  // ---------- 送出與等語音 ----------
  function sendUtterance(text) {
    const payload = String(text || '').trim();
    if (!payload || voice.mode === 'sending') return;
    const token = ++voice.sendToken;
    voice.mode = 'sending';
    voice.buffer = '';
    voice.interim = '';
    showCaption(payload);
    setMic('orange', '送出中');
    const attempt = (n) => {
      if (token !== voice.sendToken) return;
      setComposerText(payload);
      const btn = findSendButton();
      const disabled = btn && (btn.disabled || btn.getAttribute('aria-disabled') === 'true');
      if (btn && !disabled) {
        btn.click();
        armReply();
        return;
      }
      if (n >= 6) {
        pressEnter();
        armReply();
        voice.lastError = btn ? 'send-disabled' : 'send-not-found';
        return;
      }
      setTimeout(() => attempt(n + 1), 90);
    };
    setTimeout(() => attempt(0), 60);
  }
  function baselineReply() {
    document.querySelectorAll('audio').forEach((a) => {
      const k = a.currentSrc || a.src;
      if (k) voice.baselineSrc.add(k);
    });
    document.querySelectorAll('button').forEach((b) => voice.baselineBtns.add(b));
  }
  function armReply() {
    voice.mode = 'wait';
    // TTS 冷啟動＋生圖時回覆語音可能晚到，2 分鐘不夠；等 5 分鐘。
    // wait 中開口說話會直接進聽寫，不會被這個窗卡住。
    voice.replyArmAt = Date.now();
    voice.replyUntil = voice.replyArmAt + 300000;
    voice.replyGraceUntil = 0;
    voice.replyAudio = null;
    voice.baselineSrc = new Set();
    voice.handledSrc = new Set();
    voice.pendingSrc = new Set();
    voice.baselineBtns = new WeakSet();
    baselineReply();
    voice.baselineRes = new Set(performance.getEntriesByType('resource').map((r) => r.name));
    voice.baselineRows = new WeakSet(document.querySelectorAll('[data-testid="hatch-chat-attachment-presentation-audio"]'));
    showCaption('');
    setMic('orange', '等咱的語音');
  }
  function inRightColumn(el) {
    if (columnEl && columnEl.contains(el)) return true;
    const r = el.getBoundingClientRect();
    return r.width > 0 && r.left > window.innerWidth * 0.72;
  }
  function isStrictPlay(b) {
    const label = labelOf(b);
    if (!/再生|play/i.test(label)) return false;
    if (/一時停止|pause|停止|オプション/i.test(label)) return false;
    return true;
  }
  function watchAsReply(a) {
    const k = a.currentSrc || a.src || '';
    if (k && (voice.handledSrc.has(k) || voice.baselineSrc.has(k))) return;
    if (k) voice.pendingSrc.add(k);
    let playingSince = 0;
    let tries = 0;
    const check = () => {
      if (voice.mode !== 'wait' && voice.mode !== 'play') return;
      if (a.ended) { if (k) voice.pendingSrc.delete(k); return; }
      if (a.paused) {
        playingSince = 0;
        if (tries++ < 12) { setTimeout(check, 200); return; }
        if (k) voice.pendingSrc.delete(k);
        return;
      }
      if (a.duration && isFinite(a.duration) && a.duration < 0.75) {
        if (k) voice.pendingSrc.delete(k);
        return;
      }
      if (!playingSince) playingSince = Date.now();
      if (Date.now() - playingSince < 380) { setTimeout(check, 180); return; }
      if (k) voice.handledSrc.add(k);
      voice.replyAudio = a;
      voice.mode = 'play';
      setMic('blue', '咱在說話');
    };
    check();
  }
  function scanReply() {
    if (voice.mode !== 'wait') return;
    if (Date.now() > voice.replyUntil) {
      goWake('這次回覆沒有語音。說 hey マイ');
      return;
    }
    // 新對話跳轉後的短暫緩衝：這段時間出現的音訊/按鈕只標記為基準、不播，
    // 避免把跳轉後才渲染出來的既有語音當新回覆。真正的回覆語音不會這麼快到。
    if (Date.now() < voice.replyGraceUntil) {
      baselineReply();
      // 刪除對話後自動載入別的舊對話時，頁面會一次冒出多則既有語音；
      // 真正的新對話首句回覆不會在緩衝期內出現兩則以上語音。
      // 一旦偵測到，取消等語音，免得緩衝結束後把舊語音當新回覆播。
      const playBtns = [...document.querySelectorAll('button')].filter((b) => isStrictPlay(b) && !inRightColumn(b)).length;
      if (voice.baselineSrc.size - voice.navBaseAudio >= 2 || playBtns - voice.navBasePlayBtns >= 2) {
        voice.lastNav += ' old-chat-detected';
        voice.sendToken++;
        if (voice.want) goWake('已切換對話，不播舊語音。說 hey マイ');
        else voice.mode = 'off';
      }
      return;
    }
    const resUrls = performance.getEntriesByType('resource').map((r) => r.name)
      .filter((u) => /\.(mp3|wav|m4a|ogg)(\?|$)/i.test(u) && !(voice.baselineRes && voice.baselineRes.has(u)) && !voice.handledSrc.has(u));
    if (resUrls.length) {
      const url = resUrls[resUrls.length - 1];
      voice.handledSrc.add(url);
      voice.lastResUrl = url.slice(-60);
      const a = new (pageWin.Audio || Audio)(url); a.volume = 1;
      a.play().then(() => { voice.replyAudio = a; voice.mode = 'play'; setMic('blue', '咱在說話'); }).catch(() => {});
      return;
    }
    document.querySelectorAll('[data-testid="hatch-chat-attachment-presentation-audio"]').forEach((row) => {
      if (voice.baselineRows && voice.baselineRows.has(row)) return;
      if (voice.baselineRows) voice.baselineRows.add(row);
      const b = row.querySelector('button');
      if (b) b.click();
    });
    let foundAudio = false;
    document.querySelectorAll('audio').forEach((a) => {
      const k = a.currentSrc || a.src || '';
      if (!k || voice.baselineSrc.has(k) || voice.handledSrc.has(k) || voice.pendingSrc.has(k)) return;
      if (inRightColumn(a)) return;
      foundAudio = true;
      if (a.paused) a.play().catch(() => {});
      watchAsReply(a);
    });
    if (foundAudio) return;
    document.querySelectorAll('button').forEach((b) => {
      if (voice.baselineBtns.has(b)) return;
      voice.baselineBtns.add(b);
      if (inRightColumn(b)) return;
      let voiceLike = false;
      let anc = b.parentElement;
      for (let d = 0; anc && d < 4; d++, anc = anc.parentElement) {
        if (/\d+:\d{2}/.test(anc.textContent || '') && (anc.textContent || '').length < 40) { voiceLike = true; break; }
      }
      if (!isStrictPlay(b) && !voiceLike) return;
      b.click();
    });
  }
  document.addEventListener('playing', (ev) => {
    const a = ev.target;
    if (!a || a.tagName !== 'AUDIO') return;
    if (voice.mode !== 'wait' && voice.mode !== 'play') return;
    const k = a.currentSrc || a.src || '';
    if (k && voice.baselineSrc.has(k)) return;
    if (inRightColumn(a)) return;
    watchAsReply(a);
  }, true);
  document.addEventListener('ended', (ev) => {
    const a = ev.target;
    if (!a || a.tagName !== 'AUDIO') return;
    if (voice.mode !== 'play') return;
    if (voice.replyAudio && a !== voice.replyAudio) return;
    setTimeout(() => {
      const still = [...document.querySelectorAll('audio')].some((x) => !x.paused && !x.ended && x.currentTime > 0.2);
      if (still || voice.mode !== 'play') return;
      goWake(); // 播完回待命，按 T 再說話（不再自動再聽）
    }, 280);
  }, true);

  function tickVoice() {
    const now = Date.now();
    // PTT：只在按住 T 聽寫時維持辨識；聾掉（有聲音無結果 6 秒）換新階段。
    if (voice.mode === 'dictate' && voice.pttHeld && !document.hidden) {
      if (!voice.running && !voice.starting && !voice.startTimer) scheduleStart(150);
      if (voice.running && !voice.resultSinceSpeech && voice.speechAt && now - voice.speechAt > 6000) {
        voice.lastDictateEnd = 'recycle-deaf';
        recycle('deaf-after-speech');
      }
    }
    if (voice.mode === 'wake' && now - voice.lastEventAt > 4000) showCaption('');
  }

  // ---------- 喚醒詞設定 ----------
  function openWakeSettings() {
    let panel = document.getElementById('mai-wake-settings');
    if (panel) { panel.remove(); voice.training = false; return; }
    panel = document.createElement('div');
    panel.id = 'mai-wake-settings';
    panel.style.cssText = 'position:fixed;right:16px;bottom:110px;z-index:2147483647;background:#fff;color:#222;border-radius:14px;padding:16px;width:340px;box-shadow:0 12px 40px rgba(0,0,0,.22);font-size:13px;';
    panel.innerHTML =
      '<div style="font-weight:700;font-size:15px;margin-bottom:6px;">喚醒詞設定</div>' +
      '<div style="color:#666;margin-bottom:8px;">說十遍你要的喚醒詞再儲存。沒儲存時用「hey マイ」，「ヘマイ」這種聽法也認。</div>' +
      '<ol id="mai-wake-list" style="margin:0 0 6px;padding-left:20px;min-height:48px;"></ol>' +
      '<div id="mai-wake-status" style="color:#7a5ac8;min-height:18px;margin-bottom:8px;"></div>' +
      '<div style="display:flex;gap:8px;">' +
      '<button id="mai-wake-start" type="button" style="flex:1;padding:7px;border-radius:8px;border:1px solid #ccc;background:#7a5ac8;color:#fff;cursor:pointer;">開始錄製</button>' +
      '<button id="mai-wake-save" type="button" style="flex:1;padding:7px;border-radius:8px;border:1px solid #ccc;background:#fff;cursor:pointer;">儲存清單</button>' +
      '<button id="mai-wake-clear" type="button" style="padding:7px 10px;border-radius:8px;border:1px solid #ccc;background:#fff;cursor:pointer;">清除</button>' +
      '</div>' +
      '<label style="display:flex;gap:6px;align-items:center;margin-top:10px;">辨識語言' +
      '<select id="mai-recog-lang" style="flex:1;padding:5px;border-radius:8px;border:1px solid #ccc;">' +
      '<option value="ja-JP">日文（英文混說也可）</option>' +
      '<option value="en-US">English</option></select></label>' +
      '<label style="display:flex;gap:6px;align-items:center;margin-top:8px;">說完停頓' +
      '<select id="mai-silence" style="flex:1;padding:5px;border-radius:8px;border:1px solid #ccc;">' +
      '<option value="1000">1.0 秒（快，容易切斷）</option>' +
      '<option value="1500">1.5 秒</option>' +
      '<option value="2000">2.0 秒（定好的節奏）</option>' +
      '<option value="2200">2.2 秒（長句）</option></select></label>' +
      '<label style="display:flex;gap:6px;align-items:center;margin-top:8px;cursor:pointer;">' +
      '<input type="checkbox" id="mai-auto-relisten"> 語音播完後自動再聽</label>' +
      '<div id="mai-wake-saved" style="color:#888;margin-top:8px;"></div>';
    document.body.appendChild(panel);
    const listEl = panel.querySelector('#mai-wake-list');
    const savedEl = panel.querySelector('#mai-wake-saved');
    const render = () => {
      listEl.innerHTML = voice.trainingSamples.length
        ? voice.trainingSamples.map((t) => '<li>' + esc(t) + '</li>').join('')
        : '<li style="color:#aaa;list-style:none;margin-left:-20px;">尚無樣本</li>';
      savedEl.textContent = wakeVariants.length
        ? '已儲存 ' + wakeVariants.length + ' 個：' + wakeVariants.join('、')
        : '尚未儲存，目前用預設 hey マイ';
    };
    render();
    const langSel = panel.querySelector('#mai-recog-lang');
    langSel.value = localStorage.getItem(LANG_STORE) === 'en-US' ? 'en-US' : 'ja-JP';
    langSel.addEventListener('change', () => {
      try { localStorage.setItem(LANG_STORE, langSel.value); } catch (_) {}
      recycle('lang');
    });
    const silSel = panel.querySelector('#mai-silence');
    silSel.value = String(silenceMs);
    silSel.addEventListener('change', () => {
      silenceMs = clampSilence(silSel.value);
      try { localStorage.setItem(SILENCE_STORE, String(silenceMs)); } catch (_) {}
    });
    const relistenBox = panel.querySelector('#mai-auto-relisten');
    relistenBox.checked = autoRelisten;
    relistenBox.addEventListener('change', () => {
      autoRelisten = relistenBox.checked;
      try { localStorage.setItem(RELISTEN_STORE, autoRelisten ? '1' : '0'); } catch (_) {}
    });
    panel.querySelector('#mai-wake-start').addEventListener('click', (e) => {
      voice.training = true;
      voice.trainingSamples = [];
      voice.lastTrain = { text: '', at: 0 };
      if (voice.mode === 'dictate') goWake();
      e.target.textContent = '錄製中…說十遍';
      render();
      const statusEl = panel.querySelector('#mai-wake-status');
      if (statusEl) statusEl.textContent = '說一句、停一下';
      if (!voice.want) startVoice();
    });
    panel.querySelector('#mai-wake-save').addEventListener('click', () => {
      voice.training = false;
      if (voice.trainingSamples.length) {
        wakeVariants = [...new Set(voice.trainingSamples)];
        try { localStorage.setItem(WAKE_STORE, JSON.stringify(wakeVariants)); } catch (_) {}
      }
      panel.querySelector('#mai-wake-start').textContent = '開始錄製';
      render();
    });
    panel.querySelector('#mai-wake-clear').addEventListener('click', () => {
      voice.training = false;
      voice.trainingSamples = [];
      wakeVariants = [];
      try { localStorage.removeItem(WAKE_STORE); } catch (_) {}
      panel.querySelector('#mai-wake-start').textContent = '開始錄製';
      render();
    });
    panel.addEventListener('mousedown', (e) => e.stopPropagation());
  }

  document.addEventListener('keydown', (e) => {
    if (e.altKey && (e.key === 'm' || e.key === 'M')) {
      e.preventDefault();
      if (voice.want) stopVoice();
      else startVoice();
      return;
    }
    if (e.key === 'Escape' && voice.mode === 'dictate') {
      e.preventDefault();
      e.stopPropagation();
      cancelToWake('已取消');
    }
  }, true);

  // ---------- 按鍵發話（PTT）：按住 T 說話、放開送出 ----------
  function isEditableTarget(e) {
    const t = e.target;
    return !!(t && (t.tagName === 'TEXTAREA' || t.tagName === 'INPUT' || t.isContentEditable));
  }
  document.addEventListener('keydown', (e) => {
    if (e.repeat || e.altKey || e.ctrlKey || e.metaKey) return;
    if (e.key !== 't' && e.key !== 'T') return;
    if (isEditableTarget(e)) return;
    if (voice.mode === 'dictate' || voice.mode === 'sending' || voice.mode === 'play') return;
    e.preventDefault();
    voice.want = true;
    voice.pttHeld = true;
    try { updatePresence(); } catch (e) {}
    if (voice.pttFlushTimer) { clearTimeout(voice.pttFlushTimer); voice.pttFlushTimer = null; }
    enterDictate('');
    ensureRecog();
  }, true);
  document.addEventListener('keyup', (e) => {
    if (e.key !== 't' && e.key !== 'T') return;
    if (!voice.pttHeld) return;
    voice.pttHeld = false;
    try { updatePresence(); } catch (e) {}
    if (voice.mode !== 'dictate') return;
    setMic('orange', '送出中');
    // 等最後一段 final 到齊再送
    voice.pttFlushTimer = setTimeout(() => {
      voice.pttFlushTimer = null;
      if (voice.mode !== 'dictate' || voice.pttHeld) return;
      const pending = joinPhrase(voice.buffer, voice.interim).trim();
      try { if (voice.rec) voice.rec.abort(); } catch (_) {}
      if (pending) { voice.lastDictateEnd = 'ptt-send'; sendUtterance(pending); }
      else { voice.lastDictateEnd = 'ptt-empty'; goWake('沒聽到內容'); }
    }, 700);
  }, true);

  // 手動打字送出（點送出鈕或 Enter）也要等語音回覆自動播放
  document.addEventListener('click', (e) => {
    if (voice.training) return;
    const btn = e.target && e.target.closest ? e.target.closest('button') : null;
    if (btn && btn === findSendButton()) setTimeout(() => { armReply(); }, 60);
  }, true);
  document.addEventListener('keydown', (e) => {
    if (voice.training) return;
    if (e.key !== 'Enter' || e.shiftKey) return;
    const composer = findComposer();
    if (composer && (e.target === composer || composer.contains(e.target))) {
      setTimeout(() => { armReply(); }, 60);
    }
  }, true);

  let lastHref = location.href;
  function hrefPath(href) {
    try { return new URL(href).pathname; } catch (_) { return String(href || ''); }
  }
  // 還沒拿到對話 id 的網址（首頁／新對話頁）：路徑裡沒有長 id 段
  function looksLikeNewChatHref(href) {
    const segs = hrefPath(href).split('/').filter(Boolean);
    return !segs.some((s) => s.length >= 16);
  }
  function onNavigate() {
    const prevHref = lastHref;
    lastHref = location.href;
    const now = Date.now();
    // 新對話首句送出後，網址會從新對話頁跳到帶 id 的對話頁。
    // 這不是使用者切換對話，不能把剛 arm 的等語音取消，否則首句語音永遠不自動播、
    // 播完再聽的對講也接不起來。只在「剛送出不久＋跳轉前是新對話頁（或路徑沒變）」時保留 wait，
    // 並重新標記基準＋3 秒緩衝，防舊語音誤播。手動切換到別的既有對話仍照舊取消。
    const keepWait = voice.mode === 'wait' && now - voice.replyArmAt < 30000 &&
      (hrefPath(prevHref) === hrefPath(lastHref) || looksLikeNewChatHref(prevHref));
    voice.lastNav = (keepWait ? 'keep-wait ' : 'cancel ') +
      hrefPath(prevHref) + ' -> ' + hrefPath(lastHref) +
      ' armAge=' + Math.round((now - voice.replyArmAt) / 1000) + 's';
    document.querySelectorAll('audio').forEach((a) => { try { a.pause(); } catch (_) {} });
    if (keepWait) {
      baselineReply();
      voice.navBaseAudio = voice.baselineSrc.size;
      voice.navBasePlayBtns = [...document.querySelectorAll('button')].filter((b) => isStrictPlay(b) && !inRightColumn(b)).length;
      // 緩衝拉長到 10 秒：舊對話漸進渲染可能超過 3 秒才把語音元素掛上來；
      // 首句 TTS 冷啟動實測 17 秒以上，10 秒內到的幾乎必是既有語音，只標基準不播。
      voice.replyGraceUntil = now + 10000;
      setMic('orange', '等咱的語音');
      return;
    }
    voice.sendToken++;
    if (voice.want) goWake();
    else voice.mode = 'off';
    try { applyTheme(true); } catch (_) {}
  }

  // ---------- 右欄：沿用原本 v8.3 的定位與縮放，不在啟動時套用存檔倍率 ----------
  const DIVIDER_ID = 'mai-column-divider';
  const STYLE_ID = 'mai-column-style';
  const TOAST_ID = 'mai-column-toast';
  const STORE_KEY = 'mai-avatar-scale-v4';

  let columnEl = null;
  let avatarEl = null;
  let wrapperEl = null;
  let naturalSize = 0;
  let naturalBlockH = 0;
  let scale = 1;
  let pinDx = 0;
  let pinDy = 0;
  let upperEl = null;
  let manualColumn = null;
  let toastShown = false;

  function findColumnDirect() {
    const W = window.innerWidth;
    const H = window.innerHeight;
    const candidates = [];
    document.querySelectorAll('aside, section, div').forEach((el) => {
      if (el.id && el.id.indexOf('mai-') === 0) return;
      const r = el.getBoundingClientRect();
      if (r.right < W - 6) return;
      if (r.height < H * 0.8) return;
      if (r.width < 260 || r.width > 460) return;
      if (r.left < W * 0.55) return;
      candidates.push(el);
    });
    if (!candidates.length) return null;
    const named = candidates.filter((el) => {
      const t = el.textContent || '';
      return t.includes('マイ') && (t.includes('タスク') || t.includes('リンク済み'));
    });
    const pool = named.length ? named : candidates;
    pool.sort((a, b) => a.getBoundingClientRect().width - b.getBoundingClientRect().width);
    return pool[0];
  }

  function findColumnFrom(fromEl) {
    let node = fromEl;
    let found = null;
    while (node && node !== document.body && node !== document.documentElement) {
      const r = node.getBoundingClientRect();
      if (r.right >= window.innerWidth - 6 &&
          r.height >= window.innerHeight * 0.65 &&
          r.width >= 170 && r.width <= window.innerWidth * 0.6) {
        found = node;
      }
      node = node.parentElement;
    }
    return found;
  }

  function findAvatarIn(column) {
    if (!column) return null;
    const col = column.getBoundingClientRect();
    let best = null;
    let bestScore = -1;
    column.querySelectorAll('video, img, canvas').forEach((el) => {
      const r = el.getBoundingClientRect();
      if (r.width < 56 || r.width > 400) return;
      if (Math.abs(r.width - r.height) > Math.max(10, r.width * 0.35)) return;
      if (r.top > window.innerHeight * 0.88) return;
      if (Math.abs((r.left + r.width / 2) - (col.left + col.width / 2)) > col.width * 0.45) return;
      const score = r.width + (el.tagName === 'VIDEO' ? 200 : 0) - r.top * 0.5;
      if (score > bestScore) { bestScore = score; best = el; }
    });
    return best;
  }

  function findWrapper(avatar) {
    let node = avatar.parentElement;
    let fallback = null;
    while (node && node !== columnEl && node !== document.body) {
      const cls = String(node.className || '');
      if (cls.includes('aspect-square')) return node;
      if (!fallback && cls.includes('rounded-full')) fallback = node;
      node = node.parentElement;
    }
    return fallback || avatar.parentElement;
  }

  function findUpperBlock(wrapper) {
    let node = wrapper.parentElement;
    let found = null;
    while (node && node !== columnEl && node !== document.body) {
      const t = node.textContent || '';
      const r = node.getBoundingClientRect();
      if (t.includes('マイ') && r.width <= 380 && r.height <= 560 && r.height >= 200) {
        found = node;
      }
      node = node.parentElement;
    }
    return found;
  }

  function findStatusEl(column) {
    if (!column) return null;
    let found = null;
    column.querySelectorAll('div, span, p').forEach((el) => {
      if ((el.textContent || '').trim() === 'リンク済み') found = el;
    });
    return found;
  }

  function findToolbar(column) {
    if (!column) return null;
    const col = column.getBoundingClientRect();
    let best = null;
    column.querySelectorAll('div').forEach((el) => {
      const r = el.getBoundingClientRect();
      if (r.width < col.width * 0.7 || r.width > col.width + 4) return;
      if (r.height < 34 || r.height > 68) return;
      if (r.top < 240) return;
      const icons = el.querySelectorAll('svg, button').length;
      if (icons < 3) return;
      if (!best || r.top < best.getBoundingClientRect().top) best = el;
    });
    return best;
  }

  function hidePencil() {
    return; // v10 右欄簡化：移除拉桿/定位/縮放/名字覆蓋，鉛筆恢復顯示
    if (!columnEl || !wrapperEl) return;
    const wr = wrapperEl.getBoundingClientRect();
    columnEl.querySelectorAll('button, a').forEach((el) => {
      const r = el.getBoundingClientRect();
      if (r.width < 20 || r.width > 52 || Math.abs(r.width - r.height) > 8) return;
      if (r.top < 110) return;
      if (r.bottom > wr.bottom + 80) return;
      if (r.left < wr.left - 20) return;
      el.style.setProperty('display', 'none', 'important');
    });
  }

  function ensureNameOverlay() {
    let o = document.getElementById('mai-name-status');
    if (o) return o;
    o = document.createElement('div');
    o.id = 'mai-name-status';
    o.innerHTML = '<div id="mai-overlay-name" style="font-weight:700;font-size:15px;line-height:1.3;">マイ</div>' +
      '<div id="mai-overlay-status" style="font-size:12px;color:#1a9e4b;line-height:1.3;"></div>';
    o.style.cssText = 'position:fixed;z-index:2147483646;text-align:center;pointer-events:none;' +
      'background:rgba(255,255,255,.85);border-radius:10px;padding:2px 0;';
    document.body.appendChild(o);
    return o;
  }

  function syncNameStatus() {
    return; // v10 右欄簡化：移除拉桿/定位/縮放/名字覆蓋，鉛筆恢復顯示
    if (!columnEl) return;
    let nameEl = null;
    const small = [];
    columnEl.querySelectorAll('div, span, p').forEach((el) => {
      const t = (el.textContent || '').trim();
      if (!t || t.length > 40) return;
      const r = el.getBoundingClientRect();
      if (r.height > 44 || r.width > 260 || r.top > 640) return;
      if (el.querySelector('video, img, canvas')) return;
      small.push({ el, t, r });
      if (t === 'マイ' && (!nameEl || r.top < nameEl.r.top)) nameEl = { el, t, r };
    });
    let statusText = '';
    if (nameEl) {
      let bestDist = Infinity;
      small.forEach(({ t, r }) => {
        if (t === 'マイ') return;
        if (/タスク|すべて見る|今日/.test(t)) return;
        const dist = r.top - nameEl.r.bottom;
        if (dist >= -6 && dist < 90 && dist < bestDist) {
          bestDist = dist;
          statusText = t;
        }
      });
    }
    const n = document.getElementById('mai-overlay-name');
    const st = document.getElementById('mai-overlay-status');
    if (n && nameEl) n.textContent = nameEl.t;
    if (st && statusText) st.textContent = '● ' + statusText;
  }

  function hideOriginalNameStatus() {
    return; // v10 右欄簡化：移除拉桿/定位/縮放/名字覆蓋，鉛筆恢復顯示
    if (!columnEl) return;
    columnEl.querySelectorAll('div, span, p').forEach((el) => {
      const t = (el.textContent || '').trim();
      if (t !== 'マイ' && t !== 'リンク済み') return;
      const r = el.getBoundingClientRect();
      if (r.height > 44 || r.width > 220) return;
      if (el.querySelector('video, img, canvas')) return;
      el.style.setProperty('visibility', 'hidden', 'important');
    });
  }

  function ensureStyle() {
    if (document.getElementById(STYLE_ID)) return;
    const s = document.createElement('style');
    s.id = STYLE_ID;
    s.textContent = `
      #${DIVIDER_ID} {
        position: fixed; height: 12px;
        cursor: ns-resize; z-index: 2147483647;
        background: transparent; touch-action: none;
      }
      #${DIVIDER_ID}:hover, #${DIVIDER_ID}.mai-dragging {
        background: rgba(120, 90, 200, .18);
      }
      #${DIVIDER_ID}::after {
        content: ''; position: absolute; top: 50%; left: 50%;
        transform: translate(-50%, -50%);
        width: 56px; height: 4px; border-radius: 2px;
        background: rgba(120, 90, 200, .55);
      }
    `;
    document.head.appendChild(s);
  }

  function applyScale(next) {
    return; // v10 右欄簡化：移除拉桿/定位/縮放/名字覆蓋，鉛筆恢復顯示
    if (!wrapperEl || !columnEl || !naturalSize) return;
    const colW = columnEl.getBoundingClientRect().width;
    const maxScale = Math.max(1, (colW - 24) / naturalSize);
    const minScale = Math.min(1, 96 / naturalSize);
    scale = Math.min(maxScale, Math.max(minScale, next));
    wrapperEl.style.setProperty('transform',
      'translate(' + pinDx + 'px,' + pinDy + 'px) scale(' + scale + ')', 'important');
    wrapperEl.style.setProperty('transform-origin', 'top center', 'important');
    const extra = Math.min(280, naturalSize * (scale - 1));
    if (upperEl && columnEl) {
      let section = upperEl;
      while (section.parentElement && section.parentElement !== columnEl) {
        section = section.parentElement;
      }
      let spacer = document.getElementById('mai-spacer');
      if (!spacer || spacer.previousElementSibling !== section) {
        if (spacer) spacer.remove();
        spacer = document.createElement('div');
        spacer.id = 'mai-spacer';
        spacer.style.cssText = 'width:100%;flex:0 0 auto;pointer-events:none;';
        section.after(spacer);
      }
      spacer.style.height = Math.max(0, extra) + 'px';
    }
    columnEl.querySelectorAll('div, span, p').forEach((el) => {
      const t = (el.textContent || '').trim();
      if (t === 'マイ' || t === 'リンク済み') {
        el.style.setProperty('transform', 'translateY(' + extra + 'px)', 'important');
        el.style.setProperty('position', 'relative', 'important');
        el.style.setProperty('z-index', '9999', 'important');
        el.style.setProperty('background', 'rgba(255,255,255,.85)', 'important');
        el.style.setProperty('border-radius', '8px', 'important');
        el.style.setProperty('padding', '1px 8px', 'important');
        let anc = el.parentElement;
        while (anc && anc !== columnEl && anc !== document.body) {
          if (getComputedStyle(anc).position === 'static') {
            anc.style.setProperty('position', 'relative', 'important');
          }
          anc.style.setProperty('z-index', '9998', 'important');
          anc = anc.parentElement;
        }
      }
    });
    hidePencil();
    let node = wrapperEl.parentElement;
    while (node && node !== document.body) {
      node.style.setProperty('overflow', 'visible', 'important');
      node = node.parentElement;
    }
    positionDivider();
  }

  function resetScale() {
    return; // v10 右欄簡化：移除拉桿/定位/縮放/名字覆蓋，鉛筆恢復顯示
    try { localStorage.removeItem(STORE_KEY); } catch (_) {}
    scale = 1;
    pinDx = 0;
    pinDy = 0;
    if (wrapperEl) {
      wrapperEl.style.removeProperty('transform');
      wrapperEl.style.removeProperty('transform-origin');
      wrapperEl.style.removeProperty('margin-bottom');
    }
    const spacer = document.getElementById('mai-spacer');
    if (spacer) spacer.remove();
    if (columnEl) {
      columnEl.querySelectorAll('div, span, p').forEach((el) => {
        const t = (el.textContent || '').trim();
        if (t === 'マイ' || t === 'リンク済み') el.style.removeProperty('transform');
      });
    }
    requestAnimationFrame(positionDivider);
  }

  function positionDivider() {
    return; // v10 右欄簡化：移除拉桿/定位/縮放/名字覆蓋，鉛筆恢復顯示
    const d = document.getElementById(DIVIDER_ID);
    if (!d || !columnEl) return;
    const col = columnEl.getBoundingClientRect();
    if (col.width === 0 || col.left >= window.innerWidth - 10 || !document.contains(columnEl)) {
      d.style.display = 'none';
      const o = document.getElementById('mai-name-status');
      if (o) o.style.display = 'none';
      return;
    }
    d.style.display = '';
    const toolbar = findToolbar(columnEl);
    const status = findStatusEl(columnEl);
    const anchorTop = toolbar
      ? toolbar.getBoundingClientRect().top
      : (status ? status.getBoundingClientRect().bottom + 16 : col.top + 300);
    d.style.left = col.left + 'px';
    d.style.width = col.width + 'px';
    d.style.top = (anchorTop - 14) + 'px';
    const o = ensureNameOverlay();
    o.style.left = (col.left + col.width / 2 - 70) + 'px';
    o.style.width = '140px';
    o.style.top = (anchorTop - 64) + 'px';
    o.style.display = '';
    hideOriginalNameStatus();
    syncNameStatus();
  }

  function buildDivider() {
    return; // v10 右欄簡化：移除拉桿/定位/縮放/名字覆蓋，鉛筆恢復顯示
    let d = document.getElementById(DIVIDER_ID);
    if (d) return d;
    d = document.createElement('div');
    d.id = DIVIDER_ID;
    d.title = '上下拖動：往下拉頭像放大、下區變小；雙擊恢復預設';
    document.body.appendChild(d);
    let drag = null;
    d.addEventListener('pointerdown', (e) => {
      drag = { startY: e.clientY, startScale: scale };
      d.classList.add('mai-dragging');
      d.setPointerCapture(e.pointerId);
      e.preventDefault();
    });
    d.addEventListener('pointermove', (e) => {
      if (!drag || !naturalSize) return;
      applyScale(drag.startScale + (e.clientY - drag.startY) / naturalSize);
    });
    const endDrag = () => {
      if (!drag) return;
      drag = null;
      d.classList.remove('mai-dragging');
      try { localStorage.setItem(STORE_KEY, String(scale)); } catch (_) {}
    };
    d.addEventListener('pointerup', endDrag);
    d.addEventListener('pointercancel', endDrag);
    d.addEventListener('dblclick', resetScale);
    window.addEventListener('resize', positionDivider);
    window.addEventListener('scroll', positionDivider, true);
    return d;
  }

  function showToast(msg) {
    if (toastShown) return;
    toastShown = true;
    const t = document.createElement('div');
    t.id = TOAST_ID;
    t.textContent = msg;
    t.style.cssText = 'position:fixed;right:16px;bottom:16px;z-index:2147483647;background:#333;color:#fff;padding:10px 14px;border-radius:10px;font-size:13px;max-width:320px;box-shadow:0 8px 28px rgba(0,0,0,.25);';
    document.body.appendChild(t);
    setTimeout(() => t.remove(), 9000);
  }


  // ---------- 主題：和室背景＋左右側欄毛玻璃＋頭像背後背景（Alt+B 開關）----------
  // 只動底層背景、側欄底與頭像背後；不碰聊天框與聊天泡泡本身。
  const THEME_STORE = 'mai-theme-enabled-v1';
  let themeEnabled = localStorage.getItem(THEME_STORE) !== '0';
  let themeLastApply = 0;
  let leftGlassEls = [];

  function ensureThemeStyle() {
    if (document.getElementById('mai-theme-style')) return;
    const st = document.createElement('style');
    st.id = 'mai-theme-style';
    st.textContent = `
      html.mai-theme-on, html.mai-theme-on body {
        background: transparent !important;
        background-image: none !important;
      }
      html.mai-theme-on .mai-theme-clear {
        background: transparent !important;
        background-image: none !important;
      }
      html.mai-theme-on .mai-theme-keep {
        background-color: rgba(24, 18, 12, .78) !important;
        background-image: none !important;
        backdrop-filter: blur(8px) !important;
        -webkit-backdrop-filter: blur(8px) !important;
      }
      html.mai-theme-on .mai-glass {
        background: linear-gradient(180deg, rgba(255,250,240,.20), rgba(255,244,230,.12)) !important;
        backdrop-filter: blur(18px) saturate(1.28) !important;
        -webkit-backdrop-filter: blur(18px) saturate(1.28) !important;
        box-shadow: inset 0 1px 0 rgba(255,255,255,.45), 0 0 0 1px rgba(120,84,40,.08) !important;
      }
      html.mai-theme-on .mai-glass-left { border-right: 1px solid rgba(255,255,255,.48) !important; }
      html.mai-theme-on .mai-glass-right { border-left: 1px solid rgba(255,255,255,.48) !important; }
      html.mai-theme-on div.border-fill-divider.overflow-hidden.border-s {
        background-color: rgba(252,250,246,.55) !important;
        background-image: none !important;
        backdrop-filter: blur(14px) saturate(1.1) !important;
        -webkit-backdrop-filter: blur(14px) saturate(1.1) !important;
      }
      html.mai-theme-on div.pointer-events-none.absolute.inset-x-0.bottom-0.h-10 {
        background: transparent !important;
        background-image: none !important;
        box-shadow: none !important;
      }
      #mai-avatar-backdrop {
        position: absolute; inset: 0; border-radius: 50%;
        background: transparent; /* v10：不放另一張背景，融進毛玻璃欄 */
        z-index: -1; pointer-events: none;
        box-shadow: inset 0 0 0 1px rgba(255,255,255,.55), inset 0 -18px 34px rgba(92,58,24,.18);
      }
      html:not(.mai-theme-on) #mai-avatar-backdrop { display: none !important; }
      #mai-avatar-keyed {
        position: absolute; inset: 0; width: 100%; height: 100%;
        border-radius: 50%; object-fit: cover;
        z-index: 6; pointer-events: none;
      }
      html:not(.mai-theme-on) #mai-avatar-keyed { display: none !important; }
      html.mai-theme-on .mai-avatar-wrap { background: transparent !important; }
      html.mai-theme-on .mai-avatar-stale {
        visibility: hidden !important;
        opacity: 0 !important;
        pointer-events: none !important;
      }
      html.mai-theme-on .mai-glass-left *:not(input) { background-color: transparent !important; background-image: none !important; }
      html.mai-theme-on .mai-shell-clear { background: transparent !important; background-image: none !important; }
      #mai-dynamic-bg {
        position: absolute; inset: 0; z-index: 0; pointer-events: none; overflow: hidden;
      }
      #mai-dynamic-bg video {
        position: absolute; inset: 0; width: 100%; height: 100%;
        object-fit: cover; transition: opacity .8s ease;
      }
      html:not(.mai-theme-on) #mai-dynamic-bg { display: none !important; }
      html.mai-theme-on .mai-bubble-tail { position: relative !important; overflow: visible !important; }
      html.mai-theme-on .mai-bubble-tail::after {
        content: ''; position: absolute; left: -9px; bottom: 14px;
        width: 0; height: 0;
        border-top: 7px solid transparent; border-bottom: 7px solid transparent;
        border-right: 10px solid rgba(255,252,246,.96);
        filter: drop-shadow(-1px 0 0 rgba(120,84,40,.18));
      }
      html.mai-theme-on .hatch-chat-groupable-bubble { position: relative !important; z-index: 3 !important; }
      html.mai-theme-on .hatch-chat-groupable-bubble[class*="--hatch-agent-bubble-bg"] { background-color: rgba(255,252,246,.96) !important; background-image: none !important; }
      html.mai-theme-on .hatch-chat-groupable-bubble:not([class*="--hatch-agent-bubble-bg"]) { background-color: rgba(182,183,199,.96) !important; background-image: none !important; }
      #mai-own-avatar {
        position: fixed; left: 10px; bottom: 70px; width: 230px; z-index: 5;
        pointer-events: none; display: none; background: transparent;
      }
      #mai-open-right {
        position: fixed; left: 12px; bottom: 118px; width: 44px; height: 44px;
        border-radius: 50%; z-index: 2147483645; cursor: pointer;
        background: rgba(255,250,240,.85); border: 1px solid rgba(120,84,40,.35);
        color: #4a3826; font-size: 12px; backdrop-filter: blur(8px);
      }
      @keyframes mai-float { 0%,100% { transform: translateY(0); } 50% { transform: translateY(-8px); } }
      #mai-own-avatar .mai-own-status {
        text-align: center; font-size: 13px; color: #4a3826;
        text-shadow: 0 1px 6px rgba(255,250,240,.9); margin-top: 2px;
      }
      html:not(.mai-theme-on) #mai-dynamic-bg { display: none !important; }
      html.mai-theme-on .mai-glass:has(textarea) {
        backdrop-filter: none !important; -webkit-backdrop-filter: none !important;
        background: transparent !important; box-shadow: none !important;
      }
      html.mai-theme-on .mai-small-relocated {
        z-index: 5 !important; visibility: visible !important; opacity: 1 !important;
        transform-origin: top left !important; transition: none !important;
      }
      #mai-small-label {
        position: fixed; z-index: 5; text-align: center; width: 400px;
        font-size: 15px; color: #4a3826; pointer-events: none;
        text-shadow: 0 1px 6px rgba(255,250,240,.95);
      }
      html.mai-theme-on .mai-small-relocated video,
      html.mai-theme-on .mai-small-relocated canvas { width: 100% !important; height: 100% !important; }
      html.mai-theme-on .mai-small-avatar-moved {
        position: fixed !important; left: 18px !important; bottom: 96px !important;
        width: 150px !important; height: 150px !important;
        z-index: 5 !important; border: none !important; border-radius: 0 !important;
        pointer-events: none !important;
      }
      html.mai-theme-on #mai-avatar-backdrop.mai-avatar-multiply {
        z-index: 6; mix-blend-mode: multiply; opacity: .58;
        filter: brightness(1.22) saturate(.94);
      }
    `;
    document.head.appendChild(st);
  }

  function isOpaqueBg(el) {
    const bg = getComputedStyle(el).backgroundColor || '';
    const m = bg.match(/rgba?\(([^)]+)\)/);
    if (!m) return false;
    const parts = m[1].split(',').map((x) => parseFloat(x));
    const alpha = parts.length > 3 ? parts[3] : 1;
    return alpha > 0.92;
  }

  function isInModal(el) {
    return !!(el && el.closest && el.closest('[role="dialog"], [aria-modal="true"], .mai-theme-keep'));
  }
  function preserveModals() {
    document.querySelectorAll('[role="dialog"], [aria-modal="true"]').forEach((d) => {
      d.classList.remove('mai-theme-clear');
      d.querySelectorAll('.mai-theme-clear, .mai-glass').forEach((e) => {
        if (e !== columnEl) e.classList.remove('mai-theme-clear', 'mai-glass', 'mai-glass-left', 'mai-glass-right');
      });
    });
    document.querySelectorAll('div, section').forEach((el) => {
      if (el.id && el.id.indexOf('mai-') === 0) return;
      if (columnEl && el.contains(columnEl)) return;
      const r = el.getBoundingClientRect();
      if (r.width < window.innerWidth * 0.55 || r.height < window.innerHeight * 0.85) return;
      const cs = getComputedStyle(el);
      if (cs.position !== 'fixed') return;
      const z = parseInt(cs.zIndex, 10);
      if (!Number.isFinite(z) || z < 40) return;
      const big = Array.from(el.querySelectorAll('img')).some((img) => {
        const ir = img.getBoundingClientRect();
        return ir.width > 420 && ir.height > 300;
      });
      if (!big) return;
      el.classList.add('mai-theme-keep');
      el.classList.remove('mai-theme-clear');
      el.querySelectorAll('.mai-theme-clear, .mai-glass').forEach((e) => {
        e.classList.remove('mai-theme-clear', 'mai-glass', 'mai-glass-left', 'mai-glass-right');
      });
    });
  }

  function restoreChatBubbles() {
    const composerEl = findComposer();
    document.querySelectorAll('.mai-theme-clear').forEach((el) => {
      if (composerEl && el.contains(composerEl)) return;
      if (columnEl && columnEl.contains(el)) return;
      const r = el.getBoundingClientRect();
      if (r.left < 80) return;
      if (columnEl && r.right > columnEl.getBoundingClientRect().left + 4) return;
      if (r.height >= window.innerHeight * 0.85) return;
      if (r.width >= window.innerWidth * 0.55 && r.height >= window.innerHeight * 0.6) return;
      if (el.querySelectorAll('article, [data-message-id], [data-testid*="message"]').length >= 2) return;
      const cs = getComputedStyle(el);
      if (/(auto|scroll)/.test(cs.overflowY || '')) return;
      if ((el.textContent || '').trim().length < 20) return;
      el.classList.remove('mai-theme-clear');
    });
  }

  function clearLargeBackgrounds(rootEl) {
    if (!rootEl) return;
    const rr = rootEl.getBoundingClientRect();
    rootEl.querySelectorAll('div, section, aside, nav, main, header, footer').forEach((el) => {
      if (el.id && el.id.indexOf('mai-') === 0) return;
      if (isInModal(el)) return;
      const r = el.getBoundingClientRect();
      if (r.width < rr.width * 0.72) return;
      if (r.height < 80) return;
      if (/^(BUTTON|A|INPUT|TEXTAREA|SELECT)$/.test(el.tagName)) return;
      if (isOpaqueBg(el)) el.classList.add('mai-theme-clear');
    });
  }

  function findLeftPanels() {
    const H = window.innerHeight;
    const seen = new Set();
    const candidates = [];
    document.querySelectorAll('aside, nav, section, div').forEach((el) => {
      if (el.id && el.id.indexOf('mai-') === 0) return;
      if (isInModal(el)) return;
      if (columnEl && (el === columnEl || columnEl.contains(el))) return;
      const r = el.getBoundingClientRect();
      if (r.left < -4 || r.left > 430) return;
      if (r.right > 480) return;
      if (r.width < 44 || r.width > 390) return;
      if (r.height < H * 0.82 || r.top > 90) return;
      const key = [r.left, r.top, r.width, r.height].map((n) => Math.round(n)).join(':');
      if (seen.has(key)) return;
      seen.add(key);
      let depth = 0;
      let node = el;
      while (node && node !== document.body) { depth++; node = node.parentElement; }
      candidates.push({ el, depth, left: r.left });
    });
    candidates.sort((a, b) => (a.depth - b.depth) || (a.left - b.left));
    const kept = [];
    candidates.forEach(({ el }) => {
      if (kept.some((k) => k.contains(el))) return;
      kept.push(el);
    });
    return kept;
  }

  function clearCenterBackgrounds() {
    document.querySelectorAll('body > div, #root, #__next, main').forEach((el) => {
      if (isInModal(el)) return;
      const r = el.getBoundingClientRect();
      if (r.width > window.innerWidth * 0.7 && r.height > window.innerHeight * 0.7) {
        el.classList.add('mai-theme-clear');
      }
    });
    const composerEl = findComposer();
    document.querySelectorAll('div, section, aside, nav, main').forEach((el) => {
      if (el.id && el.id.indexOf('mai-') === 0) return;
      if (isInModal(el)) return;
      if (el.classList.contains('mai-glass')) return;
      if (el.closest('[data-message-id], [data-testid*="message"], article, [role="article"]')) return;
      const r = el.getBoundingClientRect();
      if (r.width < window.innerWidth * 0.45) return;
      if (r.height < window.innerHeight * 0.45) return;
      const cs = getComputedStyle(el);
      const isScrollBox = /(auto|scroll)/.test(cs.overflowY || '') && r.height >= window.innerHeight * 0.7;
      const msgCount = el.querySelectorAll('article, [data-message-id], [data-testid*="message"]').length;
      const isShell = !!(composerEl && el.contains(composerEl)) || msgCount >= 2 ||
        (r.width >= window.innerWidth * 0.55 && r.height >= window.innerHeight * 0.6);
      if (!isScrollBox && !isShell) return;
      if (isOpaqueBg(el)) el.classList.add('mai-theme-clear');
    });
    const composer = findComposer();
    if (!composer) return;
    const cr = composer.getBoundingClientRect();
    // 輸入框本體與貼身外殼（高度接近輸入框）永遠不清除、不加毛玻璃，
    // 並把之前誤加的 class 拿掉；只有明顯比輸入框高很多的外層 shell 才清。
    composer.classList.remove('mai-theme-clear', 'mai-glass');
    let node = composer.parentElement;
    let depth = 0;
    while (node && node !== document.body && depth < 10) {
      const r = node.getBoundingClientRect();
      if (r.height <= cr.height + 32) {
        node.classList.remove('mai-theme-clear', 'mai-glass');
      } else if (r.width > 420 && r.height > 220) {
        node.classList.add('mai-theme-clear');
      }
      node = node.parentElement;
      depth++;
    }
    document.querySelectorAll('header, div').forEach((el) => {
      if (el.id && el.id.indexOf('mai-') === 0) return;
      if (isInModal(el)) return;
      if (columnEl && columnEl.contains(el)) return;
      const r = el.getBoundingClientRect();
      if (r.top > 4 || r.height < 36 || r.height > 96) return;
      if (r.width < 420) return;
      if (columnEl && r.right > columnEl.getBoundingClientRect().left + 4) return;
      if (isOpaqueBg(el)) el.classList.add('mai-theme-clear');
    });
  }

  let maiKeyState = null;
  const pausedByUs = new WeakSet();
  function releaseStaleAvatar() {
    document.querySelectorAll('.mai-avatar-stale').forEach((el) => {
      el.classList.remove('mai-avatar-stale');
      if (el.tagName === 'VIDEO' && pausedByUs.has(el)) {
        pausedByUs.delete(el);
        el.play().catch(() => {});
      }
    });
  }
  function markStale(el) {
    el.classList.add('mai-avatar-stale');
    if (el.tagName === 'VIDEO' && !el.paused) {
      try { el.pause(); pausedByUs.add(el); } catch (_) {}
    }
  }
  function pickActiveMedia(root) {
    if (!root) return null;
    const nodes = [...root.querySelectorAll('video, img')].filter((el) => {
      if (el.id === 'mai-avatar-keyed' || el.id === 'mai-avatar-backdrop') return false;
      const r = el.getBoundingClientRect();
      if (r.width < 48 || r.width > 720) return false;
      if (Math.abs(r.width - r.height) > Math.max(14, r.width * 0.45)) return false;
      return true;
    });
    if (!nodes.length) return null;
    const playing = nodes.filter((el) => el.tagName === 'VIDEO' && !el.paused && !el.ended && el.readyState >= 2);
    if (playing.length >= 2) {
      const fresh = playing.filter((v) => v.currentTime < 1.2);
      const older = playing.filter((v) => v.currentTime >= 1.2);
      if (fresh.length && older.length) return fresh[fresh.length - 1];
    }
    const pool = playing.length ? playing : nodes;
    return pool[pool.length - 1];
  }
  function stopAvatarKeying() {
    if (!maiKeyState) return;
    if (maiKeyState.timer) clearTimeout(maiKeyState.timer);
    if (maiKeyState.vid) maiKeyState.vid.style.removeProperty('visibility');
    maiKeyState = null;
  }
  function startAvatarKeying(wrapper, bd) {
    const vid = (avatarEl && (avatarEl.tagName === 'VIDEO' || avatarEl.tagName === 'IMG'))
      ? avatarEl
      : pickActiveMedia(wrapper);
    if (!vid) return;
    if (wrapper.dataset.maiKeyFailed === '1') {
      bd.classList.add('mai-avatar-multiply');
      return;
    }
    if (maiKeyState && maiKeyState.wrapper === wrapper && maiKeyState.vid === vid) return;
    stopAvatarKeying();
    let canvas = wrapper.querySelector(':scope > #mai-avatar-keyed');
    if (!canvas) {
      canvas = document.createElement('canvas');
      canvas.id = 'mai-avatar-keyed';
      wrapper.appendChild(canvas);
    }
    canvas.style.display = 'none';
    const state = { wrapper, vid, bd, canvas, timer: 0, lastTime: -1, drew: false };
    maiKeyState = state;
    const tick = () => {
      if (maiKeyState !== state) return;
      const busy = voice.mode === 'dictate' || voice.mode === 'sending' || document.hidden;
      state.timer = setTimeout(tick, busy ? 700 : 160);
      if (!themeEnabled || !document.contains(wrapper) || !document.contains(vid)) {
        canvas.style.display = 'none';
        vid.style.removeProperty('visibility');
        return;
      }
      if (busy && state.drew) return;
      if (vid.tagName === 'VIDEO' && (vid.readyState < 2 || !vid.videoWidth)) return;
      if (vid.tagName === 'VIDEO' && state.drew && Math.abs(vid.currentTime - state.lastTime) < 0.14) return;
      try {
        const srcW = vid.videoWidth || vid.naturalWidth || 192;
        const srcH = vid.videoHeight || vid.naturalHeight || 192;
        const scale = Math.min(1, 192 / Math.max(srcW, srcH));
        const w = Math.max(2, Math.round(srcW * scale));
        const h = Math.max(2, Math.round(srcH * scale));
        if (canvas.width !== w || canvas.height !== h) { canvas.width = w; canvas.height = h; }
        const ctx = canvas.getContext('2d', { willReadFrequently: true });
        ctx.drawImage(vid, 0, 0, w, h);
        const img = ctx.getImageData(0, 0, w, h);
        const d = img.data;
        for (let i = 0; i < d.length; i += 4) {
          const mx = d[i] > d[i + 1] ? (d[i] > d[i + 2] ? d[i] : d[i + 2]) : (d[i + 1] > d[i + 2] ? d[i + 1] : d[i + 2]);
          const mn = d[i] < d[i + 1] ? (d[i] < d[i + 2] ? d[i] : d[i + 2]) : (d[i + 1] < d[i + 2] ? d[i + 1] : d[i + 2]);
          if (mx - mn < 42) d[i + 3] = Math.round(d[i + 3] * Math.max(0, Math.min(1, (252 - mn) / 24)));
        }
        ctx.putImageData(img, 0, 0);
        canvas.style.display = '';
        bd.classList.remove('mai-avatar-multiply');
        vid.style.setProperty('visibility', 'hidden', 'important');
        state.drew = true;
        if (vid.tagName === 'VIDEO') state.lastTime = vid.currentTime;
      } catch (_) {
        wrapper.dataset.maiKeyFailed = '1';
        canvas.style.display = 'none';
        vid.style.removeProperty('visibility');
        bd.classList.add('mai-avatar-multiply');
        stopAvatarKeying();
      }
    };
    tick();
  }
  function syncAvatarLayers() {
    return;
  }
  function applyAvatarBackdrop() {
    return;
  }

  function clearComposerFooter() {
    const composer = findComposer();
    if (!composer) return;
    const cr = composer.getBoundingClientRect();
    const H = window.innerHeight;
    let node = composer.parentElement;
    let depth = 0;
    while (node && node !== document.body && depth < 8) {
      const r = node.getBoundingClientRect();
      if (r.width > 420 && r.bottom >= H - 4 && r.height > cr.height + 24 && isOpaqueBg(node)) {
        node.classList.add('mai-theme-clear');
      }
      node = node.parentElement;
      depth++;
    }
    document.querySelectorAll('div, footer, section').forEach((el) => {
      if (el.id && el.id.indexOf('mai-') === 0) return;
      if (isInModal(el)) return;
      if (columnEl && columnEl.contains(el)) return;
      const r = el.getBoundingClientRect();
      if (r.bottom < H - 2 || r.top < H - 260 || r.height > 260 || r.width < 420) return;
      if (r.left < 40) return;
      if (columnEl && r.right > columnEl.getBoundingClientRect().left + 4) return;
      if (el.contains(composer) && r.height <= cr.height + 24) return;
      const cs = getComputedStyle(el);
      if (isOpaqueBg(el) || /gradient/.test(cs.backgroundImage || '')) {
        el.classList.add('mai-theme-clear');
      }
    });
  }

  function clearAncestorBackgrounds(el) {
    let node = el ? el.parentElement : null;
    while (node && node !== document.body && node !== document.documentElement) {
      const r = node.getBoundingClientRect();
      if (r.height >= window.innerHeight * 0.8 && isOpaqueBg(node)) {
        node.classList.add('mai-theme-clear');
      }
      node = node.parentElement;
    }
  }

  // ---------- v10 加法介面 ----------
  // 動態背景：疊在中央聊天區。只播影片（待機／思考），不再墊靜態圖。
  // 網址：localStorage mai-bg-video-idle、mai-bg-video-thinking。
  let maiThinking = false;
  let maiMaking = false; // 製作中（生成圖像等，官方 making_something）
  let maiOfficialOnly = false; // 醒來／拿星星：沒自製版，這時才換原生複製體上場
  // 出現判定：思考中、聊天框有輸入內容、或按住 T 發話時，咱到汝面前（複製體），背景換無人版。
  let maiPresent = false;
  let maiWasPlaying = false;
  let maiGraceUntil = 0; // 語音播完後再等 5 秒，期間沒輸入/發話才回去
  function composerHasText() {
    const c = findComposer();
    if (!c) return false;
    const v = ('value' in c ? c.value : c.textContent) || '';
    return v.trim().length > 0;
  }
  function updatePresence() {
    const playing = voice.mode === 'play';
    const active = maiThinking || maiMaking || maiOfficialOnly || composerHasText() || !!voice.pttHeld;
    if (maiWasPlaying && !playing) maiGraceUntil = Date.now() + 5000;
    maiWasPlaying = playing;
    // 等待期間只要有輸入/發話，就重新起算 5 秒
    if (active && Date.now() < maiGraceUntil) maiGraceUntil = Date.now() + 5000;
    const p = active || playing || Date.now() < maiGraceUntil;
    if (p !== maiPresent) {
      maiPresent = p;
      syncBgPlayback();
      try { syncSmallAvatar(); } catch (e) {}
    }
  }
  document.addEventListener('input', () => { try { updatePresence(); } catch (e) {} }, true);
  function centerBounds() {
    let left = 0;
    let right = window.innerWidth;
    (leftGlassEls || []).forEach((el) => {
      if (document.contains(el)) left = Math.max(left, el.getBoundingClientRect().right);
    });
    if (columnEl && document.contains(columnEl)) {
      const r = columnEl.getBoundingClientRect();
      if (r.width > 0) right = Math.min(right, r.left);
    }
    return { left, right };
  }
  function ensureDynamicBg() {
    let layer = document.getElementById('mai-dynamic-bg');
    if (!layer) {
      layer = document.createElement('div');
      layer.id = 'mai-dynamic-bg';
      layer.innerHTML =
        '<video class="mai-bg-idle" muted loop playsinline preload="auto"></video>' +
        '<video class="mai-bg-thinking" muted loop playsinline preload="metadata" style="opacity:0"></video>';
      const comp0 = findComposer();
      let shell0 = null;
      let n0 = comp0 ? comp0.parentElement : null;
      while (n0 && n0 !== document.body) {
        const r0 = n0.getBoundingClientRect();
        if (r0.width >= window.innerWidth * 0.95 && r0.height >= window.innerHeight * 0.8) { shell0 = n0; break; }
        n0 = n0.parentElement;
      }
      if (shell0) shell0.prepend(layer); else document.body.appendChild(layer);
    }
    const composerEl = findComposer();
    if (composerEl) {
      let node = composerEl.parentElement;
      while (node && node !== document.body) {
        const r = node.getBoundingClientRect();
        if (r.height >= window.innerHeight * 0.8 && r.width >= window.innerWidth * 0.4) {
          node.classList.add('mai-shell-clear');
        }
        node = node.parentElement;
      }
    }
    document.querySelectorAll('aside, nav, section, div').forEach((el) => {
      if (el.id && el.id.indexOf('mai-') === 0) return;
      if (columnEl && (el === columnEl || columnEl.contains(el))) return;
      const r = el.getBoundingClientRect();
      if (r.left >= 0 && r.left < 430 && r.width >= 44 && r.width <= 400 &&
          r.height >= window.innerHeight * 0.8 && r.top < 140) {
        el.classList.add('mai-glass', 'mai-glass-left');
      }
    });
    // 中央白底與右欄收起後的白片：殼的直屬子元素與大型容器背景透掉（泡泡/輸入框不碰）
    const layerEl = document.getElementById('mai-dynamic-bg');
    const shellEl = layerEl ? layerEl.parentElement : null;
    if (shellEl) {
      [...shellEl.children].forEach((el) => {
        if (el === layerEl) return;
        if (!el.classList.contains('mai-glass')) el.classList.add('mai-shell-clear');
      });
      shellEl.querySelectorAll('div, section, main').forEach((el) => {
        if (el.id && el.id.indexOf('mai-') === 0) return;
        if (el.classList.contains('mai-glass') || el.classList.contains('mai-bubble-tail')) return;
        if (columnEl && columnEl.contains(el)) return;
        const r = el.getBoundingClientRect();
        if (r.width >= window.innerWidth * 0.45 && r.height >= window.innerHeight * 0.75 && isOpaqueBg(el)) {
          el.classList.add('mai-shell-clear');
        }
      });
    }
    layer.style.left = '0px'; layer.style.top = '0px';
    layer.style.width = '100%'; layer.style.height = '100%';
    if (localStorage.getItem('mai-bg-ver') !== '4') {
      localStorage.removeItem('mai-bg-video-idle');
      localStorage.removeItem('mai-bg-video-thinking');
      localStorage.setItem('mai-bg-ver', '4');
    }
    const leftover = layer.querySelector('.mai-bg-still');
    if (leftover) leftover.remove();
    const idleUrl = localStorage.getItem('mai-bg-video-idle') || 'https://cdn.jsdelivr.net/gh/zoreaeon-blip/mai-assets@main/%E3%81%84%E3%82%8B.mp4';
    const thinkUrl = localStorage.getItem('mai-bg-video-thinking') || 'https://cdn.jsdelivr.net/gh/zoreaeon-blip/mai-assets@main/%E3%81%84%E3%81%AA%E3%81%84.mp4';
    const idleV = layer.querySelector('.mai-bg-idle');
    const thinkV = layer.querySelector('.mai-bg-thinking');
    const loadBg = (v, url) => {
      if (!url || v.dataset.maiSrc === url) return;
      if (window.__maiBgBlob && window.__maiBgBlob[url]) { v.dataset.maiSrc = url; v.src = window.__maiBgBlob[url]; syncBgPlayback(); return; }
      v.dataset.maiSrc = url;
      const start = () => { syncBgPlayback(); };
      if (typeof GM_xmlhttpRequest === 'function') {
        GM_xmlhttpRequest({
          method: 'GET', url, responseType: 'blob',
          onload: (res) => { const u = URL.createObjectURL(res.response); window.__maiBgBlob = window.__maiBgBlob || {}; window.__maiBgBlob[url] = u; v.src = u; start(); },
          onerror: () => { v.src = url; start(); },
        });
      } else { v.src = url; start(); }
    };
    loadBg(idleV, idleUrl);
    loadBg(thinkV, thinkUrl);
    syncBgPlayback();
  }
  function syncBgPlayback() {
    const layer = document.getElementById('mai-dynamic-bg');
    if (!layer) return;
    const idleV = layer.querySelector('.mai-bg-idle');
    const thinkV = layer.querySelector('.mai-bg-thinking');
    if (!idleV || !thinkV) return;
    idleV.style.opacity = maiPresent ? '0' : '1';
    thinkV.style.opacity = maiPresent ? '1' : '0';
    const on = maiPresent ? thinkV : idleV;
    const off = maiPresent ? idleV : thinkV;
    if (on.src && on.paused) on.play().catch(() => {});
    if (!off.paused) off.pause();
  }
  // 思考判定：右欄狀態文字或頁面生成指示
  function detectThinking() {
    let thinking = false;
    const buttons = document.querySelectorAll('button');
    for (let i = 0; i < buttons.length && !thinking; i++) {
      const b = buttons[i];
      const lab = (b.getAttribute('aria-label') || '') + ' ' + (b.textContent || '');
      if (/停止|Stop generating|生成を停止/i.test(lab)) thinking = true;
    }
    let making = false;
    let officialOnly = false;
    const MAKING_RE = /作成中|製作中|制作中|画像生成|動画生成|生成中|生成しています|描いています|作っています|描画中|イラストを作成|メディアを作成|Making something|Creating|Generating image/i;
    const OFFICIAL_RE = /目覚め|起き上が|おはよう|レベルアップ|マイルストーン|達成しました|Waking|Milestone|Level up/i;
    if (columnEl && document.contains(columnEl)) {
      const nodes = columnEl.querySelectorAll('div, span, p');
      for (let i = 0; i < nodes.length; i++) {
        const el = nodes[i];
        if (el.children.length) continue;
        const t = (el.textContent || '').trim();
        if (t.length > 24) continue;
        if (!thinking && /^(考え中|思考中|生成中|Thinking|Generating)…?$/.test(t)) thinking = true;
        if (MAKING_RE.test(t)) making = true;
        if (OFFICIAL_RE.test(t)) officialOnly = true;
      }
    }
    if (!making) {
      // 製作狀態可能不在右欄、而在聊天區的工具指示行；掃全頁短文字葉節點，排除聊天泡泡與輸入框
      const leaves = document.querySelectorAll('div, span, p');
      for (let i = 0; i < leaves.length; i++) {
        const el = leaves[i];
        if (el.children.length) continue;
        const t = (el.textContent || '').trim();
        if (!t || t.length > 30 || !MAKING_RE.test(t)) continue;
        if (el.closest('.hatch-chat-groupable-bubble, textarea, #mai-caption')) continue;
        making = true;
        break;
      }
    }
    if (!making || !officialOnly) {
      const live = document.querySelectorAll('[aria-live], [role="status"]');
      for (let i = 0; i < live.length; i++) {
        const t = (live[i].textContent || '').trim();
        if (t.length > 40) continue;
        if (MAKING_RE.test(t)) making = true;
        if (OFFICIAL_RE.test(t)) officialOnly = true;
      }
    }
    if (thinking !== maiThinking) maiThinking = thinking;
    if (making !== maiMaking) maiMaking = making;
    if (officialOnly !== maiOfficialOnly) maiOfficialOnly = officialOnly;
    updatePresence();
  }
  function markBubbles() {}
  // 上方小頭像不刪、不暫停，只壓到最底層。放大複本固定在聊天框左側。
  const maiBootAt = Date.now();
  let mirrorTimer = null;
  function findSmallAvatarMedia() {
    const media = [...document.querySelectorAll('video, img, canvas')].filter((el) => {
      if (el.id && el.id.indexOf('mai-') === 0) return false;
      if (el.closest('#mai-dynamic-bg, #mai-own-avatar')) return false;
      const r = el.getBoundingClientRect();
      return r.width >= 24 && r.width <= 280 && r.height >= 20 && r.height <= 140 &&
        r.top >= -40 && r.top < 160 &&
        Math.abs(r.left + r.width / 2 - window.innerWidth / 2) < 220;
    });
    return media.find((el) => el.tagName === 'VIDEO') || media[0] || null;
  }
  function keyNearWhite(data) {
    const d = data;
    for (let i = 0; i < d.length; i += 4) {
      const r = d[i], g = d[i + 1], b = d[i + 2];
      const mx = r > g ? (r > b ? r : b) : (g > b ? g : b);
      const mn = r < g ? (r < b ? r : b) : (g < b ? g : b);
      const sat = mx - mn;
      if (r > b + 10 && mn > 140) continue;
      if (mn < 242 || sat > 14) continue;
      const dist = Math.max(255 - mn, sat * 2);
      let a = 1;
      if (dist < 6) a = 0;
      else if (dist < 16) a = (dist - 6) / 10;
      d[i + 3] = d[i + 3] * a;
      if (a > 0 && a < 1) {
        // 去污染：扣回混進邊緣的白，膚色不再變白
        d[i] = Math.max(0, Math.min(255, (r - (1 - a) * 255) / a));
        d[i + 1] = Math.max(0, Math.min(255, (g - (1 - a) * 255) / a));
        d[i + 2] = Math.max(0, Math.min(255, (b - (1 - a) * 255) / a));
      }
    }
  }
  // ---------- 自製狀態動畫（綠幕 MP4，放 mai-assets 倉庫）----------
  // 檔名：state-idle.mp4 / state-listening.mp4 / state-typing.mp4 /
  //       state-working.mp4 / state-making.mp4 / state-speaking.mp4 / state-waking.mp4
  // 檔案不存在就自動退回原生頭像複製，不影響現有行為。
  const MAI_STATE_BASE = 'https://cdn.jsdelivr.net/gh/zoreaeon-blip/mai-assets@main/';
  const MAI_STATE_FALLBACK = {
    speaking: ['speaking', 'idle'],
    working: ['working'],
    making: ['making', 'working'],
    listening: ['listening', 'typing', 'idle'],
    typing: ['typing', 'listening', 'idle'],
    waking: ['waking', 'idle'],
    idle: ['idle'],
  };
  const maiStateBlob = {};   // name -> blob URL（已載入）
  const maiStateTried = {};  // name -> true（已嘗試抓取）
  const maiStateEls = {};    // name -> <video>（每支各一個元素，預載好，切換不重載）
  function currentMaiState() {
    if (voice.mode === 'play') return 'speaking';
    if (maiMaking) return 'making';
    if (maiThinking) return 'working';
    if (voice.pttHeld) return 'listening';
    if (composerHasText()) return 'typing';
    return 'idle';
  }
  function fetchMaiState(name) {
    if (maiStateTried[name]) return;
    maiStateTried[name] = true;
    if (typeof GM_xmlhttpRequest !== 'function') return;
    GM_xmlhttpRequest({
      method: 'GET', url: MAI_STATE_BASE + 'state-' + name + '.mp4', responseType: 'blob',
      onload: (res) => {
        if (res.status === 200 && res.response && res.response.size > 10000) {
          maiStateBlob[name] = URL.createObjectURL(res.response);
          const v = document.createElement('video');
          v.muted = true;
          v.loop = true;
          v.playsInline = true;
          v.preload = 'auto';
          v.style.display = 'none';
          v.src = maiStateBlob[name];
          document.body.appendChild(v);
          v.load();
          maiStateEls[name] = v;
        }
      },
      onerror: () => {},
    });
  }
  let maiStatesPreloaded = false;
  function preloadMaiStates() {
    if (maiStatesPreloaded) return;
    maiStatesPreloaded = true;
    ['idle', 'listening', 'typing', 'working', 'making', 'speaking', 'waking'].forEach(fetchMaiState);
  }
  function pickMaiStateVideo() {
    preloadMaiStates();
    // 醒來／拿星星用官方的：這時不播自製版，換原生複製體上場
    if (maiOfficialOnly) {
      Object.values(maiStateEls).forEach((v) => { if (!v.paused) v.pause(); });
      return null;
    }
    const chain = MAI_STATE_FALLBACK[currentMaiState()] || ['idle'];
    for (const name of chain) {
      const el = maiStateEls[name];
      if (el) {
        Object.entries(maiStateEls).forEach(([n, v]) => {
          if (n !== name && !v.paused) v.pause();
        });
        if (el.paused) el.play().catch(() => {});
        return el.readyState >= 2 ? el : null;
      }
      fetchMaiState(name);
    }
    return null;
  }
  function keyGreen(data) {
    const d = data;
    for (let i = 0; i < d.length; i += 4) {
      const r = d[i], g = d[i + 1], b = d[i + 2];
      const mx = r > b ? r : b;
      const excess = g - mx;
      if (excess <= 10) continue;
      let a = 1;
      if (excess > 40) a = 0;
      else a = 1 - (excess - 10) / 30;
      d[i + 3] = d[i + 3] * a;
      if (a > 0) d[i + 1] = mx + excess * 0.25; // despill：壓掉綠邊
    }
  }
  function drawCover(ctx, vid, size) {
    const vw = vid.videoWidth || size, vh = vid.videoHeight || size;
    const scale = Math.max(size / vw, size / vh);
    const dw = vw * scale, dh = vh * scale;
    ctx.drawImage(vid, (size - dw) / 2, (size - dh) / 2, dw, dh);
  }
  function findRightPanel() {
    const x = Math.max(0, window.innerWidth - 28);
    const y = Math.round(window.innerHeight * 0.45);
    const stack = document.elementsFromPoint(x, y);
    let panel = null;
    for (let i = 0; i < stack.length; i++) {
      const el = stack[i];
      if (!el || !el.getBoundingClientRect) continue;
      if (el.id && String(el.id).indexOf('mai-') === 0) continue;
      const r = el.getBoundingClientRect();
      if (r.width < 250 || r.width > 460) continue;
      if (r.height < window.innerHeight * 0.7) continue;
      if (r.right < window.innerWidth - 24) continue;
      panel = el;
    }
    return panel;
  }
  function applyRightGlass() {
    if (!themeEnabled) return;
    const panel = findRightPanel();
    if (!panel) return;
    panel.querySelectorAll('.mai-glass, .mai-glass-right').forEach((el) => {
      el.classList.remove('mai-glass', 'mai-glass-right');
      el.style.removeProperty('background');
      el.style.removeProperty('background-color');
      el.style.removeProperty('backdrop-filter');
      el.style.removeProperty('-webkit-backdrop-filter');
      delete el.dataset.maiGlass;
    });
    [...panel.children].forEach((child) => {
      const pr = panel.getBoundingClientRect();
      const r = child.getBoundingClientRect();
      if (r.width < pr.width * 0.92 || r.height < pr.height * 0.8) return;
      child.style.setProperty('background-color', 'transparent', 'important');
      child.style.setProperty('background-image', 'none', 'important');
      child.style.setProperty('backdrop-filter', 'none', 'important');
      child.style.setProperty('-webkit-backdrop-filter', 'none', 'important');
    });
    panel.querySelectorAll('div, section, aside, header, footer, ul, li, article').forEach((c) => {
      if (c.closest('button') || c.querySelector(':scope > video, :scope > img')) return;
      c.style.setProperty('background-color', 'transparent', 'important');
      c.style.setProperty('background-image', 'none', 'important');
    });
    panel.classList.add('mai-glass', 'mai-glass-right');
    panel.style.setProperty('background', 'rgba(252,250,246,.55)', 'important');
    panel.style.setProperty('backdrop-filter', 'blur(14px) saturate(1.1)', 'important');
    panel.style.setProperty('-webkit-backdrop-filter', 'blur(14px) saturate(1.1)', 'important');
  }
  function sinkChip(el, on) {
    if (!el) return;
    if (on) {
      el.dataset.maiChip = '1';
      el.style.removeProperty('position');
      el.style.removeProperty('z-index');
      el.style.setProperty('opacity', '0', 'important');
      el.style.setProperty('pointer-events', 'none', 'important');
    } else if (el.dataset.maiChip === '1') {
      el.style.removeProperty('position');
      el.style.removeProperty('z-index');
      el.style.removeProperty('opacity');
      el.style.removeProperty('pointer-events');
      delete el.dataset.maiChip;
    }
  }
  function findNameStatusButton(src) {
    const ar = src.getBoundingClientRect();
    const cx = ar.left + ar.width / 2;
    let best = null;
    let bestScore = Infinity;
    document.querySelectorAll('button, [role="button"], a').forEach((el) => {
      if (el.id && el.id.indexOf('mai-') === 0) return;
      if (el === src || el.contains(src)) return;
      const r = el.getBoundingClientRect();
      if (r.width < 24 || r.width > 280 || r.height < 16 || r.height > 78) return;
      if (r.top < ar.bottom - 12 || r.top > ar.bottom + 110) return;
      const dx = Math.abs(r.left + r.width / 2 - cx);
      if (dx > 140) return;
      const score = dx + Math.max(0, r.top - ar.bottom);
      if (score < bestScore) { bestScore = score; best = el; }
    });
    if (best) return best;
    document.querySelectorAll('div, span, p').forEach((el) => {
      if (el.id && el.id.indexOf('mai-') === 0) return;
      if (el === src || el.contains(src) || src.contains(el)) return;
      if (el.querySelector('video, img, canvas, button')) return;
      const t = (el.textContent || '').trim();
      if (!t || t.length > 20) return;
      const r = el.getBoundingClientRect();
      if (r.width < 16 || r.width > 220 || r.height < 12 || r.height > 48) return;
      if (r.top < ar.bottom - 8 || r.top > ar.bottom + 88) return;
      const dx = Math.abs(r.left + r.width / 2 - cx);
      if (dx > 120) return;
      const score = dx + Math.max(0, r.top - ar.bottom);
      if (score < bestScore) { bestScore = score; best = el; }
    });
    return best;
  }
  function syncSmallAvatar() {
    const avRect = avatarEl && document.contains(avatarEl) ? avatarEl.getBoundingClientRect() : null;
    let mirror = document.getElementById('mai-own-avatar');
    if (!mirror || mirror.tagName !== 'CANVAS') {
      if (mirror) mirror.remove();
      mirror = document.createElement('canvas');
      mirror.id = 'mai-own-avatar';
      mirror.width = 400;
      mirror.height = 400;
      const bgLayer = document.getElementById('mai-dynamic-bg');
      if (bgLayer && bgLayer.parentElement) bgLayer.after(mirror);
      else document.body.appendChild(mirror);
    }
    const label = document.getElementById('mai-small-label');
    let gear = document.getElementById('mai-open-right');
    if (!gear) {
      gear = document.createElement('button');
      gear.id = 'mai-open-right';
      gear.title = '右欄を開く';
      gear.innerHTML = '<svg viewBox="0 0 24 24" width="30" height="30" fill="none" stroke="#f27bb5" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round">' +
        '<circle cx="12" cy="12" r="3.2"/>' +
        '<path d="M12 2.5v3M12 18.5v3M2.5 12h3M18.5 12h3M5.3 5.3l2.1 2.1M16.6 16.6l2.1 2.1M18.7 5.3l-2.1 2.1M7.4 16.6l-2.1 2.1"/></svg>';
      gear.style.cssText = 'position:fixed;left:14px;bottom:118px;width:44px;height:44px;z-index:2147483645;' +
        'background:transparent;border:none;cursor:pointer;padding:7px;';
      gear.addEventListener('click', (ev) => {
        ev.preventDefault();
        ev.stopPropagation();
        const fire = (el) => {
          if (!el || el.id === 'mai-open-right') return;
          const pe = el.style.pointerEvents;
          el.style.pointerEvents = 'auto';
          try { el.click(); } catch (_) {}
          ['pointerdown', 'mousedown', 'pointerup', 'mouseup', 'click'].forEach((t) => {
            el.dispatchEvent(new pageWin.MouseEvent(t, { bubbles: true, cancelable: true, view: pageWin }));
          });
          el.style.pointerEvents = pe;
        };
        const src = findSmallAvatarMedia();
        const nameBtn = src ? findNameStatusButton(src) : null;
        const named = [...document.querySelectorAll('button, [role="button"]')].find((b) => {
          if (b.id && b.id.indexOf('mai-') === 0) return false;
          const t = (b.textContent || '').trim();
          const r = b.getBoundingClientRect();
          return t === 'マイ' && r.top < 240 && r.width < 280;
        });
        [named, nameBtn, src].forEach((el) => {
          if (!el) return;
          fire(el);
          let n = el.parentElement;
          let d = 0;
          while (n && n !== document.body && d < 4) { fire(n); n = n.parentElement; d++; }
        });
      });
      document.body.appendChild(gear);
    }
    gear.style.display = themeEnabled ? 'block' : 'none';
    const src = findSmallAvatarMedia();
    const sink = (node, on) => {
      let cur = node;
      let depth = 0;
      while (cur && cur !== document.body && depth < 5) {
        const r = cur.getBoundingClientRect();
        if (r.width >= 28 && r.width <= 200 && r.height >= 28 && r.height <= 220) {
          if (on) {
            cur.dataset.maiSunk = '1';
            cur.style.removeProperty('position');
            cur.style.removeProperty('z-index');
            cur.style.setProperty('opacity', '0', 'important');
            cur.style.setProperty('pointer-events', 'none', 'important');
          } else if (cur.dataset.maiSunk === '1') {
            cur.style.removeProperty('position');
            cur.style.removeProperty('z-index');
            cur.style.removeProperty('opacity');
            cur.style.removeProperty('pointer-events');
            delete cur.dataset.maiSunk;
          }
        }
        cur = cur.parentElement;
        depth++;
      }
    };
    const chip = src ? findNameStatusButton(src) : null;
    document.querySelectorAll('[data-mai-chip="1"]').forEach((el) => {
      if (el !== chip) sinkChip(el, false);
    });
    const rightOpen = !!findRightPanel();
    if (!themeEnabled || !src || rightOpen || !maiPresent) {
      if (src && themeEnabled) sink(src, true);
      else if (src) sink(src, false);
      if (chip && themeEnabled) sinkChip(chip, true);
      else if (chip) sinkChip(chip, false);
      mirror.style.display = 'none';
      if (label) label.style.display = 'none';
      if (mirrorTimer) { clearInterval(mirrorTimer); mirrorTimer = null; }
      return;
    }
    sink(src, true);
    if (chip) sinkChip(chip, true);
    if (src.tagName === 'VIDEO') { src.muted = true; if (src.paused) src.play().catch(() => {}); }
    const comp = findComposer();
    const cr = comp ? comp.getBoundingClientRect() : null;
    const cx = cr ? cr.left + cr.width / 2 : window.innerWidth / 2;
    const left = Math.max(0, Math.round(cx - 600 - 200 - 20));
    mirror.style.cssText = 'position:absolute;z-index:0;width:480px;height:480px;pointer-events:none;' +
      'left:' + left + 'px;bottom:10px;background:transparent;' +
      '-webkit-mask-image:linear-gradient(to bottom, black calc(100% - 10px), transparent 100%),linear-gradient(to right, black calc(100% - 10px), transparent 100%);' +
      '-webkit-mask-composite:source-in;' +
      'mask-image:linear-gradient(to bottom, black calc(100% - 10px), transparent 100%),linear-gradient(to right, black calc(100% - 10px), transparent 100%);' +
      'mask-composite:intersect;';
    mirror.style.display = 'block';
    if (mirror.width !== 400) { mirror.width = 400; mirror.height = 400; }
    if (!mirrorTimer) {
      const cx2 = mirror.getContext('2d', { willReadFrequently: true });
      cx2.imageSmoothingEnabled = true;
      cx2.imageSmoothingQuality = 'high';
      const draw = () => {
        if (mirror.style.display === 'none') return;
        const s2 = findSmallAvatarMedia() || src;
        if (!s2 || (s2.tagName === 'VIDEO' && s2.readyState < 2)) return;
        cx2.clearRect(0, 0, 400, 400);
        const stateVid = pickMaiStateVideo();
        try {
          if (stateVid) drawCover(cx2, stateVid, 400);
          else cx2.drawImage(s2, 0, 0, 400, 400);
        } catch (_) { return; }
        const frame = cx2.getImageData(0, 0, 400, 400);
        if (stateVid) {
          const d0 = frame.data;
          const cr = d0[0], cg = d0[1], cb = d0[2];
          if (cg > cr + 30 && cg > cb + 30) keyGreen(frame.data);
          else if (Math.min(cr, cg, cb) > 240) keyNearWhite(frame.data);
        } else {
          keyNearWhite(frame.data);
        }
        cx2.putImageData(frame, 0, 0);
      };
      draw();
      mirrorTimer = setInterval(draw, 90);
    }
    if (label) label.style.display = 'none';
  }
  document.addEventListener('keydown', (e) => {
    if (!e.altKey || !e.shiftKey || e.code !== 'KeyD') return;
    const rows = [];
    document.querySelectorAll('body *').forEach((el) => {
      const r = el.getBoundingClientRect();
      if (r.width < 40 || r.height < 20) return;
      const cs = getComputedStyle(el);
      const bg = cs.backgroundColor;
      const hasBg = bg && bg !== 'rgba(0, 0, 0, 0)' && bg !== 'transparent';
      const bf = cs.backdropFilter && cs.backdropFilter !== 'none';
      if (!hasBg && !bf) return;
      rows.push(el.tagName + ' ' + Math.round(r.width) + 'x' + Math.round(r.height) + '@' +
        Math.round(r.left) + ',' + Math.round(r.top) + ' z=' + cs.zIndex + ' pos=' + cs.position +
        ' bg=' + bg + ' bf=' + cs.backdropFilter + ' cls=' + String(el.className || '').slice(0, 90));
    });
    document.querySelectorAll('div').forEach((el) => { const t=(el.textContent||'').trim(); if(/^\d+:\d{2}$/.test(t)) rows.unshift('VOICEROW ' + el.parentElement.outerHTML.slice(0,300)); });
    rows.unshift('RES ' + (voice.lastResUrl || 'none') + ' newRes=' + performance.getEntriesByType('resource').filter((r) => /\.(mp3|wav|m4a|ogg)(\?|$)/i.test(r.name)).length);
    rows.unshift('STATE cur=' + currentMaiState() + ' thinking=' + maiThinking + ' making=' + maiMaking + ' official=' + maiOfficialOnly + ' present=' + maiPresent + ' loaded=' + Object.keys(maiStateBlob).join(',') + ' cand=' + [...document.querySelectorAll('div, span, p')].filter((el) => !el.children.length && !el.closest('.hatch-chat-groupable-bubble')).map((el) => (el.textContent || '').trim()).filter((t) => t && t.length <= 30 && /中|作成|生成|描|考え/.test(t)).slice(0, 12).join('|') + ' colTexts=' + (columnEl ? [...columnEl.querySelectorAll('div, span, p')].filter((el) => !el.children.length).map((el) => (el.textContent || '').trim()).filter((t) => t && t.length <= 24).slice(0, 12).join('|') : 'none'));
    rows.unshift('VOICE mode=' + voice.mode + ' replyWaitLeft=' + Math.max(0, Math.round((voice.replyUntil - Date.now()) / 1000)) + 's audios=' + document.querySelectorAll('audio').length + ' err=' + (voice.lastError || ''));
    const blob = new Blob([rows.join('\n')], { type: 'text/plain' });
    const a = document.createElement('a');
    a.href = URL.createObjectURL(blob);
    a.download = 'mai-dom-dump.txt';
    a.click();
  });
  function paintChrome() {
    document.querySelectorAll('.mai-glass').forEach((el) => {
      if (el.dataset.maiWide === '1') return;
      const r = el.getBoundingClientRect();
      if (r.width > 460) {
        el.dataset.maiWide = '1';
        el.classList.remove('mai-glass', 'mai-glass-left', 'mai-glass-right');
      }
    });
    const shell = document.getElementById('mai-dynamic-bg');
    const shellParent = shell && shell.parentElement;
    if (shellParent && shellParent.dataset.maiFlat !== '1') {
      shellParent.dataset.maiFlat = '1';
      shellParent.style.setProperty('backdrop-filter', 'none', 'important');
      shellParent.style.setProperty('-webkit-backdrop-filter', 'none', 'important');
    }
    document.querySelectorAll('pre').forEach((el) => {
      if (el.dataset.maiTint === '1') return;
      el.dataset.maiTint = '1';
      let n = el;
      for (let i = 0; i < 4 && n; i++) {
        n.style.setProperty('background-color', 'rgba(255,252,246,0.96)', 'important');
        n = n.parentElement;
      }
    });
    document.querySelectorAll('audio').forEach((el) => {
      if (el.dataset.maiTint === '1') return;
      el.dataset.maiTint = '1';
      let n = el.parentElement;
      for (let i = 0; i < 3 && n; i++) {
        n.style.setProperty('background-color', 'rgba(255,252,246,0.96)', 'important');
        n.style.setProperty('border-radius', '22px', 'important');
        n = n.parentElement;
      }
    });
    const dialogs = document.querySelectorAll('[role="dialog"], [aria-modal="true"]');
    const viewerOpen = dialogs.length > 0;
    const gearEl = document.getElementById('mai-open-right');
    if (gearEl) gearEl.style.visibility = viewerOpen ? 'hidden' : 'visible';
    document.querySelectorAll('.mai-glass-left').forEach((el) => {
      el.style.visibility = viewerOpen ? 'hidden' : '';
    });
    if (!viewerOpen) return;
    dialogs.forEach((el) => {
      if (el.dataset.maiDim === '1') return;
      el.dataset.maiDim = '1';
      el.style.setProperty('background-color', 'rgba(20,16,12,0.92)', 'important');
    });
    document.body.querySelectorAll(':scope > div').forEach((el) => {
      if (el.dataset.maiDim === '1' || (el.id && el.id.indexOf('mai-') === 0)) return;
      const cs = getComputedStyle(el);
      if (cs.position !== 'fixed') return;
      const r = el.getBoundingClientRect();
      if (r.width > window.innerWidth * 0.7 && r.height > window.innerHeight * 0.7 &&
          el.querySelector('img, video') && !el.querySelector('textarea')) {
        el.dataset.maiDim = '1';
        el.style.setProperty('background-color', 'rgba(20,16,12,0.92)', 'important');
      }
    });
    document.querySelectorAll('.hatch-chat-groupable-bubble, [class*="bubble"]').forEach((el) => {
      if (el.dataset.maiTint === '1') {
        el.style.removeProperty('background-color');
        el.style.removeProperty('background-image');
        delete el.dataset.maiTint;
      }
    });
  }

  function clearBottomWhite() {
    document.querySelectorAll('.mai-glass').forEach((el) => {
      const r = el.getBoundingClientRect();
      if (r.width > 460) el.classList.remove('mai-glass', 'mai-glass-left', 'mai-glass-right');
    });
    const composer = findComposer();
    const H = window.innerHeight;
    document.querySelectorAll('div, footer, section').forEach((el) => {
      if (el.id && el.id.indexOf('mai-') === 0) return;
      if (composer && el.contains(composer)) return;
      if (columnEl && columnEl.contains(el)) return;
      const r = el.getBoundingClientRect();
      if (r.bottom < H - 2 || r.height > 320 || r.width < 420 || r.top < H - 340) return;
      const cs = getComputedStyle(el);
      if (isOpaqueBg(el) || /gradient/.test(cs.backgroundImage || '')) {
        el.classList.add('mai-shell-clear');
      }
    });
  }

  function applyTheme(force) {
    ensureThemeStyle();
    document.documentElement.classList.toggle('mai-theme-on', themeEnabled);
    if (!themeEnabled) return;
    const now = Date.now();
    if (!force && now - themeLastApply < 8000) return;
    themeLastApply = now;
    preserveModals();
    leftGlassEls = findLeftPanels();
    leftGlassEls.forEach((el) => {
      el.classList.add('mai-glass', 'mai-glass-left');
      clearLargeBackgrounds(el);
      clearAncestorBackgrounds(el);
    });
    document.querySelectorAll('aside, nav, section, div').forEach((el) => {
      if (el.id && el.id.indexOf('mai-') === 0) return;
      if (columnEl && (el === columnEl || columnEl.contains(el))) return;
      const r = el.getBoundingClientRect();
      if (r.left >= 40 && r.left < 430 && r.width >= 160 && r.width <= 400 &&
          r.height >= window.innerHeight * 0.8 && r.top < 120) {
        el.classList.add('mai-glass', 'mai-glass-left');
      }
    });
    if (columnEl && document.contains(columnEl) && columnEl.getBoundingClientRect().width <= 460) {
      columnEl.classList.add('mai-glass', 'mai-glass-right');
      clearLargeBackgrounds(columnEl);
      clearAncestorBackgrounds(columnEl);
    }
    // v10 加法：中央聊天區白色底色保留不刪，動態背景層疊在泡泡/輸入框之下。
    preserveModals();
    applyAvatarBackdrop();
    ensureDynamicBg();
    markBubbles();
    syncSmallAvatar();
  }

  function themeNotice(msg) {
    const old = document.getElementById('mai-theme-notice');
    if (old) old.remove();
    const t = document.createElement('div');
    t.id = 'mai-theme-notice';
    t.textContent = msg;
    t.style.cssText = 'position:fixed;left:50%;bottom:24px;transform:translateX(-50%);z-index:2147483647;' +
      'background:rgba(51,38,24,.88);color:#fff;padding:9px 14px;border-radius:10px;font-size:13px;pointer-events:none;';
    document.body.appendChild(t);
    setTimeout(() => t.remove(), 2200);
  }

  document.addEventListener('keydown', (e) => {
    if (!e.altKey || (e.key !== 'b' && e.key !== 'B')) return;
    themeEnabled = !themeEnabled;
    try { localStorage.setItem(THEME_STORE, themeEnabled ? '1' : '0'); } catch (_) {}
    if (!themeEnabled) { stopAvatarKeying(); releaseStaleAvatar(); }
    applyTheme(true);
    themeNotice(themeEnabled ? '和室主題：開（Alt+B 關閉）' : '和室主題：關（Alt+B 開啟）');
  });

  function setupColumn() {
    ensureStyle();
    if (manualColumn && document.contains(manualColumn)) columnEl = manualColumn;
    if (!columnEl || !document.contains(columnEl)) columnEl = findColumnDirect();
    if (!columnEl) { positionDivider(); return false; }
    if (!avatarEl || !document.contains(avatarEl)) {
      avatarEl = findAvatarIn(columnEl);
      wrapperEl = avatarEl ? findWrapper(avatarEl) : null;
      upperEl = wrapperEl ? findUpperBlock(wrapperEl) : null;
      if (wrapperEl) {
        if (scale === 1) {
          const prev = wrapperEl.style.transform;
          wrapperEl.style.removeProperty('transform');
          naturalSize = wrapperEl.getBoundingClientRect().width;
          naturalBlockH = upperEl ? upperEl.getBoundingClientRect().height : 0;
          if (prev) wrapperEl.style.setProperty('transform', prev, 'important');
        }
      }
    }
    buildDivider();
    hidePencil();
    positionDivider();
    applyTheme();
    return true;
  }

  function expectedAvatarPos() {
    if (!columnEl || !naturalSize) return null;
    const col = columnEl.getBoundingClientRect();
    const toolbar = findToolbar(columnEl);
    const size = naturalSize * scale;
    const anchorTop = toolbar ? toolbar.getBoundingClientRect().top : col.top + 380;
    return {
      left: col.left + (col.width - size) / 2,
      top: anchorTop - 80 - size,
    };
  }

  function pinAvatarIfDisplaced() {
    return; // v10 右欄簡化：移除拉桿/定位/縮放/名字覆蓋，鉛筆恢復顯示
    if (!wrapperEl || !document.contains(wrapperEl)) return;
    const exp = expectedAvatarPos();
    if (!exp) return;
    const r = wrapperEl.getBoundingClientRect();
    const dx = exp.left - r.left;
    const dy = exp.top - r.top;
    if (Math.abs(dx) <= 10 && Math.abs(dy) <= 10) return;
    // 補點一直加會把頭像釘走出畫面；偏太多就放棄這一輪，下次重新量。
    if (Math.abs(pinDx + dx) > 180 || Math.abs(pinDy + dy) > 180) {
      pinDx = 0;
      pinDy = 0;
      return;
    }
    pinDx += dx;
    pinDy += dy;
    wrapperEl.style.setProperty('transform',
      'translate(' + pinDx + 'px,' + pinDy + 'px) scale(' + scale + ')', 'important');
    wrapperEl.style.setProperty('transform-origin', 'top center', 'important');
  }

  document.addEventListener('keydown', (e) => {
    if (!e.altKey || (e.key !== 'r' && e.key !== 'R')) return;
    const hint = document.createElement('div');
    hint.textContent = '指定右欄：點一下右邊那一欄（頭像／思考／排程區），Esc 取消';
    hint.style.cssText = 'position:fixed;top:12px;left:50%;transform:translateX(-50%);z-index:2147483647;background:#333;color:#fff;padding:8px 16px;border-radius:10px;font-size:14px;';
    document.body.appendChild(hint);
    const cleanup = () => {
      hint.remove();
      document.removeEventListener('click', onClick, true);
      document.removeEventListener('keydown', onKey, true);
    };
    const onKey = (ev) => { if (ev.key === 'Escape') cleanup(); };
    const onClick = (ev) => {
      cleanup();
      ev.preventDefault();
      ev.stopPropagation();
      manualColumn = findColumnFrom(ev.target) || ev.target;
      columnEl = manualColumn;
      avatarEl = null;
      wrapperEl = null;
      upperEl = null;
      toastShown = true;
      const old = document.getElementById(TOAST_ID);
      if (old) old.remove();
      setupColumn();
    };
    document.addEventListener('click', onClick, true);
    document.addEventListener('keydown', onKey, true);
  });

  document.addEventListener('keydown', (e) => {
    if (!e.altKey || (e.key !== 'd' && e.key !== 'D')) return;
    const old = document.getElementById('mai-debug-badge');
    if (old) { old.remove(); return; }
    const composer = findComposer();
    const btnLines = [...document.querySelectorAll('button, [role="button"]')]
      .filter((b) => b.getBoundingClientRect().top < 220)
      .slice(0, 14)
      .map((b) => { const r = b.getBoundingClientRect(); return 'BTN ' + Math.round(r.width) + 'x' + Math.round(r.height) + '@' + Math.round(r.left) + ',' + Math.round(r.top) + ' label=' + ((b.getAttribute('aria-label') || '') + '|' + (b.textContent || '').trim().slice(0, 24)); });
    const mediaLines = [...document.querySelectorAll('video, img, canvas, svg')]
      .filter((el) => { const r = el.getBoundingClientRect(); return r.top < 260 && r.width > 0; })
      .slice(0, 12)
      .map((el) => { const r = el.getBoundingClientRect(); return 'MED ' + el.tagName + ' ' + Math.round(r.width) + 'x' + Math.round(r.height) + '@' + Math.round(r.left) + ',' + Math.round(r.top) + ' cls=' + String(el.className && el.className.baseVal !== undefined ? el.className.baseVal : el.className || '').slice(0, 50); });
    const stackLines = document.elementsFromPoint(window.innerWidth / 2, 64).slice(0, 10)
      .map((el) => { const r = el.getBoundingClientRect(); return 'STK ' + el.tagName + ' ' + Math.round(r.width) + 'x' + Math.round(r.height) + '@' + Math.round(r.left) + ',' + Math.round(r.top) + ' cls=' + String(el.className || '').slice(0, 60) + ' txt=' + (el.textContent || '').trim().slice(0, 20); });
    const blurLines = [...document.querySelectorAll('div, section, aside, main')]
      .filter((el) => { const bf = getComputedStyle(el).backdropFilter; const r = el.getBoundingClientRect(); return bf && bf !== 'none' && r.width > 300; })
      .slice(0, 10)
      .map((el) => { const r = el.getBoundingClientRect(); return 'BLUR ' + Math.round(r.width) + 'x' + Math.round(r.height) + '@' + Math.round(r.left) + ',' + Math.round(r.top) + ' cls=' + String(el.className || '').slice(0, 70); });
    const lines = [...btnLines, ...mediaLines, ...stackLines, ...blurLines,
      'version=10.0.88 themeOn=' + document.documentElement.classList.contains('mai-theme-on') +
        ' shellClear=' + document.querySelectorAll('.mai-shell-clear').length +
        ' glassLeft=' + document.querySelectorAll('.mai-glass-left').length +
        ' dynBg=' + !!document.getElementById('mai-dynamic-bg') +
        ' tails=' + document.querySelectorAll('.mai-bubble-tail').length +
        ' smallMoved=' + document.querySelectorAll('.mai-small-avatar-moved').length +
        ' ownAvatar=' + (() => { const o = document.getElementById('mai-own-avatar'); return o ? o.style.display : 'none-el'; })() +
        ' avW=' + (avatarEl ? Math.round(avatarEl.getBoundingClientRect().width) : -1) +
        ' avSrc=' + !!((avatarEl && (avatarEl.currentSrc || avatarEl.src)) || localStorage.getItem('mai-avatar-video-src')) +
        ' err2=' + (window.__maiErr || '') +
        ' wrap=' + (wrapperEl && document.contains(wrapperEl) ? Math.round(wrapperEl.getBoundingClientRect().width) + 'x' + Math.round(wrapperEl.getBoundingClientRect().height) + '@' + Math.round(wrapperEl.getBoundingClientRect().left) + ',' + Math.round(wrapperEl.getBoundingClientRect().top) : 'none') +
        ' vid=' + (() => { const v = wrapperEl && wrapperEl.querySelector('video'); return v ? ('rs' + v.readyState + (v.paused ? ' paused' : ' playing') + ' src=' + String(v.currentSrc || v.src || '').slice(0, 42)) : 'none'; })(),
      'mode=' + voice.mode + ' want=' + voice.want + ' running=' + voice.running,
      'replyWaitLeft=' + Math.max(0, Math.round((voice.replyUntil - Date.now()) / 1000)) + 's lastNav=' + voice.lastNav,
      'lang=' + (localStorage.getItem(LANG_STORE) || 'ja-JP') + ' silence=' + silenceMs,
      'buffer=' + voice.buffer.slice(0, 80),
      'interim=' + voice.interim.slice(0, 80) + ' speaking=' + voice.speaking +
        ' dictateEnd=' + voice.lastDictateEnd,
      'heard=' + voice.lastHeard,
      'err=' + voice.lastError,
      'composer=' + (composer ? composer.tagName : 'none'),
      'send=' + (findSendButton() ? labelOf(findSendButton()) : 'none'),
      '自然尺寸 ' + Math.round(naturalSize) + ' 倍率 ' + scale.toFixed(2) + ' pin ' + Math.round(pinDx) + ',' + Math.round(pinDy),
      'theme=' + (themeEnabled ? 'on' : 'off') + ' leftGlass=' + leftGlassEls.length +
        ' avatarBackdrop=' + !!(wrapperEl && wrapperEl.querySelector(':scope > #mai-avatar-backdrop')),
    ];
    let cnode = composer;
    let cdepth = 0;
    while (cnode && cnode !== document.body && cdepth < 14) {
      const r = cnode.getBoundingClientRect();
      const cs = getComputedStyle(cnode);
      lines.push('C' + cdepth + ' ' + cnode.tagName +
        ' ' + Math.round(r.width) + 'x' + Math.round(r.height) +
        ' @' + Math.round(r.left) + ',' + Math.round(r.top) +
        ' pos=' + cs.position + ' z=' + cs.zIndex + ' bg=' + cs.backgroundColor +
        ' cls=' + String(cnode.className || '').slice(0, 70));
      cnode = cnode.parentElement;
      cdepth++;
    }
    [...document.body.children].forEach((el, i) => {
      const cs = getComputedStyle(el);
      lines.push('B' + i + ' ' + el.tagName + ' id=' + (el.id || '') +
        ' pos=' + cs.position + ' z=' + cs.zIndex + ' bg=' + cs.backgroundColor);
    });
    let node = avatarEl;
    let depth = 0;
    while (node && node !== document.body && depth < 12) {
      const r = node.getBoundingClientRect();
      const cs = getComputedStyle(node);
      lines.push(depth + ' ' + node.tagName +
        ' ' + Math.round(r.width) + 'x' + Math.round(r.height) +
        ' @' + Math.round(r.left) + ',' + Math.round(r.top) +
        ' pos=' + cs.position + ' ov=' + cs.overflow + ' bg=' + cs.backgroundColor +
        ' cls=' + String(node.className || '').slice(0, 60));
      node = node.parentElement;
      depth++;
    }
    const badge = document.createElement('div');
    badge.id = 'mai-debug-badge';
    badge.textContent = '點此複製診斷\n' + lines.join('\n');
    badge.style.cssText = 'position:fixed;left:16px;bottom:16px;z-index:2147483647;background:#222;color:#0f0;padding:10px 14px;border-radius:10px;font-size:11px;max-width:560px;white-space:pre-wrap;word-break:break-all;cursor:pointer;';
    badge.addEventListener('click', () => {
      if (navigator.clipboard) navigator.clipboard.writeText(lines.join('\n'));
      badge.textContent = '已複製';
    });
    document.body.appendChild(badge);
  });

  let nameSyncAt = 0;
  let heavyAt = 0;
  setInterval(() => {
    if (Date.now() - nameSyncAt > 4000) { nameSyncAt = Date.now(); syncNameStatus(); }
    if (themeEnabled) {
      try { detectThinking(); } catch (e) { window.__maiErr = 'detectThinking: ' + (e && e.message); }
      try { syncBgPlayback(); } catch (e) { window.__maiErr = 'syncBgPlayback: ' + (e && e.message); }
      try { applyRightGlass(); } catch (e) { window.__maiErr = 'applyRightGlass: ' + (e && e.message); }
      try { syncSmallAvatar(); } catch (e) { window.__maiErr = 'syncSmallAvatar: ' + (e && e.message); }
      if (Date.now() - heavyAt > 4000) {
        heavyAt = Date.now();
        [ensureDynamicBg, clearComposerFooter, clearBottomWhite, paintChrome].forEach((fn) => {
          try { fn(); } catch (e) { window.__maiErr = fn.name + ': ' + (e && e.message); }
        });
      }
    }
    if (!columnEl || !document.contains(columnEl)) { setupColumn(); return; }
    positionDivider();
    syncAvatarLayers();
    if (!upperEl || !document.contains(upperEl)) {
      upperEl = wrapperEl ? findUpperBlock(wrapperEl) : null;
    }
    if (scale !== 1) {
      const spacerNow = document.getElementById('mai-spacer');
      const wantH = Math.max(0, Math.min(280, naturalSize * (scale - 1)));
      if (!spacerNow || Math.abs(parseFloat(spacerNow.style.height || '0') - wantH) > 2) {
        if (wrapperEl && document.contains(wrapperEl)) applyScale(scale);
      }
    }
    const lost = !wrapperEl || !document.contains(wrapperEl) ||
      !avatarEl || !document.contains(avatarEl) ||
      (scale !== 1 && wrapperEl && getComputedStyle(wrapperEl).transform === 'none');
    if (lost) {
      const keepScale = scale;
      const spacer = document.getElementById('mai-spacer');
      if (spacer) spacer.remove();
      scale = 1;
      pinDx = 0;
      pinDy = 0;
      avatarEl = null;
      wrapperEl = null;
      setupColumn();
      if (wrapperEl && keepScale !== 1) applyScale(keepScale);
      else scale = keepScale;
    }
    pinAvatarIfDisplaced();
  }, 800);

  setInterval(() => {
    if (location.href !== lastHref) onNavigate();
    tickVoice();
    positionMic();
    if (voice.mode === 'wait') scanReply();
  }, 400);

  document.addEventListener('visibilitychange', () => {
    if (document.hidden) {
      try { if (voice.rec) voice.rec.abort(); } catch (_) {}
    } else if (voice.want && voice.mode === 'dictate' && voice.pttHeld) scheduleStart(300);
  });

  let columnTimer = null;
  const scheduleColumn = () => {
    if (columnTimer) return;
    columnTimer = setTimeout(() => { columnTimer = null; setupColumn(); }, 1600);
  };
  new MutationObserver(() => {
    if (voice.mode === 'wait') scanReply();
    scheduleColumn();
  }).observe(document.documentElement, {
    childList: true, subtree: true, attributes: true, attributeFilter: ['src', 'poster']
  });

  ensureMic();
  preloadMaiStates(); // 連到網頁就預載入狀態影片，切換才流暢
  stopAvatarKeying();
  const oldKeyed = document.getElementById('mai-avatar-keyed');
  if (oldKeyed) oldKeyed.remove();
  const oldBd = document.getElementById('mai-avatar-backdrop');
  if (oldBd) oldBd.remove();
  document.querySelectorAll('video').forEach((v) => {
    if (v.style.visibility === 'hidden') v.style.removeProperty('visibility');
  });
  if (!setupColumn()) {
    setTimeout(() => {
      if (!setupColumn()) showToast('找不到右欄。按 Alt+R，再點一下右邊那一欄即可手動指定。');
    }, 3000);
  }
  startVoice();
})();