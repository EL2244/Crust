/* The reference for chained Moulin. */
#include "old.h"
typedef struct { char b[1 << 15]; long head; u8 h[64]; } text;
static text T1, T2;
static int worded(int at, u64 d, text *t) { static const char *const w[] = {"owner ", "use ", "family "}; char f[64], *p = t->b;
  long n = slot(at, (u8 *)t->b, sizeof t->b - 1); if (n < 1) return 0;
  t->b[n] = 0; sha3_512(t->h, (u8 *)t->b, n);
  for (int i = 0; i < 3; i++) { if (strncmp(p, w[i], strlen(w[i])) || !(p = strchr(p, '\n'))) return 0; p++; }
  t->head = p - t->b; return !strncmp(p, f, sprintf(f, "number %llu\n", (unsigned long long)d)); }
static u64 committee(int at, int ta, u64 d, u8 *r, const u8 *ek, const u8 *th, int me, text *t, u8 *h) { u8 x[128];
  long n = slot(at, r, HEAD + 128 * EK); int T = r[8], g = r[9], N = r[10];
  if (n < HEAD || get(r, 8) != d || g < 1 || 2 * g + 1 > T || T > N || N > 128 || n != HEAD + N * EK || !valid_keys(r + HEAD, N)) return 0;
  for (int i = 0; i < N; i++) for (int j = 0; j < i; j++) if (!memcmp(r + HEAD + EK * i, r + HEAD + EK * j, EK)) return 0;
  if (ek && (me >= N || memcmp(r + HEAD + EK * me, ek, EK))) return 0;
  if (!worded(ta, d, t) || (th && memcmp(t->h, th, 64))) return 0;
  memcpy(x, t->h, 64); sha3_512(x + 64, r, n); sha3_512(h, x, 128); return n; }
static int start(const u8 *inp, u64 n, const u8 *id, u64 in, const u8 *key, u64 kn, u8 *sec, u64 *sn) {
  static u8 msg[EK + FP + 2 * (HEAD + 128 * EK) + 1]; u8 hd[9] = {0}, q[128] = {0}, com[128] = {0}; int e = S[S_HEAD], l = 0;
  u64 d = get(S + S_HEAD + 2, 8), other = get(S + S_HEAD + 10, 8), m = EK, k = 0, k2 = 0; char what[700], h[129], g[129]; int file = e == BATCH || e == LEAVE;
  if (e < KEYGEN || e > JOIN || (e != KEYGEN && (n < 68 || inp[67] > 128 || n < 68u + inp[67])) || !has_place(id, in)) return 0;
  int me = id[EK + SK]; const u8 *th = id + TH; memcpy(msg, id, EK);
  if (file) m += FP; else { msg[m++] = me; if (!(k = committee(S_DESC, S_NAMING, d, msg + m, msg, th, me, &T1, q))) return 0; hd[3] = msg[m + 9]; hd[7] = msg[m + 10]; m += k; }
  if (e == LEAVE || e == JOIN) { if (!(k2 = committee(S_DESC2, S_NAMING2, other, msg + m, 0, 0, 0, &T2, q + 64))) return 0;
    if (!worded(S_NAMING, d, &T1) || memcmp(T1.h, th, 64) || T1.head != T2.head || memcmp(T1.b, T2.b, T1.head)) return 0;
    for (u64 i = HEAD; i < k2; i += EK) if (!memcmp(msg + m + i, msg, EK)) return 0;
    if (e == JOIN) hd[4] = hd[3], hd[8] = hd[7], hd[3] = msg[m + 9]; else hd[4] = msg[m + 9], hd[8] = msg[m + 10]; m += k2; }
  if (e != BATCH && hd[e == KEYGEN ? 7 : 8] < 2 * hd[e == KEYGEN ? 3 : 4] + 3) return 0;
  if (e != BATCH) { u8 x[64] = {0}; char a[129], b[129];
    if (k) memcpy(com, q, 64), marked(com);
    if (k2) memcpy(com + 64, q + 64, 64), marked(com + 64);
    if (e != KEYGEN && n >= 68u + inp[67] + PK) sha3_512(x, inp + 68 + inp[67], PK);
    l = snprintf(what, sizeof what, "%s %llu %llu %s %s %s %s ", e == KEYGEN ? "keygen" : e == LEAVE ? "leave" : "join", (unsigned long long)d,
      (unsigned long long)other, e == KEYGEN ? "-" : hex(h, inp, 64), hex(g, com, 64), hex(a, com + 64, 64), hex(b, x, 64));
    memcpy(what + l, S, ML); what[l + ML] = '\n'; l += ML + 1; sha3_512(x, (u8 *)what, l);
    if (memcmp(x, S + S_YES, 64)) { byte(2); add(id + EK + SK, 65); add(q, 128); add(x, 64); add(what, l); return 1; }
    if ((k && !bound(S_BOUND, q)) || (k2 && !bound(S_BOUND2, q + 64))) return 0; }
  memcpy(sec, id + EK, *sn = SK);
  if (file) { if (!whole(key, kn, FP + FS, 0) || memcmp(key, inp, 64)) return 0;
    memcpy(msg + EK, key, FP); memcpy(sec + SK, key + FP, FS); *sn += FS;
    if (get(key + FP - 12, 8) != d || key[FP - 1] != me || inp[67] > key[FP - 2]) return 0;
    hd[3] = key[FP - 3]; }
  hd[1] = e == KEYGEN ? 1 : e != BATCH ? 3 : inp[65] ? 4 : 2;
  if (e != KEYGEN) hd[7] = hd[1] == 4 ? inp[66] : inp[67];
  if (e == BATCH) { hd[5] = inp[64]; hd[6] = inp[65]; if (hd[5] != 32 || hd[1] != 4) return 0; }
  if (hd[1] == 4) { if (inp[65] < 2 || inp[66] > inp[67] || 2 * (hd[3] + inp[65]) - 1 > inp[67]) return 0; hd[8] = inp[67] - inp[66]; }
  if (!hd[3] || hd[7] < 2 * hd[3] + 1) return 0;
  if (!later(get(S + S_NOW, 8))) return no(23);
  l = 0; if (e == BATCH) for (int i = 0; i < hd[7]; i++) l += sprintf(what + l, "%s%d", i ? "," : "", inp[68 + i]);
  byte(1); add(id + EK + SK, 65); add(hd, 9); add(com, 128); byte(l); byte(l >> 8); add(what, l); add(msg, m); return 1; }
static int own(int e, const u8 *inp, u64 a, const u8 *msg, u64 n, const u8 *priv, u64 k, const u8 *fresh, u64 c, u8 *sec, u64 *sn) { static u8 r[HEAD + 128 * EK]; u8 g[64]; u64 d = get(S + S_NUMBER, 8); int f = S[S_HEAD];
  if (e == C_NAMING) { if (!worded(S_NAMING, d, &T1)) return 0; byte(1); byte(!memcmp(T1.h, S + S_TEXT, 64)); add(T1.h, 64); return 1; }
  if (e == C_COMMITTEE) { if (!committee(S_DESC, S_NAMING, d, r, S[S_THERE] ? S + S_EK : 0, S[S_KNOWN] ? S + S_TEXT : 0, S[S_ME], &T1, g)) return 0; byte(1); add(g, 64); marked(g); add(g, 64); return 1; }
  if (e == C_START) return start(inp, a, priv, k, fresh, c, sec, sn);
  if (e == C_FRAME) return byte(f >= KEYGEN && f <= JOIN ? 1 : f == DROP ? 2 : S[S_LIVE] != 1 ? 7 : f == BEGIN ? 5 : f > JOIN && f <= FREE ? 6 : 7), 1;
  char t[400], x[129], y[129]; int l = sprintf(t, "test of sharing %llu %s %s\n", (unsigned long long)d, hex(x, S + S_NAME, 64), hex(y, S + S_TEXT, 64));
  if (f != BEGIN || S[S_LIVE] != 1 || S[S_KIND] != BATCH || S[S_STATE] != 4 || !n) return 0;
  if (!(n < 15 || memcmp(msg, t, 15) || (n == (u64)l && !memcmp(msg, t, n) && fetch(S_REPORT, r, 192 + PK) && !memcmp(r, S + S_NAME, 64)))) return 0;
  byte(2); sha3_512(g, msg, n); add(g, 64); sha3_512(g, S + S_PK, PK); add(g, 64); return 1; }
