/* The reference for a quorum. */
#include "old.h"
enum { SLOTS = 8 };
static void hmac(u8 *out, const u8 *key, const u8 *a, u64 n) { u8 k[72], h[64];
  for (int i = 0; i < 72; i++) k[i] = (u8)((i < 64 ? key[i] : 0) ^ 0x36);
  sponge(h, 72, 6, k, 72, a, n); for (int i = 0; i < 72; i++) k[i] ^= 0x36 ^ 0x5c;
  sponge(out, 72, 6, k, 72, h, 64); }
int least(const u8 *h) { int g = 2 * (h[1] - 192) + 1; return h[0] > g ? h[0] : g; }
int fit(const u8 *h) { int g = h[1] - 192; return g >= 1 && g < h[0] && least(h) <= h[2] && h[2] <= 128 && g < h[3] && h[3] <= least(h); }
typedef struct { char b[1 << 15], *l[134]; u8 h[64], hd[4]; } text;
static text T1, T2;
static int worded(text *t, int at, u64 d) { static const char *const w[] = {"owner ", "use ", "family ", "sizes ", "number ", "key "}; char x[64]; u8 g[16][4]; unsigned a[4]; int c = 0, k = 0;
  long n = slot(at, (u8 *)t->b, sizeof t->b); if (n < 1 || t->b[n - 1] != '\n') return 0;
  sha3_512(t->h, (u8 *)t->b, n);
  for (char *p = t->b, *q = p; q < t->b + n; q++) if (*q == '\n') { if (c == 134 || q - p > (c < 6 ? 400 : 100)) return 0; *q = 0; t->l[c++] = p; p = q + 1; }
    else if (*q < 32 || *q > 126 || (*q == 32 && q[1] <= 32)) return 0;
  for (int i = 0; i < c; i++) { n = i < 6 ? sprintf(x, "%s", w[i]) : sprintf(x, "%d ", i - 6); if (strncmp(t->l[i], x, n)) return 0;
    t->l[i] += n; for (int j = 6; j < i; j++) if (!strcmp(t->l[i], t->l[j])) return 0; }
  sprintf(x, "%llu", (unsigned long long)d); if (c < 6 || strcmp(t->l[4], x) || (strcmp(t->l[5], "-") && (strlen(t->l[5]) != 128 || strspn(t->l[5], "0123456789abcdef") != 128))) return 0;
  for (char *s = t->l[3];; s += 2) { if (k == 16 || sscanf(s, "%3u %2u %3u %3u", a, a + 1, a + 2, a + 3) != 4) return 0;
    for (int i = 0; i < 4; i++) g[k][i] = (u8)(a[i] + 192 * (i == 1));
    n = sprintf(x, "%d %d %d %d", g[k][0], g[k][1] - 192, g[k][2], g[k][3]); if (strncmp(s, x, n) || !fit(g[k++])) return 0;
    if (!*(s += n)) break;
    if (strncmp(s, ", ", 2)) return 0; }
  memcpy(t->hd, g[d % k], 4); return c - 6 == t->hd[2]; }
static u64 committee(int at, int ta, u64 d, u8 *r, const u8 *ek, const u8 *th, int me, text *t, u8 *h) { u8 x[128];
  long n = slot(at, r, HEAD + 128 * EK); int N = r[10];
  if (n < HEAD || get(r, 8) != d || !worded(t, ta, d) || memcmp(r + 8, t->hd, 4) || n != HEAD + N * EK || !valid_keys(r + HEAD, N)) return 0;
  for (int i = 0; i < N; i++) for (int j = 0; j < i; j++) if (!memcmp(r + HEAD + EK * i, r + HEAD + EK * j, EK)) return 0;
  if (ek && (me >= N || memcmp(r + HEAD + EK * me, ek, EK) || memcmp(t->h, th, 64))) return 0;
  memcpy(x, t->h, 64); sha3_512(x + 64, r, n); sha3_512(h, x, 128); return n; }
static int load(const u8 *f, u64 n, const u8 *name, const u8 *want) { u8 h[64];
  if (!whole(f, n, FP + FS, 1) || memcmp(f, name, 64) || get(f + FH, 8) != get(S + S_NUMBER, 8) || !fit(f + FH + 8) || f[FP - 1] != S[S_ME]) return no(22);
  sha3_512(h, f, FP - 1); return want && !memcmp(h, want, 64); }
static int start(const u8 *inp, u64 n, const u8 *want, const u8 *id, u64 in, const u8 *key, u64 kn, u8 *sec, u64 *sn) {
  static u8 msg[EK + FP + 2 * (HEAD + 128 * EK) + 1]; u8 hd[9] = {0}, q[128] = {0}, com[128] = {0}; const u8 *th_ = S + S_TEXT; int e = S[S_HEAD];
  u64 d = get(S + S_NUMBER, 8), other = get(S + S_HEAD + 2, 8), wall = get(S + S_NOW, 8), m = EK, k = 0, k2 = 0; char what[700], h[129], g[129];
  int file = e == BATCH || e == LEAVE, me = S[S_ME], low = 0;
  if (e < KEYGEN || e > JOIN || (e != KEYGEN && (n < 68 || inp[67] > 128 || n < 68u + inp[67]))) return 0;
  if (!has_place(id, in) || id[EK + SK] != me || memcmp(id + TH, th_, 64)) return 0;
  memcpy(msg, id, EK);
  if (e == LEAVE && !(worded(&T1, S_NAMING, d) && !memcmp(T1.h, th_, 64))) return no(17);
  if (file) m += FP; else { msg[m++] = me; if (!(k = committee(S_DESC, S_NAMING, d, msg + m, msg, th_, me, &T1, q))) return no(17); hd[3] = msg[m + 9] - 192; hd[7] = msg[m + 10]; m += k; }
  if (e == LEAVE || e == JOIN) { if (!(k2 = committee(S_DESC2, S_NAMING2, other, msg + m, 0, 0, 0, &T2, q + 64))) return no(18);
    for (u64 i = HEAD; i < k2; i += EK) if (!memcmp(msg + m + i, msg, EK)) return 0;
    if (e == JOIN) hd[4] = hd[3], hd[8] = hd[7], hd[3] = msg[m + 9] - 192, low = least(msg + m + 8); else hd[4] = msg[m + 9] - 192, hd[8] = msg[m + 10]; m += k2; }
  if (e != BATCH) { u8 x[64] = {0}; char a[129], b[129];
    if (k) memcpy(com, q, 64), marked(com);
    if (k2) memcpy(com + 64, q + 64, 64), marked(com + 64);
    if (k2 && n < 68u + inp[67] + PK) return 0;
    if (k2) sha3_512(x, inp + 68 + inp[67], PK);
    if ((e == LEAVE ? other : d) > wall / 1000000000) return no(19);
    const text *to = e == LEAVE ? &T2 : &T1, *from = e == LEAVE ? &T1 : &T2;
    if (strcmp(to->l[5], k2 ? hex(a, x, 64) : "-") || (k2 && strcmp(from->l[5], "-") && strcmp(from->l[5], a))) return no(20);
    for (int i = 0; k2 && i < 4; i++) if (strcmp(T1.l[i], T2.l[i])) return no(21);
    int l = snprintf(what, sizeof what, "%s %llu %llu %s %s %s %s ", e == KEYGEN ? "keygen" : e == LEAVE ? "leave" : "join", (unsigned long long)d,
      (unsigned long long)other, e == KEYGEN ? "-" : hex(h, inp, 64), hex(g, com, 64), hex(a, com + 64, 64), hex(b, x, 64));
    memcpy(what + l, S, ML); what[l + ML] = '\n'; l += ML + 1; sha3_512(x, (u8 *)what, l);
    if (memcmp(x, S + S_YES, 64)) { byte(2); add(q, 128); add(x, 64); add(what, l); return 1; }
    if ((k && !bound(S_BOUND, q)) || (k2 && !bound(S_BOUND2, q + 64))) return 0; }
  memcpy(sec, id + EK, *sn = SK);
  if (file) { if (!load(key, kn, inp, want) || inp[67] > key[FH + 10]) return 0;
    memcpy(msg + EK, key, FP); memcpy(sec + SK, key + FP, FS); *sn += FS; hd[3] = msg[EK + FH + 9] - 192; low = least(msg + EK + FH + 8); }
  hd[1] = e == KEYGEN ? 1 : e != BATCH ? 3 : 4;
  if (e != KEYGEN) hd[7] = e == BATCH ? inp[66] : inp[67];
  if (e == BATCH) { hd[5] = inp[64]; hd[6] = inp[65]; hd[8] = inp[67] - inp[66];
    if (n != 68u + inp[67] || hd[5] != 32 || !hd[6] || inp[66] > inp[67] || 2 * (hd[3] + inp[65]) - 1 > inp[67]) return 0; }
  if (hd[7] < low) return 0;
  if (!later(wall)) return no(23);
  byte(1); add(hd, 9); add(com, 128); add(msg, m); return 1; }
static int may(int why, const u8 *A, const u8 *x, u64 m) { static u8 r[HEAD + 128 * EK]; u8 g[64], h[64]; char k[129], y[129], t[600]; int l = 0; const u8 *name = S + S_NAME; u64 d = get(S + S_NUMBER, 8);
  if (m < 65) return 0;
  sponge(g, 72, 6, (const u8 *)"\0", 2, x + 64, m - 64); if (memcmp(g, x, 64)) return 0;
  if (m >= 79 && !memcmp(x + 64, "test of sharing", 15)) { l = snprintf(t, sizeof t, "test of sharing %llu %s %s\n", (unsigned long long)d, hex(k, name, 64), hex(y, S + S_TEXT, 64));
    if (m - 64 != (u64)l || memcmp(x + 64, t, l)) return 0;
    if (!committee(S_DESC, S_NAMING, d, r, 0, 0, 0, &T1, h) || memcmp(T1.h, S + S_TEXT, 64)) return no(17);
    marked(h); if (!fetch(S_REPORT, r, 192 + PK) || memcmp(r, name, 64) || memcmp(r + 64 + PK, h, 64)) return 0; }
  else if (why == 3) return byte(1), 1;
  byte(why); sha3_512(g, x + 64, m - 64); add(g, 64); sha3_512(g, S + S_PK, PK); add(g, 64); strcpy(t, "-"); l = 0;
  for (int i = 0; i < 128; i++) if (A[i / 8] >> i % 8 & 1) l += sprintf(t + l, "%s%d", l ? "," : "", i);
  add(t, strlen(t)); return 1; }
static int own(int e, const u8 *inp, u64 a, const u8 *msg, u64 b, const u8 *priv, u64 k, const u8 *fresh, u64 c, u8 *sec, u64 *sn) { static u8 r[HEAD + 128 * EK]; u8 g[64], t[64], x[256];
  const u8 *h = S + S_HEAD; u64 d = get(S + S_NUMBER, 8), n = get(h + 18, 4), m = get(h + 22, 4); int f = h[0], me = S[S_ME];
  if (e == C_NAMING) { if (!worded(&T1, S_NAMING, d)) return no(17); byte(1); byte(!memcmp(T1.h, S + S_TEXT, 64)); add(T1.h, 64); add(T1.hd, 4); }
  if (e == C_COMMITTEE) { if (!committee(S_DESC, S_NAMING, d, r, S[S_THERE] ? S + S_EK : 0, S + S_TEXT, me, &T1, g)) return no(17); byte(1); add(g, 64); marked(g); add(g, 64); add(T1.h, 64); }
  if (e <= C_COMMITTEE) { if (me < T1.hd[2]) add(T1.l[6 + me], strlen(T1.l[6 + me])); return 1; }
  if (e == C_SHARE) { if (b != n + m || (f != POLL && f != PING) || (f == POLL ? n != 144 : n < 64 || m != 64) || !load(priv, k, msg, f == POLL ? msg + 80 : msg + n)) return 0; byte(1); add(priv, FP); return 1; }
  if (e == C_START) return start(inp, a, b == 64 ? msg : 0, priv, k, fresh, c, sec, sn);
  if (e == C_REQUEST) { if (b != n + m) return 0;
    if (f == POLL) return n == 144 && may(4, msg + 64, msg + n, m);
    return f == BEGIN && n >= 32 && S[S_LIVE] == 1 && S[S_KIND] == BATCH && S[S_STATE] == 4 && may(me < 128 && msg[16 + me / 8] >> me % 8 & 1 ? 2 : 3, msg + 16, msg + n, m); }
  if (k != 64) return 0;
  if (e == C_FRAME) { u64 no = get(S + S_COUNT, 8); if (a != 64 || h[1] >= SLOTS || b != n + m || n > MAXIN || m > MAXMSG || (!no && n + m)) return 0;
    sponge(g, 136, 31, h, 26, msg, b); x[0] = 0; memcpy(x + 1, S, ML); memcpy(x + 1 + ML, S + S_WHO, 73); put(x + 74 + ML, 8, no); memcpy(x + 82 + ML, g, 64); hmac(t, priv, x, 146 + ML);
    if (memcmp(t, inp, 64)) return 0;
    byte(f >= KEYGEN && f <= JOIN ? 1 : f == DROP ? 2 : f == PING && !n && !m ? 3 : f == POLL || f == PING ? 4 : S[S_LIVE] != 1 || memcmp(S + S_TAG, h + 2, 16) ? 7 : f == BEGIN ? 5 :
      !m && (f == FIRST || f == STEP || (f >= PHASE && f <= FREE)) ? 6 : 7); add(g, 64); return 1; }
  if (e == C_ANSWER) { if (a != 69) return 0; memcpy(x, S + S_CHAIN, 64); memcpy(x + 64, inp, 64); sponge(x + 128, 136, 31, inp + 64, 5, msg, b); sha3_512(g, x, 192);
    x[0] = 1; memcpy(x + 1, S + S_WHO, 73); memcpy(x + 74, g, 64); hmac(t, priv, x, 138); byte(1); add(g, 64); add(t, 64); return 1; }
  if (a != 17 || c != 64) return 0;
  memcpy(x, inp, 17); memcpy(x + 17, fresh, 64); hmac(t, priv, x, 81); byte(1); add(t, 32); return 1; }
