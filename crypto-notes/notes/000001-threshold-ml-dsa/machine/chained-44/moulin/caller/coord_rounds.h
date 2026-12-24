static int round1(coord *r, const buf *msg, buf *rep, int *blame) { int m = r->m; u8 rc[256][64], *in = malloc(5200 + 128 * 256);
  for (int i = 0; i < m; i++) { u64 c = 0; for (int j = 0; j < m; j++) c += keyTo(r, i, j);
    if (msg[i].n != 64 + 1088 * c) { *blame = r->pl[i]; free(in); return -1; } memcpy(r->nonce[i], msg[i].p, 64); }
  for (int j = 0; j < m; j++) { u8 *o = rep[j].p = malloc(128 * m + 1088 * m), *x = o + 64 * m; memcpy(o, r->nonce, 64 * m);
    for (int i = 0; i < m; i++) if (keyTo(r, i, j)) { int c = 0; for (int t = 0; t < j; t++) c += keyTo(r, i, t); memcpy(x, msg[i].p + 64 + 1088 * c, 1088); x += 1088; }
    stream(rc[j], 64, 84, o + 64 * m, x - o - 64 * m); rep[j].n = x - o + 64 * m; }
  for (int j = 0; j < m; j++) memcpy(rep[j].p + rep[j].n - 64 * m, rc, 64 * m);
  memcpy(in, r->task, r->tn); memcpy(in + r->tn, r->nonce, 64 * m); stream(r->rid, 64, 64, in, r->tn + 64 * m);
  memcpy(in, r->rid, 64); memcpy(in + 64, r->nonce, 64 * m); memcpy(in + 64 + 64 * m, rc, 64 * m); stream(r->th, 64, 65, in, 64 + 128 * m);
  free(in); r->round = 2; memcpy(r->ths[1], r->th, 64); return 0; }
static u64 *take(const u8 **x, u64 n, int q, int *ok) { u64 *v = malloc(8 * n + 8); *ok &= q ? getQ(v, *x, n) : getP(v, *x, n); *x += q ? 3 * n : lenP(n); return v; }
/* the symbols of v for the point z */
static void symbols(u64 *o, const u64 *v, u64 n, int f, u64 z, u64 m) { for (u64 g = 0; g < CD(n, f + 1); g++) { u64 a = 0;
  for (int t = f; t >= 0; t--) a = add(mul(a, z, m), (f + 1) * g + t < n ? v[(f + 1) * g + t] : 0, m); o[g] = a; } }
static u8 *putE(u8 *o, int m, const u8 *pl, int skip, u64 *const *p, const u64 *np, u64 *const *q, const u64 *nq) { u8 *c = o; int k = 0; o += 2;
  for (int i = 0; i < m; i++) if (i != skip && np[i] + nq[i]) { *o++ = pl[i]; o = putV(o, p[i], np[i], q[i], nq[i]); k++; }
  le(c, 2, k); return o; }
static u8 *putT(u8 *o, int m, const u8 *pl, int j, const u8 *const *tags, const form *F) { u8 *c = o; int k = 0; o += 2;
  for (int i = 0; i < m; i++) if (tags[i] && i != j && j >= F[i].ta && j < F[i].tb) { *o++ = pl[i];
    memcpy(o, tags[i] + 32 * (j - F[i].ta - (i >= F[i].ta && i < j)), 32); o += 32; k++; }
  le(c, 2, k); return o; }
static int round_(coord *r, const buf *msg, buf *rep, int *blame) { int m = r->m, n = r->round, rv = 0; *blame = -1;
  for (int j = 0; j < m; j++) rep[j].p = 0, rep[j].n = 0;
  if (n == 1) return round1(r, msg, rep, blame);
  form F[256]; u8 sum[256][48] = {{0}}, *text[256] = {0}, *seeds[256]; const u8 *tags[256] = {0}, *pc[256]; int g = 0, code[256] = {0};      /* code: the fault of each position; threads write their own entry only */
  u64 *v[8][257] = {{0}}, ln[8][256] = {{0}}, tp[40], tq[40];
  for (int i = 0; i < m; i++) g += sendsIn(r, n, i);
  for (int i = 0; i < m; i++) if (sendsIn(r, n, i) && msg[i].n == 1 && r->batch) { *blame = 256 + msg[i].p[0]; return -2; }
  if (n > 2) for (int i = 0; i < m; i++) if (sendsIn(r, n, i)) { if (msg[i].n < 48ULL * g) { *blame = r->pl[i]; return -1; }
    for (int j = 0, c = 0; j < m; j++) if (j != i && sendsIn(r, n, j)) { for (int t = 0; t < 48; t++) sum[j][t] ^= msg[i].p[48 * c + t]; c++; } }
  EACH for (int i = 0; i < m; i++) if (sendsIn(r, n, i)) { form f = F[i] = formOf(r, n, i); const u8 *x = msg[i].p; u64 l = msg[i].n, want = 0; int ok = 1;
    if (n > 2) { int last = (r->kind == 3 && n == 6 && i < r->nS) || (r->kind == 4 && n == 18 && i >= r->nS); u64 h = (48 + 64 * last) * (g - 1); u8 in[114];
      if (l < h + 48) { code[i] = -1; continue; } l -= h; text[i] = malloc(l); memcpy(in, sum[i], 48); memcpy(in + 48, r->th, 64); in[112] = r->pl[i]; in[113] = 0;
      stream(text[i], l, 82, in, 114); { u8 *restrict a = text[i]; const u8 *restrict b = x + h; for (u64 t = 0; t < l; t++) a[t] ^= b[t]; }
      for (int t = 0; t < 48; t++) ok &= !text[i][t];
      if (!ok) { code[i] = -3; continue; } seeds[i] = text[i] + 48; x = text[i] + 48 + 64 * f.keys; want = 48 + 64 * f.keys; }
    u64 L[8] = {f.s[0], f.s[1], f.e[0], f.e[1], f.t[0], f.t[1], f.g[0], f.g[1]}, pcs = 0, ex = 0; int nt = f.tb - f.ta - (i >= f.ta && i < f.tb);
    if (n == 2 && r->kind != 4) for (int j = 0; j < m; j++) for (int k = 0; k < 2; k++) if (piece(r, k, i, j)) pcs += lenP(CD(cntOf(r, k, 0), r->wd)) + 3 * CD(cntOf(r, k, 1), r->wd);
    if (n == 2 && r->batch) ex = 192 * ((i < r->nD ? r->Kc : 0) + (i < r->nD || r->kind == 4 ? m - 1 : r->nD));
    for (int k = 0; k < 8; k++) want += k % 2 ? 3 * L[k] : lenP(L[k]);
    if (l != want + pcs + ex + 32 * nt) { code[i] = -1; continue; }
    if (r->keep && n <= r->k + 7) { const u8 *t = n > 2 ? text[i] : msg[i].p; u64 tl = l - ex - 32 * nt; shake(r->said[n][i], 32, t, tl, 0, 0);
      if (n == 2) memcpy(r->binds[i] = malloc(ex), t + tl, ex);
      if (n == r->k + 7) memcpy(r->chal[i].p = malloc(tl), t, r->chal[i].n = tl); }
    for (int k = 0; k < 8; k++) v[k][i] = take(&x, ln[k][i] = L[k], k % 2, &ok);
    pc[i] = x; x += pcs; if (nt) tags[i] = x; if (ex && i < r->nD) memcpy(r->sh[i], x, 192 * r->Kc);
    if (!ok) code[i] = -1; }
  for (int c = -3; c < 0; c += 2) for (int i = m; i--;) if (code[i] == c) *blame = r->pl[i], rv = c;      /* the least false form, else the least seal */
  { int k = 0; for (int i = 0; i < m; i++) k += code[i] == -1; if (k > r->f) *blame = -1; }      /* more than f: the task of the coordinator is false */
  give *gv = calloc(256, sizeof *gv); u64 sl[2] = {0}, *S[2] = {0}, *o = 0, *rt = 0; u8 *C = 0, *Cw = 0, *x; u64 cn = 0, cw = 0;
  if (!rv) { for (int k = 0; k < 2; k++) { for (int i = 0; i < m; i++) if (ln[k][i]) sl[k] = ln[k][i]; S[k] = calloc(sl[k] + 1, 8);
      SPLIT for (u64 t = 0; t < sl[k]; t++) { u64 a = 0; for (int i = 0; i < m; i++) if (ln[k][i]) a += v[k][i][t]; S[k][t] = a % (k ? QQ : PP); } }
    if (r->batch && n == 3) { SPLIT for (u64 t = 0; t < 2048ULL * r->Kc; t++) for (int i = 0; i < r->nD; i++) r->yr[t] = add(r->yr[t], v[5][i][t], QQ);
      u8 *by = malloc(33000 + 10240 * r->Ka); if (!drawAudit(r, by)) rv = -4; free(by); }
    if (r->batch && n == 4) { v[4][m] = tp; v[5][m] = tq; if (!audit(r, seeds, v[4], v[5], blame)) rv = -5; v[4][m] = v[5][m] = 0; }
    if (r->batch && n > r->k + 8 && !(keyInput(r, n, v[2], r->load, 2048, PP) && keyInput(r, n, v[3], r->load + 2048, 1024 * r->K, QQ))) rv = -8;
    if (r->kind == 4 && n == 2) dealPacked(r, v[6], v[7], gv);
    if (r->kind == 4 && n >= 3 && n <= 11 && !(o = openPacked(r, n, v[6], gv))) rv = -6;
    if (r->kind == 4 && n == 11 && o) for (u64 t = 0; t < 2 * r->G * r->kap; t++) if (o[t] > 1) rv = -7;
    if (n == 3 && r->kind < 3) { rt = malloc(8 * sl[0]); if (!roots(rt, S[0], sl[0])) rv = -6; } }
  if (!rv) { u64 cap = 8 * (sl[0] + sl[1]) + 4700 * r->K + 2000 * r->G * r->kap + 200, zero[256] = {0}; int sp_ = F[0].spread;
    for (int i = 0; i < m; i++) cap += 9 + 8 * (ln[2][i] + ln[3][i]);
    for (int w = 0; w < 2; w++) { x = malloc(cap); *(w ? &Cw : &C) = x; x = putV(x, w && rt ? rt : S[0], sl[0], S[1], sl[1]);
      x = putE(x, m, r->pl, -1, v[2], sp_ ? zero : ln[2], v[3], sp_ ? zero : ln[3]);
      if (r->batch && n <= 3) { *x++ = 1; memcpy(x, r->salt + 64 * (n - 2), 64); x += 64; }
      else if (r->batch && n == 7) { *x++ = 2; x = putQ(le(x, 4, 1024 * r->K), r->wp, 1024 * r->K); }
      else if (r->kind == 4 && n == 11) { *x++ = 3; x = putP(le(x, 4, 248 * r->G * r->kap), o, 248 * r->G * r->kap); } else *x++ = 0;
      *(w ? &cw : &cn) = x - (w ? Cw : C); }
    if (r->batch && n == r->k + 10) { int f = r->f; u64 x[64], *c = malloc(8 * (f + 1) * (f + 1)); for (int i = 0; i <= f; i++) x[i] = pt(r->pl[i]);
      coefs(c, x, f + 1, QQ);
      SPLIT for (u64 u = 0; u < 1024ULL * r->K; u++) { u128 s = r->wp[u]; for (int i = 0; i <= f; i++) s += (u128)c[u % (f + 1) * (f + 1) + i] * v[3][i][u / (f + 1)];
        r->wf[u] = red(s, QQ); } free(c); }
    int nl = r->kind == 4 && n > 18 ? r->nS : m, ks = n > 2 ? 48 : 0, lo = r->kind == 3 ? r->nS : 0, fd = r->kind == 3 ? r->f2 : r->f; u8 rc[260][64], *all[256]; u64 pn[256]; int from[256];
    EACH for (int j = 0; j < nl; j++) { u8 *x; int gets = n + 1 > coord_rounds(r) ? sendsIn(r, n, j) : sendsIn(r, n + 1, j); u64 pcap = 40 + 33 * m + 64 * m + 48;
      u64 *a[4][256] = {{0}}, al[4][256] = {{0}}, *sy[256] = {0}, syl[256] = {0}, *sq[256] = {0}, sql[256] = {0}; from[j] = m;
      if (gets && n == 2 && r->kind != 4) for (int i = 0; i < r->nD; i++) { const u8 *y = pc[i]; int ok = 1;
        for (int t = 0; t <= j; t++) for (int k = 0; k < 2; k++) if (piece(r, k, i, t)) { u64 p = CD(cntOf(r, k, 0), r->wd), q = CD(cntOf(r, k, 1), r->wd);
          if (t < j) y += lenP(p) + 3 * q; else { a[2 * k][i] = take(&y, al[2 * k][i] = p, 0, &ok); a[2 * k + 1][i] = take(&y, al[2 * k + 1][i] = q, 1, &ok); pcap += 9 + 8 * (p + q); } }
        if (!ok && i < from[j]) from[j] = i; }
      if (gets && sp_) for (int i = lo; i < m; i++) if (ln[2][i] + ln[3][i]) { sy[i] = malloc(8 * ln[2][i] + 8); symbols(sy[i], v[2][i], ln[2][i], fd, pt(r->pl[j]), PP);
        sq[i] = malloc(8 * ln[3][i] + 8); symbols(sq[i], v[3][i], ln[3][i], fd, pt(r->pl[j]), QQ);
        pcap += 9 + 8 * ((syl[i] = CD(ln[2][i], fd + 1)) + (sql[i] = CD(ln[3][i], fd + 1))); }
      for (int k = 0; k < 3; k++) pcap += 8 * gv[j].n[k];
      u8 *b = malloc(cw + pcap); memcpy(b, Cw, cw); x = b + cw;
      x = putE(x, m, r->pl, j, a[0], al[0], a[1], al[1]); x = putE(x, m, r->pl, j, a[2], al[2], a[3], al[3]); x = putE(x, m, r->pl, j, sy, syl, sq, sql);
      x = putV(x, gv[j].v[0], gv[j].n[0], 0, 0); x = putV(x, gv[j].v[1], gv[j].n[1], gv[j].v[2], gv[j].n[2]);
      if (gets) x = putT(x, m, r->pl, j, tags, F); else x = le(x, 2, 0);
      all[j] = b; pn[j] = x - b - cw; memcpy(x, sum[j], ks); x += ks; if (gets) rep[j].p = b, rep[j].n = x - b + 64 * nl;
      for (int i = 0; i < m; i++) { for (int k = 0; k < 4; k++) free(a[k][i]); free(sy[i]); free(sq[i]); } }
    { int b = m; for (int j = 0; j < nl; j++) if (from[j] < b) b = from[j]; if (b < m) *blame = r->pl[b], rv = -1; }
    EACH for (int j = 0; j < nl; j += 4) { sp s[4]; const u8 *y[4]; u8 kl = ks, *o4[4]; u64 l[4];
      for (int k = 0; k < 4; k++) { int t = j + k < nl ? j + k : j; cstart(s + k, 85, 0); soak(s + k, &kl, 1); soak(s + k, sum[t], ks); y[k] = all[t] + cw; l[k] = pn[t]; o4[k] = rc[j + k]; }
      soak4(s, y, l); squeeze4(s, o4, 64); }
    for (int j = 0; j < nl; j++) if (rep[j].p) memcpy(rep[j].p + rep[j].n - 64 * nl, rc, 64 * nl); else free(all[j]);
    if (!rv && r->batch && !publicTests(r, n, rep)) rv = -7;
    if (rv) for (int j = 0; j < m; j++) free(rep[j].p), rep[j].p = 0, rep[j].n = 0;
    else if (r->keep && n < r->k + 7) { memcpy(r->com[n].p = malloc(cw), Cw, r->com[n].n = cw);
      for (int j = 0; j < nl; j++) if (rep[j].p) memcpy(r->prv[n][j].p = malloc(rep[j].n - cw), rep[j].p + cw, r->prv[n][j].n = rep[j].n - cw); }
    if (!rv) { sp s; u8 one = 1; cstart(&s, 66, 0); soak(&s, r->th, 64); soak(&s, C, cn); soak(&s, &one, 1); soak(&s, rc, 64 * nl); squeeze(&s, 4, r->th, 64); if (n < 20) memcpy(r->ths[n], r->th, 64);
      if (++r->round > r->k + 7) forget(r); } }
  for (int i = 0; i < m; i++) { free(text[i]); for (int k = 0; k < 8; k++) free(v[k][i]); for (int k = 0; k < 3; k++) free(gv[i].v[k]); }
  free(gv); free(S[0]); free(S[1]); free(o); free(rt); free(C); free(Cw); return rv; }
int coord_round(coord *r, const buf *msg, buf *rep, int *blame) { r->code = round_(r, msg, rep, blame); r->blame = *blame; return r->code; }

struct phase { coord *r; int no, n, p, round, a[3], k[6]; u8 *M, mu[64], th[64], d[3][64]; size_t mn; uint16_t e[6144], w[3][1024]; };
phase *phase_new(coord *r, int number, int n, const u8 *I, const u8 *M, size_t mn) { phase *p = calloc(1, sizeof *p); u8 tr[64], c = n + 1; sp s;
  p->r = r; p->no = number; p->n = n; p->round = 1; p->p = I[2 * n]; for (int i = 0; i < n; i++) p->a[i] = I[2 * i] % 32;
  cstart(&s, 67, 0); soak(&s, r->th, 64); soak(&s, &c, 1); soak(&s, I, 2 * n + 2); soak(&s, M, mn); squeeze(&s, 4, p->th, 64);
  memcpy(p->M = malloc(mn + 1), M, p->mn = mn); shake(tr, 64, r->pk, 1312, 0, 0); shake(p->mu, 64, tr, 64, M, mn); p_offsets(p->e, r->A); return p; }
void phase_free(phase *p) { free(p->M); free(p); }
typedef struct { u8 *o; int n; } sink;
static void onSig(void *c, const u8 *o, u64 n, const u8 *s, u64 m) { sink *k = c; (void)s; (void)m; if (n) memcpy(k->o + 2420 * k->n++, o, n); }
static void nop(void *c, u8 *p, u64 n) { (void)c; (void)p; (void)n; }
static void six(u8 *b, int c, const u64 *x) { b[0] = c; for (int k = 0; k < 10; k++) le(b + 1 + 5 * k, 5, x[k]); }
static int encresps(const phase *p, int i, int j) { int m = p->r->nS, f = p->r->f; return (i + (m - 1) * ((6 * p->p + j) * (f + 1))) % m <= f; }
/* The sum of the squares of the coefficients 1 to 127 of c c*; *zero gets coefficient 0. */
static long long sum127(const int *c, long long *zero) { int at[256], n = 0, y[128] = {0}; long long s = 0;
  for (int i = 0; i < 256; i++) if (c[i]) at[n++] = i;
  for (int a = 0; a < n; a++) for (int b = 0; b < n; b++) { int l = at[a] - at[b], v = c[at[a]] * c[at[b]]; if (l < 0) l += 256, v = -v; if (l < 128) y[l] += v; }
  for (int l = 1; l < 128; l++) s += y[l] * y[l];
  *zero = y[0]; return s; }
/* Sel: the offsets k[0], k[1] of the pair; 0 if there is none. */
static int sel(int *k, const uint16_t *e, const uint16_t *w, const u8 *mu) { static __thread u32 sc[8192], w1[1024], c[256]; static __thread u8 pk[32][768];
  int ch[32][256], off[32], n = 0, got = 0; u8 ct[32], d[256]; long long z; p_j_scores(sc, e, w);
  for (int t = 0; t < 32; t++) { u64 b = p_j_least(sc); sc[b] = 4294967295u; p_j_high(b, w1, e, w);
    for (int u = 0; u < 256; u++) { u32 x = w1[4 * u] | w1[4 * u + 1] << 6 | w1[4 * u + 2] << 12 | w1[4 * u + 3] << 18; pk[t][3 * u] = (u8)x; pk[t][3 * u + 1] = (u8)(x >> 8); pk[t][3 * u + 2] = (u8)(x >> 16); }
    for (int u = 0; u < t; u++) if (!memcmp(pk[u], pk[t], 768)) return 0;
    if (got) continue;
    shake(ct, 32, mu, 64, pk[t], 768); p_ball(c, ct); p_narrow(d, c); for (int u = 0; u < 256; u++) ch[n][u] = (signed char)d[u];
    if (sum127(ch[n], &z) > 930 || z != 39) continue;
    for (int u = 0; u < n && !got; u++) { int y[256]; for (int i = 0; i < 256; i++) y[i] = ch[u][i] + ch[n][i];
      long long s = sum127(y, &z); z = 5744075 - 58086 * z; if (z >= 0 && 4 * 301269196LL * s <= z * z) got = 1, k[0] = off[u], k[1] = (int)b; }
    off[n++] = (int)b; }
  return got; }
/* Round 3: keys, encrypted shares of the response and Assemble. */
static int lastRound(phase *p, const buf *msg, buf *rep, u8 *sig, int *nsig) { coord *r = p->r; int m = r->nS, ok = 1, j, at[128][6];
  u64 L = 60 * m, Y[7680] = {0}, x[128], w[128], *z = malloc(8 * 128 * 1024);
  for (int i = 0; i < m; i++) { u64 o = lenP(L); for (j = 0; j < 2 * p->n; j++) if (encresps(p, i, j)) at[i][j] = o, o += 3104;
    if (msg[i].n != o) { free(z); return -1; }
    const u8 *y = msg[i].p; u64 *v = take(&y, L, 0, &ok); for (u64 e = 0; e < L; e++) Y[e] = add(Y[e], v[e], PP); free(v); }
  for (j = 0; ok && j < 2 * p->n; j++) { int c = 0, open = 1;
    for (int i = 0; i < m && open; i++) if (encresps(p, i, j)) { u8 b[52], t[3136]; six(b, 254, Y + 60 * i + 10 * j);
      for (int k = 0; k < 49 && open; k++) { b[51] = k; shake(t + 64 * k, 64, b, 52, 0, 0); for (int u = 0; u < 64 && 64 * k + u < 3104; u++) t[64 * k + u] ^= msg[i].p[at[i][j] + 64 * k + u];
        if (!k) for (int u = 0; u < 32; u++) open &= !t[u]; }
      if (open) { getQ(z + 1024 * c, t + 32, 1024); x[c++] = pt(r->pl[i]); } }      /* a value out of range counts modulo q, and Assemble judges */
    if (open) { static prog_work W; sink k = {sig, 0}; prog_io io = {&k, 0, nop, onSig, 0}; u8 in[6434], e[1]; lagr(w, x, c, 0, QQ);
      memcpy(in, r->pk, 1312); le(in + 1312, 2, p->k[j]); for (int u = 0; u < 1024; u++) le(in + 1314 + 2 * u, 2, p->w[j / 2][u] - 512);
      for (int u = 0; u < 1024; u++) { u128 s = r->yp[2048 * p->a[j / 2] + u] + (u >= 512 && u < 1024 ? p->d[j / 2][(u - 512) / 8] >> u % 8 & 1 : 0);
        for (int i = 0; i < c; i++) s += (u128)w[i] * z[1024 * i + u]; le(in + 3362 + 3 * u, 3, red(s, QQ)); }
      prog_j_asm(&io, &W, e, 0, e, 0, in, 6434, p->M, p->mn, e, 0, e, 0); *nsig = k.n; break; } }
  free(z); if (!ok) return -1;
  for (int i = 0; i < m; i++) { u8 *b = rep[i].p = calloc(rep[i].n = 47, 1); b[0] = p->no; b[1] = j < 2 * p->n ? j : 6; if (j < 2 * p->n) putP(b + 2, Y + 60 * i + 10 * j, 10); }
  return 1; }
int phase_round(phase *p, const buf *msg, buf *rep, u8 *sig, int *nsig) { coord *r = p->r; int m = r->nS, f = r->f, n = p->round++, ok = 1, end = 0;
  u64 x[128], w[128], *v[128] = {0}, ln[128], zero[128] = {0}, L = n == 1 ? 10 : 2 * p->n, h = n == 1 ? 48 * m : 0, tl = lenP(L) + 32 * (m - 1);
  u8 sum[128][48] = {{0}}, *text[128] = {0}; const u8 *tags[128]; form F[128]; *nsig = 0;
  for (int i = 0; i < m; i++) rep[i].p = 0, rep[i].n = 0, x[i] = pt(r->pl[i]);
  if (n == 3) return lastRound(p, msg, rep, sig, nsig);
  for (int i = 0; i < m; i++) if (msg[i].n != h + tl) return -1;
  if (n == 1) for (int i = 0; i < m; i++) for (int j = 0, c = 0; j < m; j++) if (j != i) { for (int t = 0; t < 48; t++) sum[j][t] ^= msg[i].p[48 * c + t]; c++; }
  for (int i = 0; i < m; i++) { const u8 *y = msg[i].p;
    if (n == 1) { u8 in[114]; memcpy(in, sum[i], 48); memcpy(in + 48, p->th, 64); in[112] = r->pl[i]; in[113] = 2; stream(text[i] = malloc(48 + tl), 48 + tl, 82, in, 114);
      for (u64 t = 0; t < 48 + tl; t++) text[i][t] ^= y[h - 48 + t];
      for (int t = 0; t < 48; t++) ok &= !text[i][t];
      y = text[i] + 48; }
    v[i] = take(&y, ln[i] = L, 0, &ok); tags[i] = y; memset(F + i, 0, sizeof *F); F[i].tb = m; }
  if (ok) for (int j = 0; j < m; j++) { u8 *b = rep[j].p = malloc(200 + m * 100), *y = b;
    *y++ = p->no; y = putE(le(y, 8, 0), m, r->pl, -1, v, ln, v, zero); y = putT(le(y, 23, 0), m, r->pl, j, tags, F);
    if (n == 1) memcpy(y, sum[j], 48), y += 48;
    rep[j].n = y - b; }
  if (ok && n == 1) { u64 s[10], y[2048] = {0}, o[1024]; u8 b[52]; lagr(w, x, f + 1, 0, PP);
    for (int e = 0; e < 10; e++) { u128 a = 0; for (int i = 0; i <= f; i++) a += (u128)w[i] * v[i][e]; s[e] = red(a, PP); }
    six(b, 255, s);
    for (int j = 0; j < p->n; j++) { b[51] = j; shake(p->d[j], 64, b, 52, 0, 0); for (int u = 0; u < 512; u++) y[512 + u] = p->d[j][u / 8] >> u % 8 & 1;
      memcpy(y + 1024, r->wf + 1024 * p->a[j], 8 * 1024); abar(r, o, y);
      for (int e = 0; e < 1024; e++) p->w[j][e] = (uint16_t)((o[e] * 90112 + QQ) / (2 * QQ) % 45056 + 512);
      if (!sel(p->k + 2 * j, p->e, p->w[j], p->mu)) end = 1; } }
  for (int i = 0; i < m; i++) free(v[i]), free(text[i]);
  return !ok ? -1 : end ? 2 : 0; }
