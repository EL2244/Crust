static int round1(coord *r, const buf *msg, buf *rep, int *blame) { int m = r->m; u8 rc[256][64], *in = malloc(7400 + 128 * 256);
  for (int i = 0; i < m; i++) { u64 c = 0; for (int j = 0; j < m; j++) c += keyTo(r, i, j);
    if (msg[i].n != 64 + 1568 * c) { *blame = r->pl[i]; free(in); return -1; } memcpy(r->nonce[i], msg[i].p, 64); }
  for (int j = 0; j < m; j++) { u8 *o = rep[j].p = malloc(128 * m + 1568 * m), *x = o + 64 * m; memcpy(o, r->nonce, 64 * m);
    for (int i = 0; i < m; i++) if (keyTo(r, i, j)) { int c = 0; for (int t = 0; t < j; t++) c += keyTo(r, i, t); memcpy(x, msg[i].p + 64 + 1568 * c, 1568); x += 1568; }
    stream(rc[j], 64, 84, o + 64 * m, x - o - 64 * m); rep[j].n = x - o + 64 * m; }
  for (int j = 0; j < m; j++) memcpy(rep[j].p + rep[j].n - 64 * m, rc, 64 * m);
  memcpy(in, r->task, r->tn); memcpy(in + r->tn, r->nonce, 64 * m); stream(r->rid, 64, 64, in, r->tn + 64 * m);
  memcpy(in, r->rid, 64); memcpy(in + 64, r->nonce, 64 * m); memcpy(in + 64 + 64 * m, rc, 64 * m); stream(r->th, 64, 65, in, 64 + 128 * m);
  free(in); r->round = 2; return 0; }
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
  form F[256]; u8 sum[256][64] = {{0}}, *text[256] = {0}, *seeds[256]; const u8 *tags[256] = {0}, *pc[256]; int g = 0, code[256] = {0};      /* code: the fault of each position; threads write their own entry only */
  u64 *v[8][257] = {{0}}, ln[8][256] = {{0}}, tp[40], tq[40];
  for (int i = 0; i < m; i++) g += sendsIn(r, n, i);
  for (int i = 0; i < m; i++) if (sendsIn(r, n, i) && msg[i].n == 1 && r->batch) { *blame = 256 + msg[i].p[0]; return -2; }
  if (n > 2) for (int i = 0; i < m; i++) if (sendsIn(r, n, i)) { if (msg[i].n < 64ULL * g) { *blame = r->pl[i]; return -1; }
    for (int j = 0, c = 0; j < m; j++) if (j != i && sendsIn(r, n, j)) { for (int t = 0; t < 64; t++) sum[j][t] ^= msg[i].p[64 * c + t]; c++; } }
  EACH for (int i = 0; i < m; i++) if (sendsIn(r, n, i)) { form f = F[i] = formOf(r, n, i); const u8 *x = msg[i].p; u64 l = msg[i].n, want = 0; int ok = 1;
    u64 L[8] = {f.s[0], f.s[1], f.e[0], f.e[1], f.t[0], f.t[1], f.g[0], f.g[1]}, pcs = 0, ex = 0; int nt = f.tb - f.ta - (i >= f.ta && i < f.tb);
    if (n == 2 && r->kind != 4) for (int j = 0; j < m; j++) for (int k = 0; k < 2; k++) if (piece(r, k, i, j)) pcs += lenP(CD(cntOf(r, k, 0), r->wd)) + 3 * CD(cntOf(r, k, 1), r->wd);
    if (n == 2 && r->batch) ex = 192 * ((i < r->nD ? r->Kc : 0) + (i < r->nD || r->kind == 4 ? m - 1 : r->nD));
    for (int k = 0; k < 8; k++) want += k % 2 ? 3 * L[k] : lenP(L[k]);
    int last = (r->kind == 3 && n == 6 && i < r->nS) || (r->kind == 4 && n == 18 && i >= r->nS); u64 h = n > 2 ? (64 + 64 * last) * (g - 1) : 0;
    if (l != h + (n > 2 ? 64 + 64 * f.keys : 0) + want + pcs + ex + 32 * nt) { code[i] = -1; continue; }
    if (n > 2) { u8 in[130]; l -= h; text[i] = malloc(l); memcpy(in, sum[i], 64); memcpy(in + 64, r->th, 64); in[128] = r->pl[i]; in[129] = 0;
      stream(text[i], l, 82, in, 130); { u8 *restrict a = text[i]; const u8 *restrict b = x + h; for (u64 t = 0; t < l; t++) a[t] ^= b[t]; }
      for (int t = 0; t < 64; t++) ok &= !text[i][t];
      if (!ok) { code[i] = -3; continue; } seeds[i] = text[i] + 64; x = text[i] + 64 + 64 * f.keys; }
    if (r->keep && n <= r->k + 7) { const u8 *t = msg[i].p + h; u64 tl = l - ex - 32 * nt; u8 *z = r->said[n][i];      /* hash, first bytes and sum */
      shake(z, 64, t, tl, 0, 0); memcpy(z + 64, t, 64); memcpy(z + 128, sum[i], 64);
      if (n == 2) memcpy(r->binds[i].p = realloc(r->binds[i].p, ex), t + tl, r->binds[i].n = ex); }
    for (int k = 0; k < 8; k++) v[k][i] = take(&x, ln[k][i] = L[k], k % 2, &ok);
    pc[i] = x; x += pcs; if (nt) tags[i] = x; if (ex && i < r->nD) memcpy(r->sh[i], x, 192 * r->Kc);
    if (!ok) code[i] = -1; }
  for (int c = -3; c < 0; c += 2) for (int i = m; i--;) if (code[i] == c) *blame = r->pl[i], rv = c;      /* the least false form, else the least seal */
  { int k = 0; for (int i = 0; i < m; i++) k += code[i] == -1; if (k > r->f) *blame = -1; }      /* more than f: the task of the coordinator is false */
  give *gv = calloc(256, sizeof *gv); u64 sl[2] = {0}, *S[2] = {0}, *o = 0, *rt = 0; u8 *C = 0, *Cw = 0, *x; u64 cn = 0, cw = 0;
  if (!rv) { for (int k = 0; k < 2; k++) { for (int i = 0; i < m; i++) if (ln[k][i]) sl[k] = ln[k][i]; S[k] = calloc(sl[k] + 1, 8);
      SPLIT for (u64 t = 0; t < sl[k]; t++) { u64 a = 0; for (int i = 0; i < m; i++) if (ln[k][i]) a += v[k][i][t]; S[k][t] = a % (k ? QQ : PP); } }
    if (r->batch && n == 3) { SPLIT for (u64 t = 0; t < 3840ULL * r->Kc; t++) for (int i = 0; i < r->nD; i++) r->yr[t] = add(r->yr[t], v[5][i][t], QQ);
      u8 *by = malloc(33000 + 19200 * r->Ka); if (!drawAudit(r, by)) rv = -4; free(by); }
    if (r->batch && n == 4) { v[4][m] = tp; v[5][m] = tq; if (!audit(r, seeds, v[4], v[5], blame)) rv = -5; v[4][m] = v[5][m] = 0; }
    if (r->batch && n > r->k + 8 && (memset(r->off_, r->nc = 0, 128), !(keyInput(r, n, v[2], r->load, 3840, PP) & keyInput(r, n, v[3], r->load + 3840, 2048 * r->K, QQ)))) rv = -8;
    if (r->kind == 4 && n == 2) dealPacked(r, v[6], v[7], gv);
    if (r->kind == 4 && n >= 3 && n <= 11 && !(o = openPacked(r, n, v[6], gv))) rv = -6;
    if (r->kind == 4 && n == 11 && o) for (u64 t = 0; t < 2 * r->G * r->kap; t++) if (o[t] > 1) rv = -7;
    if (n == 3 && r->kind < 3) { rt = malloc(8 * sl[0]); if (!roots(rt, S[0], sl[0])) rv = -6; } }
  if (!rv) { u64 cap = 8 * (sl[0] + sl[1]) + 6200 * r->K + 2000 * r->G * r->kap + 200, zero[256] = {0}; int sp_ = formOf(r, n, 0).spread;
    for (int i = 0; i < m; i++) cap += 9 + 8 * (ln[2][i] + ln[3][i]);
    for (int w = 0; w < 2; w++) { x = malloc(cap); *(w ? &Cw : &C) = x; x = putV(x, w && rt ? rt : S[0], sl[0], S[1], sl[1]);
      x = putE(x, m, r->pl, -1, v[2], sp_ ? zero : ln[2], v[3], sp_ ? zero : ln[3]);
      if (r->batch && n <= 3) { *x++ = 1; memcpy(x, r->salt + 64 * (n - 2), 64); x += 64; }
      else if (r->batch && n == 7) { *x++ = 2; x = putQ(le(x, 4, 2048 * r->K), r->wp, 2048 * r->K); }
      else if (r->kind == 4 && n == 11) { *x++ = 3; x = putP(le(x, 4, 248 * r->G * r->kap), o, 248 * r->G * r->kap); } else *x++ = 0;
      *(w ? &cw : &cn) = x - (w ? Cw : C); }
    int nl = r->kind == 4 && n > 18 ? r->nS : m, ks = n > 2 ? 64 : 0, lo = r->kind == 3 ? r->nS : 0, fd = r->kind == 3 ? r->f2 : r->f; u8 rc[260][64], *all[256]; u64 pn[256]; int from[256];
    EACH for (int j = 0; j < nl; j++) { u8 *x; int gets = n + 1 > coord_rounds(r) ? sendsIn(r, n, j) : sendsIn(r, n + 1, j); u64 pcap = 40 + 33 * m + 64 * m + 64;
      u64 *a[4][256] = {{0}}, al[4][256] = {{0}}, *sy[256] = {0}, syl[256] = {0}, *sq[256] = {0}, sql[256] = {0}; from[j] = m;
      if (gets && n == 2 && r->kind != 4) for (int i = 0; i < r->nD; i++) { const u8 *y = pc[i]; int ok = 1;
        for (int t = 0; t <= j; t++) for (int k = 0; k < 2; k++) if (piece(r, k, i, t)) { u64 p = CD(cntOf(r, k, 0), r->wd), q = CD(cntOf(r, k, 1), r->wd);
          if (t < j) y += lenP(p) + 3 * q; else { a[2 * k][i] = take(&y, al[2 * k][i] = p, 0, &ok); a[2 * k + 1][i] = take(&y, al[2 * k + 1][i] = q, 1, &ok); pcap += 9 + 8 * (p + q); } }
        if (!ok && i < from[j]) from[j] = i; }
      if (gets && sp_) for (int i = lo; i < m; i++) if (ln[2][i] + ln[3][i]) { sy[i] = malloc(8 * ln[2][i] + 8); symbols(sy[i], v[2][i], ln[2][i], fd, pt(r->pl[j]), PP);
        sq[i] = malloc(8 * ln[3][i] + 8); symbols(sq[i], v[3][i], ln[3][i], fd, pt(r->pl[j]), QQ);
        pcap += 9 + 8 * ((syl[i] = CD(ln[2][i], fd + 1)) + (sql[i] = CD(ln[3][i], fd + 1))); }
      if (sp_ && r->ju) putQ(putP(r->own[j] = realloc(r->own[j], 8 * (syl[j] + sql[j])), sy[j], syl[j]), sq[j], sql[j]);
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
    if (!rv) { sp s; u8 one = 1; r->cw = cw; if (!r->batch) cstart(&s, 66, 0), soak(&s, r->th, 64), soak(&s, C, cn), soak(&s, &one, 1), soak(&s, rc, 64 * nl), squeeze(&s, 4, r->th, 64);
      if (++r->round > r->k + 7) forget(r); } }
  for (int i = 0; i < m; i++) { free(text[i]); for (int k = 0; k < 8; k++) free(v[k][i]); for (int k = 0; k < 3; k++) free(gv[i].v[k]); }
  free(gv); free(S[0]); free(S[1]); free(o); free(rt); free(C); free(Cw); return rv; }
