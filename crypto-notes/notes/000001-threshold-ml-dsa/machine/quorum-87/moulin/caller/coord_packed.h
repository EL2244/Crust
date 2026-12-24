/* The Give fields of a packed batch. out[j][0], [1], [2]: the vectors for side S, for W and modulo q, with their lengths in len. */
typedef struct { u64 *v[3], n[3]; } give;
static void sums(coord *r, u64 **g, u64 *at, int mm, int dg, u64 cnt, u64 md, give *out, int slot) {
  int op = mm - dg - 1; u64 nd = CD(cnt, r->wd), wd = r->wd, *pw_ = malloc(8 * r->m * wd), (*from)[256] = malloc(8 * 256 * 256);
  for (int i = 0; i < r->m; i++) for (u64 h = 0; h < wd; h++) pw_[i * wd + h] = h ? mul(pw_[i * wd + h - 1], pt(r->pl[i]), md) : 1;
  for (int j = 0; j < mm; j++) for (int i = 0; i < r->m; i++) { from[j][i] = at[i];
    for (int u = 0; u < mm; u++) if (corrects(mm, op, i, j, u)) at[i] += nd / mm + ((u64)u < nd % mm); }
  EACH for (int j = 0; j < mm; j++) { u64 *o = out[j].v[slot] = malloc(8 * (cnt + wd)), n = 0; u128 acc[128]; u8 c_[128][128];
    for (int u = 0; u < mm; u++) for (int i = 0; i < r->m; i++) c_[u][i] = corrects(mm, op, i, j, u);
    for (u64 u = 0, z = 0; u < nd; u++, z = z + 1 < (u64)mm ? z + 1 : 0) if ((j + mm - z) % mm < (u64)op) { memset(acc, 0, 16 * wd);
      for (int i = 0; i < r->m; i++) if (c_[z][i]) { u64 c = g[i][from[j][i]++]; for (u64 h = 0; h < wd; h++) acc[h] += (u128)c * pw_[i * wd + h]; }
      for (u64 h = 0; h < wd && wd * u + h < cnt; h++) o[n++] = red(acc[h], md); }
    out[j].n[slot] = n; }
  free(pw_); free(from); }
static void dealPacked(coord *r, u64 **gp, u64 **gq, give *out) { u64 at[256] = {0}, aq[256] = {0}, nD = r->nmx + r->nun + r->nzr, k1 = r->kap - 1, wd = r->wd;
  sums(r, gp, at, r->m, r->fb, r->n0, PP, out, 0); sums(r, gp, at, r->nS, r->f, r->n1, PP, out, 1); sums(r, gq, aq, r->nS, r->f, r->n2, QQ, out, 2);
  r->off = malloc(8 * nD * wd * k1); u64 *p = malloc(8 * r->m * wd);
  for (int i = 0; i < r->m; i++) for (u64 h = 0; h < wd; h++) p[h * r->m + i] = pw(pt(r->pl[i]), h, PP);
  SPLIT for (u64 u = 0; u < nD; u++) for (u64 h = 0; h < wd; h++) for (u64 s = 0; s < k1; s++) { u128 a = 0;
    for (int i = 0; i < r->m; i++) a += (u128)p[h * r->m + i] * gp[i][at[i] + u * k1 + s];
    r->off[(u * wd + h) * k1 + s] = red(a, PP); }
  free(p); }
static u64 maskNo(const coord *r, int n, u64 j) { u64 c = r->c, wd = r->wd, u = j / c;
  if (n == 5 && j < r->b) return wd * (c * (u / wd) + j % c) + u % wd;
  if (n == 6 && j < r->b) return wd * r->nmx + 15 * c * r->live[j / (15 * c)] + j % (15 * c);
  if (n == 11 && j >= 2 * r->G) return wd * r->nmx + 15 * c * r->Kc + j - 2 * r->G;
  return wd * (r->nmx + r->nun) + r->st[n] + j - (n == 5 || n == 6 ? r->b : 0); }
/* cnt polynomials with ks values each (in the slots) go to the side of mm places */
static void giveBack(coord *r, const u64 *o, u64 cnt, int ks, int mm, give *out, int slot) {
  u64 *w = malloc(8 * mm * mm * ks), x[256], l[256];
  for (int u = 0; u < mm; u++) { int n = 0; for (int h = 0; h < ks; h++) x[n++] = h ? 128 + h : 0;
    for (int t = 0; t < r->f; t++) x[n++] = pt(r->pl[(u + t) % mm]);
    for (int j = 0; j < mm; j++) if (rank(mm, j, u) >= (u64)r->f) { lagr(l, x, n, pt(r->pl[j]), PP); memcpy(w + (u * mm + j) * ks, l, 8 * ks); } }
  EACH for (int j = 0; j < mm; j++) { u64 *v = out[j].v[slot] = malloc(8 * cnt + 8), n = 0;
    for (u64 u = 0, z = 0; u < cnt; u++, z = z + 1 < (u64)mm ? z + 1 : 0) if (((u64)j >= z ? j - z : j + mm - z) >= (u64)r->f) { u128 a = 0; const u64 *y = w + (z * mm + j) * ks;
      for (int h = 0; h < ks; h++) a += (u128)y[h] * o[u * ks + h];
      v[n++] = red(a, PP); }
    out[j].n[slot] = n; }
  free(w); }
/* opens round n; the result holds o at kap j + h */
static u64 *openPacked(coord *r, int n, u64 **g, give *out) { u64 cnt = cntP(r, n), k = r->kap, x[256], w[64][256], *o = malloc(16 * cnt * k + 8), c = r->c;
  for (int i = 0; i < r->m; i++) x[i] = pt(r->pl[i]);
  for (u64 h = 0; h < k; h++) lagr(w[h], x, r->m, h ? 128 + h : 0, PP);
  SPLIT for (u64 j = 0; j < cnt; j++) { u64 mk = maskNo(r, n, j);
    for (u64 h = 0; h < k; h++) { u128 a = h ? r->off[mk * (k - 1) + h - 1] : 0; for (int i = 0; i < r->m; i++) a += (u128)w[h][i] * g[i][j]; o[j * k + h] = red(a, PP); } }
  if (n == 3) { if (!roots(o, o, cnt * k)) { free(o); return 0; }
    memcpy(o + cnt * k, o, 8 * cnt * k);
    EACH for (u64 j = 0; j < CD(cnt * k, 8192); j++) binv(o + cnt * k + 8192 * j, cnt * k - 8192 * j < 8192 ? cnt * k - 8192 * j : 8192); giveBack(r, o, 2 * cnt, k, r->m, out, 0); }
  else if (n == 5) { SPLIT for (u64 u = 0; u < 15ULL * r->K; u++) { u64 a[256]; for (u64 e = 0; e < 256; e++) a[e] = o[(c * u + e % c) * k + e / c];
      for (int s = 1; s < 256; s *= 2) for (int e = 0; e < 256; e++) if (!(e & s)) { u64 y = a[e], z = a[e + s]; a[e] = add(y, z, PP); a[e + s] = sub(y, z, PP); }
      for (u64 e = 0; e < 256; e++) o[(c * u + e % c) * k + e / c] = a[e]; }
    giveBack(r, o, cnt, k, r->m, out, 0); }
  else if (n == 6) { giveBack(r, o + r->b * k, cnt - r->b, k, r->m, out, 0); giveBack(r, o, r->b * k, 1, r->nS, out, 1);
    EACH for (int a = 0; a < r->K; a++) { for (int t = 0; t < 3840; t++) r->yp[3840 * a + t] = add(r->yr[3840 * r->live[a] + t],
        roundP(lam(t), o[(c * (15 * a + t / 256) + t % 256 % c) * k + t % 256 / c], 0), QQ);
      abar(r, r->wp + 2048 * a, r->yp + 3840 * a); } }
  else if (n == 11) for (int a = 0; a < r->T; a++) r->valid[a] = o[2 * (a / k) * k + a % k] == 1 && o[(2 * (a / k) + 1) * k + a % k] == 1;
  else giveBack(r, o, cnt, k, r->m, out, 0);
  return o; }
