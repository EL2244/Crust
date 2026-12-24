/* The public tests of the check, which the coordinator makes before it replies: a party that fails one erases what a replay needs. */
static void sizesOf(const u8 *hd, u64 *a, u64 *b) { u64 z[4] = {0}; p_j_size(z, hd); *a = 568480 + z[0] + z[2]; *b = 387872 + 1216256 + 24 * (80 + 480 * hd[7]) + z[1] + z[2]; }
/* The head of position j of a batch before the reply to round n. */
static void headOf(const coord *r, int j, int n, u8 *hd, u64 *a, u64 *b) { memset(hd, 0, 608); u64 pos = p_j_partySlot(0, r->pl[j], hd, r->pl, r->m);
  p_j_params(r->kind, r->pl[j], r->f, r->f, r->K, r->kap, r->nS, r->nN, pos, hd); sizesOf(hd, a, b); p_j_room(*a, *b, hd);
  memcpy(hd + 416, r->nonce[j], 64); memcpy(hd + 480, r->rid, 64); hd[9] = n; }
static int publicTests(coord *r, int n, const buf *y) { int s = n - r->k - 2, ok = 1, pk = r->kind == 4;
  if (s != 0 && s != 2 && s != 4 && s != 5) return 1;
  u8 hd[608], nm[1]; u64 a, b, pl[2320] = {0}, ix[1288] = {0}, fl[2], c[16] = {0}, q[16], z = 0; headOf(r, 0, n, hd, &a, &b);
  p_j_await(2, pl, nm, fl, hd); if (!p_j_read(ix, pl, y->p, y->n)) return 0;
  if (s == 5) return pk ? (int)p_j_p7(hd, y->p, y->n, ix, r->sg) : (int)p_j_k7(hd, y->p, y->n, ix);
  ok &= p_j_coin(0, PP, c, s == 0 && pk ? 16 : 8, y->p, y->n, ix, hd);
  if (s == 0) { ok &= p_j_coin(pk ? 72 : 36, QQ, q, 16, y->p, y->n, ix, hd); if (pk) { memcpy(r->sg, c + 8, 64); for (int t = 8; t < 16; t++) z |= c[t]; ok &= z != 0; } }
  if (s == 4) ok &= p_j_off(r->M2, c);
  return ok; }
/* Berlekamp-Welch on n points: the points off the polynomial of degree f that meets at least need of them; 0 if there is none. */
static int decode(const u64 *x, const u64 *y, int n, int f, int need, u64 m, u8 *off) { int e = (n - f - 1) / 2, w = 2 * e + f + 1, rk = 0, col[400];
  u64 *A = calloc((size_t)n * (w + 1), 8), s[400] = {0}, Q[260];
  for (int i = 0; i < n; i++) { u64 p = 1, *a = A + i * (w + 1); for (int k = 0; k <= e + f; k++, p = mul(p, x[i], m)) { a[k] = p;
      if (k < e) a[e + f + 1 + k] = sub(0, mul(p, y[i], m), m); if (k == e) a[w] = mul(p, y[i], m); } }
  for (int c = 0; c < w && rk < n; c++) { int p = rk; while (p < n && !A[p * (w + 1) + c]) p++; if (p == n) continue;
    for (int k = 0; k <= w; k++) { u64 t = A[p * (w + 1) + k]; A[p * (w + 1) + k] = A[rk * (w + 1) + k]; A[rk * (w + 1) + k] = t; }
    u64 z = inv(A[rk * (w + 1) + c], m); for (int k = 0; k <= w; k++) A[rk * (w + 1) + k] = mul(A[rk * (w + 1) + k], z, m);
    for (int i = 0; i < n; i++) if (i != rk && (z = A[i * (w + 1) + c])) for (int k = 0; k <= w; k++) A[i * (w + 1) + k] = sub(A[i * (w + 1) + k], mul(z, A[rk * (w + 1) + k], m), m);
    col[rk++] = c; }
  for (int i = 0; i < rk; i++) s[col[i]] = A[i * (w + 1) + w];
  free(A); memcpy(Q, s, 8 * (e + f + 1));
  for (int d = e + f; d >= e; d--) for (int k = 0; k < e; k++) Q[d - e + k] = sub(Q[d - e + k], mul(Q[d], s[e + f + 1 + k], m), m);      /* Q / E stands from Q[e] on */
  int hit = 0; for (int i = 0; i < n; i++) { u64 a = 0; for (int d = f; d >= 0; d--) a = add(mul(a, x[i], m), Q[e + d], m); hit += !(off[i] = a != y[i]); }
  return hit >= need && hit >= n - e; }
/* After the commit point: the L shares of load modulo md lie on polynomials of degree f, and the symbols are those of their values. off_ marks who misses. */
static int keyInput(coord *r, int n, u64 *const *v, u64 *load, u64 L, u64 md) { int m = r->nS, f = r->f, ok = 1; u64 x[128], y[128], w[128][64]; memset(r->off_, 0, 128);
  for (int i = 0; i < m; i++) x[i] = pt(r->pl[i]);
  if (n == r->k + 10) { for (int i = 0; i < m; i++) for (u64 g = 0; g < CD(L, f + 1); g++) { u64 a = 0;
      for (int t = f; t >= 0; t--) a = add(mul(a, x[i], md), (f + 1) * g + t < L ? load[(f + 1) * g + t] : 0, md);
      if (a != v[i][g]) r->off_[i] = 1, ok = 0; }
    return ok; }
  for (int i = f; i < m; i++) lagr(w[i], x, f + 1, i == f ? 0 : x[i], md);
  for (u64 t = 0; t < L; t++) for (int i = f; i < m; i++) { u128 a = 0; for (int k = 0; k <= f; k++) a += (u128)w[i][k] * v[k][t];
    if (i == f) load[t] = red(a, md);
    else if (red(a, md) != v[i][t]) { for (int k = 0; k < m; k++) y[k] = v[k][t];
      if (!decode(x, y, m, f, 2 * f + 1, md, r->off_)) memset(r->off_, 0, 128);
      return 0; } }
  return 1; }
