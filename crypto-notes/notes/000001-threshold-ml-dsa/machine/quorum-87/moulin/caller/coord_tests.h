/* The public tests of the check, which the coordinator makes before it replies: a party that fails one erases what a replay needs. */
static void sizesOf(const u8 *hd, u64 *a, u64 *b) { u64 z[4] = {0}; p_j_size(z, hd); *a = 821696 + z[0] + z[2]; *b = 505672 + 1949312 + z[1] + z[2]; }
/* The head of position j of a batch before the reply to round n. */
static void headOf(const coord *r, int j, int n, u8 *hd, u64 *a, u64 *b) { memset(hd, 0, 608); u64 pos = p_j_partySlot(0, r->pl[j], hd, r->pl, r->m);
  p_j_params(r->kind, r->pl[j], r->f, r->f, r->K, r->kap, r->nS, r->nN, pos, hd); sizesOf(hd, a, b); p_j_room(*a, *b, hd);
  memcpy(hd + 416, r->nonce[j], 64); memcpy(hd + 480, r->rid, 64); hd[9] = n; }
static int publicTests(coord *r, int n, const buf *y) { int s = n - r->k - 2, ok = 1, pk = r->kind == 4;
  if (s != 0 && s != 2 && s != 4 && s != 5) return 1;
  u8 hd[608], nm[1]; u64 a, b, pl[2320] = {0}, ix[1288] = {0}, fl[2], c[24] = {0}, q[32], z = 0; headOf(r, 0, n, hd, &a, &b);
  p_j_await(2, pl, nm, fl, hd); if (!p_j_read(ix, pl, y->p, y->n)) return 0;
  if (s == 5) return pk ? (int)p_j_p7(hd, y->p, y->n, ix, r->sg) : (int)p_j_k7(hd, y->p, y->n, ix);
  ok &= p_j_coin(0, PP, c, s == 0 && pk ? 24 : 12, y->p, y->n, ix, hd);
  if (s == 0) { ok &= p_j_coin(pk ? 108 : 54, QQ, q, 32, y->p, y->n, ix, hd); if (pk) { memcpy(r->sg, c + 12, 96); for (int t = 12; t < 24; t++) z |= c[t]; ok &= z != 0; } }
  if (s == 4) ok &= p_j_off(r->M2, c);
  return ok; }
/* After the commit point: the L shares of load modulo md lie on polynomials of degree f, and the symbols are those of their values. col lists the first
   columns of nine bytes that miss, off_ marks false symbols. */
static int keyInput(coord *r, int n, u64 *const *v, u64 *load, u64 L, u64 md) { int m = r->nS, f = r->f, ok = 1; u64 x[128], w[128][64];
  for (int i = 0; i < m; i++) x[i] = pt(r->pl[i]);
  if (n == r->k + 10) { for (int i = 0; i < m; i++) for (u64 g = 0; g < CD(L, f + 1); g++) { u64 a = 0;
      for (int t = f; t >= 0; t--) a = add(mul(a, x[i], md), (f + 1) * g + t < L ? load[(f + 1) * g + t] : 0, md);
      if (a != v[i][g]) r->off_[i] = 1, ok = 0; }
    return ok; }
  for (int i = f; i < m; i++) lagr(w[i], x, f + 1, i == f ? 0 : x[i], md);
  for (u64 t = 0; t < L; t++) for (int i = f; i < m; i++) { u128 a = 0; for (int k = 0; k <= f; k++) a += (u128)w[i][k] * v[k][t];
    if (i == f) load[t] = red(a, md);
    else if (red(a, md) != v[i][t]) { int u = md == PP ? t / 2 : 1920 + t / 3; if (ok || u != r->col[r->nc - 1]) { r->col[r->nc++] = u; if (r->nc % 8 == 0) return 0; } ok = 0; } }
  return ok; }
