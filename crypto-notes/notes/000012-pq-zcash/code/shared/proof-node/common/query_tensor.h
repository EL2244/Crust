// query tensors by the transposed transform when a coset block holds many queries (prover only)
static int addf(F *A, int l) {
  int kb = PLC + lk[l], n = QN[l], s = kb - 6;
  const u32 *q = QP[l];
  if (s < 6 || n * CP < 16 * nco[l] || !l && tq[0] < 56) return 0;
  for (u32 bl = 0; bl * CP < nco[l]; bl++) {
    _Pragma("omp parallel for schedule(dynamic)")
    for (u32 u = 0; u < 64; u++) {
      u32 c = bl << 6 | u;
      int i = 0, j;
      while (i < n && q[i] >> s < c) i++;
      for (j = i; j < n && q[j] >> s == c;) j++;
      if (j > i)
        tq_(SB + ((long)u << s), s, c << s, q + i, QB[l] + i, j - i, 0);
      else
        memset(SB + ((long)u << s), 0, 16L << s);
    }
    V w[64][2];
    for (int k = 0; k < 6; k++)
      for (int b = 0; b < 32 >> k; b++) w[(32 >> k) + b][1] = x64(w[(32 >> k) + b][0] = BF(om((bl << 6 - k) + 2 * b)));
    _Pragma("omp parallel for schedule(dynamic,16)")
    for (long x = 0; x < 1L << s; x += 16) {
      V y[64][4];
      for (int u = 0; u < 64; u++) UN for (int v = 0; v < 4; v++) y[u][v] = VL(SB + ((long)u << s) + x + 4 * v);
      for (int k = 0; k < 6; k++)
        for (int u = 0; u < 64; u++)
          if (!(u >> k & 1)) {
            const V *t = w[(32 >> k) + (u >> k + 1)];
            V *a = y[u], *b = y[u + (1 << k)];
            UN for (int v = 0; v < 4; v++) {
              a[v] = vx(a[v], b[v]);
              b[v] = vx(b[v], vf(a[v], t[0], t[1]));
            }
          }
      for (int u = 0; u < 4 * PCH; u++) UN for (int v = 0; v < 4; v++) {
          F *o = A + ((long)u << s) + x + 4 * v;
          VS(o, vx(VL(o), y[u][v]));
        }
    }
  }
  return 1;
}
static void addt0(F *, int);
static void addt(F *A, int l) {
  int n = QN[l];
  if (addf(A, l)) QN[l] = 0;
  if (QN[l] + NP[l]) addt0(A, l);
  QN[l] = n;
}
