// Positions are 64-bit integers modulo the length. Each column and each node is sent once.
static void query(Tr *t, int l) {
  static F o[2 * QM + PM_];
  int n = tq[l], nw = (n + 1) / 2;
  u64 s[QM], len = (u64)nco[l] << lk[l];
  tr_xof(t, gq[l] - tr_gx, o, n + nw + NP[l]);
  memcpy(PCF[l], o + n + nw, 16 * NP[l]);
  for (int i = 0; i < n; i++) QD[i] = ((u64 *)(o + n))[i] % len, s[i] = (u64)QD[i] << 32 | i;
  qsort(s, n, 8, cmp8);
  for (int i = 0; i < n; i++) QP[l][i] = s[i] >> 32, QB[l][i] = o[QI[i] = (u32)s[i]];
  QN[l] = n;
}
static void paths(Tr *t, int l, int by) {
  u32 x[QM];
  int n = 0;
  u8 m[32];
  for (int i = 0; i < tq[l]; i++)
    if (!n || x[n - 1] != QP[l][i]) x[n++] = QP[l][i], tr_raw(t, LB_ + 640 * QI[i], by);
  for (int v = 0; v < lk[l] + tz[l]; v++) {
    int k = 0;
    for (int i = 0; i < n; i++) {
      if (i + 1 < n && (x[i] ^ 1) == x[i + 1])
        i++;
      else
        node(l, v, x[i] ^ 1, m), tr_raw(t, m, 32);
      x[k++] = x[i] >> 1;
    }
    n = k;
  }
}
