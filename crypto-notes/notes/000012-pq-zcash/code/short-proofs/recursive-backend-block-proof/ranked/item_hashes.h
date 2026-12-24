// the design's item hashes as rows (hashT: BLAKE3 of tag block | words; counter 0, length 64, flags 10 on the last
// block). tg = the tag blocks it (27), sp (19), an (17), then SPD = depth of sp; KT = chaining values after the tag
// blocks
static u128 KT[8];
static int SPD;
static void kh_init(u32 *tg) {
  R(i, 3) b3c(B3IV, tg + 16 * i, 0, 64, 1, (u32 *)(KT + 2 * i));
  SPD = tg[48];
  if (SPD > 15) abort();
}
static L2 kh(int t, L *a, int first = 1, int last = 1) {
  if (first)
    R(j, 2) a[j] = L(KT[2 * t + j]);
  auto o = call(0, a, 0, 64, 10 * last);
  return {o[0], o[1]};
}
static L2 kh_it(const L *d, const L *a) {
  L x[6] = {0, 0, d[0], d[1], a[0], a[1]};
  return kh(0, x);
} // H_it(D, anc)
static L2 kh_up(L2 x, const L &w, int b0) {
  L a[6] = {x[0], x[1]};
  R(j, SPD) {
    mux(bit(w, b0 + j), a, a + 2);
    x = kh(1, a);
    a[0] = x[0];
    a[1] = x[1];
  }
  return x;
} // climb T.sp: bit 1 = right child, lowest level first; reads SPD siblings
static L2 kh_an(LV &sp) {
  L x[6] = {0, 0, in(), in(), in(), in()};
  L2 o = kh(2, x, 1, 0);
  az(ap(x[2], mid([&](int i) { return (u128)(i > 63) << i; }))), az(x[3]);
  L y[6] = {o[0], o[1], in(), in(), in(), in()};
  sp = {y[4], y[5]};
  return kh(2, y, 0, 1);
} // reads (n e, rt, hr, sp), 128 B; e is a u64
