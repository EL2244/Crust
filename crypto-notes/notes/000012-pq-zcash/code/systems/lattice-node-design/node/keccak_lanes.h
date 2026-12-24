// readings of the Keccak leaf that are not a fixed weight vector on one column: lanes K0..K0+5 = Sigma, X, eta.X,
// reset, Q, binary
#pragma once
static int K0 = -99, KID = -1;
static const int16_t* ZF;
static u64 NORT = 1 << 10;  // header types never released: KEC, the Keccak leaf of a signature check, whose header
                            // holds the message and the hash of the public key
static void kecver(W* o, const W (*t)[64], const W* V, const W* zh, const W* e, W e128, W ph) {
  auto S = [&](int j, int a, int b) {
    W s = W0;
    for (int u = a; u < b; u++) s = s + t[j][u];
    return s;
  };
  auto q = [&](W x) { return dbl(x + x, W0); };
  const W* n = V + 64 * jN;
  W s0 = S(0, 0, 64), s4 = e[64] * S(4, 0, 16), s2 = S(2, 0, 64) + s4, wi = W1 + ph * (e[24] - W1), h = n[54];
  for (int j = 2; j >= 0; j--) h = h * e[24] + n[51 + j];
  h = wi * h;
  h = wi * (h + n[55]);
  W a = e[64] * t[4][16], b = e[47] * S(4, 17, 34), c = e[30] * S(4, 34, 51), s3 = S(3, 0, 64);
  c = q(zh[1] + c);
  a = dbl(s2 + a, c) - s3 - b;
  a = e[64] * a;
  W s1 = S(1, 0, 64);
  c = q(zh[0]);
  o[0] = dbl(s0 - h, c) - s1 + a;
  o[1] = s0 + e[64] * s2;
  o[2] = e[1] * o[1];
  a = e[64] * t[2][55];
  b = ph * (t[0][47] - a);
  o[3] = e[1] * (a + b);
  o[4] = e128 * S(5, 0, 17);
  a = W0;
  for (int u = 143; u >= 0; u--) a = dbl(a, u < 128 ? V[64 * (jP + 2 * (u >> 6)) + (u & 63)] : n[u - 128]);
  o[5] = a;
}
template <class G>
void kectab(F (*x)[NR], G pb, const F* z0, const F* z1, const F* e, const F& ph) {
  static F A[5][NR];
  F w[64], wi = F1 + ph * (e[24] - F1), two = fu(2), fo = fu(4);
  for (int j = 0; j < 4; j++) pb(j, e, A[j]);
  for (int u = 0; u < 64; u++)
    w[u] = u < 17   ? two * e[128 + u]
           : u < 34 ? -e[111 + u]
           : u < 51 ? fo * e[94 + u]
           : u < 55 ? -two * wi * wi * e[24 * (u - 51)]
           : u < 56 ? -two * wi
                    : F0;
  pb(4, w, x[0]);
  {
    const F* a[6] = {A[0], A[1], z0, A[2], A[3], z1};
    F k[6] = {two, -F1, fo, two * e[64], -e[64], fo * e[64]};
    vlin(x[0], a, k, 6, NR, 1, 1);
  }
  for (int u = 0; u < 64; u++) w[u] = u < 17 ? e[128 + u] : F0;
  pb(5, w, x[4]);
  w[16] = F0;
  pb(4, w, x[1]);
  vaxpy(A[0], A[0], A[2], e[64], NR);
  for (int i = 0; i < NR; i++) x[1][i] += A[0][i];
  vscale(x[2], x[1], e[1], NR);
  memset(w, 0, 2048);
  w[47] = ph * e[48];
  pb(0, w, x[3]);
  w[47] = F0;
  w[55] = (F1 - ph) * e[120];
  pb(2, w, A[0]);
  for (int i = 0; i < NR; i++) x[3][i] += A[0][i];
  vpow(w, two, 64);
  pb(0, w, x[5]);
  pb(2, w, A[0]);
  memset(w + 16, 0, 32 * 48);
  pb(4, w, A[1]);
  const F* a[2] = {A[0], A[1]};
  F k[2] = {fpow(two, 64), fpow(two, 128)};
  vlin(x[5], a, k, 2, NR, 1, 1);
}
