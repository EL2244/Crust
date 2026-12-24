// gates_test.cpp: the gates over K against Keccak on bit rows, extensions against direct evaluation, h and G against known values
#include <random>
#include "../src/gates.h"
int main() { gates_init(); std::mt19937_64 g(1); int bad = 0, tried = 0; auto expect = [&](bool ok) { tried++; bad += !ok; };
  for (int rep = 0; rep < 20; rep++) { State in; for (auto& l : in.lane) l = g(); State out = in; kp(out.lane); V S[25]; for (int i = 0; i < 25; i++) S[i] = _mm512_set1_epi64(in.lane[i]); K before[256];
    for (int r = 0; r < 12; r++) { rd8(S);
      if (r % 3 == 0) { KV v[LANES] = {}; for (int l = 0; l < 25; l++) v[l].p[0] = bits_to_bytes(S[l][0]); v[25].p[0] = bits_to_bytes(1 << r / 3 | 1 << 20); K o[256]; gates(v, o);
        auto same = [&](const K* y, const State& x) { for (int s = 0; s < 68; s++) expect(eq(y[s], kfromb(((u16*)x.lane)[s]))); for (int s = 0; s < 4; s++) expect(eq(y[68 + s], kload(x.lane + 17 + 2 * s))); };
        if (r == 0) { same(o + G_BK, in); for (int s = 0; s < 4; s++) expect(eq(o[G_SELECT + s], kload(in.lane + 2 * s) ^ kload(in.lane + 8 + 2 * s))); } else expect(!memcmp(before + G_FW, o + G_BK, 72 * 16));
        if (r == 9) same(o + G_FW, out); memcpy(before, o, sizeof o); }
      S[0] = vx(S[0], _mm512_set1_epi64(RCi(r))); } }
  KV* a = alloc<KV>(640);
  for (auto [d, n] : {std::pair{102, 506}, {405, 506}, {95, 471}, {118, 586}, {469, 586}, {64, 128}, {5, 20}}) { Ks c(d), o(n); for (auto& x : c) x = _mm_set_epi64x(g(), g()); evaluate(c.data(), d, n, o.data());
    for (int x = 0; x < d; x++) kb(o[x], a + x); extend_kv(a, d, n); for (int x = 0; x < n; x++) expect(eq(kget(a + x, 7), o[x]));
    Ks e(o); interpolate(e.data(), d); for (int i = 0; i < d; i++) expect(eq(e[i], c[i])); }
  for (int rep = 0; rep < 20; rep++) { K x = _mm_set_epi64x(g(), g()), im[128], iv[128]; KV p[2], q[2]; expect(eq(mul(x, inv(x)), K1)); x_basis(x, K1, 2, p); from_kv(p, 128, im); expect(invert_map(im, iv));
    LinearMap M; M.set(iv); M.apply(p, q); M.apply(p + 1, q + 1); for (int i = 0; i < 128; i++) expect(eq(kget(q + i / 64, i & 63), beta(i))); }
  // bytes 0, 63, 64, 600, 1099 of BLAKE3 under the key BLAKE3("key"), and two bytes of h, from the Python packages
  Bytes m(5000); for (size_t i = 0; i < m.size(); i++) m[i] = i * 7; Blake k("key");
  for (auto [n, want] : {std::pair{0, 0x98e33b6765ULL}, {65, 0x8667e9594eULL}, {1024, 0x33a492f4d1ULL}, {1025, 0x71810f2e9bULL}, {5000, 0xfce495028eULL}}) { u8 o[1100]; k.ask(m.data(), n).read(0, o, 1100); u64 x = 0; for (int i : {0, 63, 64, 600, 1099}) x = x << 8 | o[i]; expect(x == want); }
  u8 h[64]; hash(1, m.data(), 1600, h); expect(h[0] == 0x05 && h[63] == 0xa4);
  printf("%d comparisons, %d failed\n", tried, bad); return bad;
}
