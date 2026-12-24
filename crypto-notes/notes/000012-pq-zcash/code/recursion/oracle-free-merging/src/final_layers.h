// final_layers.h: for the final proof (Part 9): the chain of queries, sum rounds, and the two stages of Lemma S10 as tables of products.
#pragma once
#include <functional>
#include "node.h"

static const Blake G_COLUMN("final proof: column"), G_INNER("final proof: inner"), G_CAP("final proof: cap"), G_CHAIN("final proof: chain");

// The prover writes its messages to out, and the verifier reads them from in
struct Chain {
  Bytes* out = 0; const u8 *in = 0, *end = 0; bool ok = true;
  Head state; u16 set = 0, round = 0; Bytes pending; Blake::Answer answer;
  void raw(void* p, size_t n) {
    if (out) out->insert(out->end(), (u8*)p, (u8*)p + n);
    else if (size_t(end - in) < n) ok = false, memset(p, 0, n), in = end;
    else memcpy(p, in, n), in += n;
  }
  void known(const void* p, size_t n) { pending.insert(pending.end(), (const u8*)p, (const u8*)p + n); }
  std::function<void(Chain&, void*, size_t)> lie;      // for tests: called on each message and nonce of the prover
  void send(void* p, size_t n) { if (lie) lie(*this, p, n); raw(p, n); known(p, n); }
  Blake::Answer query(u32 nonce) const { Query w; w.num(set, 2).num(round, 2).head(state).put(pending.data(), pending.size()); if (pending.empty()) w.num(nonce, 4); return G_CHAIN.ask(w.b.data(), w.b.size()); }
  K step(const Blake::Answer& a) { alignas(16) u8 o[64]; a.block(0, o); memcpy(state.b, o, 32); pending.clear(); round++; answer = a; return kload(o + 48); }
  // One challenge; more can be read from answer, from block 1 on
  K ask() { return step(query(0)); }
  // The message goes into a round of its own, so that a try costs one compression. A challenge that good() refuses counts as not ground
  template <class Good> K grind(int bits, Good good) {
    if (!bits) { K c = ask(); ok &= good(c); return c; }
    ask(); int bytes = (bits + 7) / 8 + 1; u32 nonce = 0, o[16], stop = bytes < 4 ? 1u << 8 * bytes : ~15u; Blake::Answer a = query(0);
    auto passes = [&] { a.m[9] = nonce; a.block(0, o); return !(o[8] & ((1u << bits) - 1)) && good(kload(o + 12)); };
    if (out) { nonce = Blake::grind(a, 9, bits, stop); while (nonce < stop && !passes()) nonce++; }
    if (lie) lie(*this, &nonce, bytes);
    raw(&nonce, bytes); ok &= passes(); return step(a);
  }
  // C_0 + C_1 Z + C_2 Z^2 with C_0, C_2 sent (a sum round), or C_1, C_2 (an eq round on r)
  K sum_round(K& nu, K c0, K c2) { K m[2] = {c0, c2}; send(m, 32); K z = ask(); nu = m[0] ^ mul(z, nu ^ m[1] ^ mul(z, m[1])); return z; }
  K eq_round(K& nu, K r, K c1, K c2) { K m[2] = {c1, c2}; send(m, 32); K z = ask(); nu = nu ^ mul(r, m[0] ^ m[1]) ^ mul(z, m[0] ^ mul(z, m[1])); return z; }
};
inline KV operator^(const KV& a, const KV& b) { KV o = a; ka(&o, &b); return o; }
inline KV times(const KV& a, const KV& b) { KV o; km(&a, &b, &o); return o; }
inline KV times(const KV& a, K s) { KV o; kms(&a, s, &o); return o; }
inline KV zero_kv() { KV o; k0(&o); return o; }
inline KV bits_kv(u64 m) { KV o = zero_kv(); o.p[0] = bits_to_bytes(m); return o; }
inline K masked_sum(const KV& a, u64 m) { KV t; kmask(&a, m, &t); return hs(&t); }
// eq(r, i) for i < 2^n, bit b of i against r[b]
inline Ks eq_table(const K* r, int n) { Ks e(size_t(1) << n); e[0] = K1; for (int b = 0; b < n; b++) for (int i = 0; i < 1 << b; i++) e[i + (1 << b)] = mul(e[i], r[b]), e[i] ^= e[i + (1 << b)]; return e; }
inline std::vector<KV> eq_vectors(const K* r, int n) {      // the same in vectors of 64
  Ks lo = eq_table(r, std::min(n, 6)), hi = eq_table(r + 6, std::max(n - 6, 0)); lo.resize(64, K0);
  KV x; aos2kv(lo.data(), &x); std::vector<KV> o(hi.size()); for (size_t i = 0; i < hi.size(); i++) o[i] = n > 6 ? times(x, hi[i]) : x; return o;
}
// a[i] becomes (1 + z) a[i] + z a[i + h]
inline void fold(KV* a, int h, const SE& z) { for (int i = 0; i < h; i++) { KV d = a[i] ^ a[i + h], t; kse(&d, &z, &t); ka(a + i, &t); } }
// Sum rounds on <a, b> for n runs of width vectors of 64, n a power of two: on the run's index from the top bit down, then on the low bits of the place, from the top down.
// e gets the weights of vectors, and ez those of places. With a null, the verifier's side
inline void sum_rounds(Chain& ch, K& nu, KV* a, KV* b, int n, Ks& e, KV& ez, int bits = 6, int width = 1) {
  K r[16]; int lg = __builtin_ctz(n);
  for (int i = lg; i--;) { int h = width << i; K c0 = K0, c2 = K0;
    if (a) { KV s = zero_kv(); c0 = kdot(a, b, h); for (int j = 0; j < h; j++) ka(&s, &(const KV&)times(a[j] ^ a[j + h], b[j] ^ b[j + h])); c2 = hs(&s); }
    r[i] = ch.sum_round(nu, c0, c2); if (a) { SE z; sex(r[i], &z); fold(a, h, z); fold(b, h, z); } }
  e = eq_table(r, lg); u64 live = ~0ULL;
  for (int i = bits; i--;) { int h = 1 << i; K c0 = K0, c2 = K0; KV x[32], y[32]; u64 low = 0; for (int z = 0; z < 64; z++) low |= u64(!(z & h)) << z; live &= low;
    if (a) { V up = byte_vector([&](int z) { return z ^ h; }); KV s;
      for (int j = 0; j < width; j++) kperm(a + j, ~0ULL, up, x + j), kperm(b + j, ~0ULL, up, y + j), ka(x + j, a + j), ka(y + j, b + j);
      dotv(a, b, width, &s); c0 = masked_sum(s, live); dotv(x, y, width, &s); c2 = masked_sum(s, live); }
    r[i] = ch.sum_round(nu, c0, c2); if (a) for (int j = 0; j < width; j++) a[j] = a[j] ^ times(x[j], r[i]), b[j] = b[j] ^ times(y[j], r[i]); }
  Ks p = eq_table(r, bits); K t[64]; for (int z = 0; z < 64; z++) t[z] = p[z & ((1 << bits) - 1)]; aos2kv(t, &ez);
}

// ---------------------------------------------------------------- linear maps on 25 vectors
template <class F> inline void by_planes(const KV* in, KV* out, F f) { for (int p = 0; p < 16; p++) { V a[25], b[25]; UN for (int i = 0; i < 25; i++) a[i] = in[i].p[p]; f(a, b); UN for (int i = 0; i < 25; i++) out[i].p[p] = b[i]; } }
inline void apply_linear(const KV* x, KV* o) { by_planes(x, o, [](V* a, V* b) { linear(a, 1, b, 1); }); }
// Weights on L x to weights on x
inline void pull_linear(const KV* u, KV* o) { by_planes(u, o, [](V* a, V* b) { V c[5];
  UN for (int x = 0; x < 5; x++) UN for (int y = 0; y < 5; y++) b[x + 5 * y] = rotate(a[PIx(x, y)], 64 - RHO[x + 5 * y]);
  UN for (int x = 0; x < 5; x++) c[x] = vx3(vx3(b[x], b[x + 5], b[x + 10]), b[x + 15], b[x + 20]);
  UN for (int l = 0; l < 25; l++) b[l] = vx3(b[l], c[(l + 1) % 5], rotate(c[(l + 4) % 5], 63)); }); }
// Weights on L^-1 x to weights on x
inline void pull_inverse(const KV* u, KV* o) { by_planes(u, o, [](V* a, V* b) { V p[5], c[5];
  UN for (int x = 0; x < 5; x++) p[x] = vx3(vx3(a[x], a[x + 5], a[x + 10]), a[x + 15], a[x + 20]);
  UN for (int x = 0; x < 5; x++) c[x] = vx3(p[x], p[(x + 2) % 5], p[(x + 3) % 5]);
  UN for (int i = 0; i < 6; i++) { V d[5]; UN for (int x = 0; x < 5; x++) d[x] = vx3(c[x], c[(x + (1 << i)) % 5], rotate(c[(x + 80 - (1 << i)) % 5], 64 - (1 << i))); UN for (int x = 0; x < 5; x++) c[x] = d[x]; }
  UN for (int x = 0; x < 5; x++) UN for (int y = 0; y < 5; y++) b[PIx(x, y)] = rotate(vx3(a[x + 5 * y], p[x], c[x]), RHO[x + 5 * y]); }); }

// ---------------------------------------------------------------- the stages
// Wires come in three sets of 25 lanes: T (t or t'), Y and N (n_0 .. n_3, n'_4). On five entries, output i of a layer is the product of the
// covering wire number pivot[i] with a wire of the set other, plus a sum of wires
enum { T_SET, Y_SET, N_SET };
struct Layer { int set, cover[3], other, pivot[5], with[5]; u8 own[5], more[5]; /* masks of the summands in set and in other */ };
constexpr Layer CHI{T_SET, {0, 2, 4}, T_SET, {1, 1, 2, 2, 0}, {1, 3, 3, 0, 1}, {5, 10, 20, 9, 18}, {}};
constexpr Layer BACK_A{Y_SET, {0, 2, 4}, N_SET, {2, 1, 0, 2, 0}, {4, 3, 4, 0, 1}, {4, 2, 0, 8, 16}, {5, 8, 20, 1, 2}};
constexpr Layer BACK_B{Y_SET, {1, 3, 4}, Y_SET, {0, 1, 1, 2, 0}, {2, 2, 4, 0, 3}, {5, 10, 20, 9, 2}, {}};
enum { REST = 30, PRODUCTS = 31, SLOTS = 32 };
// A stage's claim: weights on the outputs of its two layers, and for (B) on the wires y
struct Stage {
  bool second; KV w[3][25];
  const Layer& layer(int h) const { return h ? (second ? BACK_B : BACK_A) : CHI; }
  // The vectors a and b from wires over K
  void vectors(const KV (*x)[25], KV* a, KV* b) const {
    for (int h = 0; h < 2; h++) { const Layer& L = layer(h);
      for (int r = 0; r < 25; r += 5) { int s = 15 * h + 3 * r / 5;
        for (int j = 0; j < 3; j++) a[s + j] = x[L.set][r + L.cover[j]], k0(b + s + j);
        for (int i = 0; i < 5; i++) kma(&w[h][r + i], &x[L.other][r + L.with[i]], b + s + L.pivot[i]); } }
  }
  // The weights on the wires: q on the terms of degree 1, and on the places (s, z) ea[s] ez in a and eb[s] ez in b
  void wires(K q, const K* ea, const K* eb, const KV& ez, KV (*o)[25]) const {
    SE qe; sex(q, &qe); memset((void*)o, 0, sizeof(KV) * 75);
    if (second) for (int l = 0; l < 25; l++) kse(&w[2][l], &qe, &o[Y_SET][l]);
    for (int h = 0; h < 2; h++) { const Layer& L = layer(h);
      for (int r = 0; r < 25; r += 5) { int s = 15 * h + 3 * r / 5; KV f[3], t;
        for (int i = 0; i < 5; i++) { kse(&w[h][r + i], &qe, &t); for (int k = 0; k < 5; k++) { if (L.own[i] >> k & 1) ka(&o[L.set][r + k], &t); if (L.more[i] >> k & 1) ka(&o[L.other][r + k], &t); } }
        if (!ea) continue;
        for (int j = 0; j < 3; j++) kms(&ez, ea[s + j], &t), ka(&o[L.set][r + L.cover[j]], &t), kms(&ez, eb[s + j], f + j);
        for (int i = 0; i < 5; i++) kma(&w[h][r + i], f + L.pivot[i], &o[L.other][r + L.with[i]]); } }
  }
  // (A) from weights on F and Bk; (B) from the weights on the wires of (A)
  void first(const KV* on_f, const KV* on_bk) { second = false; memcpy((void*)w[0], on_f, sizeof w[0]); pull_inverse(on_bk, w[1]); }
  void next(const KV (*o)[25]) { second = true; pull_linear(o[T_SET], w[0]); memcpy((void*)w[1], o[N_SET], sizeof w[1]); memcpy((void*)w[2], o[Y_SET], sizeof w[2]); }
};
// End: the entry at REST of each vector a is 1. Gives the factors on the places of a and of b
inline void end_round(Chain& ch, K& nu, K a_hat, const Ks& e, const KV& ez, Ks& ea, Ks& eb) {
  ch.send(&a_hat, 16); K theta = ch.ask(), z0 = kget(&ez, 0); nu ^= mul(theta, a_hat); ea.resize(e.size()); eb.resize(e.size());
  for (size_t i = 0; i < e.size(); i++) { ea[i] = mul(theta, e[i]); eb[i] = mul(a_hat, e[i]); if (i % SLOTS == REST) nu ^= mul(ea[i], z0); }
}
