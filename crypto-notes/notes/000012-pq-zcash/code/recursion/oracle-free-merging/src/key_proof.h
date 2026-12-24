// key_proof.h: the approval proof, which is the key proof of Appendix E of end-to-end-theorem: the port is rk = h(alpha, h(sk)).
#pragma once
#include "row_prover.h"

struct KeyProof : RowSystem {
  enum { OUTPUT = 24, QUOTIENT = 26, PAD = 62, FILLER = 84 };
  static inline u64 PADS[2] = {pad_lane(T_LEDGER), pad_lane(T_LEDGER + 1)};
  KeyProof() { s = {1, 160, 19, 25, 6400, 92, 24, 27, 1, 1, 10, {6, 6, 9, 10}}; for (int u = 0; u < 16; u++) basis[u] = CBa[u]; plain_basis = false; ZIP_HALF = byte_vector([](int i) { return i / 2; });
    for (int g = 0; g < 10; g++) gates.push_back({comp(g / 2 + 1, g & 1), comp(g / 2 + 2, g & 1), 0, g}), read.push_back(6 + g);
    init("oracle-free merging: approval proof", PADS, 16);
    for (int c = 0; c < 12; c++) { auto in = [](int l) { return l >= QUOTIENT && l < PAD; }; slot_of[c] = byte_vector([&](int l) { return in(l) ? (36 * c + l - QUOTIENT) / 16 : 0; });
      for (int h = 0; h < 2; h++) bit_of[c][h] = byte_vector([&](int l) { return in(l) ? 1 << ((36 * c + l - QUOTIENT) & 15) >> 8 * h & 255 : 0; }), pad_of[c][h] = byte_vector([&](int l) { return (11 * c + (64 * h + l + 4) % 11) & 127; }); } }
  static int comp(int x, int e) { return 6 + 2 * (x % 5) + e; }
  int point(int n) const override { return 0x8000 | (n & 127) | (n >> 7 & 7) << 8 | (n >> 10) << 12; }
  bool tail(int c) const override { return c < 4; }
  std::pair<int, int> quotient_place(int, int slot, int bit) const override { int e = 16 * slot + bit; return {QUOTIENT + e % 36, 4 + e / 36}; }
  int pad_count() const override { return 132; }
  std::pair<int, int> pad_place(int pad, int a) const override { return {PAD + 11 * pad + a % 11, 4 + a / 11}; }
  // The rank test: evaluation maps the polynomials of degree below 32 with coefficients of trace zero onto B^t
  bool may_open(const int* pos) const override {
    typedef std::array<u64, 7> Row; std::vector<Row> a(480); std::vector<u16> p(s.t, 1);
    for (int j = 0; j < 32; j++) for (int q = 0; q < s.t; q++) { for (int u = 0; u < 15; u++) ((u16*)a[15 * j + u].data())[q] = b16(p[q], basis[u]); p[q] = b16(p[q], WB[point(pos[q])]); }
    for (int b = 0; b < 16 * s.t; b++) { int k = b; while (k < 480 && !(a[k][b >> 6] >> (b & 63) & 1)) k++; if (k == 480) return false; std::swap(a[k], a[b]);
      for (int i = k + 1 > b + 1 ? b + 1 : k + 1; i < 480; i++) { u64 m = -(a[i][b >> 6] >> (b & 63) & 1); for (int w = b >> 6; w < 7; w++) a[i][w] ^= a[b][w] & m; } }
    return true;
  }
  // A state and its ten components: bit (x, y, z) is coefficient 32 y + z / 2 of component (x, z mod 2)
  static void put(Rows& w, int row, const u64* a) { for (int l = 0; l < 25; l++) for (int e = 0; e < 2; e++) ((u32*)w.at(row, comp(l % 5, e)))[l / 5] = _pext_u64(a[l], 0x5555555555555555ULL << e); }
  static void get(const Rows& w, int row, u64* a) { for (int l = 0; l < 25; l++) { a[l] = 0; for (int e = 0; e < 2; e++) a[l] |= _pdep_u64(((const u32*)w.at(row, comp(l % 5, e)))[l / 5], 0x5555555555555555ULL << e); } }
  // Lays both calls; returns rk. sk has 128 bytes and alpha 64
  void lay(Rows& w, const u8* sk, const u8* alpha, u8* rk) const { State st = {}; memcpy(st.lane, sk, 128);
    for (int c = 0; c < 2; c++) { st.lane[16] = PADS[c];
      for (int r = 0; r < 12; r++) { u64 b[25]; keccak_linear(st.lane, b); put(w, 12 * c + r, b); keccak_chi(b, st.lane); st.lane[0] ^= RCi(r); }
      put(w, OUTPUT + c, st.lane); memcpy(rk, st.lane, 64); st = {}; memcpy(st.lane, alpha, 64); memcpy(st.lane + 8, rk, 64); } }
  void gate_rest(const Rows& w, int l, int g, u64* out) const override { u64 b[25], a[25]; if (l % 12 < 11) get(w, l + 1, b), keccak_linear_inverse(b, a); else get(w, OUTPUT + l / 12, a);
    a[0] ^= RCi(l % 12); out[2] = 0; for (int y = 0; y < 5; y++) ((u32*)out)[y] = _pext_u64(a[g / 2 + 5 * y], 0x5555555555555555ULL << (g & 1));
    for (int k = 0; k < 3; k++) out[k] ^= w.at(l, comp(g / 2, g & 1))[k] ^ w.at(l, comp(g / 2 + 2, g & 1))[k]; }

  // Weights on the 1,600 bits of a state, by Keccak lane, to weights on its components
  static void by_component(const KV* w, KV (*o)[4]) { for (int x = 0; x < 5; x++) for (int e = 0; e < 2; e++) for (int k = 0; k < 3; k++) for (int p = 0; p < 16; p++)
    o[2 * x + e][k].p[p] = permb2(w[x + 10 * k].p[p], e ? ODD : EVEN, k < 2 ? w[x + 10 * k + 5].p[p] : ZV); }
  // The weights of the gates on the lane after their own, up to L_l(zeta), and those of the glue on the first lanes and outputs
  struct Forms { KV next[25], in[2][25], out[2][25]; K pub, last[4]; };      // by Keccak lane
  void forms(const LeafRecord& r, Forms& f) const { KV tp[3], w[25], u, low, half, pick[5]; powers(r.tau, K1, 3, tp);
    // bit (x, y, z) of a round's output weighs kappa_(x, z mod 2) tau^(32 y + z / 2)
    kperm(tp, ~0ULL, ZIP_HALF, &half); K g[64] = {}; memcpy(g, r.kappa_g, 160); aos2kv(g, &u); for (int x = 0; x < 5; x++) kperm(&u, ~0ULL, byte_vector([&](int i) { return 2 * x + (i & 1); }), &low), km(&low, &half, pick + x);
    for (int y = 0; y < 5; y++) { SE e; sex(kget(tp + y / 2, 32 * (y & 1)), &e); for (int x = 0; x < 5; x++) if (y) kse(pick + x, &e, w + x + 5 * y); else w[x] = pick[x]; }
    K rc = K0, lag[64]; kv2aos(r.lagrange, lag); for (int i = 0; i < 12; i++) kmask(w, RCi(i), &u), rc ^= mul(hs(&u), lag[i] ^ lag[12 + i]);
    weights_through_inverse(w, f.next);
    // groups 1 .. 36: lanes 16 .. 24 of both inputs; 37 .. 52: lanes 8 .. 15 of the second input; 53 .. 56: the port
    KV th; K v[64]; powers(r.v[0], r.v[0], 1, &th); kv2aos(&th, v); kperm(tp, ~0ULL, byte_vector([](int i) { return i & 31; }), &u); kmask(&u, HALF32, &low); kmask(&u, ~HALF32, &half); kms(&half, r.v[0], &u); ka(&low, &u);
    f.pub = rc; memset((void*)f.out, 0, sizeof f.out);
    for (int c = 0; c < 2; c++) { memset((void*)w, 0, 16 * sizeof(KV)); for (int l = 16; l < 25; l++) kms(&low, v[18 * c + 2 * (l - 16)], w + l);
      kmask(w + 16, PADS[c], &u); f.pub ^= hs(&u);
      if (c) for (int l = 0; l < 8; l++) kms(&low, v[36 + 2 * l], w + 8 + l), f.out[0][l] = w[8 + l];
      weights_through_inverse(w, f.in[c]); }
    for (int l = 0; l < 8; l++) kms(UNIT + (l & 1), f.last[l / 2] = v[52 + l / 2], f.out[1] + l);
  }
  // The values at xi of the weights on the ten components. at[y] = xi^(32 y), half[z] = xi^(z / 2)
  static void at_xi(const KV* w, int rows, const SE* at, const KV* half, K* o) { for (int x = 0; x < 5; x++) { KV t, u; dots(w[x].p, 80, at, 1, rows, t.p); km(&t, half, &u);
    kmask(&u, 0x5555555555555555ULL, &t); o[2 * x] = hs(&t); o[2 * x + 1] = hs(&u) ^ o[2 * x]; } }
  static inline V ZIP_HALF;
  static constexpr u64 HALF32 = 0xffffffffULL;
  // the weight of component c of a lane in the C_g, as a multiple of tau^j
  static K own_weight(const LeafRecord& r, int g) { return r.kappa_g[g] ^ r.kappa_g[(g + 6) % 10]; }
  void quotient_weights(const LeafRecord& r, K c, K* o) const { KV x; K t[64]; x_basis(r.zeta, mul(c, mul(r.kappa, r.vanish)), 1, &x); kv2aos(&x, t); for (int e = 0; e < 432; e++) o[e] = kb16(t[e / 16], 1 << (e & 15)); }
  V slot_of[12], bit_of[12][2], pad_of[12][2];      // for each of the 12 columns 4 .. 15: the slot and bit in each row of quotients, and the pad weight in each row of pads
  void weigh(LeafRecord& r) const override { static thread_local Forms f; forms(r, f); Weights& w = r.weights; w.room = 24; w.used = 0; w.parts.clear(); w.ports.clear();
    KV xp[3], tp[3], u, t, x, two[2], high[2], single; powers(r.xi, K1, 3, xp); powers(r.theta[0], K1, 3, tp); kmask(tp + 2, HALF32, tp + 2); ka(tp, tp + 1); ka(tp, tp + 2);
    K geo = hs(tp), g[64] = {}, next[10]; SE at[5], e[2]; for (int y = 0; y < 5; y++) sex(kget(xp + y / 2, 32 * (y & 1)), at + y);
    kperm(xp, ~0ULL, ZIP_HALF, &u); at_xi(f.next, 5, at, &u, next); for (int h = 0; h < 2; h++) at_xi(f.in[h], 5, at, &u, g + 10 * h), at_xi(f.out[h], 2, at, &u, g + 20 + 10 * h);
    for (int h = 0; h < 2; h++) { K c = mul(kget(r.lagrange, 12 * h + 11), geo); for (int i = 0; i < 10; i++) g[20 + 10 * h + i] ^= mul(c, r.kappa_g[i]); }
    aos2kv(g, &single); x_basis(r.zeta, mul(geo, mul(r.kappa, r.vanish)), 1, &x); two[0] = r.lagrange[0]; kperm(r.lagrange, 0xffeffe, ROT[1], two + 1);
    sex(mul(kget(xp + 2, 31), r.xi), e); kse(UNIT, e, high); kse(UNIT + 1, e, high + 1); KV* value = w.take(24);
    V first = byte_vector([](int l) { return l == 12 ? 10 : l == OUTPUT ? 20 : l == OUTPUT + 1 ? 30 : 0; });
    for (int c = 0; c < 12; c++) { KV *o = value + 2 * c; int i = c - 2;
      if (i >= 0) { sex(mul(own_weight(r, i), geo), e); sex(next[i], e + 1); dots(two->p, 16, e, 1, 2, o->p); kperm(&single, 0x3001001, _mm512_add_epi8(first, _mm512_set1_epi8(i)), &t); ka(o, &t); } else k0(o);
      kperm(&x, ~0ULL, slot_of[c], &t); mul_symbols(&t, bit_of[c][0], bit_of[c][1], o);
      UN for (int p = 0; p < 16; p++) { o->p[p] = vx(o->p[p], _mm512_maskz_permutex2var_epi8(3ULL << PAD, UNIT[0].p[p], pad_of[c][0], UNIT[1].p[p]));
        o[1].p[p] = vx(_mm512_maskz_permutex2var_epi8(0x1ff, UNIT[0].p[p], pad_of[c][1], UNIT[1].p[p]), _mm512_maskz_permutex2var_epi8(0x7ff << 9, high[0].p[p], pad_of[c][1], high[1].p[p])); } }
    w.parts.push_back({0, FILLER, false, {4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15}, value, 0});
    w.pub = f.pub; for (int i = 0; i < 4; i++) w.ports.push_back({0, 128 * i, 128, f.last[i], K0});
  }
  void linear_part(const Rows& w, const LeafRecord& r, const KV (*own)[4], std::vector<Pair>& pairs, Correlation& loose) const override {
    static thread_local Forms f; forms(r, f); KV shifted, t, geo[3], sum[3] = {}, x[3]; kperm(r.lagrange, 0xffeffe, ROT[1], &shifted); K lag[64], q[432]; kv2aos(r.lagrange, lag); quotient_weights(r, K1, q);
    powers(r.tau, K1, 3, geo); kmask(geo + 2, HALF32, geo + 2);
    static thread_local KV next[10][4], in[2][10][4], out[2][10][4]; by_component(f.next, next); for (int h = 0; h < 2; h++) by_component(f.in[h], in[h]), by_component(f.out[h], out[h]);
    for (int i = 0; i < 10; i++) { pairs.emplace_back(); memcpy((void*)pairs.back().u, next[i], 3072); fold_rows(w, 0, 24, &shifted, 6 + i, pairs.back().v);
      for (int k = 0; k < 3; k++) { kms(own[6 + i] + k, own_weight(r, i), &t); ka(sum + k, &t);
        for (int h = 0; h < 2; h++) { loose.add(k, in[h][i] + k, w.at(12 * h, 6 + i)); kms(geo + k, mul(r.kappa_g[i], lag[12 * h + 11]), &t); ka(&t, out[h][i] + k); loose.add(k, &t, w.at(OUTPUT + h, 6 + i)); } } }
    for (int c = 4; c < 16; c++) { to_kv(q + 36 * (c - 4), 36, &t); fold_rows(w, QUOTIENT, 36, &t, c, x); for (int k = 0; k < 3; k++) ka(sum + k, x + k); }
    pairs.emplace_back(); memcpy((void*)pairs.back().u, geo, 3072); memcpy((void*)pairs.back().v, sum, 3072);
  }
};
