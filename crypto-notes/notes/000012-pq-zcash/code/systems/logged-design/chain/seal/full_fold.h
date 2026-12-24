// full_fold.h: the sum of weight times word over all public words of a full item, without writing the words out. What depends on the weights alone
// is folded once for the class. The weight of word j of column q has the form a_q u_j, because of the places that the programs give these words.
#pragma once
#include "bit_forms.h"
#include "full_item.h"
namespace seal {
class FullFold : public Fold {
  const GroupKit& K; const Tables& T; bool pair; Vec nu, w, y;   // y: the coins of the bits of an octet's number
  Vec AL, crossW, a, u, wideT, late1, late2; std::vector<Four> localW; F roundW[4], whole, part, first; u32 octets;
  std::unique_ptr<BitForm> slots;
  Vec v, a2, u2, gamma, late3[5];                                // the approval's side
  struct Folded { std::shared_ptr<const EpochTable> tab; std::vector<Four> file; };
  mutable std::mutex guard; mutable std::vector<std::shared_ptr<Folded>> tables;

  /// For each closed epoch, the weighted sum of its tops.
  std::shared_ptr<Folded> folded(const std::shared_ptr<const EpochTable>& t) const {
    std::lock_guard<std::mutex> lock(guard);
    for (auto& x : tables) if (x->tab == t) return x;
    auto x = std::make_shared<Folded>(); x->tab = t; x->file.resize(T.K); Vec rest(T.TN + 1); for (u32 i = T.TN; i--;) rest[i] = rest[i + 1] + AL[64 + i];
    for (u32 f = 0; f < T.K; f++) {
      bool closed = f < t->R.e(); u32 k = closed ? t->tops.start[f + 1] - t->tops.start[f] : 1; Sum4 s; s.add(spread4(rest[std::min(k, T.TN)]), load4(K.G.padded.c));
      if (closed) for (u32 i = 0; i < k; i++) s.add(spread4(AL[64 + i]), load4(t->tops.top[t->tops.start[f] + i].c));
      store4(x->file[f].c, s.lanes());
    }
    tables.push_back(x); return x;
  }
  F sums(const FullItem& it, const GroupCoins& n) const {
    Equations q(n, it.h); const F* gz = n.gz(); F raw[W_PATH], s;
    rawHead(it.h, it.stub, raw); raw[W_Y0] = q.y0; s = dot(raw, w.data(), W_PATH);
    for (u32 c = 0; c < 40; c++) { for (u32 b = n.place[c] & 1023; b; b &= b - 1) s += w[W_PATH + 10 * c + __builtin_ctz(b)]; s += w[W_TOP + 24 * c + n.place[c] / 1024]; }
    s += dot(q.port.data(), &w[W_PORT], T.NPW) + valueAt(&w[W_X1], 316, n.r[0]) + valueAt(&w[W_X2], 156, n.r[1]) + valueAt(&w[W_X3], T.NP3(), n.r[2]);
    s += valueAt(&w[T.PT()], 1752, n.th) + n.xi * valueAt(&w[T.PU()], T.DL(), n.th) + dot(n.psi().data(), &w[T.PS()], T.DL());
    F rw[4]; for (u32 k = 0; k < 4 * T.be; k++) rw[k % 4] += n.Lc[k];
    s += dot(rw, roundW, 4) + dot(q.cross.data(), crossW.data(), crossW.size()) + q.word * AL[1620];
    Sum4 g; auto tab = folded(it.tab);   // the terms that read the four coins gz
    for (u32 k = 0; k < 28; k++) g.add(spread4(q.WE[k]), load4(&w[T.PW() + 4 * k]));
    for (size_t k = 0; k < localW.size(); k++) g.add(spread4(q.local[k]), load4(localW[k].c));
    for (u32 f = 0; f < T.K; f++) g.add(spread4(q.file[f]), load4(tab->file[f].c));
    Sum4 t; t.add(g.lanes(), load4(gz)); return s + t.total();
  }
  F columns(const GroupCoins& n) const {
    // R = the sum of the octets' weights times the powers of the coins a, as a product over the bits of the octet's number
    static thread_local Vec4 P(1024), Q(1024); Vec R(640); int bits = lg(octets + 1);
    for (u32 j = 0; j < 640; j += 4) {
      F4 x = load4(&n.a[j]), p = x, t[10], below[10], one = spread4(1), sum = _mm512_setzero_si512(), m = one; below[0] = one;
      for (int b = 0; b < bits; b++) { t[b] = mul4(p, spread4(y[b])); if (b + 1 < bits) p = mul4(p, p), below[b + 1] = b ? mul4(below[b], add4(one, t[b])) : add4(one, t[b]); }
      for (int b = bits; b--;) if (octets >> b & 1) sum = add4(sum, mul4(m, below[b])), m = mul4(m, t[b]);
      Sum4 r; r.add(add4(sum, below[1]), spread4(whole)); r.add(m, spread4(part)); store4(&R[j], mul4(r.lanes(), x));
    }
    // the quotients of M S and R S by s^10, from their values on two cosets
    static const u32 coset[4] = {0, 1, 0, 1};
    for (u32 j = 0; j < 1024; j++) {
      P[j] = j > 640 ? _mm512_setzero_si512() : _mm512_mask_blend_epi64(0xf0, spread4(n.M[j]), spread4(j < 640 ? R[j] : F()));
      Q[j] = j < 384 ? _mm512_setzero_si512() : spread4(n.S[j - 384]);
    }
    transform(P.data(), 10, coset, 641); transform(Q.data(), 10, coset, 1024);
    for (u32 j = 0; j < 1024; j++) P[j] = mul4(P[j], Q[j]);
    transformBack(P.data(), 10, coset);
    for (u32 j = 0; j <= 640; j++) { F* p = (F*)&P[j]; F z[4] = {n.M[j], p[0] + p[1], j < 640 ? R[j] : F(), p[2] + p[3]}; Q[j] = load4(z); P[j] = halfSum(Q[j]); }
    ColumnCoins cc(n); need(cc.ok);
    u8 pairs[32] = {}; for (int i = 0; i < 128; i++) pairs[i / 4] |= 3 * cc.top.bit(i) << 2 * (i % 4);
    static thread_local Vec X4(40 * 128); F4 ab[40]; F m[40], val[40][4]; Vec Mx(40);
    for (u32 q = 0; q < 40; q++) {
      F x = n.y[q], s1 = WT[n.place[q] >> 1], X[4] = {1, x, s1, x * s1}, b[4], lo[32], hl[32], *z = &X4[128 * q], top9 = WT[n.place[q] >> 9];
      z[0] = 1; for (int k = 0; k < 7; k++) scale(z + (1 << k), z, WT[n.place[q] >> (k + 2)], 1 << k);
      quarters(X, b); ab[q] = mul4(spread4(a[q]), load4(b)); 
      F4 c = _mm512_setzero_si512(); for (int i = 0; i < 32; i++) c = _mm512_mask_xor_epi64(c, pairs[i], c, load4(z + 4 * i));
      { F t[4]; store4(t, c); m[q] = top9 + t[0] + t[1] + t[2] + t[3]; }
      for (int k = 0; k < 8; k++) { F4 t = mul4(spread4(z[k]), load4(X)); store4(lo + 4 * k, t); store4(hl + 4 * k, halfSum(t)); }
      Sum4 o[2]; o[1].add(spread4(z[32]), Q[640]);
      for (int k = 0; k < 20; k++) { Sum3 t; for (int i = 0; i < 32; i++) t.add(spread4(lo[i]), spread4(hl[i]), Q[32 * k + i], P[32 * k + i]); o[k / 16].add(spread4(z[8 * (k % 16)]), t.lanes()); }
      store4(val[q], add4(o[0].lanes(), mul4(spread4(top9), o[1].lanes()))); Mx[q] = val[q][0]; need(!Mx[q].zero());
    }
    Mx = inverses(Mx); F s, plain = u[8] + dot(n.aa.data(), &u[64], T.nO);
    for (u32 q = 0; q < 40; q++) { F mb = m[q] * val[q][1] * Mx[q]; s += a[q] * (mb * (first + val[q][2]) + m[q] * (plain + val[q][3])) + nu[q] * (late1[n.place[q]] + mb * late2[n.place[q]]); }
    // C[t][s]: what the element whose traces are x^s weighs in quarter t, summed over the columns
    F G[4][128], C[4][128];
    for (int i = 0; i < 128; i++) { Sum4 t; for (u32 q = 0; q < 40; q++) t.add(spread4(X4[128 * q + i]), ab[q]); F4 r = t.lanes(); for (int k = 0; k < 4; k++) G[k][i] = ((F*)&r)[k]; }
    for (int t = 0; t < 4; t++) cc.images(G[t], C[t]);
    // the slots of groups
    Vec cs = products(T.g, [&](u32 g) { return n.Lb[g % 32]; }, [&](u32 g) { return n.Lc[g / 32]; }); cs.resize(slots->m.size() / 2);
    F A[128]; slots->apply(BitForm::bits(cs.data(), cs.size()), A);
    F4 A4[128], H[128]; for (int i = 0; i < 128; i++) A4[i] = spread4(A[i]);
    hankel(cc.sequence, A4, 128, H); Sum4 r; for (int i = 0; i < 128; i++) { F c[4] = {C[0][i], C[1][i], C[2][i], C[3][i]}; r.add(load4(c), H[i]); }
    s += r.total();
    // the slots of wide rows
    Vec sw = n.wideWeights();
    for (int t = 1; t < 4; t++) {
      F z[128], o[128];
      for (int c = 0; c < 128; c += 4) { Sum4 x; for (int k = 0; k < 17; k++) x.add(spread4(sw[k]), load4(&wideT[128 * (17 * (t - 1) + k) + c])); store4(z + c, x.lanes()); }
      tracesMany(z, z, 128);
      transposer.apply(BitForm::bits(z, 128), o); s += dot(o, C[t], 128);
    }
    return s;
  }
  F approval(const FullItem& it) const {
    static const Vec spread = [] { Vec t; for (u32 j = 0; j < 1024; j++) { Vec z = spreadBlocks(WT[j + 32], {F(1)}); t.insert(t.end(), z.begin(), z.end()); } return t; }();
    auto p = std::make_unique<ApprovalCoins>(K.A, it.ac.data(), false); auto& n = *p; F head[V_PATH], s, zeta[32];
    n.head(it.approvalStub, it.h.b + Head::M, it.h.g(), head); s = dot(head, v.data(), V_PATH) + dot(n.rho, &v[V_RHO], 28) + dot(n.de, &v[V_DE], 136);
    for (u32 q = 0; q < 37; q++) {
      u32 J = n.J[q]; for (u32 b = J & 15; b; b &= b - 1) s += v[V_PATH + 4 * q + __builtin_ctz(b)];
      F e[5]; for (int k = 0; k < 5; k++) e[k] = late3[k][J + 32];
      s += v[V_TOP + 27 * q + J / 16] + v[V_POINT + q] * WT[(J + 32) / 32] + dot(e, &nu[K.fa + 5 * q], 5);
    }
    for (int i = 0; i < 32; i += 4) { Sum4 t; for (u32 q = 0; q < 37; q++) t.add(spread4(a2[q]), load4(&spread[32 * n.J[q] + i])); store4(zeta + i, t.lanes()); }
    for (int i = 0; i < 32; i += 4) { Sum4 t, z; for (int r = 0; r < 68; r++) t.add(spread4(u2[r]), load4(n.cell + 32 * r + i)); z.add(t.lanes(), load4(zeta + i)); s += z.total(); }
    Sum4 t, z; F at[4]; for (int r = 0; r < 67; r++) t.add(spread4(u2[68 + r]), load4(n.qw + 4 * r));
    for (int k = 0; k < 4; k++) at[k] = dot(zeta, n.Nr[k], 32);
    z.add(t.lanes(), load4(at)); F ga[176]; for (int i = 0; i < 176; i++) ga[i] = symbols(le16(&it.ac[2 * i]));
    return s + z.total() + dot(ga, gamma.data(), 176);
  }
 public:
  bool ok = true;
  FullFold(const GroupKit& K, bool pair, const F* nu_, const Weights& W) : K(K), T(K.T), pair(pair), nu(nu_, nu_ + K.fa + 185 * pair), w(W.w[0]), AL(1664) {
    u32 stride = columnStride(T), sb_ = lg(stride), end = 8 + T.ns(); w.resize(T.PC() + 2560 * T.NB);
    if (W.y.size() < sb_ + 6) { ok = false; return; }
    u = pwt(W.y.data(), 1, sb_); a = pwt(&W.y[sb_], W.c, 6); y.assign(W.y.begin() + 3, W.y.begin() + sb_); y.push_back(0);
    { Vec t(stride); for (u32 q = 0; q < 40; q++) { scale(t.data(), u.data(), a[q], stride); ok &= !memcmp(&t[8], &w[T.PC() + 64 * T.NB * q + 8], 16 * T.ns()); } }
    for (u32 k = 0; k < 1664; k++) AL[(k + 1600) % 1664] = w[T.PAL() + k];
    for (auto& p : T.local) { Sum4 s; for (auto& z : p) s.add(spread4(AL[z.first]), load4(z.second.c)); localW.emplace_back(); store4(localW.back().c, s.lanes()); }
    for (auto& p : T.cross) { F s; for (auto& z : p) s += AL[z.first] * z.second; crossW.push_back(s); }
    for (int s = 0; s < 4; s++) for (int i = 0; i < 192; i++) if (RC[3 * s + i / 64] >> i % 64 & 1) roundW[s] += w[T.PRC() + i];
    octets = end / 8; whole = dot(u.data(), KA.data(), 8); part = dot(u.data(), KA.data(), end % 8); first = dot(&u[8], KA.data(), 8);
    Vec s(T.g.size() + 15 & ~15); std::copy(&u[64], &u[64] + T.g.size(), s.begin()); slots = std::make_unique<BitForm>(s.data(), s.size());
    // wideT[t, k][c] = the sum of ze_b over the bits b of wide row k in quarter t whose weight has bit c
    Vec kappa(51 * 128); wideT.resize(51 * 128); BitForm ze(ZE.data(), 128);
    for (int j = 16; j < 63; j++) for (int c = 16; c < 64; c++) { int i = wide(j, c); if (i >= 0) kappa[128 * (17 * (c / 16 - 1) + i / 128) + i % 128] = u[j] * DUa[c % 16]; }
    for (int k = 0; k < 51; k++) ze.apply(BitForm::bits(&kappa[128 * k], 128), &wideT[128 * k]);
    Vec l = W.w[1]; l.resize(7648); late1 = valuesAt(l.data(), 7008, 13, 65536); late2 = valuesAt(&l[7008], 640, 10, 65536);
    if (!pair) return;
    v = W.w[2]; v.resize(V_WORDS); l = W.w[3]; l.resize(V_LATE); u2 = pwt(W.y.data(), 1, 8); Vec hi = pwt(&W.y[8], W.c, W.y.size() - 8), t(152); F N[4]; gamma.resize(184);
    for (u32 q = 0; q < 37; q++) {
      F c = hi[40 * stride / 256 + q]; scale(t.data(), u2.data(), c, 152); ok &= !memcmp(t.data(), &l[256 * q], 16 * 151);
      a2.push_back(c * nu[K.fa + 5 * q + 4]); for (int e = 0; e < 4; e++) N[e] += c * nu[K.fa + 5 * q + e];
    }
    for (int e = 0; e < 4; e++) for (int k = 0; k < (e < 3 ? 8 : 2); k++) { F c = N[e] * KA[k]; for (int r = 0; r < 151; r++) gamma[8 * e + k + r] += c * u2[r]; }
    for (int e = 0; e < 5; e++) late3[e] = valuesAt(&l[256 * (40 + e)], 101, 7, 1536);
  }
  F operator()(const Item& x) const override {
    auto& it = static_cast<const FullItem&>(x); GroupCoins n(K.G, it.co.data());
    return sums(it, n) + columns(n) + (pair ? approval(it) : F());
  }
};
struct FullType : ItemType {
  const GroupKit& K; bool pair;
  FullType(const GroupKit& K, bool pair) : K(K), pair(pair) {}
  std::unique_ptr<Fold> fold(const F* nu, const Weights& W) const override { auto f = std::make_unique<FullFold>(K, pair, nu, W); if (!f->ok) f.reset(); return f; }
};
}
