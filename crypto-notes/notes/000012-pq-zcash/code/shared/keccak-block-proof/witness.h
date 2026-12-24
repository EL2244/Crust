// witness.h: running a type's program on eight slots at a time.
#pragma once
#include "slices.h"
#include "type.h"
namespace block {
/// A linear map by byte tables, for the bytes that it reads.
struct Map { int n = 0; u8 at[16]; const F* table[16]; F operator()(const u8* x) const { F s; for (int i = 0; i < n; i++) s += table[i][x[at[i]]]; return s; } };
struct Maps {
  std::vector<Map> m; std::map<std::vector<u64>, Vec> tables;
  explicit Maps(const Type& T, F extra = 1) : m(T.G.mp.size() / 128) {
    for (u32 k = 0; k < m.size(); k++) for (int p = 0; p < 16; p++) {
      std::vector<u64> key; u64 any = 0; for (int i = 0; i < 8; i++) { F x = T.image(k, 8 * p + i, extra); key.push_back(x.lo()); key.push_back(x.hi()); any |= !T.image(k, 8 * p + i).zero(); }
      if (!any) continue;
      Vec& t = tables[key];
      if (t.empty()) { t.resize(256); for (int b = 0; b < 8; b++) for (int i = 0; i < 1 << b; i++) t[(1 << b) + i] = t[i] + T.image(k, 8 * p + b, extra); }
      m[k].at[m[k].n] = p; m[k].table[m[k].n++] = t.data();
    }
  }
};
/// The wires under some roots, renumbered in order.
struct Cone {
  std::vector<u32> wire, number;
  Cone(const Type& T, const std::vector<u32>& roots) : number(T.nw, NOL) {
    auto& G = T.G; std::vector<bool> in(T.nw); for (u32 w : roots) in[w] = true;
    for (u32 w = T.nw; w--;) if (in[w] && G.w[w].t == SUM) {
      auto& q = G.w[w];
      for (u32 j = 0; j < q.nx; j++) in[G.X[q.x0 + j]] = true;
      for (u32 j = 0; j < q.nl; j++) in[G.L[q.l0 + j].w] = true;
      for (u32 j = 0; j < q.np; j++) in[G.P[q.p0 + j].u] = in[G.P[q.p0 + j].v] = true;
    }
    for (u32 w = 0; w < T.nw; w++) if (in[w]) number[w] = wire.size(), wire.push_back(w);
  }
};
struct Octet {
  const Type& T; const Maps& maps; Big<V> lane; Big<F> words, value; const Item* item[8];
  Octet(const Type& T, const Maps& maps, size_t cone) : T(T), maps(maps), lane(50 * T.calls), words(8 * T.G.npub), value(8 * cone) {}
  V at(u32 l) const { return l == NOL ? _mm512_setzero_si512() : lane[l]; }
  /// All lanes. If theta is given, it is called with each call's number and L S of its last round.
  template <class Fn> void run(Fn theta) {
    alignas(64) u64 base[3][8]; u16 x[8][164] = {};
    for (int s = 0; s < 8; s++) {
      for (int q = 0; q < TQ; q++) x[s][q] = position(item[s]->record->x[q]);
      pw_pub(item[s]->record, (GF_*)&words[s * T.G.npub]);
      base[0][s] = u64(&words[s * T.G.npub]); base[1][s] = u64(x[s]) - T.xAt; base[2][s] = u64(item[s]->body) - T.bodyAt;
    }
    for (auto& h : T.G.h) switch (h.t) {
      case 0: {
        V p = _mm512_add_epi64(vload(base[h.a >= T.bodyAt ? 2 : h.a >= T.xAt]), _mm512_set1_epi64(h.a)), x = _mm512_i64gather_epi64(p, 0, 1);
        if (h.c < 8) x = _mm512_and_si512(x, _mm512_set1_epi64((1ULL << 8 * h.c) - 1));
        lane[h.d] = xor2(x, at(h.b)); break;
      }
      case 1: lane[h.d] = xor3(_mm512_set1_epi64(h.c), at(h.a), at(h.b)); break;
      case 2: {
        V a[25], t[25], *l = &lane[50 * h.d]; UNROLL for (int i = 0; i < 25; i++) a[i] = l[2 * i];
        keccak8(a, t); UNROLL for (int i = 0; i < 25; i++) l[2 * i + 1] = a[i];
        theta(h.d, t); break;
      }
      case 3: {
        __mmask8 m = 0; for (int s = 0; s < 8; s++) m |= ((((const u8*)base[1][s])[h.a + h.c / 8] >> h.c % 8) & 1) << s;
        for (int i = 0; i < 8; i++) { V a = lane[h.d + 2 * i], b = lane[h.b + 2 * i]; lane[h.d + 2 * i] = _mm512_mask_blend_epi64(m, a, b); lane[h.b + 2 * i] = _mm512_mask_blend_epi64(m, b, a); }
      }
    }
  }
  /// A view in the eight slots; slot s goes to out[s * stride].
  void view(const Wire& q, F* out, size_t stride) const {
    V lo = xor2(at(q.ln[0]), at(q.ln[1])), hi = xor2(at(q.ln[2]), at(q.ln[3])); alignas(64) u8 x[128];
    vstore(x, _mm512_permutex2var_epi64(lo, _mm512_set_epi64(11, 3, 10, 2, 9, 1, 8, 0), hi));
    vstore(x + 64, _mm512_permutex2var_epi64(lo, _mm512_set_epi64(15, 7, 14, 6, 13, 5, 12, 4), hi));
    if (!q.map) { UNROLL for (int s = 0; s < 8; s++) out[s * stride] = F::load(x + 16 * s); return; }
    const Map& m = maps.m[q.map];
    if (m.n == 2) { const u8 *a = x + m.at[0], *b = x + m.at[1]; UNROLL for (int s = 0; s < 8; s++) out[s * stride] = m.table[0][a[16 * s]] + m.table[1][b[16 * s]]; }
    else UNROLL for (int s = 0; s < 8; s++) out[s * stride] = m(x + 16 * s);
  }
  /// The wires of a cone: wire number n in slot s is value[8 n + s].
  void evaluate(const Cone& c) {
    auto& G = T.G;
    for (size_t n = 0; n < c.wire.size(); n++) {
      auto& q = G.w[c.wire[n]]; F* o = &value[8 * n];
      if (q.t == VIEW) { view(q, o, 1); continue; }
      if (q.t == WORD) { for (int s = 0; s < 8; s++) o[s] = words[s * G.npub + q.k]; continue; }
      F4 a = spread4(toF(G.kc[q.k])), b = a;
      for (u32 j = 0; j < q.nx; j++) { F* x = &value[8 * c.number[G.X[q.x0 + j]]]; a = add4(a, load4(x)); b = add4(b, load4(x + 4)); }
      if (q.nl + q.np) {
        Sum4 s, t;
        for (u32 j = 0; j < q.nl; j++) { F* x = &value[8 * c.number[G.L[q.l0 + j].w]]; F4 k = spread4(toF(G.kc[G.L[q.l0 + j].c])); s.add(load4(x), k); t.add(load4(x + 4), k); }
        for (u32 j = 0; j < q.np; j++) { F *x = &value[8 * c.number[G.P[q.p0 + j].u]], *y = &value[8 * c.number[G.P[q.p0 + j].v]]; s.add(load4(x), load4(y)); t.add(load4(x + 4), load4(y + 4)); }
        a = add4(a, s.lanes()); b = add4(b, t.lanes());
      }
      store4(o, a); store4(o + 4, b);
    }
  }
};
/// The column words of one record, and in set A its modulus words.
struct ColumnWords {
  const Map& m; Big<u16> small; Big<F> common;
  ColumnWords(const Type& T, const Map& m) : m(m), small(WORDS * T.column.a.size()), common(64 * 32) {}
#if defined SET_BASE
  enum { WORDS = 1 };
  void load(const Rec* r) { pw_big(r, (GF_*)common.p, small.p); }
  F operator()(u32 key) const { u16 x = small[key]; return common[(key >> (6 + QBITS) << 6) + (key & 63)] + m.table[0][x & 255] + m.table[1][x >> 8]; }
  F modulus(u32) const { return 0; }
#elif defined SET_A
  enum { WORDS = 2 };
  void load(const Rec* r) { pw_big(r, (Ent*)small.p); }
  F operator()(u32 key) const { u16 x = ((Ent*)small.p)[key >> 6].R[key & 63]; return m.table[0][x & 255] + m.table[1][x >> 8]; }
  F modulus(u32 key) const { return toF(((Ent*)small.p)[key >> 3].W[key & 7]); }
#else
  enum { WORDS = 3 };
  void load(const Rec* r) { pw_big(r, small.p); }
  F operator()(u32 key) const { return m((const u8*)&small[3 * key]); }
  F modulus(u32) const { return 0; }
#endif
};
/// The message words, sum_q nu_q X_k(x_q) for k < 2^14. The low bits of k are expanded point by point, and the high ones by cosets of 2^low points.
/// out and work have 2^14 and 2^16 entries.
inline void messageWords(const Rec* r, const F* nu, F* out, F* work) {
#ifdef SET_A
  return pw_msgw(r, (const GF_*)nu, (GF_*)out);   // its points lie in drawn strata
#endif
  const int low = std::max(9, 16 - QBITS), high = 14 - low; const size_t w = 1 << low; std::vector<bool> seen(65536 / w); F t[1024];
  for (int q = 0; q < TQ; q++) {
    size_t c = r->x[q] >> low; F* u = seen[c] ? t : work + w * c;
    u[0] = nu[q]; for (int b = 0; b < low; b++) scale(u + (1 << b), u, toF(pw_phib(pw_wb[r->x[q] >> b])), 1 << b);
    if (seen[c]) for (size_t i = 0; i < w; i += 4) store4(work + w * c + i, add4(load4(work + w * c + i), load4(t + i)));
    seen[c] = true;
  }
  for (size_t c = 0; c < seen.size(); c++) if (!seen[c]) std::fill(work + w * c, work + w * (c + 1), F());
  // After step b, block (p << (b + 1)) + j holds the sum over the cosets c with c >> (b + 1) = p, for the low b + 1 high bits j of k.
  for (int b = 0; b < high; b++) for (int p = 0; p < 1 << (15 - low - b); p++) {
    F4 c = spread4(toF(pw_phib(pw_wb[2 * p]))); F *x = work + (w << b) * 2 * p, *y = x + (w << b);
    for (size_t i = 0; i < w << b; i += 4) { F4 s = add4(load4(x + i), load4(y + i)); store4(x + i, s); store4(y + i, add4(load4(y + i), mul4(s, c))); }
  }
  for (size_t i = 0; i < 16384; i += 4) store4(out + i, xor3(add4(load4(work + i), load4(work + 16384 + i)), load4(work + 32768 + i), load4(work + 49152 + i)));
}
}
