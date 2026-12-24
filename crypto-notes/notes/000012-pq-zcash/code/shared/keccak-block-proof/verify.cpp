// verify.cpp: the verifier of steps 1 to 6.
#include <atomic>
#include "type.h"
#include SET_DERIVE
namespace block {
const Entry* entryFor(const LevelList& levels, const List& list) { for (auto& e : levels) if (Layout(e, list.counts()).units <= e.units) return &e; return nullptr; }
Digest firstState(const LevelList& levels, const List& list) {
  std::vector<u32> w = {u32(levels.size())};
  for (auto& e : levels) {
    w.insert(w.end(), {u32(e.kind), u32(e.lambda), u32(e.a), u32(e.b), u32(e.units), u32(e.list), u32(e.levels.size())});
    for (auto& l : e.levels) { w.push_back(l.size()); w.insert(w.end(), l.begin(), l.end()); }
  }
  w.push_back(list.parts.size()); for (auto& p : list.parts) w.push_back(p.second.size());
  w.push_back(4 * w.size());
  std::vector<Digest> d = {bytesDigest(11, (const u8*)w.data(), 4 * w.size())};
  for (auto& p : list.parts) d.push_back(p.first->id);
  for (auto& p : list.parts) for (auto& x : p.second) { d.emplace_back(); memcpy(d.back().data(), x.record->item, 32); }
  return treeDigest(12, d);
}
namespace {
struct Verifier {
  const Entry& e; Reader& tr; F v;
  F coin(int d) { return tr.round(e.grind(d), 1)[0]; }
  void sumRound(F& y) { Vec h = tr.words(2); y = coin(2); v = h[0] + y * (v + h[1] + y * h[1]); }
  void eqRound(F& r) { Vec h = tr.words(2); F y = coin(2); v = v + r * (h[0] + h[1]) + y * (h[0] + y * h[1]); r = y; }
  Closing close(int bits, bool four) {
    int keep = four ? 4 : 1; Closing c;
    for (int i = bits - lg(keep); i--;) { Vec h = tr.words(2); F y = coin(2); v = h[0] + y * (v + y * h[1]); c.y.push_back(y); c.pi *= y; }
    c.alpha = tr.words(keep); c.gamma = tr.round(e.grind(1), keep);
    for (int i = 0; i < keep; i++) v += c.alpha[i] * c.gamma[i];
    return c;
  }
};
/// The sum of o[view] times e[at]
F gather(const std::vector<u32>& view, const std::vector<u32>& at, const F* o, const F* e) {
#ifdef BLOCK_PORTABLE
  __m128i l = {}, m = {}, h = {};
  for (size_t i = 0; i < view.size(); i++) {
    __m128i x = o[view[i]].v, y = e[at[i]].v;
    l ^= _mm_clmulepi64_si128(x, y, 0); h ^= _mm_clmulepi64_si128(x, y, 0x11); m ^= _mm_clmulepi64_si128(x, y, 1) ^ _mm_clmulepi64_si128(x, y, 0x10);
  }
  return Sum4::one(l, m, h);
#endif
  Sum4 s; size_t n = view.size(), i = 0; const u32 *a = view.data(), *b = at.data();
  auto four = [](const F* p, const u32* x) {
    F4 t = _mm512_castsi128_si512(p[x[0]].v); t = _mm512_inserti32x4(t, p[x[1]].v, 1); t = _mm512_inserti32x4(t, p[x[2]].v, 2); return _mm512_inserti32x4(t, p[x[3]].v, 3); };
  for (; i + 4 <= n; i += 4) s.add(four(o, a + i), four(e, b + i));
  F t = s.total(); for (; i < n; i++) t += o[a[i]] * e[b[i]];
  return t;
}
/// The sum over the slots of eq(r, i) times the weighted public words of slot i.
F publicWords(const Part& p, const std::vector<Item>& items, const Weights& W, const Vec& r, const Vec& y, F factor) {
  const Type& T = *p.T; int bits = y.size(); auto coin = [&](int b) { return b < bits ? y[bits - 1 - b] : F(1); };
  Vec w(T.G.npub), fs, fq, fb(40), c(bits + 5), one(bits + 5, F(1));
  for (u32 x : T.words) w[T.G.w[x].k] += W.o[x];
  for (int b = 0; b < bits + 5; b++) c[b] = coin(b);
  fs = tens(&c[0], &one[0], 1, 6); Vec t = tens(&c[6 + QBITS], &one[0], 1, 5); std::copy(t.begin(), t.end(), fb.begin());
  F high = factor, msg = factor;
  for (int b = 0; b < 5; b++) fb[32 + b] = c[6 + QBITS + b];
  for (int b = 11 + QBITS; b < bits; b++) high *= c[b];
  for (int b = MESSAGE_BITS; b < bits; b++) if (!((T.message.at >> b) & 1)) msg *= c[b];
  fq = tens(&c[6], &one[0], high, QBITS);
  for (int q = 0; q < 1 << QBITS; q++) fq[q] = q < TQ ? fq[q] * W.row[q] : F();
  Vec nu = W.nu(msg);
#ifdef SET_A
  Vec ma = tens(&c[0], &one[0], 1, 3), mq = tens(&c[3], &one[0], factor, 6), mb = tens(&c[9], &one[0], 1, bits - 9);
  for (int q = 0; q < 64; q++) mq[q] = q < TQ ? mq[q] * W.row[TQ + q] : F();
  mb.erase(mb.begin(), mb.begin() + (T.modulus.at >> 9)); mb.resize(32);
#endif
  Vec eq = eqt(r.data(), 1, r.size()); for (u32 i = p.records; i < p.slots; i++) eq[p.records - 1] += eq[i];
  Vec part(p.records); setExtra(W.extra);
  auto g = [](const Vec& a) { return (const GF_*)a.data(); };
#ifdef SET_A
  const Tops* tops = (const Tops*)items[0].tops; std::unique_ptr<GF_, void (*)(void*)> fold(tops ? rec_fold(tops, g(w)) : nullptr, free); std::atomic<int> bad{0};
#endif
  parallel(p.records, [&](size_t i) {
    const Rec* x = items[i].record;
#ifdef SET_A
    GF_ s; if (tops) bad += (items[i].tops != tops) | pw_mods_lean((Rec*)x, g(mb), g(mq), g(ma), &s); else s = pw_mods(x, g(mb), g(mq), g(ma));
    part[i] = toF(s); if (tops) part[i] += toF(rec_dot(x, tops, fold.get()));
#endif
    part[i] += toF(pw_dot(x, g(w))) + toF(pw_cols(x, g(fb), g(fq), g(fs))) + toF(pw_msg(x, g(nu), g(c)));
  });
#ifdef SET_A
  need(!bad);
#endif
  return dot(part.data(), eq.data(), p.records);
}
}

bool verify(const LevelList& levels, const List& list, const u8* proof, size_t n, u8* last) try {
  size_t M = list.parts.size();
  need(M >= 1 && M <= 8);
  for (auto& p : list.parts) {
    need(!p.second.empty());
    for (auto& x : p.second) need(u32(x.record->beta) == p.first->G.beta);
    for (auto& q : list.parts) need(&p == &q || p.first->id != q.first->id);
  }
  need(entryFor(levels, list)); const Entry& e = *entryFor(levels, list); Layout L(e, list.counts());
  Reader tr(firstState(levels, list), proof, n, e.codedNonces()); auto opening = e.kind == ONE_ROW ? oneRowVerifier(e, L.units) : listsVerifier(e, L.units);
  opening->commit(tr);
  Verifier V{e, tr}; Vec A, B;
  std::vector<Weights> W; std::vector<Vec> r(M), rc(M), u(M); Vec vIn(M), vOut(M);
  for (size_t t = 0; t < M; t++) {   // steps 1 to 3
    const Part& p = L.parts[t]; const Type& T = *p.T;
    Vec c = tr.round(e.grind(p.slotBits + T.rowBits + EXTRA), p.slotBits + T.rowBits + EXTRA); r[t].assign(c.begin(), c.begin() + p.slotBits);
    W.emplace_back(T, &c[p.slotBits]); Weights& w = W.back(); V.v = 0; Vec y; F factor;
    for (int d = 3; d >= 1; d--) {
      w.expand(d); for (F& x : r[t]) V.eqRound(x);
      Closing k = V.close(T.level[d].bits, e.fourTermClosing() && d > 1); y = k.y; factor = w.scale * k.alpha[0]; w.close(d, k);
    }
    w.expand(0);
    V.v += w.one * below(r[t], p.slots) + publicWords(p, list.parts[t].second, w, r[t], y, factor);
    vIn[t] = tr.words(1)[0]; V.v += vIn[t];
    rc[t].resize(T.callBits); for (F& x : rc[t]) V.sumRound(x);
    Vec em = eqt(rc[t].data(), 1, T.callBits); u[t].resize(1600);
    for (auto& x : T.outReads) { F s = gather(x.view, x.at, w.o.data(), em.data()); for (int z = 0; z < 64; z++) u[t][64 * x.lane + z] += s * w.image(x.map, 64 * x.half + z); }
    vOut[t] = V.v;
  }
  Vec rho, U;   // step 4
  if (M == 1) rho = Layout::site(L.parts[0], r[0], rc[0]), U = u[0];
  else {
    F mu = V.coin(M), m = 1; Vec mus, xi(11); V.v = 0;
    for (size_t t = 0; t < M; t++) { mus.push_back(m *= mu); V.v += m * vOut[t]; }
    for (int b = 11; b--;) V.sumRound(xi[b]);
    rho.resize(L.siteBits); for (F& x : rho) V.sumRound(x);
    U = eqt(xi.data(), 1, 11); F omega;
    for (size_t t = 0; t < M; t++) {
      Vec s = Layout::site(L.parts[t], r[t], rc[t]); F c = mus[t] * dot(u[t].data(), U.data(), 1600) * L.prefixPart(L.parts[t], rho);
      for (size_t b = 0; b < s.size(); b++) c *= s[b] + rho[b] + 1;
      omega += c;
    }
    U.resize(1600); scale(U.data(), U.data(), omega, 1600);
  }
  for (int k = 12; k--;) {   // step 5
    F live; for (auto& p : L.parts) live += L.prefixPart(p, rho) * below(Layout::slotPart(p, rho), p.slots) * below(Layout::callPart(p, rho), p.T->calls);
    V.v += laneDot(U.data(), RC[k]) * live;
    for (F& x : rho) V.eqRound(x);
    Closing c = V.close(10, e.fourTermClosing()); closingWeights(c.y, c.alpha, c.gamma, A, B); U = Chi::pullBack(U, A, B, c.pi);
  }
  F mu = V.coin(M), m = 1; Vec mus; std::vector<Vec> em(M); int placeBits = e.b;   // step 6
  for (size_t t = 0; t < M; t++) {
    const Part& p = L.parts[t]; const Type& T = *p.T; mus.push_back(m *= mu); V.v += m * vIn[t];
    Vec c = Layout::callPart(p, rho); em[t] = eqt(c.data(), L.prefixPart(p, rho), T.callBits); F k;
    for (int l = 0; l < 25; l++) {   // constant lanes, by value
      std::map<u64, F> by; for (size_t j = 0; j < T.constCall[l].size(); j++) by[T.constValue[l][j]] += em[t][T.constCall[l][j]];
      for (auto& x : by) k += x.second * laneDot(&U[64 * l], x.first);
    }
    V.v += k * below(Layout::slotPart(p, rho), p.slots); placeBits = std::max(placeBits, lg(T.places));
  }
  Vec xi(6 + placeBits); for (size_t b = 12; b < xi.size(); b++) V.sumRound(xi[b]);
  for (int b = 12; b--;) V.sumRound(xi[b]);
  Claim claim; claim.v = V.v; Vec ez = eqt(xi.data(), 1, 6), ep = eqt(&xi[6], 1, placeBits), eh = eqt(&xi[6 + e.b], 1, placeBits - e.b);
  for (size_t t = 0; t < M; t++) {
    const Part& p = L.parts[t]; const Type& T = *p.T; F c[2];
    for (auto& x : T.inReads) { F s; for (int z = 0; z < 64; z++) s += ez[z] * W[t].image(x.map, 64 * x.half + z); c[0] += s * gather(x.view, x.at, W[t].o.data(), ep.data()); }
    c[0] *= mus[t];
    for (int l = 0; l < 25; l++) c[1] += dot(&U[64 * l], ez.data(), 64) * gather(T.byLane[l][0], T.byLane[l][1], em[t].data(), ep.data());
    for (int j = 0; j < 2; j++) claim.terms.push_back(term(e, L, p, j ? Layout::slotPart(p, rho) : r[t], xi, eh, c[j]));
  }
  opening->open(tr, claim); auto state = tr.finish(); if (last) memcpy(last, state.data(), 32);
  return true;
} catch (const Refused&) { return false; }
}
