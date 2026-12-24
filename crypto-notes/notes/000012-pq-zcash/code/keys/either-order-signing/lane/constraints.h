// Runs the lane's text as constraints of the block proof: the batch verifier with the lane in place of its first draw.
// Include after builder.h, node_verifier.h and leaf_batch_verifier.h of shared/proof-node.
#pragma once
extern "C" {
#include "field8.h"
}
#pragma push_macro("R")
#undef R
#include "text.h"
#include "lane_file.h"
namespace sig {
struct Rows_ {
  typedef ::L V;
  typedef vector<V> LV;
  typedef vector<std::pair<V, V>> PV;
  static const bool native = false;
  Vf &vf;
  const char *skip = getenv("SKIP"); // control tests: a check to leave out, or "grinding" (too few bits) or "map" (two lanes swapped)
  u32 mcan, mphi, mp, mq;
  std::map<u128, u32> times;
  std::map<int, u32> frobs;
  // A product in K' comes from two in GF(2^128): modulo f(X) and, after the substitution phi of X + 1 for X, modulo f(X + 1).
  Rows_(Vf &vf) : vf(vf) {
    Im ph{1};
    for (int i = 1; i < 128; i++) ph[i] = ph[i - 1] ^ ph[i - 1] << 1;
    u128 di = fu(finv(uf(0x86 ^ apl(ph, 0x87))));
    auto c2 = [&](u128 y) { return kmul(0x81, kcan(apl(ph, mu(y, di)))); };
    mcan = mid([](int i) { return kcan((u128)1 << i); }), mphi = mid([&](int i) { return ph[i]; });
    mp = mid([&](int i) { return kcan((u128)1 << i) ^ c2(ph[i]); }), mq = mid([&](int i) { return c2((u128)1 << i); });
#ifndef HOOKS
    skip = 0;
#endif
  }
  u128 val(const V &) { return 0; }
  u128 forge(u128 x, const char *) { return x; }
  V con(u128 c) { return V(c); }
  V add(const V &a, const V &b) { return a + b; }
  V can(const V &a) { return ap(a, mcan); }
  V keep(const V &a) { return cm(a, 4); }
  V frob(const V &a, int j) {
    j = (j % 127 + 127) % 127;
    if (!frobs.count(j)) frobs[j] = mid([&](int i) { return kfrob(kcan((u128)1 << i), j); });
    return ap(a, frobs[j]);
  }
  V high(const V &a, int from) { return ap(a, mid([&](int i) { return (u128)(i >= from) << i; })); }
  V kdot(const PV &p) {
    PV x, y;
    V s;
    for (auto &[a, b] : p)
      if (a.k() || b.k()) {
        u128 c = kcan(a.k() ? a.kv() : b.kv());
        if (!times.count(c)) times[c] = mid([&](int i) { return kmul(c, kcan((u128)1 << i)); });
        s += ap(a.k() ? b : a, times[c]);
      } else x.push_back({a, b}), y.push_back({ap(a, mphi), ap(b, mphi)});
    if (x.empty()) return s;
    V u = ::dot(x), w = ::dot(y);
    return s + ap(u, mp) + ap(w, mq);
  }
  V bits(const V &a, const V *w, int off, int st, int n) { PV p; for (int i = 0; i < n; i++) p.push_back({::bit(a, off + st * i), w[i]}); return keep(::dot(p)); }
  LV halves(const PV &a, long n) {
    int k = a.size();
    if (k < 2) return {a[0].first, a[0].second};
    LV l = halves(PV(&a[0], &a[k / 2]), 1 << k / 2), h = halves(PV(&a[k / 2], &a[0] + k), 1 << k - k / 2), o;
    for (long i = 0; i < n; i++) o.push_back(kdot({{l[i % l.size()], h[i / l.size()]}}));
    return o;
  }
  LV tensor(const V *r, int k, long n) { PV a; for (int j = k; j--;) a.push_back({r[j] + V(1), r[j]}); return halves(a, n); }
  void zero(const V &a, const char *check) { if (!skip || strcmp(skip, check)) az(a); }
  template <class T> LV recv(long n, T) { return vf.rcv(n); }
  LV coins(int g, long n) { return vf.coins(g, n); }
  V coin(int g) { return vf.ch(skip && !strcmp(skip, "grinding") && g == 2 ? 0 : g); }
  void cross(Text<Rows_> &t, const V &th, const LV &P, const LV &r, const LV &ez, const LV &el, const LV &eh) {
    LV p = ::pw(th, 128), nb(256), lo, hi;
    auto lift = [&](const V &a, int k) { V x = k ? cm(can(a)) : a; PV q; for (int i = 0; i < 128 - k; i++) q.push_back({::bit(x, i), p[i]}); return ::dot(q); };
    V la = t.nu.back(), v;
    t.nu.pop_back();
    for (auto &x : r) t.rc.push_back(lift(x, 1));
    for (int i = P.size(); i--;) { V y = lift(P[i], 0); v = ::dot({{v, ::frob(th, 7)}}, y); }
    for (auto &x : ez) t.bit.push_back(lift(x, 1));
    for (auto &x : el) lo.push_back(lift(x, 1));
    for (auto &x : eh) hi.push_back(la * lift(x, 1));
    for (int i = 0; i < 256; i++) if (i % 16) nb[i] = cm(nb[i & i - 1 | i & 240] + t.bit[i / 16 * 4 + __builtin_ctz(i)]);
    auto held = t.A.held();
    LV e = ::eqt(&t.rc[t.L - SLOT_BITS], SLOT_BITS, SLOT_BITS == 6 ? 56 : 128);
    for (int i = 0; i < LAY[TOP].words; i++) t.word.push_back(hi[i / 64] * lo[i % 64]);
    PV last;
    for (auto &h : held) {
      PV s;
      LV u;
      for (size_t i = 0; i < h.words.size(); i++) { LV y; for (int k = 0; k < 16; k++) y.push_back(nb[16 * k + (h.words[i] >> 4 * k & 15)]); s.push_back({t.word[TOP_ROW * ROWS + h.first + i], ::sum(&y[0], 16)}); }
      for (int q : h.slots) u.push_back(e[q]);
      last.push_back({::dot(s), ::sum(&u[0], u.size())});
    }
    last.push_back({la, v});
    t.v0 = ::dot(last);
  }
};
struct LaneVerifier : Vk {
  LaneFile file;
  LaneVerifier(Fm &f, const char *program) : Vk(f, program), file(program, G, TOP) {}
  LV draw(::L &v) override {
    auto s = sec;
    sec = "lane";
    Rows_ b(*this);
    Text<Rows_> t(b, TOP, file.A, g + 3);
    t.run(NRB);
    for (int io = 0; io < 2; io++) for (int i = 0; i < TOP_ROW * ROWS; i++) if (u32 l = file.lane(io, i); l != NOL) XL[io].push_back({l, t.word[i]});
    if (b.skip && !strcmp(b.skip, "map")) std::swap(XL[0][0].first, XL[0][1].first);
    ZB = t.bit, v = t.v0, sec = s;
    t.rc.insert(t.rc.end(), t.nu.begin(), t.nu.end());
    return t.rc;
  }
};
} // namespace sig
#pragma pop_macro("R")
