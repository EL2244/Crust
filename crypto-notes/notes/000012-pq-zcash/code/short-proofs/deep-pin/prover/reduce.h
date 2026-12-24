// reduce.h: parameters, the two transcripts, and the rounds that both arguments share (zerocheck, evaluations, descent).
#pragma once
#include <chrono>
#include "encode.h"
#include "relation.h"
inline double cpu() { timespec t; clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &t); return t.tv_sec + 1e-9 * t.tv_nsec; }

struct Params { bool pin; int nu, H, L, eta, D, k1, k2, t, e, q, last, cap;  // last: grinding in hundredths of a bit; cap: a limit for tests
  int k, r, kap, N; vec<int> fac; vec<Grind> g; std::string id;
  void finish() { k = k1 * k2; kap = D * L; r = (((size_t)1 << nu) + k * L - 1) / (k * L); N = k + e - 1;
    assert(H <= L && q < k && e < k);
    for (int x = kap, p = 2; x > 1; p++) while (x % p == 0) fac.push_back(p), x /= p;
    auto add = [&](double err, bool always = false) { int c = 100 * std::max(0, (int)ceil(128.5 + err)); c = std::min(c, cap); g.push_back({c, c > 0 || always}); };
    g.push_back({0, false}); add(log2(nu) - kap); for (int i = 0; i < nu; i++) add(1 - kap); for (size_t i = 0; i <= fac.size(); i++) add(-kap);
    if (pin) add(log2(2 * k1 - 3 + D) - kap, true), g.push_back({0, false});
    g.push_back({std::min(last, cap), true});
    for (int x : {(int)pin, nu, H, L, eta, D, k1, k2, t, e, q, last, cap}) id += std::to_string(x) + ","; }
  Digest key(const char* tag, int i) const { return derive(id + tag + std::to_string(i)); }
  int nonce_bits() const { int s = 0; for (auto& x : g) s += x.bits(); return s; }
  size_t formula_bits(int sib) const { size_t a = 2 * nu + 2; for (int f : fac) a += f - 1;  // the size formulas of the two pages
    if (pin) return L * (t + (2 * k1 - 1 - D) + D * (k2 - 1) + eta * (k - 1 - q)) + q * (r * L + H) + 256 * sib + kap * a + nonce_bits();
    return eta * L * (N - q) + L * (2 * k - 1 - q - D) + q * r * L + 256 * (sib + 1) + kap * (a + 1) + nonce_bits(); }
};

inline int unground = -1;  // for tests: the round in which the prover takes a nonce that does not pass
// One round: the message goes in, the prover searches for a nonce or the verifier checks the given one, and the challenge comes out.
struct Transcript { const Params& P; bool prover, ok = true; int i = 0; vec<u64> nonce; vec<u8> head; Digest cv; double last_time = 0; u64 last_tries = 0;
  Transcript(const Params& p, const Digest& st, bool pr) : P(p), prover(pr), nonce(p.g.size(), 0) {
    if (P.pin) app(head, st); else cv = hash(P.key("init", 0), st.data(), 32); }
  static void app(vec<u8>& a, const Digest& d) { a.insert(a.end(), (const u8*)d.data(), (const u8*)d.data() + 32); }
  Digest commit(const BitW& m) const {
    if (!P.pin) return hash(P.key("message", i + 1), m.b.data(), m.b.size());
    size_t e = (size_t)P.r * P.L, n = 2; while (n * e < m.n) n *= 2;  // a tree over entries of rL bits
    Digest k = P.key("G", i + 1); vec<u8> pad = m.b; pad.resize((n * e + 7) / 8, 0); BitR in(pad); vec<Digest> a;
    for (size_t j = 0; j < n; j++) { vec<u32> v = in.syms(P.r); vec<u8> l = Encoder::leaf_of(v.data(), P.r); a.push_back(hash(k, l.data(), l.size())); }
    for (; n > 1; n /= 2) for (size_t j = 0; j < n / 2; j++) a[j] = hash2(k, a[2 * j], a[2 * j + 1]);
    return a[0]; }
  BitR expand(const Node& o, size_t bits) const {  // the challenge bits
    if (P.pin) return BitR(o.xof(32 + bits / 8 + 1), 256);
    Digest c = o.value(ROOT); return BitR(last_node(P.key("expand", 0), (const u8*)c.data(), 32).xof(bits / 8 + 1)); }
  template <class Ok> BitR round(const Digest& cm, size_t bits, Ok accept) { const Grind& g = P.g[i]; vec<u8> in; Digest k = P.key(P.pin ? "H" : "chain", i + 1);
    if (P.pin) app(head, cm), in = head, in.insert(in.end(), (u8*)nonce.data(), (u8*)(nonce.data() + i + 1));
    else app(in, cv), app(in, cm), in.insert(in.end(), (u8*)&nonce[i], (u8*)&nonce[i] + 8);
    if (prover && i == unground) { search(k, in, {0, true}, [&](const Node& o) { BitR c = expand(o, bits); return accept(c) && !g.pass(o.value(ROOT)); });
      memcpy(&nonce[i], &in[in.size() - 8], 8); }
    else if (prover) { double t = cpu(); ok &= search(k, in, g, [&](const Node& o) { BitR c = expand(o, bits); return accept(c); });
      memcpy(&nonce[i], &in[in.size() - 8], 8); last_time = cpu() - t; last_tries = g_tries; }
    Node o = last_node(k, in.data(), in.size()); cv = o.value(ROOT); if (!prover) ok &= g.pass(cv);
    i++; return expand(o, bits); }
  BitR round(const BitW& m, size_t bits) { return round(commit(m), bits, [](BitR&) { return true; }); }
  void write(BitW& o) const { for (size_t j = 0; j < nonce.size(); j++) o.put(nonce[j], P.g[j].bits()); }
  void read(BitR& in) { for (size_t j = 0; j < nonce.size(); j++) nonce[j] = in.get(P.g[j].bits()); }
};
inline void append(BitW& a, const BitW& b) { for (size_t i = 0; i < b.n; i += 8) a.put(b.b[i / 8], std::min<size_t>(8, b.n - i)); }
inline vec<u32> positions(BitR& c, const Params& P) { vec<u32> p(P.q); for (auto& x : p) x = c.get(P.H); return p; }

struct Claim { vec<K> B; K y, gamma, extra; };  // <B, Omega> = y; the polynomial test adds one more value and weight

// The coefficients of Y and Y^2 in one zerocheck round, over n pairs. val(g, j) is entry j of table g.
template <class F> void zero_round(size_t n, const K* tau, int nv, F val, K& c1, K& c2) { int lo = std::min(nv, 10);
  auto eq = [&](int a, int b) { vec<K> e{fl->one}; for (int i = a; i < b; i++) { size_t s = e.size(); e.resize(2 * s); for (size_t j = 0; j < s; j++) e[s + j] = e[j] * tau[i], e[j] += e[s + j]; } return e; };
  vec<K> el = eq(0, lo), eh = eq(lo, nv); c1 = c2 = K();
  for (size_t h = 0; h < eh.size(); h++) { KAcc s1, s2;
    for (size_t l = 0, j = h << lo; l < el.size(); l++, j++) { K a = val(0, 2 * j), b = val(1, 2 * j), da = a + val(0, 2 * j + 1), db = b + val(1, 2 * j + 1);
      KAcc x; x.mac(a, db); x.mac(b, da); s1.mac(el[l], x.get() + val(2, 2 * j) + val(2, 2 * j + 1)); s2.mac(el[l], da * db); }
    c1 += eh[h] * s1.get(); c2 += eh[h] * s2.get(); }
}

// Steps 3 to 5. The prover passes the witness and writes to out; the verifier reads from in. extra is the pole check's value.
inline Claim reduce(const Params& P, const Relation& R, const Digest& st, Transcript& T, const vec<K>& tau, Bits* w, const vec<K>* omega_arr,
                    const K* extra, BitW* out, BitR* in) { int nu = P.nu, kap = P.kap; vec<K> om; K cl;
  auto send = [&](vec<K> v, size_t n, size_t c) { BitW m; if (!w) v = in->els(n); for (K x : v) m.el(x); if (w) append(*out, m);
    BitR ch = T.round(m, c * kap); return std::make_pair(v, ch.els(c)); };
  Bits u[3] = {Bits(w ? (size_t)1 << nu : 0), Bits(w ? (size_t)1 << nu : 0), Bits(w ? (size_t)1 << nu : 0)}; if (w) R.run(*w, false, st, u);
  vec<K> tab[3], small{K(), fl->one};  // for four rounds an entry is read from 1, 2, 4 or 8 bits through a small table
  for (int i = 0; i < nu; i++) { K c1, c2; size_t n = (size_t)1 << (nu - 1 - i); int b = 1 << std::min(i, 3);
    auto bits = [&](int g, size_t j) { return small[u[g].w[j * b >> 6] >> (j * b & 63) & ((1 << b) - 1)]; };
    if (w) { if (i < 4) zero_round(n, &tau[i + 1], nu - 1 - i, bits, c1, c2); else zero_round(n, &tau[i + 1], nu - 1 - i, [&](int g, size_t j) { return tab[g][j]; }, c1, c2); }
    auto [v, ch] = send({c1, c2}, 2, 1); K x = ch[0]; om.push_back(x); cl = cl + tau[i] * (v[0] + v[1]) + (v[0] + v[1] * x) * x;
    if (!w) continue;
    if (i < 3) { vec<K> s(small.size() * small.size()); for (size_t j = 0; j < s.size(); j++) { K a = small[j % small.size()]; s[j] = a + x * (a + small[j / small.size()]); } small = s; }
    else for (int g = 0; g < 3; g++) { if (i == 3) tab[g].resize(n);
      for (size_t j = 0; j < n; j++) { K a = i == 3 ? bits(g, 2 * j) : tab[g][2 * j], c = i == 3 ? bits(g, 2 * j + 1) : tab[g][2 * j + 1]; tab[g][j] = a + x * (a + c); } } }
  auto [ys, beta] = send(w ? vec<K>{tab[0][0], tab[1][0]} : vec<K>{}, 2, 3);
  K y0 = beta[0] * ys[0] + beta[1] * ys[1] + beta[2] * (ys[0] * ys[1] + cl);
  vec<K> S(kap);  // S_m = <B_0^(m), Fr^m Omega>, from which every message of the descent follows
  if (w) { vec<K> bk(16 * 256);
    R.transpose(om, beta.data(), st, [&](size_t o, const vec<K>& v) { size_t io = o / kap; int b = o % kap;
      for (K x : v) { K p = fl->dual[b] * (*omega_arr)[io]; alignas(16) u8 y[16]; _mm_store_si128((__m128i*)y, p.v); for (int a = 0; a < 16; a++) bk[256 * a + y[a]] += x;
        if (++b == kap) b = 0, io++; } });
    for (int i = fl->sh; i < 128; i++) { K gsum, e((u128)1 << i); for (int y = 0; y < 256; y++) if (y >> (i & 7) & 1) gsum += bk[256 * (i / 8) + y];
      for (int m = 0; m < kap; m++, e = e * e) S[m] += gsum * e; } }
  vec<K> Dl{fl->one}; K lead = fl->one, rest; Claim C;  // the claim's value is lead * cl'_0 + rest
  for (size_t e = 0; e < P.fac.size(); e++) { int f = P.fac[e], d = Dl.size(), last = extra && e + 1 == P.fac.size(); vec<K> v;
    if (w) { for (int l = 1; l < f; l++) { K s; for (int j = 0; j < d; j++) { K a; for (int m = 0; m < kap; m += d * f) a += S[m + l * d + j];
        s += fl->frob(Dl[j], -l * d) * fl->frob(a, -l * d - j); } v.push_back(s); }
      if (last) v.push_back(*extra); }
    auto [y, b] = send(v, f - 1 + last, f + last);
    for (int l = 1; l < f; l++) rest += fl->frob(y[l - 1], l * d);
    rest = rest * b[0]; lead = lead * b[0]; for (int l = 1; l < f; l++) rest += b[l] * y[l - 1];
    vec<K> n(d * f); for (int l = 0; l < f; l++) for (int j = 0; j < d; j++) n[j + l * d] = b[l] * fl->frob(Dl[j], -l * d); Dl = n;
    if (last) C.extra = y[f - 1], C.gamma = b[f]; }
  vec<K> col(128); for (int i = fl->sh; i < 128; i++) { K x((u128)1 << i); for (int m = 0; m < kap; m++, x = x * x) col[i] += Dl[(kap - m) % kap] * x; }
  auto* th = new LinMap; th->make(col.data()); C.B.assign(R.W / kap, K());
  K off = R.transpose(om, beta.data(), st, [&](size_t o, const vec<K>& v) { size_t io = o / kap; int b = o % kap; KAcc a;
    for (K x : v) { a.mac(fl->dual[b], (*th)(x)); if (++b == kap) C.B[io++] += a.get(), a = KAcc(), b = 0; }
    if (b) C.B[io] += a.get(); });
  delete th; C.y = lead * (y0 + off) + rest; return C;
}
inline vec<u32> coords_of(const vec<K>& a) { vec<u32> s(a.size() * fl->D); for (size_t i = 0; i < a.size(); i++) fl->coords(a[i], &s[i * fl->D]); return s; }
inline u32 dot(const u32* a, const u32* b, size_t n) { __m128i s = _mm_setzero_si128();
  for (size_t i = 0; i < n; i++) s = _mm_xor_si128(s, _mm_clmulepi64_si128(_mm_cvtsi32_si128(a[i]), _mm_cvtsi32_si128(b[i]), 0)); return fl->red(_mm_cvtsi128_si64(s)); }
struct Stats { double tree = 0, total = 0, last = 0; u64 tries = 0; int sib = 0; size_t bits = 0; };
struct Witness { Bits w; vec<u32> sym; vec<K> arr;
  Witness(const Params& P, Bits b) : w(std::move(b)), sym((size_t)P.r * P.k), arr(sym.size() / P.D) {
    for (size_t i = 0; i < sym.size(); i++) sym[i] = w.get(i * P.L, P.L);
    for (size_t i = 0; i < arr.size(); i++) arr[i] = fl->from_coords(&sym[i * P.D]); } };
inline void write_columns(BitW& o, const vec<u32>& f, const Params& P, const vec<u32>& pos) {
  for (u32 x : pos) { vec<u32> pw(P.k); pw[0] = 1; for (int j = 1; j < P.k; j++) pw[j] = fl->mul(pw[j - 1], x); for (int i = 0; i < P.r; i++) o.sym(dot(&f[(size_t)i * P.k], pw.data(), P.k)); } }
