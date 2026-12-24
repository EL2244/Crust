// fold.h: the weighted sum of a record's words, for weights that all records of a stacked class share, without listing the words.
#pragma once
#include "approval.h"
namespace pv {
/// With PLAIN set, stacked classes list their words, as they do if the weights have no product form.
static const bool PLAIN = getenv("PLAIN");
/// Writes w_(stride q + j) as a_q b_j, for q < rows and j < n; false if that is not possible.
inline bool rankOne(const F* w, size_t stride, size_t rows, size_t n, V& a, V& b) {
  a.assign(rows, ZERO); b.assign(n, ZERO);
  for (size_t q = 0; q < rows; q++) for (size_t j = 0; j < n; j++) if (!w[stride * q + j].zero()) {
    b.assign(w + stride * q, w + stride * q + n); F i = inv(b[j]);
    for (size_t u = 0; u < rows; u++) { a[u] = w[stride * u + j] * i; for (size_t k = 0; k < n; k++) if (a[u] * b[k] != w[stride * u + k]) return false; }
    return true;
  }
  return true;
}
/// The value at x of sum a_j X_j, j < n, by folding from the top.
inline F atX(V a, F x) {
  int l = lg(a.size()); F s[24]; for (int b = 0; b < l; b++, x = sq(x) + x) s[b] = x;
  for (size_t n = a.size(); l--;) { size_t h = size_t(1) << l; By y(s[l]); for (size_t i = h; i < n; i++) a[i - h] += y(a[i]); n = h; }
  return a[0];
}
/// A polynomial of degree below 2^n, to be read at points WT[p], p < count 2^n. The transform stops at blocks of 2^stop, which a reading folds.
struct Spread {
  V a; int stop = 0;
  Spread() {}
  Spread(V c, int n, u32 count, int stop) : a(size_t(count) << n), stop(stop) {
    c.resize(size_t(1) << n);
    for (u32 k = 0; k < count; k++) { copy(c.begin(), c.end(), &a[size_t(k) << n]); fft(&a[size_t(k) << n], n, k, stop); }
  }
  F operator()(u32 p) const {
    if (!stop) return a[p];
    F t[512]; const F* x = &a[p >> stop << stop];
    for (int k = stop; k--; x = t) { By s = BY[p >> k]; for (int i = 0; i < 1 << k; i++) t[i] = x[i] + s(x[i + (1 << k)]); }
    return t[0];
  }
};
/// A polynomial on powers whose coefficients are, on most aligned blocks, products of fixed ratios. Such a block is a product of binomials.
struct Blocks {
  struct Node { int k; F c; int lo, hi; };   // a block of 2^k: c times the binomials if lo = hi = -1, else lo + x^(2^(k - 1)) hi; -2 is an empty half
  vector<Node> nodes; F y[16]; int n = 0, root = -2;
  Blocks() {}
  explicit Blocks(V c) {
    n = lg(c.size()); c.resize(size_t(1) << n); V ci = invAll(c);
    for (int b = 0; b < n; b++) {   // the most common ratio
      map<pair<u64, u64>, int> seen; int best = 0;
      for (size_t i = 0; i < c.size(); i++) if (!(i >> b & 1) && !c[i].zero()) { F r = c[i + (1 << b)] * ci[i]; int k = ++seen[{r.lo(), r.hi()}]; if (k > best) best = k, y[b] = r; }
    }
    V t = pwt(y, ONE, n);
    function<int(size_t, int)> go = [&](size_t o, int k) {
      bool zero = true, pure = true;
      for (size_t i = 0; i < size_t(1) << k; i++) zero &= c[o + i].zero(), pure &= c[o + i] == c[o] * t[i];
      if (zero) return -2;
      if (pure) nodes.push_back({k, c[o], -1, -1}); else { int a = go(o, k - 1), b = go(o + (size_t(1) << (k - 1)), k - 1); nodes.push_back({k, ZERO, a, b}); }
      return int(nodes.size()) - 1;
    };
    root = go(0, n);
  }
  /// The values at the m points x; nodes come after their halves.
  V at(const F* x, size_t m) const {
    if (root < 0) return V(m);
    vector<V> sqr(n + 1, V(x, x + m)), pre(n + 1, V(m, ONE)), val(nodes.size()); int top = 0;
    for (auto& z : nodes) if (z.lo == -1) top = max(top, z.k);
    for (int b = 0; b < n; b++) for (size_t i = 0; i < m; i++) sqr[b + 1][i] = sq(sqr[b][i]);
    for (int b = 0; b < top; b++) for (size_t i = 0; i < m; i++) pre[b + 1][i] = pre[b][i] * (ONE + y[b] * sqr[b][i]);
    for (size_t j = 0; j < nodes.size(); j++) {
      auto& z = nodes[j]; V& o = val[j];
      if (z.lo == -1) { o.resize(m); for (size_t i = 0; i < m; i++) o[i] = z.k ? z.c * pre[z.k][i] : z.c; continue; }
      if (z.hi < 0) { o.swap(val[z.lo]); continue; }
      o.swap(val[z.hi]); for (size_t i = 0; i < m; i++) o[i] *= sqr[z.k - 1][i];
      if (z.lo >= 0) for (size_t i = 0; i < m; i++) o[i] += val[z.lo][i];
    }
    return val[root];
  }
};
/// A polynomial on powers whose coefficients, in rows of 17, are mostly d_(2m) u + d_(2m + 1) v for fixed u (on 0 .. 8) and v (on 8 .. 16).
struct Rows17 {
  struct Row { F d[2]; Terms rest; }; vector<Row> rows; F u[17], v[17];
  Rows17(const V& c, const F* u_, const F* v_, const V& d) {
    copy(u_, u_ + 17, u); copy(v_, v_ + 17, v);
    for (size_t m = 0; 17 * m < c.size(); m++) {
      Row a{{d.at(2 * m), d.at(2 * m + 1)}, {}}, b;
      for (u32 r = 0; r < 17; r++) { F x = 17 * m + r < c.size() ? c[17 * m + r] : ZERO, y = x + a.d[0] * u[r] + a.d[1] * v[r]; if (!x.zero()) b.rest.push_back({r, x}); if (!y.zero()) a.rest.push_back({r, y}); }
      rows.push_back(a.rest.size() + 2 < b.rest.size() ? a : b);
    }
  }
  V at(const F* x, size_t n) const {
    V o(n);
    for (size_t i = 0; i < n; i++) {
      F p[18], s; p[0] = ONE; p[1] = x[i];
      for (int k = 2; k < 18; k++) p[k] = k % 2 ? p[k - 1] * p[1] : sq(p[k / 2]);
      F a = dot(u, p, 9), b = dot(v + 8, p + 8, 9);
      for (size_t m = rows.size(); m--;) { Acc z; z.add(s, p[17]); z.add(rows[m].d[0], a); z.add(rows[m].d[1], b); for (auto& t : rows[m].rest) z.add(t.second, p[t.first]); s = z.get(); }
      o[i] = s;
    }
    return o;
  }
};
/// GF(2^16) in the coordinates of the points WT, by logarithms.
struct Small {
  vector<u16> exp; vector<u32> log;
  Small() : exp(65535), log(65536) {
    unordered_map<u64, u16> at; for (u32 p = 0; p < 65536; p++) at[WT[p].lo() ^ WT[p].hi() * 0x9e3779b97f4a7c15] = p;
    u32 g = 1 << 15; auto primitive = [&] { for (u32 f : {3, 5, 17, 257}) if (pow(WT[g], 65535 / f) == ONE) return false; return true; };
    while (!primitive()) g++;
    F x = ONE; for (u32 k = 0; k < 65535; k++, x *= WT[g]) { exp[k] = at[x.lo() ^ x.hi() * 0x9e3779b97f4a7c15]; log[exp[k]] = k; }
  }
  /// o_j is the number of the point X_j(WT[p]), j < n <= 1024
  void X(u32 p, u32 n, u16* o) const {
    u32 l[1024], zero = 0; l[0] = 0;
    for (u32 h = 1, b = 0; h < n; h *= 2, b++) {
      u32 s = log[p >> b], m = min(h, n - h); if (!(p >> b)) zero |= h;
      for (u32 i = 0; i < m; i++) { u32 t = l[i] + s; l[h + i] = min(t, t - 65535); }
    }
    for (u32 j = 0; j < n; j++) o[j] = exp[l[j]];
    if (zero) for (u32 j = 0; j < n; j++) if (j & zero) o[j] = 0;
  }
};

struct GroupFold {
  const Tables& T; V nu, al, be, aq, bj, onAL, onCross, wideW[4]; vector<u32> wideI[4]; vector<Quad> onLocal;
  F onRC[4], onTops, B1; bool fast; Spread late; V quarter;   // quarter: the late weights are a lane's weight times one of four
  function<V(const V& a)> modulus;   // entry j is the sum over e >= 2 of a_j^(e + 1) times the weight of word e of a column
  map<const History*, vector<Quad>> tops;
  /// al weighs the words of kinds 2 and 4, be those of kind 5. A caller with few records gives the weights of the columns'
  /// words as two factors, and sets modulus.
  GroupFold(const Tables& T, const V& nu, V al_, V be_, const V* byColumn = 0, const V* bySlot = 0) : T(T), nu(nu), al(move(al_)), be(move(be_)), onAL(1664) {
    u32 N = 64 * T.NB; bool few = fast = byColumn; be.resize(7648);
    if (few) aq = *byColumn, bj = *bySlot;
    else { al.resize(T.PC() + 40 * N); if (!(fast = !PLAIN && rankOne(&al[T.PC()], N, 40, N, aq, bj))) return; }
    for (int n = 0; n < 1664; n++) onAL[n] = al[T.PAL() + (n + 64) % 1664];
    onLocal.resize(T.lp.size());
    for (size_t k = 0; k < T.lp.size(); k++) for (int r = 0; r < 4; r++) { Acc s; for (auto& z : T.lt[k][r]) s.add(onAL[z.first], z.second); onLocal[k][r] = s.get(); }
    for (auto& t : T.xt) { Acc s; for (auto& z : t) s.add(onAL.at(z.first), z.second); onCross.push_back(s.get()); }
    onTops = T.TN ? total(&onAL[65], T.TN - 1) : ZERO;
    for (int i = 0; i < 192; i++) for (int s = 0; s < 4; s++) if (RC[12 + 3 * s + i / 64] >> i % 64 & 1) onRC[s] += al[T.PRC() + i];
    V lanes;
    if (rankOne(be.data(), 4, 1752, 4, lanes, quarter)) late = Spread(lanes, 11, 8, few ? 6 : 0); else quarter.clear(), late = Spread(V(&be[0], &be[7008]), 13, 8, 0);
    for (int j = 0, i; j < 64; j++) for (int k = 16; k < 64; k++) if ((i = wideIndex(j, k)) >= 0) wideI[k / 16].push_back(i), wideW[k / 16].push_back(bj[j] * DUa[k % 16]);
    V Be(8 * T.NB); for (u32 j = 0; j < N; j++) Be[j / 8] += bj[j] * KA(j % 8);
    B1 = Be[1];
    if (few) return;
    Blocks best; int shift = 0;   // the blocks may be aligned at 0, 1 or 2; terms below 2 are taken out again
    for (int s = 0; s < 3; s++) { Blocks b(V(Be.begin() + s, Be.end())); if (!s || b.nodes.size() < best.nodes.size()) best = b, shift = s; }
    F d0 = shift ? ZERO : Be[0], d1 = shift > 1 ? ZERO : Be[1];
    modulus = [=](const V& a) {
      V R = best.at(a.data(), a.size());
      for (size_t j = 0; j < a.size(); j++) { F a2 = sq(a[j]); Acc z; z.add(R[j], shift == 0 ? a[j] : shift == 1 ? a2 : a2 * a[j]); z.add(d0, a[j]); z.add(d1, a2); R[j] = z.get(); }
      return R;
    };
  }
  V part(u32 o, u32 n) const { return V(&al[o], &al[o] + n); }
  F operator()(const Group& G) {
    if (!fast) { V w, w5; G.words(nu, w, w5); return dot(w.data(), al.data(), w.size()) + dot(w5.data(), be.data(), w5.size()); }
    return statement(G) + columns(G);
  }
  F statement(const Group& G) {
    Acc s; F t; const F* c = &G.c[64]; u32 e = G.x.e();
    for (int k = 0; k < 47; k++) s.add(al[k], k == 33 ? G.y0() : G.raw(k));
    for (int q = 0; q < 40; q++) { for (int b = 0; b < 10; b++) if (G.place[q] >> b & 1) t += al[47 + 10 * q + b]; t += al[447 + 25 * q + G.place[q] / 1024 - q]; }
    for (size_t i = 0; i < T.R.size(); i++) if (T.R[i].kind > 1 && T.R[i].idx < 113) s.add(G.right[i].second, al[1447 + T.R[i].idx]);
    t += atX(part(1560, 316), G.r0) + atX(part(1876, 156), G.r1) + atX(part(2032, T.NP3()), G.r2);
    for (int y = 0; y < 28; y++) s.add(G.WE[y], dot(c, &al[T.PW() + 4 * y], 4));
    for (size_t k = 0; k < T.xt.size(); k++) s.add(G.wx[k], onCross[k]);
    auto f = tops.find(G.x.hist);
    if (f == tops.end()) {
      f = tops.emplace(G.x.hist, vector<Quad>(G.x.hist->tops.size())).first; Quad pad = T.pad + T.empty;
      for (size_t i = 0; i < f->second.size(); i++) {
        auto& l = G.x.hist->tops[i]; size_t n = min<size_t>(l.size(), T.TN); Acc z[4]; F v = total(&onAL[64], n);
        for (size_t j = 0; j < n; j++) for (int r = 0; r < 4; r++) z[r].add(onAL[64 + j], l[j][r]);
        for (int r = 0; r < 4; r++) f->second[i][r] = z[r].get() + v * pad[r];
      }
    }
    F pads = total(G.uf.data(), T.K) * onTops + total(G.uf.data(), e) * onAL[64];
    for (int r = 0; r < 4; r++) {
      Acc z; z.add(pads, T.pad[r]);
      for (size_t k = 0; k < T.lp.size(); k++) z.add(G.wl[k], onLocal[k][r]);
      for (u32 i = 0; i < e; i++) z.add(G.uf[i], f->second[i][r]);
      s.add(c[r], z.get()); s.add(G.rw[r], onRC[r]);
    }
    t += atX(part(T.PT(), 1792), G.th); s.add(G.xi, atX(part(T.PU(), T.DL()), G.th));
    u32 k = 0;
    for (auto z : G.psi()) { u32 n = min(z.n, T.DL() - k); F h; for (u32 i = n; i--;) h = h * z.r + al[T.PS() + k + i]; s.add(h, z.z); k += n; }
    return t + s.get();
  }
  F columns(const Group& G) {
    static const Small small;
    // R is the polynomial that the weights of the slots put on the random modulus. QM and QR are the quotients of M Sh and R Sh by X_1024.
    V R = modulus(G.a);
    static V sh(1024), u(1024), QM(1024), QR(1024); static F four[641][4];
    for (int c = 0; c < 2; c++) {
      fill(sh.begin(), sh.begin() + 384, ZERO); copy(G.S.begin(), G.S.end(), &sh[384]); fft(sh.data(), 10, c);
      for (int k = 0; k < 2; k++) {
        const V& f = k ? R : G.M; V& Q = k ? QR : QM;
        copy(f.begin(), f.end(), u.begin()); fill(u.begin() + f.size(), u.end(), ZERO); fft(u.data(), 10, c);
        for (int i = 0; i < 1024; i++) u[i] *= sh[i];
        ifft(u.data(), 10, c);
        for (int i = 0; i < 641; i++) Q[i] = c ? Q[i] + u[i] : u[i];
      }
    }
    for (int j = 0; j < 641; j++) four[j][0] = G.M[j], four[j][1] = QM[j], four[j][2] = j < 640 ? R[j] : ZERO, four[j][3] = QR[j];
    V den(40), S(512); F val[40][6], m[40];
    for (int q = 0; q < 40; q++) {
      // The X_j(y) lie in GF(2^16): five polynomials are summed into buckets by pieces of 6, 5 and 5 bits of X_j(y).
      u16 X[641], mm; small.X(G.place[q], 641, X); __m256i bk[128][2]; F b5[128]; memset(bk, 0, sizeof bk);
      for (int j = 0; j < 641; j++) {
        __m256i a = _mm256_loadu_si256((__m256i*)four[j]), b = _mm256_loadu_si256((__m256i*)(four[j] + 2)), *x = bk[X[j] & 63], *y = bk[64 + (X[j] >> 6 & 31)], *z = bk[96 + (X[j] >> 11)];
        x[0] ^= a; x[1] ^= b; y[0] ^= a; y[1] ^= b; z[0] ^= a; z[1] ^= b;
        if (j < 640) { F c = be[7008 + j]; b5[X[j] & 63] += c; b5[64 + (X[j] >> 6 & 31)] += c; b5[96 + (X[j] >> 11)] += c; }
      }
      Acc s[5];
      for (int t = 15; t >= 0; t--) {
        int base = t < 6 ? 0 : t < 11 ? 64 : 96, h = 1 << (t - (t < 6 ? 0 : t < 11 ? 6 : 11)); __m256i a = {}, b = {}; F c;
        for (int i = base; i < base + h; i++) { a ^= bk[i + h][0]; b ^= bk[i + h][1]; bk[i][0] ^= bk[i + h][0]; bk[i][1] ^= bk[i + h][1]; c += b5[i + h]; b5[i] += b5[i + h]; }
        s[4].add(WC[t], c);
        s[0].add(WC[t], _mm256_castsi256_si128(a)); s[1].add(WC[t], _mm256_extracti128_si256(a, 1));
        s[2].add(WC[t], _mm256_castsi256_si128(b)); s[3].add(WC[t], _mm256_extracti128_si256(b, 1));
      }
      for (int k = 0; k < 5; k++) val[q][k] = s[k].get();
      if (quarter.empty()) val[q][5] = late(G.place[q]);
      else { Acc z; for (int i = 0; i < 4; i++) z.add(quarter[i], WT[X[i]]); val[q][5] = z.get() * late(G.place[q] >> 2); }
      if ((den[q] = val[q][0]).zero()) NO("vderive");
      mm = X[512]; for (int i = 0; i < 128; i++) mm ^= X[4 * i] & -G.top.bit(i);
      m[q] = WT[mm];
      F lo[256], hi[256];
      for (int b = 0; b < 8; b++) { F x = aq[q] * WC[b], y = aq[q] * WC[8 + b]; for (int i = 0; i < 1 << b; i++) lo[(1 << b) + i] = lo[i] + x, hi[(1 << b) + i] = hi[i] + y; }
      for (int n = 0; n < 512; n++) S[n] += lo[X[n] & 255] + hi[X[n] >> 8];
    }
    den = invAll(den); Acc s; F k = bj[8] + dot(&bj[64], G.aa.data(), T.nO);
    for (int q = 0; q < 40; q++) {
      F mb = m[q] * val[q][1] * den[q]; Acc z; z.add(m[q], k + val[q][3]); z.add(mb, B1 + val[q][2]);
      s.add(aq[q], z.get()); s.add(nu[q], val[q][5] + mb * val[q][4]);
    }
    F D[128], E[128], l[128], o[128], t, y[768]; byBits(G.cs.data(), &bj[64], G.cs.size(), D);
    for (int c = 0; c < 4; c++) {
      for (int i = 0; i < 128; i++) { E[i] = ZERO; for (int j = 0; j < 4; j++) if (BT[c] >> j & 1) E[i] += S[4 * i + j]; }
      Lin4 map(E); for (int b = 0; b < 128; b++) l[b] = map(G.IT[b]);
      shifted(G.Mu[c].data(), l, o); t += dot(D, o, 128);
      for (size_t i = 0; i < wideI[c].size(); i++) y[i] = G.wd[wideI[c][i]];
      if (c) { byBits(y, wideW[c].data(), wideI[c].size(), o); t += dot(l, o, 128); }
    }
    return t + s.get();
  }
};

struct ApprovalFold {
  const F* nu; V al, be, bq, cr, onSymbols; Spread late[5]; bool fast;
  ApprovalFold(const F* nu, V al_, V be_, bool few = false) : nu(nu), al(move(al_)), be(move(be_)), onSymbols(604) {
    al.resize(1404); be.resize(11520);
    if (!(fast = !PLAIN && rankOne(be.data(), 256, 37, 135, bq, cr))) return;
    for (int q = 0; q < 37; q++) { bq[q] *= nu[5 * q + 4]; for (int i = 0; i < 604; i++) onSymbols[i] += be[256 * q + i / 4] * nu[5 * q + i % 4]; }
    for (int e = 0; e < 5; e++) late[e] = Spread(V(&be[256 * (40 + e)], &be[256 * (40 + e)] + 101), 7, 9, few ? 4 : 0);
  }
  F operator()(const Approval& A) const {
    if (!fast) { V a2, a5; A.words(nu, a2, a5); return dot(a2.data(), al.data(), 1404) + dot(a5.data(), be.data(), 11520); }
    F t = dot(al.data(), A.head.data(), 16) + dot(&al[1200], A.rho.data(), 28) + dot(&al[1228], A.de.data(), 136) + dot(onSymbols.data(), A.gw.data(), 604);
    Acc s, z[32], n[4];
    for (int q = 0; q < 37; q++) {
      u32 j = A.J[q];
      for (int b = 0; b < 4; b++) if (j >> b & 1) t += al[16 + 4 * q + b];
      if (j / 16 - q < 28) t += al[164 + 28 * q + j / 16 - q];
      s.add(al[1364 + q], WT[(j + 32) / 32]);
      for (int e = 0; e < 5; e++) s.add(nu[5 * q + e], late[e](j + 32));
      for (int i = 0; i < 32; i++) z[i].add(bq[q], A.Zg[q][i]);
      for (int i = 0; i < 4; i++) n[i].add(bq[q], A.qn[4 * q + i]);
    }
    F y2 = A.T.Y1 + sy(0x21), k[16];
    for (int r = 0; r < 34; r++) k[conjugateOf(r)] += cr[34 + r] * A.ep(r);
    for (int i = 0; i < 32; i++) {
      Acc a, b;
      for (int r = 0; r < 34; r++) a.add(cr[r], A.gv[2 * (32 * r + i)]), b.add(cr[r], A.gv[2 * (32 * r + i) + 1]);
      for (int j = 0; j < 16; j++) b.add(k[j], A.T.fi[j](A.La[2112 + i]));
      s.add(z[i].get(), y2 * a.get() + b.get());
    }
    for (int i = 0; i < 4; i++) { Acc a; for (int r = 0; r < 67; r++) a.add(cr[68 + r], A.qw[4 * r + i]); s.add(a.get(), n[i].get()); }
    return t + s.get();
  }
};
}
