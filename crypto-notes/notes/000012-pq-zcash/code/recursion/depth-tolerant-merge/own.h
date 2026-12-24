// The two sinks, and the own values of a node at its point r.
#pragma once
#include "weights.h"

struct Acc {  // a sum of products in K, reduced at the end
  U a[3] = {0, 0, 0};
  void add(const K& x, const K& y) {
    const u64 *p = x.a, *b = y.a, d1 = 2 * p[1], d2 = 2 * p[2];
    a[0] += (U)p[0] * b[0] + (U)d1 * b[2] + (U)d2 * b[1];
    a[1] += (U)p[0] * b[1] + (U)p[1] * b[0] + (U)d2 * b[2];
    a[2] += (U)p[0] * b[2] + (U)p[1] * b[1] + (U)p[2] * b[0];
  }
  void add(const K& x) {
    for (int c = 0; c < 3; c++) a[c] += x.a[c];
  }
  K get() const { return K(red(a[0]), red(a[1]), red(a[2])); }
};
static inline K signed_times(const K& w, const K& c) { return c == K(1) ? w : c == MINUS1 ? neg(w) : w * c; }
static K lagrange_one(const K& x, const K& xm, int i) {  // L_i(x), given x^m
  return ((xm - K(1)) * kinv(x - K(om[i]))).s(mu(om[i], inv_small(M)));
}
template <class S> void spread_wiring(S& s, const Program& pr, const KV& te, KV& sw) {
  sw.assign(pr.sites.size(), K());
  for (size_t e = 0; e < pr.wiring.size(); e++)
    for (auto& x : pr.wiring[e]) {
      int kind = x.first >> 20, i = x.first & 0xfffff;
      K w = signed_times(te[E_WIRE + e], x.second);
      if (kind == wSITE) sw[i] += w;
      else s.row(kind == wI ? rI : rWa + 2 * kind + i / M, i % M, w);
    }
  for (size_t i = 0; i < pr.sites.size(); i++) {
    auto& t = pr.sites[i];
    if (t.kind <= sFIX) s.site(t, sw[i]);
    if (t.kind == sRING) s.row(rLO + t.lane, t.off, sw[i]), s.row(rHI + t.lane, t.off + 1, sw[i]);
  }
}

struct Expand {  // weights as vectors
  const Powers& p;
  vector<KV> rows;
  std::map<int, KV> dense;                          // reading weights phi_k
  std::map<int, vector<std::pair<int, K>>> sparse;  // offsets and weights of geometric sites
  KV sw, Lk;
  K cst;
  Expand(const Powers& p_, int n) : p(p_), rows(n, KV(M)) {}
  K* phi(int id) {
    auto& v = dense[id];
    if (v.empty()) v.resize(M);
    return v.data();
  }
  void constant(const K& w) { cst += w; }
  void row(int id, int i, const K& w) { rows[id][i] += w; }
  void span(int id, int r0, int n, int st, const K& w) {
    for (int k = 0; k < n; k++) rows[id][r0 + st * k] += w;
  }
  void planes(int id, int r0, int n, K w, int bits = 1) {
    for (int k = 0; k < n; k++) {
      rows[id][r0 + k] += w;
      for (int b = 0; b < bits; b++) w += w;
    }
  }
  void message(int id, int r0, K w) {
    for (int k = 0; k < 4; k++, w *= p.xi[16]) rows[id][r0 + k] += w;
  }
  void window(int id, int a, const K& w) {
    for (int j = 1; j <= 4; j++) message(id, row_u(j, a + j - 1), w);
  }
  void coef(int id, int o, const K& w) { phi(id)[o] += w; }
  void run(int id, int o, int n, K w, int base, bool ext = false) {
    K *f = phi(id) + o, b = p.base(base);
    for (int k = 0; k < n; k++, w *= b)
      if (!ext) f[k] += w;
      else {
        u64 d1 = ad(w.a[1], w.a[1]), d2 = ad(w.a[2], w.a[2]);
        f[3 * k] += w, f[3 * k + 1] += K(d2, w.a[0], w.a[1]), f[3 * k + 2] += K(d1, d2, w.a[0]);
      }
  }
  const KV& kappa() {
    if (Lk.empty()) Lk = lagrange(p.c.kappa, M);
    return Lk;
  }
  void kappa_rows(int id, int r0, int n, const K& w) {
    for (int i = r0; i < r0 + n; i++) rows[id][i] += w * kappa()[i];
  }
  void gate_rows(int id, int k, const K& w) {
    for (int i = 0; i < M; i++)
      if (i % (k ? 2 : 4)) rows[id][i] = w * kappa()[i];
  }
  void site(const Site& t, const K& w) {
    if (t.kind == sGEO) sparse[coef_id(t.page, t.lane, t.type)].push_back({t.off, w});
    else
      for (auto& x : fix_weights(t)) phi(coef_id(t.page, t.lane, -1))[x.first] += w * x.second;
  }
  void wiring(const Program& pr, const KV& te) { spread_wiring(*this, pr, te, sw); }
};

struct Point {  // what the evaluation at r shares between slots
  const Powers& p;
  K r, rinv, rm, ext, fixed[4], kappa_all, kappa_m;
  KV L, pr, L324, four, prefix[2];  // prefix: unreduced sums of L at strides 1 and 4
  std::map<int, K> sums;
  Point(const Powers& p_, const K& r_)
      : p(p_), r(r_), L(lagrange(r, M)), pr(pows(r, M + 1)), L324(lagrange(p.c.nu, 324)) {
    rinv = kinv(r), rm = pr[M], ext = K(1) + TT[1] * rinv + TT[2] * rinv * rinv;
    K r3 = rinv * rinv * rinv;
    fixed[fONE] = K(1), fixed[fEXT] = ext;
    for (int i = 7; i >= 0; i--) fixed[fLANE] = fixed[fLANE].s(64) * r3 + ext;
    for (int i = 26; i >= 0; i--) fixed[fBITS] = fixed[fBITS].s(2) * r3 + ext;
    for (int k = 0; k < 2; k++) {
      prefix[k].resize(M + 4);
      u64* s = prefix[k][0].a;
      if (k)
        for (int i = 0; i < 3 * M; i++) s[i + 12] = s[i] + L[0].a[i];
      else {
        u64 a = 0, b = 0, c = 0;
        for (auto& v : L) s[3] = a += v.a[0], s[4] = b += v.a[1], s[5] = c += v.a[2], s += 3;
      }
    }
    kappa_m = kpw(p.c.kappa, M), kappa_all = kernel(p.c.kappa, kappa_m, M);
  }
  K prefactor(int n, int g) const {  // (g^n / m) (r^m - 1) / (r^n - g^n), for the coset of omega^g
    if (n == M) return K(inv_small(M));
    u64 gn = om[g * n % M];
    return ((rm - K(1)) * kinv(pr[n] - K(gn))).s(mu(gn, inv_small(M)));
  }
  K kernel(const K& v, const K& vn, int n) const {
    return prefactor(n, 0) * (K(1) + (v * pr[n] - vn * r) * kinv(r - v));
  }
  K run_sum(int base, int n, bool e) {  // sum_k (base / r^step)^k
    int key = (base * 512 + n) * 2 + e;
    auto it = sums.find(key);
    if (it != sums.end()) return it->second;
    K x = p.base(base) * (e ? rinv * rinv * rinv : rinv), d = x - K(1);
    K s = d.z() ? K(n) : (kpw(x, n) - K(1)) * kinv(d);
    return sums[key] = e ? s * ext : s;
  }
  const K& message(int r0) {  // sum_{k<4} xi^(16k) L_{r0+k}
    if (four.empty()) {
      KV two = L;
      axpy(&two[0], &L[1], p.xi[16], M - 8, true);
      four = two, axpy(&four[0], &two[2], p.xi[32], M - 16, true);
    }
    return four[r0];
  }
};
struct Flat {  // the wiring equations as flat lists
  // the ends of its added and subtracted entries in "from"
  struct Sum {
    int to, plus, minus;
  };
  struct Scaled {
    int eq, to;
    K c;
  };
  struct Read {
    int site, off, part;
  };
  vector<Sum> sums;
  vector<int> from;
  vector<std::pair<int, int>> single, opposite;  // places with one entry
  struct Turned {
    int eq, to, c;
  };
  vector<Turned> turned;
  vector<Scaled> other;
  KV w;
  vector<Read> reads;
  vector<std::pair<int, int>> parts;  // a group, and the form of its fixed sites
  vector<size_t> rings;
  bool used[7] = {0};
  void build(const Program& pr) {
    std::map<int, vector<int>> part[2];
    w.resize(7 * M + pr.sites.size() + 8);
    for (size_t e = 0; e < pr.wiring.size(); e++)
      for (auto& x : pr.wiring[e]) {
        int kind = x.first >> 20, i = x.first & 0xfffff, lane = kind == wI ? 6 : 2 * kind + i / M;
        int to = kind == wSITE ? 7 * M + i : lane * M + i % M;
        if (kind != wSITE) used[lane] = true;
        int c = 0;
        while (c < 6 && !(x.second == (c % 2 ? neg(TT[c / 2]) : TT[c / 2]))) c++;
        part[0][to];
        if (c == 6) other.push_back({(int)e, to, x.second});
        else if (c > 1) turned.push_back({(int)e, to, c});
        else part[c][to].push_back(e);
      }
    for (auto& p : part[0]) {
      auto& m = part[1][p.first];
      if (p.second.size() + m.size() == 1) {
        (m.empty() ? single : opposite).push_back({p.first, (m.empty() ? p.second : m)[0]});
        continue;
      }
      from.insert(from.end(), p.second.begin(), p.second.end());
      int plus = from.size();
      from.insert(from.end(), part[1][p.first].begin(), part[1][p.first].end());
      sums.push_back({p.first, plus, (int)from.size()});
    }
    std::map<std::pair<int, int>, int> number;
    for (size_t i = 0; i < pr.sites.size(); i++) {
      auto& t = pr.sites[i];
      if (t.kind == sRING) rings.push_back(i);
      if (t.kind > sFIX) continue;
      std::pair<int, int> k = {coef_id(t.page, t.lane, t.kind == sGEO ? t.type : -1),
                               t.kind == sGEO ? fONE : t.type};
      if (!number.count(k)) number[k] = parts.size(), parts.push_back(k);
      reads.push_back({(int)i, t.off, number[k]});
    }
    std::stable_sort(reads.begin(), reads.end(),
                     [](const Read& a, const Read& b) { return a.part < b.part; });
  }
};
struct Evaluate {  // weights at the point r
  Point& x;
  vector<Acc> rows, coefs;
  KV sw;
  K cst;
  Evaluate(Point& x_, int n, int nc) : x(x_), rows(n), coefs(nc) {}
  void constant(const K& w) { cst += w; }
  void row(int id, int i, const K& w) { rows[id].add(w, x.L[i]); }
  void span(int id, int r0, int n, int st, const K& w) {
    u64 s[3] = {0, 0, 0};
    if (st == 1 || st == 4) {
      const K* sum = x.prefix[st / 4].data() + r0;
      for (int c = 0; c < 3; c++) s[c] = sum[st * n].a[c] - sum[0].a[c];
    } else
      for (int k = 0; k < n; k++)
        for (int c = 0; c < 3; c++) s[c] += x.L[r0 + st * k].a[c];
    rows[id].add(w, K(re2(s[0]), re2(s[1]), re2(s[2])));
  }
  void planes(int id, int r0, int n, const K& w, int bits = 1) {
    U s[3] = {0, 0, 0};
    for (int k0 = 0; k0 < n; k0 += 16 / bits) {  // 16 bits of shift fit in a word
      __m256i t = _mm256_setzero_si256();
      for (int k = std::min(n, k0 + 16 / bits) - 1; k >= k0; k--)
        t = _mm256_add_epi64(_mm256_slli_epi64(t, bits), _mm256_maskz_loadu_epi64(7, x.L[r0 + k].a));
      for (int c = 0; c < 3; c++) s[c] += (U)(u64)t[c] << bits * k0;
    }
    rows[id].add(w, K(red(s[0]), red(s[1]), red(s[2])));
  }
  void message(int id, int r0, const K& w) { rows[id].add(w, x.message(r0)); }
  void window(int id, int a, const K& w) {
    rows[id].add(w, x.message(row_u(1, a)) + x.message(row_u(2, a + 1)) + x.message(row_u(3, a + 2)) +
                        x.message(row_u(4, a + 3)));
  }
  void coef(int id, int o, const K& w) { coefs[id].add(w, x.pr[M - 1 - o]); }
  void run(int id, int o, int n, const K& w, int base, bool ext = false) {
    coefs[id].add(w * x.run_sum(base, n, ext), x.pr[M - 1 - o]);
  }
  void kappa_rows(int id, int r0, int n, const K& w) {
    K pre[32], acc(1);
    for (int i = 0; i < n; i++) pre[i] = acc, acc *= x.p.c.kappa - K(om[r0 + i]);
    acc = kinv(acc);
    Acc s;
    for (int i = n - 1; i >= 0; i--) {
      s.add((acc * pre[i]).s(om[r0 + i]), x.L[r0 + i]);
      acc *= x.p.c.kappa - K(om[r0 + i]);
    }
    rows[id].add((w * (x.kappa_m - K(1))).s(inv_small(M)), s.get());
  }
  void gate_rows(int id, int k, const K& w) {  // all rows, less those of the subgroup of order n
    int n = k ? 648 : 324;
    K kn = kpw(x.p.c.kappa, n);
    K sub = ((x.kappa_m - K(1)) * kinv(kn - K(1))).s(mu(n, inv_small(M))) * x.kernel(x.p.c.kappa, kn, n);
    rows[id].add(w, x.kappa_all - sub);
  }
  // The wiring adds up powers of tau for each wire, place of I and site; then each lane is one sum.
  void wiring(const Program& pr, const KV& te) {
    static std::map<const Program*, Flat> flat;
    Flat& f = flat[&pr];
    if (f.sums.empty()) f.build(pr);
    KV& w = f.w;  // places without entries stay 0
    const K* t = &te[E_WIRE];
    for (size_t i = 0, k = 0; i < f.sums.size(); i++) {
      __m256i s = _mm256_setzero_si256();
      for (; k < (size_t)f.sums[i].plus; k++)
        s = _mm256_add_epi64(s, _mm256_maskz_loadu_epi64(7, t[f.from[k]].a));
      for (; k < (size_t)f.sums[i].minus; k++)
        s = _mm256_add_epi64(
            s, _mm256_maskz_sub_epi64(7, _mm256_set1_epi64x(q), _mm256_maskz_loadu_epi64(7, t[f.from[k]].a)));
      _mm256_mask_storeu_epi64(w[f.sums[i].to].a, 7, s);
    }
    for (auto& e : f.single)
      _mm256_mask_storeu_epi64(w[e.first].a, 7, _mm256_maskz_loadu_epi64(7, t[e.second].a));
    for (auto& e : f.opposite)
      _mm256_mask_storeu_epi64(
          w[e.first].a, 7,
          _mm256_sub_epi64(_mm256_set1_epi64x(q), _mm256_maskz_loadu_epi64(7, t[e.second].a)));
    for (auto& e : f.turned) {  // times t or t^2
      const u64* a = t[e.eq].a;
      u64 *d = w[e.to].a, v[5] = {2 * a[1], 2 * a[2], a[0], a[1], a[2]};
      for (int c = 0; c < 3; c++) d[c] += e.c % 2 ? 2 * q - v[2 - e.c / 2 + c] : v[2 - e.c / 2 + c];
    }
    for (auto& e : f.other) {
      K v = t[e.eq] * e.c;
      for (int c = 0; c < 3; c++) w[e.to].a[c] += v.a[c];
    }
    for (int k = 0; k < 8; k++)
      for (size_t i = 3 * M * k; (k == 7 || f.used[k]) && i + 8 <= (k < 7 ? 3 * M * (k + 1) : 3 * w.size());
           i += 8)
        _mm512_storeu_si512(w[0].a + i, csq(fo(_mm512_loadu_si512(w[0].a + i))));
    for (int k = 0; k < 7; k++)
      if (f.used[k]) rows[rWa + k].add(dot_ext(&w[k * M], x.L.data(), M));
    sw.assign(w.begin() + 7 * M, w.end() - 8);
    for (size_t i = 0, k = 0; i < f.parts.size(); i++) {
      Acc s;
      for (; k < f.reads.size() && f.reads[k].part == (int)i; k++)
        s.add(sw[f.reads[k].site], x.pr[M - 1 - f.reads[k].off]);
      coefs[f.parts[i].first].add(s.get(), x.fixed[f.parts[i].second]);
    }
    for (size_t i : f.rings)
      row(rLO + pr.sites[i].lane, pr.sites[i].off, sw[i]),
          row(rHI + pr.sites[i].lane, pr.sites[i].off + 1, sw[i]);
  }
};
// the weight at r of every hash lane
static void hash_lane_weights(const HashWeights& h, const Powers& p, const KV& L, const K& bits, K* out) {
  Acc msg, dig[8];
  K e[32], all[32], word[32];
  for (int u = 0; u < NCALLS; u++) {
    const K* l = &L[32 * u];
    U w[3] = {0, 0, 0}, top[3] = {0, 0, 0};
    axpy(u % 2 ? all : e, l, p.sg[u], 32, true);
    if (h.use[u].word.z()) continue;
    for (int c = 0; c < 3; c++) {
      u64 low = 0, high = 0;
      for (int i = 0; i < 16; i++)
        low += l[i].a[c] << i, high += l[16 + i].a[c] << i, top[c] += l[16 + i].a[c];
      w[c] = low + ((U)high << 16);
    }
    msg.add(h.use[u].word, K(red(w[0]), red(w[1]), red(w[2])));
    msg.add(h.use[u].count, K(red(top[0]), red(top[1]), red(top[2])));
    for (int n = 0; n < DG && u % 2 && !h.use[u].out[0].z(); n++) {
      __m256i s = _mm256_setzero_si256();
      int o = HL_.offset[HL_.out_lane + n / 4] + n % 4 * 8;
      for (int i = 7; i >= 0; i--)
        s = _mm256_add_epi64(_mm256_add_epi64(s, s), _mm256_maskz_loadu_epi64(7, l[(o + i) % 32].a));
      dig[n / 4].add(h.use[u].out[n], K(re2(s[0]), re2(s[1]), re2(s[2])));
    }
  }
  K m = msg.get();
  for (int i = 0; i < 32; i++) all[i] += e[i];
  auto read = [&](const K* v, int o) {
    U s[3] = {0, 0, 0};
    for (int c = 0; c < 3; c++) {
      u64 low = 0, high = 0;
      for (int i = 0; i < 16; i++) low += v[(i + o) % 32].a[c] << i, high += v[(i + o + 16) % 32].a[c] << i;
      s[c] = low + ((U)high << 16);
    }
    return K(red(s[0]), red(s[1]), red(s[2]));
  };
  word[0] = read(all, 0);
  for (int o = 31; o > 0; o--) word[o] = word[(o + 1) % 32] + word[(o + 1) % 32] - all[o].s(0xffffffff);
  axpy(out, h.xor_, bits, 512, false);
  for (int n = 0; n < HL_.lanes; n++) {
    Acc s;
    s.add(h.word[n], word[HL_.offset[n]]), s.add(out[n]);
    if (n < CARRY_LANES) s.add(dot_ext(h.carry + 32 * n, all, 32));
    else if (n < MSG_LANE + 16) s.add(m, p.xi[4 * (n - MSG_LANE)]);
    else if (n >= HL_.out_lane && n < HL_.out_lane + 8) {
      int k = n - HL_.out_lane;
      s.add(h.link[k], read(e, HL_.offset[n])), s.add(dig[k].get());
    }
    out[n] = s.get();
  }
}
// own values that are constant in Y
static K own_scalar(const Own& k, const Powers& p) {
  switch (k[0]) {
    case oONE: return K(1);
    case oTAU: return k[2] == SLOT_SHIFT ? p.shift : p.tau[k[2]];
    case oSG: return p.sg[k[2]];
    case oXI: {
      if (k[3] == 2) return p.xi[64] - p.xi[14];
      if (k[3] == 0) return kpw(p.xinv, -k[2]);
      K s;
      for (int i = 0; i < LANES; i++) s = (s + K(1)) * p.xinv;
      return s;
    }
    case oBASE: return k[2] == bXI ? p.c.xi : k[2] == bSG ? p.c.sigma : p.sg[3];
  }
  abort();
}
static K site_weight(const Own& k, const NodeId& id, const KV& sw) {
  int i = PROG[id.child[k[1]]].find({k[2], 0, k[2] >= sQH ? 0 : k[3], 0, 0});
  return i < 0 ? K() : sw[i];
}
