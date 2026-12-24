// The polynomial interpreter: it turns the program into a sum of products of polynomials in Y.
#pragma once
#include "node_check.h"
#include <deque>

static K* fresh_vector(bool reset = false) {
  static vector<K*> pool;
  static size_t used = 0;
  if (reset) {
    used = 0;
    return 0;
  }
  if (used == pool.size()) pool.push_back(alc<K>(M + 8));
  return pool[used++];
}
static K* zero_vector() {
  K* v = fresh_vector();
  memset((void*)v, 0, sizeof(K) * M);
  return v;
}

struct Factor {
  enum { VALUES, FORM, READ, GEOM } kind;
  const K* v = 0;                             // VALUES, or a FORM once computed; READ: dense weights
  int col = -1, lane = -1, uses = 0, id = 0;  // FORM: a field lane, or else the weights pi
  K pi[D];
  const vector<std::pair<int, K>>* sparse = 0;  // READ
  bool ext = false;
  K base;  // GEOM
  int n = 0, stride = 0;
};
struct Poly {
  static const bool scalar = false;
  bool sealed = false;
  struct Mono {
    K c;
    int n = 0;
    Factor* f[4];
  };
  struct V {
    mutable vector<Mono> m;
    V operator+(const V& o) const {
      V r = *this;
      r.m.insert(r.m.end(), o.m.begin(), o.m.end());
      return r;
    }
    V operator*(const K& c) const {
      V r = *this;
      if (c.z()) r.m.clear();
      for (auto& x : r.m) x.c *= c;
      return r;
    }
    V operator-(const V& o) const { return *this + o * MINUS1; }
  };
  const NodeId& id;
  const Powers& p;
  Expand* const* ex;     // slot 0, slot 1, leaf slots
  const NodeBody* body;  // the node's first-round pages
  const K* base;         // the node's bases
  const i16* const* col = 0;
  const u64* const* vals = 0;             // field lanes of the columns that have them
  const K *child_base = 0, *child_I = 0;  // the true copy, in the final proof
  std::deque<Factor> arena;
  std::map<Site, Factor*> site_cache;
  std::map<Own, Factor*> own_cache;

  Factor* make(int kind) {
    arena.emplace_back();
    arena.back().kind = (decltype(Factor::kind))kind;
    arena.back().id = arena.size();
    return &arena.back();
  }
  static V constant(const K& c) {
    V r;
    if (!c.z()) r.m.push_back({c});
    return r;
  }
  static V single(Factor* f, const K& c = K(1)) {
    V r;
    if (!c.z()) r.m.push_back({c, 1, {f}});
    return r;
  }
  V values(const K* v) {
    Factor* f = make(Factor::VALUES);
    f->v = v;
    return single(f);
  }
  V indicator(int first, int step) {
    K* v = zero_vector();
    for (int i = first; i < M; i += step) v[i] = K(1);
    return values(v);
  }
  static bool is_constant(const V& x) {
    for (auto& m : x.m)
      if (m.n) return false;
    return true;
  }
  static K value(const V& x) {
    assert(is_constant(x));
    K s;
    for (auto& m : x.m) s += m.c;
    return s;
  }
  static void weights(const Factor& f, const K& c, K* pi) {
    if (f.lane < 0) axpy(pi, f.pi, c, D, true);
    else
      for (int k = 0; k < 8; k++) pi[8 * f.lane + k] += c.s(1ULL << 6 * k);
  }
  const K* compute(Factor* f) {
    if (f->v) return f->v;
    K* v = fresh_vector();
    if (f->lane >= 0)
      for (int i = 0; i < M; i++) v[i] = K(vals[f->col][16 * i + f->lane]);
    else contract(col[f->col], f->pi, v);
    return f->v = v;
  }
  V own(const Own& k) {
    if (k[0] == oSITE) {
      K w = site_weight(k, id, ex[k[1]]->sw);
      return k[2] == sHL ? indicator(0, 4) * w : constant(w);
    }
    if (k[0] == oCONST) return constant(ex[k[1]]->cst);
    if (k[0] != oROW && k[0] != oCOEF && k[0] != oL16 && k[0] != oL36 && k[0] != oLROW)
      return constant(own_scalar(k, p));
    Factor*& f = own_cache[k];
    if (f) return single(f);
    if (k[0] == oCOEF) {
      int c = k[1] == 2 ? k[2] : k[2] < 0 ? idFT + cFT - k[2] : coef_id(k[2], k[3], k[4]);
      auto& e = *ex[k[1]];
      if (!e.dense.count(c) && !e.sparse.count(c)) return V();
      f = make(Factor::READ);
      if (e.dense.count(c)) f->v = e.dense[c].data();
      else f->sparse = &e.sparse[c], f->ext = GEO[k[4]].ext;
    } else if (k[0] == oROW) f = values(ex[k[1]]->rows[k[2]].data()).m[0].f[0];
    else f = indicator(k[2], k[0] == oL16 ? 16 : k[0] == oL36 ? 36 : M).m[0].f[0];
    return single(f);
  }
  K ring(int z, int row) {
    return dot_small(p.xi.data(), &body->mc[row * D + 64 * z], 64) +
           dot_small(&p.xi[64], &body->mc[(row + 1) * D + 64 * z], 64);
  }
  V site(const Site& s) {
    if (s.kind == sRING) return constant(ring(s.lane, s.off));
    if (s.kind <= sFIX && s.page == PA) {
      if (s.kind == sFIX)
        return constant(s.type == fONE ? K(body->a(s.lane, s.off)) : body->x(s.lane, s.off));
      return constant(dot_field(p.xi.data(), &body->cf[s.lane / 16][16 * s.off + s.lane % 16], D, 16));
    }
    Factor*& f = site_cache[s];
    if (f) return single(f);
    if (s.kind <= sFIX && s.page == P3) {
      f = make(Factor::FORM);
      int l0 = s.off % 512 / 3;
      f->col = 2 * s.lane + s.off / 512;
      if (s.kind == sGEO) {
        K x(1);
        for (int l = 0; l < GEO[s.type].n; l++, x *= base[GEO[s.type].b]) f->pi[l0 + l] = x;
      } else if (s.type == fLANE) f->lane = l0 / 8;
      else
        for (int l = 0; l < (s.type == fEXT ? 1 : 27); l++) f->pi[l0 + l] = K(1ULL << l);
      return single(f);
    }
    K* v = fresh_vector();
    if (s.kind == sGEO) table_form(3 * s.lane + s.off / 384, p.xi.data(), v);
    else if (s.kind == sC81) {
      for (int i = 0; i < M; i++) v[i] = i < 81 ? ring(s.lane, row_psi2(i)) : v[i - 81];
    } else {
      K pi[D], *g = fresh_vector();
      if (s.kind == sXS) std::copy(p.xi.begin(), p.xi.begin() + 16, pi + 16 * s.lane);
      else pi[16 * s.lane + 14] = K(1);
      contract(body->mc.data(), pi, g);
      shifted_sums(g, p.c.sigma, p.sg[24], v);
    }
    return single(f = values(v).m[0].f[0]);
  }
  template <class T> V copied_base(T& d, int z, int x) {
    return sealed ? constant(child_base[x]) : d.fix(PA, x_lane(z), 3 * x, fEXT);
  }
  V public_copy() { return values(child_I); }
  // Merges the linear part of a sum: forms on one column, then all that has values.
  void collapse(const V& x) {
    vector<Mono> rest, forms, lin;
    for (auto& m : x.m)
      (m.n == 1 && m.f[0]->kind == Factor::FORM                   ? forms
       : m.n == 0 || (m.n == 1 && m.f[0]->kind == Factor::VALUES) ? lin
                                                                  : rest)
          .push_back(m);
    if (forms.size() + lin.size() < 2) return;
    std::map<int, vector<Mono>> by_col;
    for (auto& m : forms) by_col[m.f[0]->col].push_back(m);
    forms.clear();
    for (auto& c : by_col) {
      if (c.second.size() == 1) {
        forms.push_back(c.second[0]);
        continue;
      }
      Factor* f = make(Factor::FORM);
      f->col = c.first;
      for (auto& m : c.second) weights(*m.f[0], m.c, f->pi);
      forms.push_back({K(1), 1, {f}});
    }
    if (!sealed) lin.insert(lin.end(), forms.begin(), forms.end()), forms.clear();
    if (lin.size() > 1) {
      K *v = fresh_vector(), c;
      bool first = true;
      for (auto& m : lin)
        if (!m.n) c += m.c;
      if (!c.z()) std::fill(v, v + M, c), first = false;
      for (auto& m : lin)
        if (m.n) axpy(v, compute(m.f[0]), m.c, M, !first), first = false;
      lin = values(v).m;
    }
    x.m = rest;
    x.m.insert(x.m.end(), forms.begin(), forms.end()), x.m.insert(x.m.end(), lin.begin(), lin.end());
  }
  V mul(const V& x, const V& y) {
    if (is_constant(x)) return y * value(x);
    if (is_constant(y)) return x * value(y);
    collapse(x), collapse(y);
    V r;
    for (auto& a : x.m)
      for (auto& b : y.m) {
        Mono m = a;
        m.c *= b.c;
        assert(a.n + b.n <= 4);
        for (int i = 0; i < b.n; i++) m.f[m.n++] = b.f[i];
        r.m.push_back(m);
      }
    return r;
  }
  V mul_low(const V& x, const V& y) {  // a product of degree below m
    collapse(x), collapse(y);
    if (x.m.empty() || y.m.empty()) return V();
    K* v = fresh_vector();
    for (int i = 0; i < M; i++) v[i] = x.m[0].f[0]->v[i] * y.m[0].f[0]->v[i];
    return values(v) * (x.m[0].c * y.m[0].c);
  }
  V div(const V& n, const V& d) { return constant(value(n) * kinv(value(d))); }
  void zero(const V&, int) {}
  V geo(const V& b, int n, int stride) {
    Factor* f = make(Factor::GEOM);
    f->base = value(b), f->n = n, f->stride = stride;
    return single(f);
  }
  V kernel(const V& v, int n, int g) {
    K* o = zero_vector();
    KV L = lagrange(value(v), n);
    for (int u = 0; u < n; u++) o[g + u * (M / n)] = L[u];
    return values(o);
  }
  V shift_kernel(const V& r, const V& sg) {
    KV L = lagrange(value(r), M), rev(M), t(M);
    K* o = fresh_vector();
    for (int i = 0; i < M; i++) rev[i] = L[(M - i) % M];
    shifted_sums(rev.data(), value(sg), kpw(value(sg), 24), t.data());
    for (int i = 0; i < M; i++) o[i] = t[(M - i) % M];
    return values(o);
  }
  V row_geo(const V& kappa, int n) {  // sum_{k<36} (kappa omega^(i-n))^k on the rows i = n mod 4
    K X[27], k[LI], *o = zero_vector();
    X[X_TAU] = K(1), X[X_KAPPA] = value(kappa), X[X_KAPPA36] = kpw(X[X_KAPPA], 36);
    row_weights(X, k);
    for (int i = 0; i < LI; i++) o[4 * i + n] = k[i];
    return values(o);
  }
  // Adds up the reading weights that meet one factor: reads[factor][k] is the weight on coefficient k.
  std::map<Factor*, K*> reads;
  vector<Mono> products;
  void gather(const V& total) {
    std::map<array<void*, 3>, KV> geos;
    u64 im = inv(M);
    for (auto m : total.m) {
      Factor *rd = 0, *g[2] = {0, 0}, *other = 0;
      for (int i = 0; i < m.n; i++) {
        Factor* f = m.f[i];
        if (f->kind == Factor::READ) rd = f;
        else if (f->kind == Factor::GEOM) g[g[0] != 0] = f;
        else other = f;
      }
      if (!rd) {
        for (int i = 0; i < m.n; i++) m.f[i]->uses++;
        products.push_back(m);
        continue;
      }
      K*& acc = reads[other];
      if (!acc) acc = zero_vector(), other->uses++;
      K c = m.c.s(im);
      if (rd->v) {
        axpy(acc, rd->v, c, M, true);
        continue;
      }
      KV& t = geos[{g[0], g[1], (void*)(size_t)rd->ext}];
      if (t.empty()) {
        KV a = pows(g[0]->base, g[0]->n);
        K s(1);
        for (int r = 0; r < (g[1] ? g[1]->n : 1); r++, s *= g[1] ? g[1]->base : s)
          for (auto& x : a)
            for (int e = 0; e < (rd->ext ? 3 : 1); e++) t.push_back(x * s * TT[e]);
        t.resize(t.size() + 8);
      }
      for (auto& o : *rd->sparse) axpy(acc + o.first, t.data(), c * o.second, t.size() - 8, true);
    }
    for (auto& r : reads) std::reverse(r.second, r.second + M);  // now coefficients of Y^i
  }
  void terms(vector<Term>& T) {
    for (auto& r : reads) T.push_back({{r.second, 1}, {compute(r.first), 0}, {0, 0}});
    for (auto& m : products) {
      assert(m.n == 2 || m.n == 3);
      const K* v[3] = {0, 0, 0};
      int pick = -1;
      if (!(m.c == K(1))) {
        for (int i = 0; i < m.n; i++)
          if (pick < 0 || m.f[i]->uses < m.f[pick]->uses) pick = i;
        for (int i = 0; i < m.n; i++) {
          Factor* f = m.f[i];
          if (f->kind == Factor::FORM && f->lane < 0 && !f->v && f->uses == 1) {
            axpy(f->pi, f->pi, m.c, D, false);
            pick = -1;
            break;
          }
        }
      }
      for (int i = 0; i < m.n; i++) {
        v[i] = compute(m.f[i]);
        if (i == pick) {
          K* s = fresh_vector();
          axpy(s, v[i], m.c, M, false);
          v[i] = s;
        }
      }
      T.push_back({{v[0], 0}, {v[1], 0}, {v[2], 0}});
    }
  }
};
