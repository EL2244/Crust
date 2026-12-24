// forms.h: the verifier is written once on forms; a run checks a proof and records the circuit (blocks, mul, lin, dot rows) and witness
#pragma once
#include "field.h"
enum { wT = 0, wLF = 1, wM = 2, wK = 10, wCUR = 14, wOUT = 18, wAUX = 27, NWS = 54 };
struct Tm {
  u32 w;
  E c;
}; // w = rep<<31 | block<<6 | word; ONE = the constant word
static const u32 ONE = 0x7fffffff;
static int fast;
static vector<u8> tape;
static long tpp; // fast: values only; shape decisions are replayed from the first run
struct F {
  vector<Tm> t;
  E v;
  F() {}
  F(E c) : v(c) {
    if (!fast && !c.z()) t.push_back({ONE, c});
  }
  F(u64 c) : F(E(c)) {}
  F(int c) : F(E((u64)c)) {}
  bool cst() const {
    if (fast) return tape[tpp++];
    int r = 1;
    for (auto &x : t) r &= x.w == ONE;
    tape.push_back(r);
    return r;
  }
  bool big_(size_t n) const {
    if (fast) return tape[tpp++];
    tape.push_back(t.size() > n);
    return t.size() > n;
  }
};
static F &operator+=(F &a, const F &b) {
  for (auto &y : b.t) {
    int f = 0;
    for (size_t i = 0; i < a.t.size(); i++)
      if (a.t[i].w == y.w) {
        a.t[i].c += y.c;
        if (a.t[i].c.z()) a.t.erase(a.t.begin() + i);
        f = 1;
        break;
      }
    if (!f) a.t.push_back(y);
  }
  a.v += b.v;
  return a;
}
static F operator+(F a, const F &b) { return a += b; }
static F sc(F a, E c) {
  if (c.z()) return F();
  for (auto &x : a.t) x.c = x.c * c;
  a.v = a.v * c;
  return a;
}
struct Row {
  int kind;
  vector<F> f;
  const char *nm = "";
};
static FILE *ops; // 0 mul (a,b,c), 1 lin, 2 dot (c,a0..7,b0..7)
struct Step {
  char kind; // 'w' new word, 'c' new call, 'a' adder, 'r' row
  u32 key;
  const char *name;
};
static vector<Step> *trace; // the order in which a recording run makes words, calls and rows
struct Cx {
  vector<std::array<u64, NWS>> bl[2];
  vector<Row> rw[2];
  long na[2] = {}, nb[2] = {}, nr = 0;
  int cp = -1, bad = 0, rec = 1;
  const u64 *pf;
  long pp = 0, pl = 0, calls = 0;
  std::map<const char *, int> why;
  const char *skip = 0;
  u32 key(long g, int w) {
    int r = cp >= 0;
    long b = r ? 4 * g + cp : g;
    if (bl[r].size() <= b + 4) bl[r].resize(b + 64);
    return (u32)r << 31 | b << 6 | w;
  }
  u64 &at(u32 k) { return bl[k >> 31][(k & ONE) >> 6][k & 63]; }
  void row(Row &&r) {
    if (!rec) return;
    if (trace) trace->push_back({'r', 0, r.nm});
    if (ops) {
      fprintf(ops, "%s %s", r.kind == 1 ? "lin" : r.kind ? "dot" : "mul", *r.nm ? r.nm : "-");
      for (auto &f : r.f) {
        fputs(" ;", ops);
        for (auto &x : f.t) fprintf(ops, " %x:%lx,%lx,%lx", x.w, x.c.a[0], x.c.a[1], x.c.a[2]);
      }
      fputs("\n", ops);
    }
    if (cp <= 0) {
      if (cp == 0)
        for (auto &f : r.f)
          for (auto &x : f.t)
            if (x.w >> 31 && (x.w >> 6 & 3)) puts("rep row names another copy"), abort();
      rw[cp == 0].push_back(std::move(r));
    } else {
      Row &q = rw[1][nr++];
      if (q.kind != r.kind) abort();
      for (size_t i = 0; i < q.f.size(); i++) {
        if (q.f[i].t.size() != r.f[i].t.size()) puts("copies differ"), abort();
        for (size_t j = 0; j < q.f[i].t.size(); j++) {
          auto &x = q.f[i].t[j], &y = r.f[i].t[j];
          if (!(x.c == y.c) || y.w != x.w + (x.w >> 31 ? cp << 6 : 0)) puts("copies differ"), abort();
        }
      }
    }
  }
  void fail(const char *s) {
    bad++;
    why[s]++;
  }
} cx;
static F wd(u32 k) {
  E c(1);
  F f;
  if (!fast) f.t.push_back({k, c});
  f.v = E(cx.at(k));
  return f;
}
static F hintk(u64 v) {
  long n = cx.na[cx.cp >= 0]++;
  u32 k = cx.key(n / 27, wAUX + n % 27);
  cx.at(k) = v;
  if (ops) fprintf(ops, "new %x\n", k);
  if (trace) trace->push_back({'w', k});
  return wd(k);
}
static F pk3(const F &a, const F &b, const F &c) {
  if (fast) return F(a.v + E(b.v.a[2], b.v.a[0] ^ b.v.a[2], b.v.a[1]) + E(c.v.a[1], c.v.a[1] ^ c.v.a[2], c.v.a[0] ^ c.v.a[2]));
  return a + sc(b, E(0, 1)) + sc(c, E(0, 0, 1));
}
static F hint(E v) {
  F a = hintk(v.a[0]), b = hintk(v.a[1]);
  return pk3(a, b, hintk(v.a[2]));
}
static F co(const F &a, int j) {
  F o;
  for (auto &x : a.t)
    if (x.c.a[j]) o.t.push_back({x.w, E(x.c.a[j])});
  o.v = E(a.v.a[j]);
  return o;
} // k-coordinate, free
// Test hook: the controls in negatives.h drop a named constraint, to show that it is the one that refuses a false witness.
static int off(const char *s) { return cx.skip && strstr(cx.skip, s); }
static void az(const F &a, const char *s) {
  if (off(s)) return;
  if (!a.v.z()) cx.fail(s);
  if (cx.rec) cx.row({1, {a}, s});
}
static void azm(const F &a, const F &b, const F &c, const char *s) {
  if (off(s)) return;
  if (!(a.v * b.v == c.v)) cx.fail(s);
  if (cx.rec) cx.row({0, {a, b, c}, s});
}
static F mul(const F &a, const F &b, const F &add = F(), int k = 0) {
  if (a.cst()) return sc(b, a.v) + add;
  if (b.cst()) return sc(a, b.v) + add;
  E v = a.v * b.v + add.v;
  F h = k ? hintk(v.a[0]) : hint(v);
  azm(a, b, h + add, "mul");
  return h;
} // a b + add as new words
static F mulk(const F &a, const F &b, const F &add = F()) { return mul(a, b, add, 1); }
static F mat(const F &a, int k = 0) {
  F h = k ? hintk(a.v.a[0]) : hint(a.v);
  az(a + h, "mat");
  return h;
}
typedef vector<F> VF;
static F dot(const F *a, const F *b, int n, F acc = F(), const char *zero = 0, int k = 0) {
  VF x, y;
  for (int i = 0; i < n; i++)
    if (a[i].cst()) acc += sc(b[i], a[i].v);
    else if (b[i].cst()) acc += sc(a[i], b[i].v);
    else x.push_back(a[i]), y.push_back(b[i]);
  n = x.size();
  if (!n && zero) az(acc, zero); // acc + <a,b>; zero: assert it is 0
  for (int o = 0; o < n; o += 8) {
    Row r = {2, VF(17)};
    E v = acc.v;
    for (int i = 0; i < 8 && o + i < n; i++) r.f[1 + i] = x[o + i], r.f[9 + i] = y[o + i], v += x[o + i].v * y[o + i].v;
    F h;
    if (o + 8 >= n && zero) {
      if (off(zero)) break;
      if (!v.z()) cx.fail(zero);
    } else {
      h = k ? hintk(v.a[0]) : hint(v);
      if (!(h.v == v)) cx.fail("dotk");
    }
    r.f[0] = acc + h;
    r.nm = o + 8 >= n && zero ? zero : "def";
    cx.row(std::move(r));
    acc = h;
  }
  return acc;
}
static F dot(const VF &a, const VF &b, F acc = F(), const char *zero = 0, int k = 0) {
  return dot(a.data(), b.data(), std::min(a.size(), b.size()), acc, zero, k);
}
static F finv(const F &a) {
  F h = hint(inv(a.v));
  azm(a, h, F(1), "inv");
  return h;
}
static VF eqf(const F *r, int n, F s = F(1)) {
  VF o = {s};
  for (int b = 0; b < n; b++) {
    int m = o.size();
    o.resize(2 * m);
    for (int i = 0; i < m; i++) o[i + m] = mul(o[i], r[b]), o[i] += o[i + m];
  }
  return o;
} // entries are sums; mat() those used often
static void rep(std::function<void(int)> f) {
  long a = cx.na[1], b = cx.nb[1], r = cx.rw[1].size();
  for (int c = 0; c < 4; c++) {
    cx.cp = c;
    cx.na[1] = a;
    cx.nb[1] = b;
    cx.nr = r;
    f(c);
    if (c && cx.rec && cx.nr != cx.rw[1].size()) abort();
  }
  cx.cp = -1;
} // four copies of one piece; inside, rows name top words or words of the same copy
static u64 rd() {
  if (ops) fprintf(ops, "read %ld\n", cx.pp);
  return cx.pp < cx.pl ? cx.pf[cx.pp++] : (cx.fail("short"), 0);
}
static const u64 LF0 =
    64 | 27ull << 32 | 1ull << 56; // + bits 57,58 CUR = K; 59,60 CUR = M0..3; 61,62 CUR = M4..7; 63 CUR = second half of the output
struct Call {
  u32 b;
  Call() {
    b = cx.key(cx.nb[cx.cp >= 0]++, 0);
    cx.calls++;
    if (trace) trace->push_back({'c', b});
  }
  F w(int i) const { return wd(b | i); }
  void set(int i, u64 v) {
    if (ops) fprintf(ops, "set %x\n", b | i);
    cx.at(b | i) = v;
  } // set: free word
  void tie(int i, const F &f, const char *s = "tie") {
    set(i, f.v.a[0]);
    az(w(i) + f, s);
  }
  void run() {
    if (ops) fprintf(ops, "call %x\n", b);
    u64 o[8], *p = &cx.at(b), lf = p[wLF];
    G(p + wK, p + wM, p[wT], o, lf & 255, lf >> 32 & 255);
    memcpy(p + wOUT, o, 32);
    if (lf >> 63) memcpy(p + wCUR, o + 4, 32);
    for (int j = 0; j < 3; j++)
      for (int u = 0; u < 4; u++)
        if (lf >> 57 + 2 * j + u / 2 & 1 && p[wCUR + u] != p[(j ? wM + 4 * j - 4 : wK) + u]) cx.fail("select");
  }
};
struct VT {
  F st[4], gw;
  u32 lq;
  int n = 0; // verifier transcript
  F step(VF &m, int L, int fresh) {
    F c;
    if (fresh) m.clear();
    for (int i = 0; i < L || !i; i += 8) {
      Call q;
      for (int j = 0; j < 4; j++) q.tie(wK + j, st[j]);
      for (int j = 0; j < 8; j++)
        if (i + j >= L) q.set(wM + j, 0);
        else if (fresh) q.set(wM + j, rd()), m.push_back(q.w(wM + j));
        else q.tie(wM + j, m[i + j]);
      int la = i + 8 >= L;
      q.tie(wT, F(TG(K_STEP, n++)));
      q.tie(wLF, F(LF0 | (u64)la << 63));
      q.run();
      lq = q.b;
      for (int j = 0; j < 4; j++) st[j] = q.w(wOUT + j);
      if (la) c = pk3(q.w(wCUR), q.w(wCUR + 1), q.w(wCUR + 2)), gw = q.w(wCUR + 3);
    }
    return c;
  }
  F absorb(VF m) { return step(m, m.size(), 0); }
  F recvw(VF &m, int L) { return step(m, L, 1); }
  F recv(VF &e, int n) {
    VF m;
    F c = step(m, 3 * n, 1);
    e.clear();
    for (int i = 0; i < n; i++) e.push_back(pk3(m[3 * i], m[3 * i + 1], m[3 * i + 2]));
    return c;
  }
  VF sqz(int j) {
    Call q;
    for (int i = wM; i < wCUR; i++) q.tie(i, wd(lq | i));
    q.tie(wT, F(TG(K_SQZ, n - 1, j)));
    q.tie(wLF, F(LF0 | (u64)1 << 63));
    q.run();
    VF o;
    for (int i = 0; i < 8; i++) o.push_back(q.w(i < 4 ? wOUT + i : wCUR + i - 4));
    return o;
  }
};
// round E_d(r): send h_1..h_d, coin x, v += sum (r + x^i) h_i
static F rnd(VT &t, F &v, const F &r, int d) {
  VF h, p;
  F x = t.recv(h, d), y = x;
  for (int i = 0; i < d; i++) {
    if (i) y = mul(y, x);
    p.push_back(y + r);
  }
  v = dot(p, h, v);
  return x;
}
static void stats(const char *s) {
  long n[2][3] = {}, e[2] = {};
  for (int r = 0; r < 2; r++)
    for (auto &q : cx.rw[r]) {
      n[r][q.kind]++;
      for (auto &f : q.f) e[r] += f.t.size();
    }
  printf("%s: calls %ld (top %ld) words %ld (top %ld) mul %ld lin %ld dot %ld entries top %ld rep %ld bad %d", s, cx.calls, cx.nb[0],
         cx.na[0] + 4 * cx.na[1], cx.na[0], n[0][0] + 4 * n[1][0], n[0][1] + 4 * n[1][1], n[0][2] + 4 * n[1][2], e[0], e[1], cx.bad);
  for (auto &w : cx.why) printf(" %s:%d", w.first, w.second);
  puts("");
}
