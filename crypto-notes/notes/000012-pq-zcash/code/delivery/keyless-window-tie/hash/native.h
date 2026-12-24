// The gadgets' language, evaluated on values. It writes the inputs that a run of the compiled program reads, in order.
#include <array>
#include <vector>
#include <functional>
extern "C" {
#include "interface.h"
#include "blake3.h"
}
using namespace std;
#define R(i, n) for (long i = 0; i < (long)(n); i++)
#define NATIVE 1
static u128 mu(u128 a, u128 b) { return fu(fm(uf(a), uf(b))); }
struct L {
  u128 v;
  L() : v(0) {}
  L(u128 c) : v(c) {}
  L(int c) : v(c) {}
};
typedef vector<L> LV;
typedef array<L, 2> L2;
typedef vector<pair<L, L>> PV;
static L operator+(L a, L b) { return a.v ^ b.v; }
static L &operator+=(L &a, L b) { return a = a + b; }
static L operator*(L a, L b) { return mu(a.v, b.v); }
static L sc(L a, u128 c) { return mu(a.v, c); }
static L frob(L a, int j) { return fu(fsn(uf(a.v), j)); }
static L cm(L a) { return a; }
static thread_local vector<u128> *tape;  // the run's inputs
static thread_local long broken, ncalls; // constraints that fail, and hash calls
static L put(u128 x) {
  tape->push_back(x);
  return x;
}
#define IN(x) put(x)
static void az(L a) { broken += a.v != 0; }
static void az(const PV &p, L c) {
  for (auto &x : p) c += x.first * x.second;
  az(c);
}
static L dot(const PV &p, L c = L()) {
  for (auto &x : p) c += x.first * x.second;
  return c;
}
static L fld(L x, int from, int n, int to = 0) { return (x.v >> from & (n < 128 ? ((u128)1 << n) - 1 : ~(u128)0)) << to; }
struct Lin { // bit i of the argument contributes c[i]
  u128 c[128];
  void set(function<u128(int)> f) { R(i, 128) c[i] = f(i); }
  L operator()(L x) const {
    u128 r = 0;
    for (u64 h = 0, w; h < 2; h++)
      for (w = x.v >> 64 * h; w; w &= w - 1) r ^= c[64 * h + __builtin_ctzl(w)];
    return r;
  }
};
static array<L, 4> call(u32 ctr, const L *i, u32 hi, u32 len, u32 fl) {
  array<L, 4> o;
  b3c((const u32 *)i, (const u32 *)(i + 2), ctr | (u64)hi << 32, len, fl, (u32 *)&o[0]);
  ncalls++;
  return o;
}
static u128 inv0(u128 x) { return fu(finv(uf(x))); }
