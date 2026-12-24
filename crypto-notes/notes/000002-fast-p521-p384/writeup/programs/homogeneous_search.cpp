// Exhaustive search over F_q for homogeneous programs that double (X, N, L, Z), of weights 2, 3, 4, 1, over any denominator.
// A step multiplies two homogeneous combinations over F_q of the inputs and of earlier products. A program of at most
// MAX steps is sought whose values include Z'' and u^2 X', u^3 N', u^4 L' for u = Z'' / (-N Z).
//   homog Q free  MAX [first]       X, N, L, Z free
//   homog Q a A   MAX [first]       L = 3 X^2 + A Z^4
//   homog Q ab A B MAX [first]      also N^2 = 4 (X^3 + A X Z^4 + B Z^6)
// Steps are taken in order of weight. If Z'' has weight d, the other results have weights 2d, 3d and 4d, and each needs a
// step of its own weight, so Z'' is known after MAX - 3 steps. Values are kept as their values at seven random points over
// F_(q^k), written out over F_q, and at two more, one with N = 0 and one with Z = 0, at which Z'' has to vanish. For
// MAX <= 7 the weight d is below 32: otherwise u^2 X' would be a multiple of Z''^2.
// build: g++ -O3 -o homog homogeneous_search.cpp
#include <array>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <random>
#include <string>
#include <vector>
using namespace std;

const int M = 7, WEIGHTS = 130;
int q, k, Q, MAXP, used_digits, all_digits, inv_q[64];
bool first;
vector<int> ex, lg;  // powers and logarithms of a generator of F_(q^k); an element is a number in base q

int add(int x, int y) { int r = 0; for (int i = 0, p = 1; i < k; i++, p *= q, x /= q, y /= q) r += (x % q + y % q) % q * p; return r; }
int mul(int x, int y) { return x && y ? ex[lg[x] + lg[y]] : 0; }
int inv(int x) { return ex[Q - 1 - lg[x]]; }
int power(int x, int e) { int r = 1; while (e--) r = mul(r, x); return r; }
int mod(int c) { return (c % q + q) % q; }

typedef array<signed char, 64> Digits;
struct Value { array<int, M + 2> v; Digits d; };
void to_digits(Value &e) { int t = 0; for (int x : e.v) for (int j = 0; j < k; j++, x /= q) e.d[t++] = x % q; }
void from_digits(Value &e) { int t = 0; for (int &x : e.v) { x = 0; for (int j = 0, p = 1; j < k; j++, p *= q) x += e.d[t++] * p; } }
Value operator*(const Value &x, const Value &y) { Value r; for (int i = 0; i < M + 2; i++) r.v[i] = mul(x.v[i], y.v[i]); to_digits(r); return r; }
Value plus_times(const Value &x, int c, const Value &y) { Value r; for (int i = 0; i < all_digits; i++) r.d[i] = (x.d[i] + c * y.d[i]) % q; from_digits(r); return r; }

// The known values of one weight: an echelon basis, and one member of each line.
struct Space { vector<Digits> rows; vector<int> pivots; vector<Value> lines; } W[WEIGHTS];
bool reduce(const Space &s, Digits &d) {  // true if d lies in s
  for (size_t i = 0; i < s.rows.size(); i++)
    if (int c = d[s.pivots[i]]) for (int j = 0; j < used_digits; j++) d[j] = (d[j] + (q - c) * s.rows[i][j]) % q;
  for (int j = 0; j < used_digits; j++) if (d[j]) return false;
  return true;
}
void push(Space &s, const Value &e, Digits d) {
  int p = 0; while (!d[p]) p++;
  int c = inv_q[(int)d[p]];
  for (int j = 0; j < used_digits; j++) d[j] = d[j] * c % q;
  s.rows.push_back(d); s.pivots.push_back(p);
  size_t n = s.lines.size(); s.lines.push_back(e);
  for (size_t i = 0; i < n; i++) for (int t = 1; t < q; t++) s.lines.push_back(plus_times(e, t, s.lines[i]));
}
void pop(Space &s) { s.rows.pop_back(); s.pivots.pop_back(); s.lines.resize((s.lines.size() - 1) / q); }

Value dblX, dblN, dblL, dblZ, target[3];
int d;
long long found, denominators;
vector<string> trace;

template <class F> void products(int w, F f) {  // every product of weight w that is new, with its residue
  for (int i = 1; 2 * i <= w; i++) {
    size_t ni = W[i].lines.size(), nj = W[w - i].lines.size();
    for (size_t x = 0; x < ni; x++) for (size_t y = 2 * i == w ? x : 0; y < nj; y++) {
      Value p = W[i].lines[x] * W[w - i].lines[y]; Digits r = p.d;
      if (!reduce(W[w], r)) f(p, r, to_string(i) + "+" + to_string(w - i));
    }
  }
}
void finish(int steps, int last, int t) {  // the targets t .. 2 remain
  if (t == 3) {
    if (!found++) { printf("  weights of the factors:"); for (auto &s : trace) printf(" %s", s.c_str()); puts(""); }
    return;
  }
  int wt = (t + 2) * d, spare = MAXP - steps - (3 - t);
  for (int w = wt; w >= (spare ? last : wt); w--) products(w, [&](const Value &p, const Digits &r, string name) {
    if (first && found) return;
    bool hit = false;
    if (w == wt) { Space one; push(one, p, r); Digits s = target[t].d; reduce(W[w], s); hit = reduce(one, s); }
    if (!hit && !spare) return;
    push(W[w], p, r); trace.push_back(name + (hit ? "!" : "")); finish(steps + 1, w, t + hit); trace.pop_back(); pop(W[w]);
  });
}
void begin(int steps, int last, int until) {  // Z'' takes the product number until
  for (int w = last; 4 * w < WEIGHTS; w++) products(w, [&](const Value &p, const Digits &r, string name) {
    if (first && found) return;
    size_t n = W[w].lines.size();
    push(W[w], p, r); trace.push_back(name);
    if (steps + 1 < until) begin(steps + 1, w, until);
    else for (size_t i = n; i < W[w].lines.size(); i++) {
      Value z = W[w].lines[i], u;
      if (z.v[M] || z.v[M + 1]) continue;
      denominators++;
      for (int m = 0; m < M + 2; m++) u.v[m] = m < M ? mul(z.v[m], inv(dblZ.v[m])) : 0;
      Value uu = u * u;
      target[0] = uu * dblX; target[1] = uu * u * dblN; target[2] = uu * uu * dblL; d = w;
      trace.back() = name + "!"; finish(steps + 1, w, 0); trace.back() = name;
    }
    trace.pop_back(); pop(W[w]);
  });
}

int main(int argc, char **argv) {
  if (argc < 4) return 1;
  q = atoi(argv[1]);
  int given = !strcmp(argv[2], "free") ? 0 : strlen(argv[2]), a = given > 0 ? atoi(argv[3]) : 0, b = given > 1 ? atoi(argv[4]) : 0;
  MAXP = atoi(argv[3 + given]); first = argc > 4 + given;
  k = q <= 7 || given == 2 ? 6 : 4; Q = 1;
  for (int i = 0; i < k; i++) Q *= q;
  all_digits = (M + 2) * k; used_digits = M * k;
  for (int i = 1; i < q; i++) for (int j = 1; j < q; j++) if (i * j % q == 1) inv_q[i] = j;
  mt19937 g(1);
  for (int n = 0; n < Q - 1;) {  // a primitive polynomial, by trial
    vector<int> f(k), s(k); for (int &c : f) c = g() % q;
    ex.assign(2 * Q, 0); lg.assign(Q, -1); s[0] = 1;
    for (n = 0; n < Q - 1; n++) {
      int x = 0; for (int i = k - 1; i >= 0; i--) x = x * q + s[i];
      if (!x || lg[x] >= 0) break;
      lg[x] = n; ex[n] = x;
      int t = s[k - 1]; for (int i = k - 1; i > 0; i--) s[i] = (s[i - 1] + t * f[i]) % q;
      s[0] = t * f[0] % q;
    }
  }
  for (int i = Q - 1; i < 2 * Q; i++) ex[i] = ex[i - (Q - 1)];
  auto unit = [&] { return 1 + (int)(g() % (Q - 1)); };
  Value X, N, L, Z;
  for (int m = 0; m < M + 2;) {
    int x = unit(), n = m == M ? 0 : unit(), z = m == M + 1 ? 0 : unit(), l = unit();
    if (given > 0) l = add(mul(3, mul(x, x)), mul(mod(a), power(z, 4)));
    if (given > 1) {
      int r = mul(4, add(power(x, 3), add(mul(mod(a), mul(x, power(z, 4))), mul(mod(b), power(z, 6)))));
      if (m == M ? r != 0 : !r || lg[r] % 2) continue;
      if (m != M) n = mul(ex[lg[r] / 2], g() & 1 ? 1 : q - 1);
    }
    X.v[m] = x; N.v[m] = n; L.v[m] = l; Z.v[m] = z; m++;
  }
  for (Value *e : {&X, &N, &L, &Z}) to_digits(*e);
  Value gg = N * N, A = L * L, v = gg * X, D = plus_times(A, mod(-3), v), NZ = N * Z;
  dblX = plus_times(A, mod(-2), v); dblN = plus_times(gg * gg, 2, L * D); dblL = plus_times(D * D, 1, L * dblN);
  dblZ = plus_times(NZ, mod(-2), NZ);
  push(W[1], Z, Z.d); push(W[2], X, X.d); push(W[3], N, N.d); push(W[4], L, L.d);
  for (int until = 1; until <= MAXP - 3; until++) begin(0, 2, until);
  printf("q = %d, %s", q, given ? "" : "free a");
  if (given) printf("a = %d", a);
  if (given > 1) printf(", b = %d", b);
  printf(", at most %d multiplications: %s (%lld denominators tried)\n", MAXP, found ? "found" : "none", denominators);
}
