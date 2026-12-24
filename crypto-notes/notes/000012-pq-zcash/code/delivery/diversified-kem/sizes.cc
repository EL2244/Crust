// The product steps of kem.c (scalar build, cut out by gen.sh as bin/steps.h), run on bounds: each value stands for the largest size that it can have.
// Fails unless all sums and results stay below 2^15 and the last residues below 2^13. Then each reduction is left out, one level at a time.
// stdout: the line for tables.out; stderr: bounds for test.c.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <set>
#define AL
#define INL static
#define NI static
#define LN 1
#define restrict
#include "tables.h"
static long top, last, skip;
static std::set<long> used;
struct B { // a residue
    long m;
    B(long x = 0) : m(labs(x)) {}
};
static B sized(long x) { return top = std::max(top, x), B(x); }
static B operator+(B a, B b) { return sized(a.m + b.m); }
static B operator-(B a, B b) { return a + b; }
static B &operator+=(B &a, B b) { return a = a + b; }
static B operator*(B, B) { return 0; } // w / p mod 2^16, which wraps
struct U {                             // a 32-bit word: m bounds each of its halves
    long m;
    operator B() const { return m; }
    U operator+(int) const { return *this; }
    U operator>>(int) const { return *this; }
};
typedef B i16, vd, vh;
typedef U u32, i32;
enum { VD = 1, VH = 1, N = 256, M = 1024 };
static B red(B a, int p, long site) {
    used.insert(site);
    return site == skip ? a : sized((16384L * PR[p] + a.m * labs(32768 - PR[p] * RV[p])) / 32768);
}
#define ALL(T, w, i) B((w)[(i) & 3])
#define MUL(T, a, w, v, i) sized(((a).m * B(w).m + 32768L * PR[(i) & 3]) / 65536)
#define RED(T, a, i) red(a, (i) & 3, __COUNTER__)
static void crt(U *, const B *a, int n) {
    for (int i = 0; i < 4 * n; i++) last = std::max(last, a[i].m);
}
#include "steps.h"
static B A[16 * M], V[4 * M], S[4 * M], Y[4 * M], Z[4 * M];
static void most(const B *a, int n) {
    long m[4] = {};
    for (int i = 0; i < n; i++) m[i & 3] = std::max(m[i & 3], a[i].m);
    if (skip < 0) fprintf(stderr, "{%ld,%ld,%ld,%ld},", m[0], m[1], m[2], m[3]);
}
static bool fits() {
    static U x[4 * M], o[M];
    top = last = 0;
    std::fill(x, x + 4 * M, U{32768}), fwd16(A, x), fwd4(V, x);
    std::fill(x, x + M, U{442}), fwdn(S, x); // 68 for r and s, 442 for key-shaped errors
    mulrA(Y, A, S), inv4(o, Y), dot(o, V, S), mulAs(Y, A, S);
    most(A, 16 * M), most(S, 4 * M), most(Y, 4 * M);
    for (int i = 0; i < 4 * M; i++) Z[i] = Y[i] - Y[i]; // as in timing.sh
    inv4(o, Y), small(Z), inv4(o, Z);
    return top < 1 << 15 && last < 1 << 13;
}
int main() {
    skip = -1, fputs("static const int16_t MOST[3][4]={", stderr);
    bool ok = fits();
    fputs("}; // the two factors, and a sum of four products\n", stderr);
    printf("products: largest sum or result %ld, largest last residue %ld; ", top, last);
    int needed = 0;
    for (long site : std::set<long>(used)) skip = site, needed += !fits();
    printf("%d of %zu reductions are needed for these bounds\n", needed, used.size());
    return !ok;
}
