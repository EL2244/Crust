// gcc -O3 -march=native convolution.c; arg: log h
// one column's contribution to c by convolution over F_{p^2}, p=2^61-1, i^2=-1; checked against the pair loop
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <time.h>
typedef uint64_t u;
typedef unsigned __int128 U;
const u P = (1ULL << 61) - 1;
typedef struct {
    u a, b;
} E;
static inline u red(u x) {
    u y = (x & P) + (x >> 61);
    return y >= P ? y - P : y;
}
static inline u r2(U x) { return red(((u)x & P) + ((u)(x >> 61) & P) + (u)(x >> 122)); }
static inline u ml(u a, u b) { return r2((U)a * b); }
static inline E em(E x, E y) { return (E){r2((U)x.a * y.a + (U)x.b * (P - y.b)), r2((U)x.a * y.b + (U)x.b * y.a)}; }
u pw(u a, u e) {
    u r = 1;
    for (; e; e >>= 1, a = ml(a, a))
        if (e & 1) r = ml(r, a);
    return r;
}
E ep(E a, u e) {
    E r = {1, 0};
    for (; e; e >>= 1, a = em(a, a))
        if (e & 1) r = em(r, a);
    return r;
}
u st = 7;
u g() {
    st += 0x9E3779B97F4A7C15ULL;
    u z = st;
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}
E *w;
size_t n; // w[s+j]=root of order 2s to the j
void dif(E *x, size_t m) {
    if (m == 1) return;
    size_t s = m / 2;
    for (size_t j = 0; j < s; j++) {
        E a = x[j], b = x[j + s];
        x[j] = (E){red(a.a + b.a), red(a.b + b.b)};
        x[j + s] = em((E){red(a.a + P - b.a), red(a.b + P - b.b)}, w[s + j]);
    }
    dif(x, s);
    dif(x + s, s);
}
void dit(E *x, size_t m) {
    if (m == 1) return;
    size_t s = m / 2;
    dit(x, s);
    dit(x + s, s);
    for (size_t j = 0; j < s; j++) {
        E c = w[s + j];
        c.b = c.b ? P - c.b : 0;
        E a = x[j], b = em(x[j + s], c);
        x[j] = (E){red(a.a + b.a), red(a.b + b.b)};
        x[j + s] = (E){red(a.a + P - b.a), red(a.b + P - b.b)};
    }
}
double now() {
    struct timespec t;
    clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t);
    return t.tv_sec + t.tv_nsec * 1e-9;
}
int main(int c, char **v) {
    int lg = c == 2 ? atoi(v[1]) : 0;
    if (lg < 1 || lg > 30) return puts("usage: convolution LOG_H  (1 to 30)"), 2;
    size_t h = 1ULL << lg;
    n = 2 * h;
    E r;
    for (;;) {
        r = ep((E){g() % P, g() % P}, P - 1);
        r = ep(r, (1ULL << 61) / n);
        E t = ep(r, n / 2);
        if (t.a == P - 1 && t.b == 0) break;
    }
    w = malloc(16 * n);
    for (size_t s = n / 2; s; s /= 2, r = em(r, r)) {
        E t = {1, 0};
        for (size_t j = 0; j < s; j++, t = em(t, r)) w[s + j] = t;
    }
    E *k = calloc(n, 16), *x = calloc(n, 16);
    u *iv = malloc(8 * h), *A = malloc(8 * h), *B = malloc(8 * h), *C = malloc(8 * h), ni = pw(n, P - 2);
    for (size_t d = 1; d < h; d++) {
        iv[d] = pw(d, P - 2);
        k[d].a = ml(iv[d], ni);
        k[n - d].a = P - k[d].a;
    }
    dif(k, n);
    for (size_t i = 0; i < h; i++) {
        int o = g() & 1;
        A[i] = !o || (g() % 64 == 0);
        B[i] = o ? (1ULL << 33) + (g() >> 31) : 0;
    }
    double t = now();
    for (size_t i = 0; i < h; i++) x[i] = (E){A[i], B[i]};
    dif(x, n);
    for (size_t i = 0; i < n; i++) x[i] = em(x[i], k[i]);
    dit(x, n);
    for (size_t i = 0; i < h; i++) C[i] = r2((U)A[i] * x[i].b + (U)B[i] * x[i].a);
    t = now() - t;
    int ok = 1;
    for (int q = 0; q < 40; q++) {
        size_t X = g() % h;
        u s = 0;
        for (size_t Y = 0; Y < h; Y++)
            if (Y != X) {
                u i = X > Y ? iv[X - Y] : P - iv[Y - X];
                if (A[X]) s = red(s + ml(B[Y], i));
                if (A[Y]) s = red(s + P - ml(B[X], P - i));
            }
        ok &= s == C[X];
    }
    printf("h=2^%d half-full column, h/2 probes: %.4f s by convolution, matches pair loop on 40 rows: %d; pairs %.3g\n",
           lg, t, ok, h * (double)h / 4);
    return !ok;
}
