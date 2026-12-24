// gcc -O2 -mpclmul decoder.c -o decoder;  ./decoder n k l
// The list decoder of a keel, over GF(2^64), with a count of its multiplications.
// A word has four rows of length n. The decoder lists all messages of 4k words whose encodings agree with it on A
// columns, where A is the least threshold that Sudan's algorithm reaches with degree l in Y.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <wmmintrin.h>
typedef unsigned long long u;
enum { ROWS = 4, BASE = 5, MAXL = 16 };
static u count;
static int n, k, l, L, A;

/* ---- the field GF(2)[x]/(x^64+x^4+x^3+x+1) ---- */
static inline u mul(u a, u b) {
    count++;
    __m128i p = _mm_clmulepi64_si128(_mm_cvtsi64_si128(a), _mm_cvtsi64_si128(b), 0);
    u lo = _mm_cvtsi128_si64(p), hi = _mm_cvtsi128_si64(_mm_srli_si128(p, 8));
    hi ^= hi >> 60 ^ hi >> 61 ^ hi >> 63;
    return lo ^ hi ^ hi << 1 ^ hi << 3 ^ hi << 4;
}
static u squares(u a, int t) {
    while (t--) a = mul(a, a);
    return a;
}
static u inv(u a) { // a^(2^64-2): 63 squarings and 10 products
    u b = a;        // a^(2^t-1) for t = 1, 3, 7, ..., 63
    for (int t = 1; t < 63; t = 2 * t + 1) b = mul(squares(mul(squares(b, t), b), 1), a);
    return mul(b, b);
}
static u seed = 88172645463325252ULL;
static u rnd(void) {
    seed ^= seed << 13;
    seed ^= seed >> 7;
    return seed ^= seed << 17;
}
static void *mem(size_t words) { return calloc(words, 8); }
static int lg(long x) {
    int m = 0;
    while (1L << m < x) m++;
    return m;
}

/* ---- points and transforms. With a Cantor basis b_0 = 1, b_i^2 + b_i = b_(i-1), the point w(x) sums the b_i over the
   bits of x. W_i, the i-fold composition of X^2 + X, vanishes on w(x) for x < 2^i and sends w(x) to w(x >> i). The
   basis of Lin, Chung and Han is X_j = the product of W_i over the bits of j. ---- */
static u basis[64], wlo[1 << 16], whi[1 << 16];
static inline u w(u x) { return wlo[x & 0xffff] ^ whi[x >> 16]; }
static void setup(void) {
    u img[64], pre[64];
    int have[64] = {0}; // echelon form of y -> y^2 + y
    for (int i = 0; i < 64; i++) {
        u y = 1ULL << i, v = mul(y, y) ^ y;
        for (int t = 63; t >= 0 && v; t--)
            if (v >> t & 1) {
                if (!have[t]) {
                    have[t] = 1;
                    img[t] = v;
                    pre[t] = y;
                    break;
                }
                v ^= img[t];
                y ^= pre[t];
            }
    }
    basis[0] = 1;
    for (int i = 1; i < 64; i++) {
        u v = basis[i - 1], y = 0;
        for (int t = 63; t >= 0; t--)
            if (v >> t & 1) {
                v ^= img[t];
                y ^= pre[t];
            }
        basis[i] = y;
    }
    for (int x = 1; x < 1 << 16; x++) {
        int t = __builtin_ctz(x);
        wlo[x] = wlo[x & (x - 1)] ^ basis[t];
        whi[x] = whi[x & (x - 1)] ^ basis[16 + t];
    }
}
static void fft(u *a, int m, u at) { // coefficients to values at w(at), ..., w(at + 2^m - 1)
    for (int i = m - 1; i >= 0; i--)
        for (long j = 0, h = 1L << i; j < 1L << m; j += 2 * h) {
            u t = w((at + j) >> i);
            for (long x = j; x < j + h; x++) {
                a[x] ^= mul(t, a[x + h]);
                a[x + h] ^= a[x];
            }
        }
}
static void ifft(u *a, int m, u at) {
    for (int i = 0; i < m; i++)
        for (long j = 0, h = 1L << i; j < 1L << m; j += 2 * h) {
            u t = w((at + j) >> i);
            for (long x = j; x < j + h; x++) {
                a[x + h] ^= a[x];
                a[x] ^= mul(t, a[x + h]);
            }
        }
}
static void shift(u *a, int m, u at) { // f(X) to f(X + w(at)), in the basis X_j
    for (int i = 0; i < m; i++)
        for (long j = 0, h = 1L << i; j < 1L << m; j += 2 * h)
            for (long x = j; x < j + h; x++) a[x] ^= mul(w(at >> i), a[x + h]);
}
static inline void lower(u *a, int i, u q) { // adds q (W_i - X^(2^i)); the coefficients of W_i are the binomials mod 2
    for (int j = 0; j < i; j++)
        if ((j & i) == j) a[1L << j] ^= q;
}
static void to_basis(u *a, int m) { // powers of X to the basis X_j, by additions only
    if (!m) return;
    long h = 1L << (m - 1);
    for (long d = h - 1; d >= 0; d--) lower(a + d, m - 1, a[h + d]);
    to_basis(a, m - 1);
    to_basis(a + h, m - 1);
}
static void to_powers(u *a, int m) {
    if (!m) return;
    long h = 1L << (m - 1);
    to_powers(a, m - 1);
    to_powers(a + h, m - 1);
    for (long d = 0; d < h; d++) lower(a + d, m - 1, a[h + d]);
}

/* ---- step 1: interpolation. Koetter's algorithm, with its row operations multiplied together along a binary tree of
   cosets. A node of 2^m points gives an L x L matrix of polynomials of degree at most 2^m: coefficients c (2^m + 1
   each) and values v on its points. ---- */
typedef struct {
    u *c, *v;
} Mat;
static long deg[MAXL]; // weighted degree of each row
static const char *absent;
static int least(void) {
    int r = 0;
    for (int i = 1; i < L; i++)
        if (deg[i] < deg[r]) r = i;
    return r;
}
static void values(const u *c, int m, u at, u *out) { // degree at most 2^m, on a coset, where X_(2^m) is constant
    memcpy(out, c, 8L << m);
    out[0] ^= mul(c[1L << m], w(at >> m));
    fft(out, m, at);
}
static Mat leaf(long at, u *res) {
    int S = 1 << BASE;
    Mat p = {mem(L * L * (S + 1)), mem(L * L * S)};
    for (int i = 0; i < L; i++) p.c[(i * L + i) * (S + 1)] = 1;
    for (int t = 0; t < S && at + t < n; t++) {
        int r = -1;
        for (int i = 0; i < L; i++)
            if (res[t * L + i] && (r < 0 || deg[i] < deg[r])) r = i;
        if (r < 0 || absent[at + t]) continue;
        u s = inv(res[t * L + r]), x = w(at + t);
        for (int i = 0; i < L; i++)
            if (i != r) {
                u q = mul(res[t * L + i], s);
                for (int j = 0; j < L; j++)
                    for (int d = 0; d <= t; d++)
                        p.c[(i * L + j) * (S + 1) + d] ^= mul(q, p.c[(r * L + j) * (S + 1) + d]);
                for (int y = t + 1; y < S; y++) res[y * L + i] ^= mul(q, res[y * L + r]);
            }
        for (int j = 0; j < L; j++) {
            u *c = p.c + (r * L + j) * (S + 1);
            for (int d = t + 1; d > 0; d--) c[d] = c[d - 1] ^ (d <= t ? mul(x, c[d]) : 0);
            c[0] = mul(x, c[0]);
        }
        for (int y = t + 1; y < S; y++) res[y * L + r] = mul(res[y * L + r], w(at + y) ^ x);
        deg[r]++;
    }
    for (int e = 0; e < L * L; e++) {
        u *c = p.c + e * (S + 1);
        lower(c, BASE, c[S]);
        to_basis(c, BASE);
        values(c, BASE, at, p.v + e * S);
    }
    return p;
}
// res holds, for each point, the value of each row there. On the last branch only the row of least degree is kept.
static Mat node(int m, long at, u *res, int last) {
    if (m == BASE) return leaf(at, res);
    long S = 1L << m, N = S / 2;
    int empty = at + N >= n;
    Mat a = node(m - 1, at, res, last && empty), p = {mem(L * L * (S + 1)), mem(L * L * S)};
    int r0 = last ? least() : 0, r1 = last ? r0 + 1 : L;
    if (empty) {
        for (int e = r0 * L; e < r1 * L; e++) {
            memcpy(p.c + e * (S + 1), a.c + e * (N + 1), 8 * (N + 1));
            memcpy(p.v + e * S, a.v + e * N, 8 * N);
            values(a.c + e * (N + 1), m - 1, at + N, p.v + e * S + N);
        }
        free(a.c);
        free(a.v);
        return p;
    }
    u *a2 = mem(L * L * N), *b1 = mem(L * L * N), t[MAXL];
    for (int e = 0; e < L * L; e++) values(a.c + e * (N + 1), m - 1, at + N, a2 + e * N);
    for (long x = 0; x < N; x++) {
        u *f = res + (N + x) * L;
        for (int i = 0; i < L; i++) {
            t[i] = 0;
            for (int j = 0; j < L; j++) t[i] ^= mul(a2[(i * L + j) * N + x], f[j]);
        }
        memcpy(f, t, 8 * L);
    }
    Mat b = node(m - 1, at + N, res + N * L, last);
    r0 = last ? least() : 0;
    r1 = last ? r0 + 1 : L;
    for (int e = r0 * L; e < r1 * L; e++) values(b.c + e * (N + 1), m - 1, at, b1 + e * N);
    for (int i = r0; i < r1; i++)
        for (int j = 0; j < L; j++) {
            u *v = p.v + (i * L + j) * S, *c = p.c + (i * L + j) * (S + 1);
            for (int h = 0; h < L; h++) {
                long e = i * L + h, f = h * L + j;
                for (long x = 0; x < N; x++) {
                    v[x] ^= mul(b1[e * N + x], a.v[f * N + x]);
                    v[N + x] ^= mul(b.v[e * N + x], a2[f * N + x]);
                }
                c[S] ^= mul(b.c[e * (N + 1) + N], a.c[f * (N + 1) + N]);
            }
            memcpy(c, v, 8 * S);
            ifft(c, m, at);
            c[0] ^= mul(c[S], w(at >> m));
        }
    free(a.c);
    free(a.v);
    free(b.c);
    free(b.v);
    free(a2);
    free(b1);
    return p;
}
static u *interpolate(const u *f, int a) { // Q of least weighted degree, as L polynomials of 2^a >= A coefficients
    int M = lg(n);
    u *res = mem(L << M), *Q = mem((long)L << a);
    for (long x = 0; x < n; x++) {
        res[x * L] = 1;
        res[x * L + 1] = f[x];
        for (int j = 2; j < L; j++) res[x * L + j] = mul(res[x * L + j - 1], f[x]);
    }
    for (int j = 0; j < L; j++) deg[j] = (long)j * (k - 1);
    Mat p = node(M, 0, res, 1);
    int r = least();
    if (deg[r] >= A) {
        puts("degree too high");
        exit(1);
    }
    for (int j = 0; j < L; j++) memcpy(Q + ((long)j << a), p.c + (r * L + j) * ((1L << M) + 1), 8L << a);
    free(p.c);
    free(p.v);
    free(res);
    return Q;
}

/* ---- small polynomials in Y, with the degree in d (-1 for zero) ---- */
typedef struct {
    int d;
    u c[2 * MAXL];
} Y;
static void trim(Y *a) {
    while (a->d >= 0 && !a->c[a->d]) a->d--;
}
static Y divide(Y *a, const Y *b) { // without inversions: a becomes a multiple of the remainder, and a multiple of the
                                    // quotient is returned
    Y q = {a->d - b->d, {0}};
    for (int s = a->d - b->d; s >= 0; s--) {
        u x = a->c[b->d + s], y = b->c[b->d];
        a->c[b->d + s] = 0;
        for (int i = 0; i < b->d + s; i++) a->c[i] = mul(a->c[i], y) ^ (i >= s ? mul(x, b->c[i - s]) : 0);
        for (int i = s + 1; i <= q.d; i++) q.c[i] = mul(q.c[i], y);
        q.c[s] = x;
    }
    trim(a);
    return q;
}
static void reduce(Y *a, const Y *b) {
    for (trim(a); a->d >= b->d; trim(a)) {
        int s = a->d - b->d;
        u x = a->c[a->d], y = b->c[b->d];
        a->c[a->d] = 0;
        for (int i = 0; i < a->d; i++) a->c[i] = mul(a->c[i], y) ^ (i >= s ? mul(x, b->c[i - s]) : 0);
    }
}
static Y gcd(Y a, Y b) {
    while (b.d >= 0) {
        reduce(&a, &b);
        Y t = a;
        a = b;
        b = t;
    }
    return a;
}
// In characteristic 2, a / gcd(a, a') has the roots of odd multiplicity. Those that are not roots of the gcd are
// simple.
static int simple(Y a, Y *out) {
    Y d = {a.d - 1, {0}};
    for (int i = 1; i <= a.d; i += 2) d.c[i - 1] = a.c[i];
    trim(&d);
    Y g = gcd(a, d), odd = divide(&a, &g), h = gcd(odd, g);
    if (out)
        *out = divide(&odd, &h);
    else
        return odd.d - h.d;
    return out->d;
}
static void monic(Y *a) {
    u s = inv(a->c[a->d]);
    for (int i = 0; i <= a->d; i++) a->c[i] = mul(a->c[i], s);
}
static void split(Y r, const Y *frob, int i, u *root,
                  int *found) { // r has distinct roots in the field; Tr(2^i y) separates them
    if (r.d < 1) return;
    monic(&r);
    if (r.d == 1) {
        root[(*found)++] = r.c[0];
        return;
    }
    Y t = {MAXL, {0}};
    u b = 1ULL << i;
    for (int j = 0; j < 64; j++, b = mul(b, b))
        for (int e = 0; e <= frob[j].d; e++) t.c[e] ^= mul(b, frob[j].c[e]);
    trim(&t);
    Y g = gcd(r, t), rest = divide(&r, &g);
    split(g, frob, i + 1, root, found);
    split(rest, frob, i + 1, root, found);
}
static int roots(Y s, u *root) { // the roots in the field of a squarefree s
    if (s.d < 1) return 0;
    monic(&s);
    Y frob[65] = {{1, {0, 1}}};
    int found = 0;
    reduce(frob, &s);
    for (int j = 0; j < 64; j++) {
        Y t = {2 * frob[j].d, {0}};
        for (int e = 0; e <= frob[j].d; e++) t.c[2 * e] = mul(frob[j].c[e], frob[j].c[e]);
        if (frob[j].d < 0) t.d = -1;
        reduce(&t, &s);
        frob[j + 1] = t;
    }
    Y d = frob[64];
    d.d = MAXL;
    for (int e = 0; e <= frob[0].d; e++) d.c[e] ^= frob[0].c[e];
    trim(&d);
    split(gcd(s, d), frob, 0, root, &found);
    return found;
}

/* ---- step 2: among 2 l A points, one where Q keeps its degree in Y and has the most simple roots ---- */
static long choose(const u *Q, int a, Y *best) {
    long S = 1L << a, at = -1;
    int top = l, most = -1;
    u *v = mem(L * S);
    for (;; top--) {
        long x = 0;
        while (x < S && !Q[top * S + x]) x++;
        if (x < S) break;
    }
    for (long c = 0; c < 2L * l * A; c += S) {
        memcpy(v, Q, 8 * L * S);
        for (int j = 0; j < L; j++) fft(v + j * S, a, c);
        for (long x = 0; x < S && c + x < 2L * l * A; x++)
            if (v[top * S + x]) {
                Y y = {top, {0}};
                for (int j = 0; j <= top; j++) y.c[j] = v[j * S + x];
                int s = simple(y, 0);
                if (s > most) {
                    most = s;
                    at = c + x;
                    *best = y;
                }
            }
    }
    free(v);
    return at;
}

/* ---- step 3: Newton's iteration lifts each simple root to a power series ---- */
static void product(const u *x, const u *y, u *z, int m) { // modulo T^(2^m)
    long P = 1L << m;
    u *s = mem(2 * P), *t = mem(2 * P);
    memcpy(s, x, 8 * P);
    memcpy(t, y, 8 * P);
    to_basis(s, m);
    to_basis(t, m);
    fft(s, m + 1, 0);
    fft(t, m + 1, 0);
    for (long i = 0; i < 2 * P; i++) s[i] = mul(s[i], t[i]);
    ifft(s, m + 1, 0);
    to_powers(s, m + 1);
    memcpy(z, s, 8 * P);
    free(s);
    free(t);
}
static void lift(const u *Q, int a, u root, u *p, int kk) {
    long K = 1L << kk;
    u *q = mem(K), *d = mem(K), *v = mem(K);
    memset(p, 0, 8 * K);
    p[0] = root;
    for (int m = 0; m <= kk; m++) { // p is right modulo T^(2^(m-1)); q = Q(p), d = Q'(p) and v = 1/d
        long P = 1L << m;
        memcpy(q, Q + ((long)l << a), 8 * P);
        memset(d, 0, 8 * P);
        for (int j = l - 1; j >= 0; j--) {
            product(d, p, d, m);
            for (long i = 0; i < P; i++) d[i] ^= q[i];
            product(q, p, q, m);
            for (long i = 0; i < P; i++) q[i] ^= Q[((long)j << a) + i];
        }
        if (!m) {
            v[0] = inv(d[0]);
            continue;
        }
        product(v, v, v, m);
        product(v, d, v, m);
        product(q, v, q, m);
        for (long i = 0; i < P; i++) p[i] ^= q[i];
    }
    free(q);
    free(d);
    free(v);
}
static void encode(const u *p, int kk, u *c) { // c has room for n + 2^kk values
    for (long at = 0; at < n; at += 1L << kk) {
        memcpy(c + at, p, 8L << kk);
        fft(c + at, kk, at);
    }
}

/* ---- one row, and step 4: the join ---- */
typedef struct {
    u *p;
    char *agree;
} Cand;
static u part[4];
static int row(const u *f, Cand *out) {
    int a = lg(A), kk = lg(k), found = 0;
    u c0 = count, root[MAXL], *c = mem(n + (1L << kk));
    Y y, s;
    u *Q = interpolate(f, a);
    part[0] += count - c0;
    c0 = count;
    long at = choose(Q, a, &y);
    part[1] += count - c0;
    c0 = count;
    simple(y, &s);
    int r = roots(s, root);
    for (int j = 0; j < L; j++) {
        shift(Q + ((long)j << a), a, at);
        to_powers(Q + ((long)j << a), a);
    }
    for (int i = 0; i < r; i++) {
        u *p = mem(1L << kk);
        lift(Q, a, root[i], p, kk);
        memset(p + k, 0, 8 * ((1L << kk) - k));
        to_basis(p, kk);
        shift(p, kk, at);
        part[2] += count - c0;
        c0 = count;
        encode(p, kk, c);
        part[3] += count - c0;
        c0 = count;
        char *g = malloc(n);
        long agree = 0;
        for (long x = 0; x < n; x++) agree += g[x] = !absent[x] && c[x] == f[x];
        if (agree >= A)
            out[found++] = (Cand){p, g};
        else {
            free(p);
            free(g);
        }
    }
    part[2] += count - c0;
    free(Q);
    free(c);
    return found;
}
typedef struct {
    u *p[ROWS];
    char *agree;
} Member;
static int decode(u *f[ROWS], Member *list) {
    int size = 1;
    list[0].agree = memset(malloc(n), 1, n);
    for (int r = 0; r < ROWS; r++) {
        Cand c[MAXL];
        Member next[256];
        int found = row(f[r], c), kept = 0;
        for (int i = 0; i < size; i++)
            for (int j = 0; j < found; j++) {
                char *g = malloc(n);
                long agree = 0;
                for (long x = 0; x < n; x++) agree += g[x] = list[i].agree[x] & c[j].agree[x];
                if (agree < A) {
                    free(g);
                    continue;
                }
                next[kept] = list[i];
                next[kept].p[r] = c[j].p;
                next[kept++].agree = g;
            }
        memcpy(list, next, kept * sizeof *next);
        size = kept;
    }
    return size;
}

/* ---- tests: members planted on A columns (2A in the last test), among other contents ---- */
static int test(const char *name, int planted, int fill) {
    int kk = lg(k), hits = 0;
    u *f[ROWS], *msg[MAXL][ROWS], *c = mem(n + (2L << kk));
    char *gone = calloc(n, 1);
    long *order = mem(n);
    Member list[256];
    for (long x = 0; x < n; x++) {
        long y = rnd() % (x + 1);
        order[x] = order[y];
        order[y] = x;
    }
    for (int r = 0; r < ROWS; r++) {
        f[r] = mem(n);
        u *h = mem(2L << kk);
        if (fill == 2) {
            for (int i = 0; i < k; i++) h[i] = rnd();
            encode(h, kk, c);
        } // another codeword in each row ...
        if (fill == 3) {
            for (int i = 0; i < 2 * k - 2; i++) h[i] = rnd();
            encode(h, kk + 1, c);
        } // square roots: Q gets the factor Y^2 + h
        for (long x = 0; x < n; x++) {
            f[r][x] = fill == 2 ? c[x] : fill == 3 ? squares(c[x], 63) : rnd();
            if (fill == 2 && x % ROWS == r) f[r][x] = rnd(); // ... on different columns
        }
        free(h);
        for (int i = 0; i < planted; i++) {
            msg[i][r] = mem(1L << kk);
            for (int j = 0; j < k; j++)
                msg[i][r][j] = i && r == 0 && fill == 4 ? msg[0][0][j] : rnd(); // members that share a row
            encode(msg[i][r], kk, c);
            for (long x = (long)i * A; x < (long)(i + 1 + (fill == 5)) * A; x++) f[r][order[x]] = c[order[x]];
        }
    }
    if (fill == 1)
        for (long x = (long)planted * A; x < n; x++) gone[order[x]] = 1;
    absent = gone;
    memset(part, 0, sizeof part);
    int size = decode(f, list);
    for (int i = 0; i < planted; i++)
        for (int j = 0; j < size; j++) {
            int same = 1;
            for (int r = 0; r < ROWS; r++) same &= !memcmp(msg[i][r], list[j].p[r], 8L << kk);
            hits += same;
        }
    printf("%d %d %d %d %-8s planted %d found %d listed %d products %llu %llu %llu %llu\n", n, k, l, A, name, planted,
           hits, size, part[0], part[1], part[2], part[3]);
    return hits == planted;
}
int main(int argc, char **argv) {
    if (argc < 4) return 2;
    n = atoi(argv[1]);
    k = atoi(argv[2]);
    l = atoi(argv[3]);
    L = l + 1;
    setup();
    if (l < 1 || L > MAXL || k < 2 || n <= 1 << BASE) return 2;
    for (A = k;; A++) {
        long s = 0;
        for (int j = 0; j <= l; j++)
            if (A > (long)j * (k - 1)) s += A - (long)j * (k - 1);
        if (s > n) break;
    }
    if (2L * A > n) return 2; // the last test plants a member on 2A columns
    int most = n / A < l ? n / A : l;
    const char *name[] = {"random", "full", "erased", "rows", "roots", "shared", "twice"};
    int fill[] = {0, 0, 1, 2, 3, 4, 5}, ok = 1;
    for (int i = 0; i < 7; i++) ok &= test(name[i], i == 1 || i == 5 ? most : 1, fill[i]);
    return !ok;
}
