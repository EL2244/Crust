// gcc -O3 -march=native cascade.c -o cascade -lm; ./cascade m 16 20 20 (full cascade: log k, log n, w); ./cascade t
// (toy provers)
// The sieve cascade: prover, verifier, an extractor that reads only the log, and malicious provers. Demo field
// F_p[X]/(X^2-7), p=2^64-2^32+1; G = Keccak-f[1600] sponge, one call/query.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
#include <math.h>
typedef uint64_t u64;
typedef unsigned __int128 u128;
typedef uint32_t u32;
#define P 0xFFFFFFFF00000001ULL
static inline u64 ad(u64 a, u64 b) {
    u128 s = (u128)a + b;
    return s >= P ? s - P : s;
}
static inline u64 sb(u64 a, u64 b) { return a >= b ? a - b : a + (P - b); }
static inline u64 ml(u64 a, u64 b) {
    u128 x = (u128)a * b;
    u64 lo = x, hi = x >> 64, h1 = hi >> 32, h0 = hi & 0xFFFFFFFF;
    u64 t = lo >= P ? lo - P : lo;
    return ad(sb(t, h1), h0 * 0xFFFFFFFFULL % P);
}
u64 pw(u64 a, u64 e) {
    u64 r = 1;
    for (; e; e >>= 1, a = ml(a, a))
        if (e & 1) r = ml(r, a);
    return r;
}
u64 inv(u64 a) { return pw(a, P - 2); }
u64 root(int lg) { return pw(7, (P - 1) >> lg); }
void ntt(u64 *a, int lg, int iv) {
    u64 n = 1ULL << lg;
    for (u64 i = 1, j = 0; i < n; i++) {
        u64 b = n >> 1;
        for (; j & b; b >>= 1) j ^= b;
        j ^= b;
        if (i < j) {
            u64 t = a[i];
            a[i] = a[j];
            a[j] = t;
        }
    }
    static u64 *tw = 0;
    static int tl = -1;
    if (lg > tl) {
        free(tw);
        tl = lg;
        tw = malloc(8ULL << lg);
        u64 w = root(lg);
        tw[0] = 1;
        for (u64 i = 1; i < n; i++) tw[i] = ml(tw[i - 1], w);
    }
    for (int s = 1; s <= lg; s++) {
        u64 h = 1ULL << (s - 1), st = 1ULL << (tl - s), M = (1ULL << tl) - 1;
        for (u64 i = 0; i < n; i += 2 * h)
            for (u64 j = 0; j < h; j++) {
                u64 w = tw[(iv ? -(j * st) : j * st) & M], x = a[i + j], y = ml(a[i + j + h], w);
                a[i + j] = ad(x, y);
                a[i + j + h] = sb(x, y);
            }
    }
    if (iv) {
        u64 c = inv(n);
        for (u64 i = 0; i < n; i++) a[i] = ml(a[i], c);
    }
}
typedef struct {
    u64 a, b;
} F;
static inline F fa(F x, F y) { return (F){ad(x.a, y.a), ad(x.b, y.b)}; }
static inline F fs(F x, F y) { return (F){sb(x.a, y.a), sb(x.b, y.b)}; }
static inline F fm(F x, F y) { return (F){ad(ml(x.a, y.a), ml(7, ml(x.b, y.b))), ad(ml(x.a, y.b), ml(x.b, y.a))}; }
static const u64 RC[24] = {1,
                           0x8082,
                           0x800000000000808a,
                           0x8000000080008000,
                           0x808b,
                           0x80000001,
                           0x8000000080008081,
                           0x8000000000008009,
                           0x8a,
                           0x88,
                           0x80008009,
                           0x8000000a,
                           0x8000808b,
                           0x800000000000008b,
                           0x8000000000008089,
                           0x8000000000008003,
                           0x8000000000008002,
                           0x8000000000000080,
                           0x800a,
                           0x800000008000000a,
                           0x8000000080008081,
                           0x8000000000008080,
                           0x80000001,
                           0x8000000080008008};
#define R(x, n) (((x) << (n)) | ((x) >> (64 - (n))))
// Keccak-f[1600], following the step mappings of FIPS 202, Section 3.2. Lane (x,y) is A[x+5*y].
void kf(u64 *A) {
    static const int off[5][5] = {{0, 36, 3, 41, 18},
                                  {1, 44, 10, 45, 2},
                                  {62, 6, 43, 15, 61},
                                  {28, 55, 25, 21, 56},
                                  {27, 20, 39, 8, 14}}; // rho offsets, off[x][y]
    for (int r = 0; r < 24; r++) {
        u64 C[5], D[5], B[25];
        for (int x = 0; x < 5; x++) C[x] = A[x] ^ A[x + 5] ^ A[x + 10] ^ A[x + 15] ^ A[x + 20];
        for (int x = 0; x < 5; x++) D[x] = C[(x + 4) % 5] ^ R(C[(x + 1) % 5], 1);
        for (int x = 0; x < 5; x++)
            for (int y = 0; y < 5; y++) {
                u64 v = A[x + 5 * y] ^ D[x];
                B[y + 5 * ((2 * x + 3 * y) % 5)] = off[x][y] ? R(v, off[x][y]) : v;
            } // theta, rho, pi
        for (int y = 0; y < 5; y++)
            for (int x = 0; x < 5; x++)
                A[x + 5 * y] = B[x + 5 * y] ^ (~B[(x + 1) % 5 + 5 * y] & B[(x + 2) % 5 + 5 * y]); // chi
        A[0] ^= RC[r];
    }
} // iota
#define M 4
typedef struct {
    u64 t[4];
} Tag;
typedef struct {
    u64 j;
    F s[M];
} El;
int CAN = 1;
int canon(const El *e) {
    if (!CAN) return 1;
    for (int r = 0; r < M; r++)
        if (e->s[r].a >= P || e->s[r].b >= P) return 0;
    return 1;
}
typedef struct {
    Tag st;
    El e;
    u64 ty, c0;
} Log;
Log *lg_;
u64 nl, cap, nq;
int logon = 1;
// G(type, st, c, v, el) -> 17 words; types 0 bin, 1 root, 2 link, 3 fin, 4 salt
void G(u64 ty, const Tag *st, const Tag *c, u64 v, const El *e, u64 *o) {
    u64 s[25] = {0};
    s[0] = ty | (v << 8);
    memcpy(s + 1, st, 32);
    if (c) memcpy(s + 5, c, 32);
    if (e) memcpy(s + 9, e, 72);
    s[18] = 0x1f;
    s[20] = 1ULL << 63;
    kf(s);
    memcpy(o, s, 136);
    nq++;
    if (e && logon) {
        if (nl == cap) {
            cap = cap ? cap * 2 : 1024;
            lg_ = realloc(lg_, cap * sizeof(Log));
        }
        lg_[nl++] = (Log){*st, *e, ty, c ? c->t[0] : 0};
    }
}
typedef struct {
    int lk, ln, u, g, gam, e;
    u64 d;
} Lv;
int RB = 0; // RB>0: rho coordinates drawn from 2^RB values (toy provers)
typedef struct {
    u64 salt, v;
    El e[64];
} Cert;
u64 rs = 88172645463325252ULL;
u64 rnd() {
    rs ^= rs << 13;
    rs ^= rs >> 7;
    rs ^= rs << 17;
    return rs;
}
F rf() { return (F){rnd() % P, rnd() % P}; }
Tag salted(Tag st, u64 salt) {
    u64 o[17];
    G(4, &st, 0, salt, 0, o);
    Tag r;
    memcpy(&r, o, 32);
    return r;
}
void getrho(u64 *o, F *rho) {
    rho[0] = (F){1, 0};
    for (int r = 1; r < M; r++)
        rho[r] = RB ? (F){1 + (o[4 + 2 * r] & ((1ULL << RB) - 1)), 0} : (F){o[4 + 2 * r] % P, o[5 + 2 * r] % P};
}
F *encode(F *U, int rows, int lk, int ln) {
    u64 k = 1ULL << lk, n = 1ULL << ln;
    F *C = malloc(n * rows * 16);
    u64 *t = malloc(8 * n);
    for (int r = 0; r < rows; r++)
        for (int h = 0; h < 2; h++) {
            memset(t, 0, 8 * n);
            for (u64 i = 0; i < k; i++) t[i] = h ? U[r * k + i].b : U[r * k + i].a;
            ntt(t, ln, 0);
            for (u64 j = 0; j < n; j++)
                if (h)
                    C[j * rows + r].b = t[j];
                else
                    C[j * rows + r].a = t[j];
        }
    free(t);
    return C;
}
F *fold(F *U, int lk, F *rho) {
    u64 k = 1ULL << lk;
    F *V = malloc(16 * k);
    for (u64 i = 0; i < k; i++) {
        F x = {0, 0};
        for (int r = 0; r < M; r++) x = fa(x, fm(rho[r], U[r * k + i]));
        V[i] = x;
    }
    return V;
}
u32 *hd, *nx;
F *Cw;
Lv *L;
Tag S;
Cert *ct;
u64 fin[17], nfound;
int countall = 0;
El el(u64 j) {
    El e;
    e.j = j;
    memcpy(e.s, Cw + j * M, 16 * M);
    return e;
}
int dfs(int l, Tag c, u64 bin) {
    for (u32 j = hd[bin]; j != ~0u; j = nx[j]) {
        El e = el(j);
        u64 o[17];
        int last = l == L->u - 1;
        G(last ? 3 : 2, &S, &c, l, &e, o);
        ct->e[l] = e;
        if (last) {
            if (!(o[4] & ((1ULL << L->gam) - 1))) {
                nfound++;
                memcpy(fin, o, 136);
                if (!countall) return 1;
            }
        } else {
            Tag c2;
            memcpy(&c2, o, 32);
            if (dfs(l + 1, c2, o[4] & ((1ULL << L->ln) - 1))) return 1;
        }
    }
    return 0;
}
// search using only A of the n columns of Cw (A=n honest); returns roots tried or 0
u64 search(Lv *lv, Tag st, u64 A, Cert *c, u64 dmax) {
    L = lv;
    S = st;
    ct = c;
    u64 n = 1ULL << lv->ln;
    hd = malloc(4 * n);
    nx = malloc(4 * n);
    memset(hd, 255, 4 * n);
    u64 o[17], ret = 0;
    for (u64 a = 0; a < A; a++) {
        u64 j = (a * 2654435761ULL + 12345) & (n - 1);
        El e = el(j);
        G(0, &st, 0, 0, &e, o);
        u64 b = o[4] & (n - 1);
        nx[j] = hd[b];
        hd[b] = j;
    }
    for (u64 v = 0; v < dmax; v++) {
        G(1, &st, 0, v, 0, o);
        if (o[5] & ((1ULL << lv->g) - 1)) continue;
        Tag t;
        memcpy(&t, o, 32);
        c->v = v;
        if (dfs(0, t, o[4] & (n - 1))) {
            ret = v + 1;
            break;
        }
    }
    free(hd);
    free(nx);
    return ret;
}
int verify(Lv *lv, Tag st0, Cert *c, F *rho, Tag *nxt, Tag *stS, u64 *clast) {
    Tag st = salted(st0, c->salt);
    *stS = st;
    u64 o[17], p[17], n = 1ULL << lv->ln;
    if (c->v >= lv->d) return 0;
    G(1, &st, 0, c->v, 0, o);
    if (o[5] & ((1ULL << lv->g) - 1)) return 0;
    for (int l = 0; l < lv->u; l++) {
        if (c->e[l].j >= n || !canon(&c->e[l])) return 0;
        G(0, &st, 0, 0, &c->e[l], p);
        if ((p[4] ^ o[4]) & (n - 1)) return 0;
        Tag t;
        memcpy(&t, o, 32);
        *clast = t.t[0];
        G(l == lv->u - 1 ? 3 : 2, &st, &t, l, &c->e[l], o);
    }
    if (o[4] & ((1ULL << lv->gam) - 1)) return 0;
    getrho(o, rho);
    memcpy(nxt, o, 32);
    return 1;
}
u64 *pm(u64*a,u64 na,u64*b,u64 nb){
    u64 n = na + nb - 1;
    u64 *r;
    if (na < 24 || nb < 24) {
        r = calloc(n, 8);
        for (u64 i = 0; i < na; i++)
            for (u64 j = 0; j < nb; j++) r[i + j] = ad(r[i + j], ml(a[i], b[j]));
        return r;
    }
    int l = 0;
    while ((1ULL << l) < n) l++;
    r = calloc(1ULL << l, 8);
    u64 *t = calloc(1ULL << l, 8);
    memcpy(r, a, 8 * na);
    memcpy(t, b, 8 * nb);
    ntt(r, l, 0);
    ntt(t, l, 0);
    for (u64 i = 0; i < (1ULL << l); i++) r[i] = ml(r[i], t[i]);
    ntt(r, l, 1);
    free(t);
    return r;
}
u64 *van(u64 *x, u64 n) {
    if (n == 1) {
        u64 *r = malloc(16);
        r[0] = sb(0, x[0]);
        r[1] = 1;
        return r;
    }
    u64 h = n / 2, *a = van(x, h), *b = van(x + h, n - h), *r = pm(a,h+1,b,n-h+1);
    free(a);
    free(b);
    return r;
}
// decode interleaved RS from points pts[0..np): returns U or 0
F *decode(El *pt, u64 np, int lk, int ln, int pass) {
    u64 k = 1ULL << lk, n = 1ULL << ln;
    if (np < k) return 0;
    u64 w = root(ln), *x = malloc(8 * np);
    for (u64 i = 0; i < np; i++) x[i] = pw(w, pt[i].j);
    u64 *Z = van(x, np), *t = calloc(n, 8);
    for (u64 i = 1; i <= np; i++) t[(i - 1) & (n - 1)] = ad(t[(i - 1) & (n - 1)], ml(Z[i], i));
    ntt(t, ln, 0);
    u64 *wt = malloc(8 * np);
    for (u64 i = 0; i < np; i++) wt[i] = inv(t[pt[i].j]);
    u64 ns = np - k;
    F *U = 0;
    u64 co[2 * M];
    for (int i = 0; i < 2 * M; i++) co[i] = rnd() % P;
    memset(t, 0, 8 * n);
    for (u64 i = 0; i < np; i++) {
        u64 y = 0;
        for (int r = 0; r < M; r++) y = ad(y, ad(ml(co[2 * r], pt[i].s[r].a), ml(co[2 * r + 1], pt[i].s[r].b)));
        t[pt[i].j] = ml(y, wt[i]);
    }
    ntt(t, ln, 0);
    int nz = 0;
    for (u64 i = 0; i < ns; i++) nz |= t[i] != 0;
    if (nz) {
        if (pass) goto out;
        u64 *C = calloc(ns + 2, 8), *B = calloc(ns + 2, 8), *T = malloc(8 * (ns + 2)), Ld = 0, m = 1, b = 1;
        C[0] = B[0] = 1; // Berlekamp-Massey
        for (u64 i = 0; i < ns; i++) {
            u64 d = t[i];
            for (u64 j = 1; j <= Ld; j++) d = ad(d, ml(C[j], t[i - j]));
            if (!d) {
                m++;
                continue;
            }
            u64 q = ml(d, inv(b));
            memcpy(T, C, 8 * (ns + 2));
            for (u64 j = 0; j + m < ns + 2; j++) C[j + m] = sb(C[j + m], ml(q, B[j]));
            if (2 * Ld <= i) {
                Ld = i + 1 - Ld;
                memcpy(B, T, 8 * (ns + 2));
                b = d;
                m = 1;
            } else
                m++;
        }
        u64 q = 0;
        for (u64 i = 0; i < np; i++) {
            u64 y = 0;
            for (u64 j = 0; j <= Ld; j++) y = ad(ml(y, x[i]), C[j]);
            if (y) pt[q++] = pt[i];
        }
        if (2 * Ld <= ns && np - q == Ld) U = decode(pt, q, lk, ln, 1);
        free(C);
        free(B);
        free(T);
        goto out;
    }
    U = malloc(16 * M * k);
    for (int r = 0; r < 2 * M; r++) {
        memset(t, 0, 8 * n);
        for (u64 i = 0; i < np; i++) t[pt[i].j] = ml(r & 1 ? pt[i].s[r / 2].b : pt[i].s[r / 2].a, wt[i]);
        ntt(t, ln, 0);
        u64 *rv = malloc(8 * np);
        for (u64 i = 0; i < np; i++) rv[i] = t[np - 1 - i];
        u64 *pr = pm(Z,np+1,rv,np);
        for (u64 i = 0; i < k; i++) {
            if (r & 1)
                U[(r / 2) * k + i].b = pr[np + i];
            else
                U[(r / 2) * k + i].a = pr[np + i];
        }
        free(rv);
        free(pr);
    }
out:
    free(x);
    free(Z);
    free(t);
    free(wt);
    return U;
}
F *extract(Lv *lv, Tag st, u64 clast, El *elast, F *rho, F *Unext, int ordered) {
    u64 n = 1ULL << lv->ln, k = 1ULL << lv->lk;
    F *fp = encode(Unext, 1, lv->lk, lv->ln);
    u64 *sl = calloc(n, 8);
    for (u64 i = 0; i < nl; i++) {
        Log *q = lg_ + i;
        if (memcmp(&q->st, &st, 32) || q->e.j >= n || !canon(&q->e)) continue;
        F x = {0, 0};
        for (int r = 0; r < M; r++) x = fa(x, fm(rho[r], q->e.s[r]));
        if (x.a == fp[q->e.j].a && x.b == fp[q->e.j].b) {
            u64 *z = sl + q->e.j;
            if (!*z)
                *z = i + 1;
            else if (*z != ~0ULL && memcmp(&lg_[*z - 1].e, &q->e, 72))
                *z = ~0ULL;
        }
        if (ordered && q->ty == 3 && q->c0 == clast && !memcmp(&q->e, elast, 72)) break;
    }
    u64 mx = k + 2 * lv->e, np = 0;
    if (mx > n - 1) mx = n - 1;
    El *pt = malloc(sizeof(El) * mx);
    for (u64 j = 0; j < n; j++)
        if (sl[j] && sl[j] != ~0ULL && np < mx) pt[np++] = lg_[sl[j] - 1].e;
    F *U = decode(pt, np, lv->lk, lv->ln, 0);
    free(fp);
    free(sl);
    free(pt);
    return U;
}
void junk(Tag st, u64 j, F del) {
    El e = el(j);
    F c = rf();
    e.s[0] = fs(e.s[0], fm(c, del));
    e.s[1] = fa(e.s[1], c);
    u64 o[17];
    G(0, &st, 0, 0, &e, o);
} // passes iff rho[1]==del
double now() {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec + t.tv_nsec * 1e-9;
}
// mode bits: 1 early random+structured junk, 2 late decoys everywhere, 4 level-0 certificate for another word, 8 zero
// second coordinates in the last row, 16 second encodings queried first
int run(int r, Lv *lv, int mode, int ordered, int vb) {
    nl = 0;
    nq = 0;
    u64 N = (u64)M << lv[0].lk;
    F *U[16];
    U[0] = malloc(16 * N);
    for (u64 i = 0; i < N; i++) U[0][i] = rf();
    if (mode & 8)
        for (u64 i = 3 * N / 4; i < N; i++) U[0][i].b = 0;
    Tag st0 = {{rnd(), rnd(), rnd(), rnd()}}, st = st0;
    Cert c[16];
    F rho[16][M];
    double t0 = now(), te = 0;
    u64 bits = 0;
    for (int i = 0; i < r; i++) {
        double a = now();
        Cw = encode(U[i], M, lv[i].lk, lv[i].ln);
        te += now() - a;
        u64 n = 1ULL << lv[i].ln;
        if ((mode & 4) && i == 0)
            for (u64 j = 0; j < n; j++) Cw[j * M] = rf();
        Tag s;
        for (c[i].salt = 0;; c[i].salt++) {
            s = salted(st, c[i].salt);
            if (mode & 1)
                for (u64 j = 0; j < n; j++) junk(s, j, (F){j >> 6, 1});
            if ((mode & 16) && i == 0)
                for (u64 j = 0; j < n; j++) {
                    El e = el(j);
                    e.s[3].b = P;
                    u64 o[17];
                    G(0, &s, 0, 0, &e, o);
                }
            if (search(lv + i, s, n, c + i, lv[i].d)) break;
        }
        getrho(fin, rho[i]);
        memcpy(&st, fin, 32);
        if (mode & 2)
            for (u64 j = 0; j < n; j++) junk(s, j, rho[i][1]);
        U[i + 1] = fold(U[i], lv[i].lk, rho[i]);
        free(Cw);
        bits += lv[i].u * (128 * M + lv[i].ln) + lv[i].g + lv[i].gam + 7;
    }
    bits += 128ULL << lv[r - 1].lk;
    double t1 = now();
    u64 q0 = nq;
    Tag ss[16];
    u64 cl[16];
    st = st0;
    int ok = 1;
    for (int i = 0; i < r; i++) {
        F rh[M];
        Tag nx2;
        ok &= verify(lv + i, st, c + i, rh, &nx2, ss + i, cl + i);
        st = nx2;
    }
    double t2 = now();
    int tr = 1;
    for (int i = 0; i < r; i++)
        for (int l = 0; l < lv[i].u; l++) {
            u64 x = pw(root(lv[i].ln), c[i].e[l].j), k = 1ULL << lv[i].lk;
            for (int rr = 0; rr < M; rr++) {
                F y = {0, 0};
                for (u64 t = k; t--;) y = fa((F){ml(y.a, x), ml(y.b, x)}, U[i][rr * k + t]);
                tr &= !memcmp(&y, &c[i].e[l].s[rr], 16);
            }
        }
    double t3 = now();
    F *V = U[r];
    for (int i = r; i-- && V;) {
        V = extract(lv + i, ss[i], cl[i], &c[i].e[lv[i].u - 1], rho[i], V, ordered);
    }
    int ex = V && !memcmp(V, U[0], 16 * N);
    if (vb) {
        printf("mode %d ordered %d: D=%lu B cert=%lu B native-accept %d claims-true %d extracted %d\n", mode, ordered,
               16 * N, bits / 8, ok, tr, ex);
        fprintf(stderr,
                "queries %lu log %lu verifier queries %lu prover %.1fs (encoding %.1fs) verify %.2fms extract %.1fs\n",
                q0, nl, nq - q0, t1 - t0, te, (t2 - t1) * 1e3, now() - t3);
    }
    return ex;
}
int main(int ac, char **av) {
    {
        u64 *t = calloc(1 << 21, 8);
        ntt(t, 21, 0);
        free(t);
    }
    if (av[1][0] == 'm') {
        int lk = atoi(av[2]), ln = atoi(av[3]), w = atoi(av[4]), r = 0;
        Lv lv[16];
        for (; lk >= 4; lk -= 2, r++) {
            int u = ceil((128. - w) / log2((double)(1 << ln) / ((1 << lk) + 64)));
            lv[r] = (Lv){lk, ln, u, w - 14, 14, 64, 7ULL << w};
            printf("%slvl k2^%d n2^%d u%d;", r ? " " : "", lk, ln, u);
        }
        puts("");
        run(r, lv, 0, 1, 1);
        run(r, lv, 0, 1, 1);
        run(r, lv, 0, 1, 1);
        run(r, lv, 3, 1, 1);
        run(r, lv, 2, 0, 1);
        run(r, lv, 4, 1, 1);
        puts("alias prover, rule on");
        run(r, lv, 24, 1, 1);
        CAN = 0;
        puts("alias prover, rule off");
        run(r, lv, 24, 1, 1);
        return 0;
    }
    // T1 thin prover: success per root vs (A/n)^u 2^-(g+gam)
    F U[M * 16];
    for (int i = 0; i < M * 16; i++) U[i] = rf();
    Cw = encode(U, M, 4, 7);
    Cert c;
    logon = 0;
    for (int A = 16; A <= 32; A *= 2) {
        Lv lv = {4, 7, 3, 1, 2, 4, 64};
        u64 w = 0, T = 0;
        for (int it = 0; it < 20000; it++) {
            Tag s = {{rnd(), rnd(), 0, 0}};
            u64 x = search(&lv, s, A, &c, 64);
            w += x > 0;
            T += x ? x : 64;
        }
        printf("T1 A=%d per-root success %.3g bound %.3g\n", A, (double)w / T, pow(A / 128., 3) / 8);
    }
    // T2 number of valid true certificates per state
    {
        Lv lv = {4, 7, 6, 0, 7, 4, 3 * 128};
        countall = 1;
        u64 h[64] = {0}, s = 0;
        for (int it = 0; it < 3000; it++) {
            Tag t = {{rnd(), rnd(), 1, 0}};
            nfound = 0;
            search(&lv, t, 128, &c, lv.d);
            h[nfound > 63 ? 63 : nfound]++;
            s += nfound;
        }
        int mx = 63;
        while (!h[mx]) mx--;
        printf("T2 c=3 mean F %.2f P[F=0] %.3f (e^-3=.050) max %d\n", s / 3000., h[0] / 3000., mx);
        countall = 0;
    }
    // T3 lazy prover with A=k+e true queries, groups of size gs, rho from 2^6 values; best of 1, 3 or 200 certificates
    logon = 1;
    RB = 6;
    for (int cfg = 0; cfg < 5; cfg++) {
        int gs = cfg == 0 ? 4 : 5, ng = cfg == 0 ? 64 : 8,
            tries = cfg <= 1   ? 1
                    : cfg == 2 ? 3
                    : cfg == 3 ? 200
                               : 1,
            tie = cfg == 4;
        Lv lv = {4, 7, 2, 0, 0, 4, 1 << 30};
        int fail = 0, IT = 3000;
        for (int it = 0; it < IT; it++) {
            nl = 0;
            Tag s = {{rnd(), rnd(), 2, 0}};
            for (int g = 0; g < ng; g++)
                for (int a = 0; a < gs; a++)
                    junk(s, (((tie ? 0 : 20) + a + (tie ? 0 : (g * 5) % 100)) * 2654435761ULL + 12345) & 127,
                         (F){1 + g, 0});
            F rho[M];
            int bad = 0;
            L = &lv;
            u64 n = 128, o[17];
            hd = malloc(4 * n);
            nx = malloc(4 * n);
            memset(hd, 255, 4 * n);
            S = s;
            ct = &c;
            for (u64 a = 0; a < 20; a++) {
                u64 j = (a * 2654435761ULL + 12345) & 127;
                El e = el(j);
                G(0, &s, 0, 0, &e, o);
                nx[j] = hd[o[4] & 127];
                hd[o[4] & 127] = j;
            }
            u64 v = 0;
            for (int t = 0; t < tries; t++) {
                Tag tg;
                for (;; v++) {
                    G(1, &s, 0, v, 0, o);
                    memcpy(&tg, o, 32);
                    if (dfs(0, tg, o[4] & 127)) break;
                }
                v++;
                getrho(fin, rho);
                if (rho[1].a <= ng) break;
            }
            u64 cl = lg_[nl - 1].c0;
            F *V = fold(U, 4, rho), *X = extract(&lv, s, cl, &c.e[1], rho, V, 1);
            bad = !(X && !memcmp(X, U, sizeof U));
            fail += bad;
            free(V);
            free(X);
            free(hd);
            free(nx);
        }
        printf("T3 group %d x %d %s certs<=%d: extraction fails %.3f, bound f*J/((e+1)|F|)=%.3f\n", gs, ng,
               tie ? "ties" : "errors", tries, (double)fail / IT, tries * gs * ng / (5. * 64));
    }
    // T4 all n true queried, groups of ties of size n-k / n-k+1, bounded nonce range c=3, filter and rho in one query,
    // uncapped decoder
    for (int gs = 112; gs <= 113; gs++) {
        Lv lv = {4, 7, 3, 0, 4, 100, 48};
        int fail = 0, IT = 3000, ng = 4;
        for (int it = 0; it < IT; it++) {
            nl = 0;
            Tag s = {{rnd(), rnd(), 3, 0}};
            for (int g = 0; g < ng; g++)
                for (int a = 0; a < gs; a++) junk(s, a, (F){1 + g, 0});
            F rho[M];
            L = &lv;
            u64 n = 128, o[17];
            hd = malloc(4 * n);
            nx = malloc(4 * n);
            memset(hd, 255, 4 * n);
            S = s;
            ct = &c;
            for (u64 j = 0; j < n; j++) {
                El e = el(j);
                G(0, &s, 0, 0, &e, o);
                nx[j] = hd[o[4] & 127];
                hd[o[4] & 127] = j;
            }
            for (u64 v = 0; v < lv.d; v++) {
                Tag tg;
                G(1, &s, 0, v, 0, o);
                memcpy(&tg, o, 32);
                if (dfs(0, tg, o[4] & 127)) {
                    getrho(fin, rho);
                    if (rho[1].a <= ng) {
                        F *V = fold(U, 4, rho), *X = extract(&lv, s, lg_[nl - 1].c0, &c.e[2], rho, V, 1);
                        fail += !(X && !memcmp(X, U, sizeof U));
                        free(V);
                        free(X);
                        break;
                    }
                }
            }
            free(hd);
            free(nx);
        }
        printf("T4 full prover, %d groups of %d: fails %.3f, c*J/((n-k+1)|F|)=%.3f\n", ng, gs, (double)fail / IT,
               3. * ng * gs / (113 * 64));
    }
    return 0;
}
