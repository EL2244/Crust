// The circuit, the oracle and the IOP of Sections B and C, at profile P1.
#include "field.h"
#include "hash.h"
enum {
    A8 = 8,
    GATES = 7 * 8 * 6 * 31,
    SALT = 9,
    TK = 16
}; // rounds of the ring switch; AND gates of a compression; words of a salt and of a cap key
typedef struct {
    int nu, lgn, j, t, comps, lgk;
    size_t n, N, nw, g, k, b, K, el, coins;
} Par;
static Par P;
static void params(int nu, int lgn, int j, int t, int comps) {
    P = (Par){nu, lgn, j, t, comps};
    P.n = 1ull << lgn;
    P.N = P.n >> j;
    P.nw = 1ull << (nu - 8);
    P.g = (size_t)comps * GATES + 256;
    P.k = P.nw + 2 * nu + 4 + 2 * A8;
    P.b = ((size_t)t << j) + 2;
    P.K = P.k + P.b;
    P.el = 2 * nu + 5 + A8;
    P.coins = 2 * nu + 4 + A8 + P.b + P.K;
    while (P.K > 1ull << P.lgk) P.lgk++;
}
#define ALPHA P.nw
#define MU (P.nw + 2)
#define PI (P.nw + 2 * P.nu + 4)
static void *mem(size_t n) {
    void *p = aligned_alloc(64, (n + 63) & ~63ull);
    memset(p, 0, n);
    return p;
}

// The statement: pk is the first 32 bytes of a chain of BLAKE3 hashes, each of the 64 bytes that the one before puts
// out. Witness bits: the 512 bits of the key, then one carry for each gate. gate[] holds the bits of A1, A2 and A3.
static u8 *gate, *wbit;
static size_t gi;
static u32 adder(u32 a, u32 b) {
    u32 s = a + b, c = s ^ a ^ b;
    for (int i = 0; i < 31; i++, gi++)
        gate[gi] = ((a ^ c) >> i & 1) | ((b ^ c) >> i & 1) << 1 | ((c ^ c >> 1) >> i & 1) << 2,
        wbit[512 + gi] = c >> (i + 1) & 1;
    return s;
}
static void circuit(const u32 *key, const u32 *pk, u32 *out) {
    u32 m[16], v[16];
    memcpy(m, key, 64);
    gi = 0;
    for (int i = 0; i < 512; i++) wbit[i] = m[i / 32] >> i % 32 & 1;
    for (int k = 0; k < P.comps; k++) {
        memcpy(v, IV, 32);
        memcpy(v + 8, IV, 16);
        v[12] = v[13] = 0;
        v[14] = 64;
        v[15] = 11;
        for (int r = 0; r < 7; r++)
            for (int g = 0; g < 8; g++)
                for (int h = 0; h < 2; h++) {
                    u32 *a = v + LANE[g][0], *b = v + LANE[g][1], *c = v + LANE[g][2], *d = v + LANE[g][3];
                    *a = adder(adder(*a, *b), m[SCHED[r][2 * g + h]]);
                    *d ^= *a;
                    *d = ROR(*d, h ? 8 : 16);
                    *c = adder(*c, *d);
                    *b ^= *c;
                    *b = ROR(*b, h ? 7 : 12);
                }
        for (int i = 0; i < 8; i++) m[i] = v[i] ^ v[i + 8], m[i + 8] = v[i + 8] ^ IV[i];
    }
    memcpy(out, m, 32);
    if (pk)
        for (int i = 0; i < 256; i++) gate[gi++] = ((m[i / 32] ^ pk[i / 32]) >> i % 32 & 1) | 2;
}
static void eqtab(F *o, const F *z, int m, F seed) {
    o[0] = seed;
    ct->mul += (1ull << m) - 1;
    for (int i = 0; i < m; i++)
        for (size_t x = 0; x >> i == 0; x++)
            o[x + (1ull << i)] = mul0(o[x], z[i]), o[x] = add(o[x], o[x + (1ull << i)]);
}

// Theta, by running the XOR network backward. For each vector v_e it returns s_e[b], the sum over wires u of v_e[u]
// times the element whose bit i is bit b of Theta[u,i]. It also returns the constant, the sum of eta^tau a_tau(z).
static F *lo, *hi[3];
static int lm;
I F weight(int t, size_t g) { return mul0(hi[t][g >> lm], lo[g & ((1ull << lm) - 1)]); } // eta^(t+1) eq(z, g)
static void back_add(F *a, F *b, size_t g, F *th) {                                      // a = a + b
    F e[3][32], prev = ZERO;
    size_t o = g & ((1ull << lm) - 1);
    for (int t = 0; t < 3; t++)
        if ((o + 30) >> lm)
            for (int i = 0; i < 31; i++) e[t][i] = weight(t, g + i);
        else {
            By h = by(hi[t][g >> lm]);
            for (int i = 0; i < 32; i += 4) mul4(e[t] + i, lo + o + i, h);
        }
    for (int i = 0; i < 31; i++) {
        F x = add(a[i], e[0][i]);
        if (i) th[i - 1] = add(add(x, e[1][i]), add(e[2][i], prev));
        b[i] = add(b[i], add(a[i], e[1][i]));
        a[i] = x;
        prev = e[2][i];
    }
    th[30] = add(a[31], prev);
    b[31] = add(b[31], a[31]);
}
static void back_xor(F *d, F *a, int r) { // d = (d ^ a) rotated right by r
    F x[32];
    for (int i = 0; i < 32; i++) x[(i + r) & 31] = d[i];
    for (int i = 0; i < 32; i++) d[i] = x[i], a[i] = add(a[i], x[i]);
}
static F constant(const F *w, u32 c) {
    F s = ZERO;
    for (int i = 0; i < 32; i++)
        if (c >> i & 1) s = add(s, w[i]);
    ct->add += __builtin_popcount(c);
    return s;
}
static F theta(const F *z, F eta, const u32 *pk, int nv, const F **v, F (*s)[256]) {
    static F V[16][32], M[16][32], th[GATES + 1024], T[256];
    static Acc acc[2][256];
    lm = (P.nu + 1) / 2;
    lo = mem((32ull << lm) + 32);
    eqtab(lo, z, lm, ONE);
    F p = eta, cst = ZERO;
    for (int t = 0; t < 3; t++, p = mul(p, eta)) hi[t] = mem(32ull << (P.nu - lm)), eqtab(hi[t], z + lm, P.nu - lm, p);
    memset(acc, 0, sizeof acc);
    memset(M, 0, sizeof M);
    memset(th, 0, sizeof th);
    for (int i = 0; i < 256; i++) {
        F e = M[i / 32][i % 32] = weight(0, P.g - 256 + i);
        cst = add(cst, add(weight(1, P.g - 256 + i), pick(pk[i / 32] >> i % 32 & 1, e)));
    }
    size_t top = (512 + P.g - 256 + 255) / 256; // wires from top on are done or unused
    for (int k = P.comps - 1; k >= 0; k--) {
        size_t g0 = (size_t)k * GATES, g = g0 + GATES, base = k ? (512 + g0) / 256 : 0,
               off = 512 - 256 * base; // th[i] is bit 256 base + i
        for (int i = 0; i < 8; i++) {
            cst = add(cst, constant(M[i + 8], IV[i]));
            for (int b = 0; b < 32; b++) V[i][b] = M[i][b], V[i + 8][b] = add(M[i][b], M[i + 8][b]);
        }
        memset(M, 0, sizeof M);
        for (int r = 6; r >= 0; r--)
            for (int q = 7; q >= 0; q--)
                for (int h = 1; h >= 0; h--) {
                    F *a = V[LANE[q][0]], *b = V[LANE[q][1]], *c = V[LANE[q][2]], *d = V[LANE[q][3]];
                    back_xor(b, c, h ? 7 : 12);
                    g -= 31;
                    back_add(c, d, g, th + off + g);
                    back_xor(d, a, h ? 8 : 16);
                    g -= 31;
                    back_add(a, M[SCHED[r][2 * q + h]], g, th + off + g);
                    g -= 31;
                    back_add(a, b, g, th + off + g);
                }
        for (int i = 0; i < 16; i++)
            cst = add(cst, constant(V[i], i < 12 ? IV[i & 7] : i == 14 ? 64 : i == 15 ? 11 : 0));
        if (!k) memcpy(th, M, sizeof M);
        size_t first = (512 + g0) % 256 && k ? base + 1 : base;
        for (size_t u = first; u < top; u++) {
            transpose(T, th + 256 * (u - base));
            for (int i = 0; i < nv; i++)
                for (int b = 0; b < 256; b++) mac(&acc[i][b], v[i][u], T[b]);
            ct->mul += 256 * nv;
        }
        if (k) {
            size_t nb = k > 1 ? (512 + g0 - GATES) / 256 : 0;
            if (first > base) memmove(th + 256 * (base - nb), th, 256 * 32);
        }
        top = first;
        ct->add += 336 * (31 * 6 - 1) + 224 * 32 + 256;
    }
    ct->mul += 3 * P.g - 256;
    for (int i = 0; i < nv; i++)
        for (int b = 0; b < 256; b++) s[i][b] = red(acc[i][b]);
    free(lo);
    for (int t = 0; t < 3; t++) free(hi[t]);
    return cst;
}

// The oracle: a tag is a chaining value that names the statement, and the counter holds the position.
enum { LEAF, NODE = 2, CAP = 4, OOD, CHAL, SQUEEZE, RND, TAGS };
static u32 tagcv[TAGS][8], xh[8];
typedef struct {
    u32 w[8];
} Dg;
I void H(void *o, const u32 *cv, const void *block, u64 t) {
    ct->b3++;
    b3(o, cv, block, t, 0);
}
static void oracle(const u32 *x) { // x is pk and the message, 64 bytes
    H(xh, IV, x, P.nu | P.lgn << 8 | P.j << 16 | (u64)P.t << 24 | (u64)P.comps << 40);
    for (int i = 0; i < TAGS; i++) {
        u32 b[16] = {i};
        H(tagcv[i], xh, b, 0);
    }
}
typedef struct {
    u32 cv[8];
    u64 n;
} Tr;
static void absorb(Tr *t, const void *p, size_t bytes) {
    for (size_t o = 0; o < bytes; o += 64) {
        u8 b[64] = {0};
        memcpy(b, (u8 *)p + o, bytes - o < 64 ? bytes - o : 64);
        H(t->cv, t->cv, b, t->n++);
    }
}
static F squeeze(Tr *t, u64 i) {
    u32 b[16] = {0}, o[8];
    memcpy(b, t->cv, 32);
    H(o, tagcv[SQUEEZE], b, i);
    return ld(o);
}
static F say(Tr *t, const F *m, int n) {
    absorb(t, m, 32 * n);
    return squeeze(t, 0);
}
static Tr start(const u64 *hd, F *r) {
    Tr t = {{0}, 0};
    memcpy(t.cv, tagcv[CHAL], 32);
    absorb(&t, hd, 8 * TK + 32);
    for (int i = 0; i < P.nu; i++) r[i] = squeeze(&t, i);
    return t;
}

// <v, Omega>, from the sums s[b] of theta(). Xi(x^b) is a Horner rule in squarings.
static F omega_dot(const F *v, const F *s, const F *r, const F *z, F eta, const F *e) {
    static F d[256], xi[256];
    d[0] = ONE;
    for (int u = 0; u < A8; u++) {
        int h = 1 << u;
        F p = e[u], q = frob(p, h + 1);
        for (int i = 0; i < h; i++, p = sq(p), q = sq(q)) d[h + i] = mul(d[i], q), d[i] = mul(d[i], p);
    }
    memset(xi, 0, sizeof xi);
    for (int l = 0; l < 256; l++) {
        F y = d[l];
        for (int b = 0; b < 256; b++, y = mulx(y)) xi[b] = sq0(add(xi[b], y));
    }
    ct->sq += 65536;
    ct->mulx += 65536;
    ct->add += 65536;
    ct->mul += 256;
    Acc a = ACC0;
    for (int b = 0; b < 256; b++) mac(&a, xi[b], s[b]);
    F zl = z[P.nu - 1], x = ZERO;
    for (int i = 0; i < P.nu; i++) {
        F p = z[i];
        for (int l = 0; l < (i < P.nu - 1 ? 2 : 4); l++, p = mul(p, z[i]))
            x = add(x, mul(add(r[i], p), v[MU + 2 * i + l]));
    }
    x = mul(eta, add(mul(mul(zl, add(zl, ONE)), add(v[ALPHA], mul(eta, v[ALPHA + 1]))), mul(sq(eta), x)));
    for (int u = 0; u < A8; u++) x = mul(e[u], add(add(x, v[PI + 2 * u + 1]), mul(e[u], v[PI + 2 * u])));
    return add(red(a), x);
}

// Steps 2 to 6 for the pair c = (f, m): the short messages, then q. Returns 0 if the challenges are not good.
static int iop_prove(const u64 *hd, const u32 *pk, const F *c, F *msg, Tr *tr) {
    const F *f = c, *m = c + P.K;
    F r[32], z[32], e[A8], *T[3], *ms = msg;
    int nu = P.nu;
    size_t len = P.g;
    *tr = start(hd, r);
    for (int t = 0; t < 3; t++) T[t] = mem(16 * len + 64);
    for (int i = 0; i < nu - 1; i++) {
        int w = (nu - 1 - i) / 2;
        size_t h = (len + 1) / 2, W = 1ull << w;
        F *el = mem(32 * W), *eh = mem(32ull << (nu - 1 - i - w)), h1 = ZERO, h2 = ZERO, *A = T[0], *B = T[1],
          *C = T[2];
        eqtab(el, r + i + 1, w, ONE);
        eqtab(eh, r + i + 1 + w, nu - 1 - i - w, ONE);
        for (size_t o = 0; o < h; o += W) {
            F s1 = ZERO, s2 = ZERO;
            Acc a1 = ACC0, a2 = ACC0;
            for (size_t p = o; p < o + W && p < h; p++)
                if (!i) {
                    int x = gate[2 * p], y = gate[2 * p + 1], d = x ^ y, q = d & d >> 1;
                    s2 = add(s2, pick(q & 1, el[p - o]));
                    s1 = add(s1, pick(((x & x >> 1) ^ (y & y >> 1) ^ q ^ d >> 2) & 1, el[p - o]));
                } else {
                    Acc t = ACC0;
                    mac(&t, A[2 * p], B[2 * p]);
                    mac(&t, A[2 * p + 1], B[2 * p + 1]);
                    F q = mul0(add(A[2 * p], A[2 * p + 1]), add(B[2 * p], B[2 * p + 1]));
                    mac(&a2, q, el[p - o]);
                    mac(&a1, add(add(red(t), q), add(C[2 * p], C[2 * p + 1])), el[p - o]);
                }
            if (i) s1 = red(a1), s2 = red(a2);
            h1 = add(h1, mul(s1, eh[o >> w]));
            h2 = add(h2, mul(s2, eh[o >> w]));
        }
        ms[0] = add(h1, f[MU + 2 * i]);
        ms[1] = add(h2, f[MU + 2 * i + 1]);
        z[i] = say(tr, ms, 2);
        ms += 2;
        for (int t = 0; t < 3; t++) {
            F *a = T[t], x[64], d[64];
            if (!i)
                for (size_t p = 0; p < h; p++)
                    a[p] = add(pick(gate[2 * p] >> t & 1, add(z[0], ONE)), pick(gate[2 * p + 1] >> t & 1, z[0]));
            else
                for (size_t o = 0; o < h; o += 64) {
                    size_t n = h - o < 64 ? h - o : 64;
                    for (size_t p = 0; p < n; p++) x[p] = a[2 * (o + p)], d[p] = add(x[p], a[2 * (o + p) + 1]);
                    muladd(a + o, x, d, z[i], n);
                }
            T[t][h] = ZERO;
        }
        if (i)
            ct->mul += 8 * h, ct->add += 14 * h;
        else
            ct->add += 5 * h;
        len = h;
        free(el);
        free(eh);
    }
    F a[3] = {T[0][0], add(add(T[0][0], T[0][1]), f[ALPHA]), f[ALPHA]},
      b[3] = {T[1][0], add(add(T[1][0], T[1][1]), f[ALPHA + 1]), f[ALPHA + 1]};
    for (int l = 0; l < 4; l++) ms[l] = f[MU + 2 * nu - 2 + l];
    ms[0] = add(ms[0], add(T[2][0], T[2][1]));
    for (int i = 0; i < 3; i++)
        for (int l = !i; l < 3; l++) ms[i + l - 1] = add(ms[i + l - 1], mul(a[i], b[l]));
    for (int t = 0; t < 3; t++) free(T[t]);
    F zl = z[nu - 1] = say(tr, ms, 4);
    ms += 4;
    if (iszero(zl) || same(zl, ONE)) return 0;
    ms[0] = horner(a, 3, zl);
    ms[1] = horner(b, 3, zl);
    F eta = say(tr, ms, 2);
    ms += 2;
    static F s[2][256], R[256];
    const F *v[2] = {f, m};
    theta(z, eta, pk, 2, v, s);
    // R[l] is <f, Omega_l> raised to 2^(l + h - 1) before the round with s_u = h, so that only forward squarings are
    // needed
    for (int l = 1; l < 256; l++) {
        F y = ZERO;
        for (int x = 255; x >= 0; x--) s[0][x] = sq0(s[0][x]), y = add(mulx(y), s[0][x]);
        R[l] = y;
    }
    ct->sq += 255 * 256;
    ct->mulx += 255 * 256;
    ct->add += 255 * 256;
    for (int u = 0; u < A8; u++) {
        int h = 1 << u;
        F y = ZERO;
        for (int l = h; l < 256; l += 2 * h) y = add(y, R[l]);
        *ms = add(frob(y, 257 - 2 * h), f[PI + 2 * u]);
        e[u] = say(tr, ms++, 1);
        F p = frob(e[u], 2 * h - 1), q = sq(p);
        for (int l = 2 * h; l < 256; l += 2 * h) R[l] = add(mul(p, frob(R[l], h)), mul(q, R[l + h]));
    }
    *ms = omega_dot(m, s[1], r, z, eta, e);
    F lam = say(tr, ms++, 1);
    for (size_t i = 0; i < P.K; i++) ms[i] = add(m[i], mul0(lam, f[i]));
    ct->mul += P.K;
    absorb(tr, ms, 32 * P.K);
    return 1;
}
// The challenges and the sum check
static int iop_check(const u64 *hd, const u32 *pk, const F *msg, Tr *tr, F *lam) {
    F r[32], z[32], e[A8], x = ZERO;
    const F *ms = msg, *q = msg + P.el;
    static F s[1][256];
    int nu = P.nu;
    *tr = start(hd, r);
    for (int i = 0; i < nu; i++) {
        int D = i < nu - 1 ? 2 : 4;
        F p = z[i] = say(tr, ms, D);
        for (int l = 0; l < D; l++, p = mul(p, z[i])) x = add(x, mul(add(r[i], p), *ms++));
    }
    if (iszero(z[nu - 1]) || same(z[nu - 1], ONE)) return 0;
    F eta = say(tr, ms, 2), v = add(theta(z, eta, pk, 1, &q, s),
                                    mul(eta, add(ms[0], mul(eta, add(ms[1], mul(eta, add(mul(ms[0], ms[1]), x)))))));
    ms += 2;
    for (int u = 0; u < A8; u++, ms++)
        e[u] = say(tr, ms, 1), v = mul(e[u], add(add(v, frob(*ms, 1 << u)), mul(e[u], *ms)));
    *lam = say(tr, ms, 1);
    absorb(tr, q, 32 * P.K);
    return same(omega_dot(q, s[0], r, z, eta, e), add(*ms, mul(*lam, v)));
}
