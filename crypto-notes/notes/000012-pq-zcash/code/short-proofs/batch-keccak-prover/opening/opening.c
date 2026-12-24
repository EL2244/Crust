// The commitment and the opening of Section C, compiled with BLAKE3 as in Section E, on a random table W and a random
// claim <W,A>=T. opening rows reps: times a table of that many live rows.   opening rows 0: tests.
#include "field.h"
#include <math.h>
typedef uint32_t u32;
#include "blake3.h"
enum { K0 = 1 << 15, N0 = 53248, HT = 16, LEAF = 1, NODE, STEP };
static int R, MR, NQ = 364, GB = 16; // live rows, rounds of folding, positions, ground bits
#define CL _mm512_clmulepi64_epi128
#define BQ _mm512_set1_epi64
#define ZV _mm512_setzero_si512()

// K = F2[X]/(X^64+X^4+X^3+X+1) and F = K[Y]/(Y^2+Y+X^61)
typedef struct {
    u64 a, b;
} E;
#define X61 (1ULL << 61)
static u64 kr(u64 l, u64 h) {
    h ^= h >> 63 ^ h >> 61 ^ h >> 60;
    return l ^ h ^ h << 1 ^ h << 3 ^ h << 4;
}
static u64 km(u64 a, u64 b) {
    u128 p = fu(_mm_clmulepi64_si128(_mm_cvtsi64_si128(a), _mm_cvtsi64_si128(b), 0));
    return kr(p, p >> 64);
}
static E ea(E x, E y) { return (E){x.a ^ y.a, x.b ^ y.b}; }
static E em(E x, E y) {
    u64 p = km(x.a, y.a);
    return (E){p ^ km(X61, km(x.b, y.b)), p ^ km(x.a ^ x.b, y.a ^ y.b)};
}
static E ei(E x) {
    E r = {1, 0};
    for (int i = 1; i < 128; i++) x = em(x, x), r = em(r, x);
    return r;
}
static int ee(E x, E y) { return x.a == y.a && x.b == y.b; }
// eight elements of K at a time: unreduced products of the even and the odd ones
typedef struct {
    V e, o;
} P;
AI void mac(P *p, V a, V b) {
    p->e = vx(p->e, CL(a, b, 0));
    p->o = vx(p->o, CL(a, b, 17));
}
AI V red8(P p) {
    V l = _mm512_unpacklo_epi64(p.e, p.o), h = _mm512_unpackhi_epi64(p.e, p.o);
    h = vx(vx3(h, _mm512_srli_epi64(h, 63), _mm512_srli_epi64(h, 61)), _mm512_srli_epi64(h, 60));
    return vx3(vx3(l, h, _mm512_slli_epi64(h, 1)), _mm512_slli_epi64(h, 3), _mm512_slli_epi64(h, 4));
}
static u64 sum8(P p) {
    u128 s = fu(vh(vx(p.e, p.o)));
    return kr(s, s >> 64);
}

// points omega_x, and evaluation in the basis N_k: the first need values on the 2^k points from base
static u64 OM[1 << 16];
static void points() {
    u64 col[64], pre[64], c = 1;
    int pv[64], n = 0;
    for (int i = 1; i < 64; i++) {
        u64 v = km(1ULL << i, 1ULL << i) ^ 1ULL << i, p = 1ULL << i;
        for (int j = 0; j < n; j++)
            if (v >> pv[j] & 1) v ^= col[j], p ^= pre[j];
        pv[n] = 63 - __builtin_clzll(v);
        col[n] = v;
        pre[n++] = p;
    }
    for (int i = 0; i < 16; i++) {
        for (int x = 0; x < 1 << i; x++) OM[(1 << i) + x] = OM[x] ^ c;
        u64 v = c, p = 0;
        for (int j = 0; j < n; j++)
            if (v >> pv[j] & 1) v ^= col[j], p ^= pre[j];
        if (v || (km(p, p) ^ p) != c) abort();
        c = p;
    }
}
AI void fly(V *u, V *v, int x) {
    P p = {CL(*v, BQ(OM[x]), 0), CL(*v, BQ(OM[x]), 17)};
    *u = vx(*u, red8(p));
    *v = vx(*u, *v);
}
static void eval(V *a, int k, int base, int need) {
    if (!k) return;
    int h = 1 << (k - 1);
    V t = BQ(OM[base >> (k - 1)]);
    if (k > 2 && need == 2 * h) {
        int q = h / 4, x = base >> (k - 1);
        for (int i = 0; i < q; i++) {
            V y[8]; // three levels at once
            _Pragma("GCC unroll 8") for (int j = 0; j < 8; j++) y[j] = a[i + j * q];
            _Pragma("GCC unroll 4") for (int j = 0; j < 4; j++) fly(y + j, y + j + 4, x);
            _Pragma("GCC unroll 4") for (int j = 0; j < 4; j++)
                fly(y + j / 2 * 4 + j % 2, y + j / 2 * 4 + j % 2 + 2, 2 * x + j / 2 * 2);
            _Pragma("GCC unroll 4") for (int j = 0; j < 4; j++) fly(y + 2 * j, y + 2 * j + 1, 4 * x + 2 * j);
            _Pragma("GCC unroll 8") for (int j = 0; j < 8; j++) a[i + j * q] = y[j];
        }
        if (k > 3)
            for (int j = 0; j < 8; j++) eval(a + j * q, k - 3, base + j * q, q);
        return;
    }
    for (int i = 0; i < h; i++) {
        V u = a[i], v = a[i + h];
        if (base) {
            P p = {ZV, ZV};
            mac(&p, v, t);
            a[i] = u = vx(u, red8(p));
        }
        if (need > h) a[i + h] = vx(u, v);
    }
    eval(a, k - 1, base, need < h ? need : h);
    if (need > h) eval(a + h, k - 1, base + h, need - h);
}
static void encode(V *a) {
    memcpy(a + K0, a, 64L * K0);
    eval(a, 15, 0, K0);
    eval(a + K0, 15, K0, N0 - K0);
}

// BLAKE3 in hash mode: one input with long output, 16 inputs of one length, and the search for a nonce in the last 8
// bytes
typedef struct {
    u32 cv[8], m[16], len, fl;
    u64 ctr;
} B;
static size_t left(size_t n) {
    size_t l = 1024;
    while (2 * l < n) l *= 2;
    return l;
}
static void chain(const B *b, u32 *cv) {
    u32 o[16];
    b3c(b->cv, b->m, b->ctr, b->len, b->fl, o);
    memcpy(cv, o, 32);
}
static void tree(const u8 *p, size_t n, u64 ctr, B *b) {
    memcpy(b->cv, B3IV, 32);
    b->ctr = ctr;
    if (n > 1024) {
        size_t l = left(n);
        B c;
        tree(p, l, ctr, &c);
        chain(&c, b->m);
        tree(p + l, n - l, ctr + l / 1024, &c);
        chain(&c, b->m + 8);
        b->ctr = 0;
        b->len = 64;
        b->fl = B3P;
        return;
    }
    for (b->fl = B3S, b->len = 64; n > 64; n -= 64, p += 64, b->fl = 0) {
        memcpy(b->m, p, 64);
        chain(b, b->cv);
    }
    memset(b->m, 0, 64);
    memcpy(b->m, p, n);
    b->len = n;
    b->fl |= B3E;
}
static void H(const void *p, size_t n, void *out, size_t on) {
    B b;
    u32 o[16];
    tree(p, n, 0, &b);
    for (u64 c = 0; 64 * c < on; c++) {
        b3c(b.cv, b.m, c, b.len, b.fl | B3R, o);
        memcpy((u8 *)out + 64 * c, o, on - 64 * c < 64 ? on - 64 * c : 64);
    }
}
static V IV16[8];
static void tree16(const u8 *p, size_t st, size_t n, u32 ctr, int root, V *o) {
    V m[16]; // inputs at stride st, zero up to the next multiple of 64
    if (n > 1024) {
        size_t l = left(n);
        tree16(p, st, l, ctr, 0, m);
        tree16(p + l, st, n - l, ctr + l / 1024, 0, m + 8);
        b3c16(IV16, m, ZV, 64, B3P | root, o, 0);
        return;
    }
    for (int f = B3S;; f = 0, n -= 64, p += 64) {
        b3t16(p, st, m);
        b3c16(f ? IV16 : o, m, _mm512_set1_epi32(ctr), n > 64 ? 64 : n, n > 64 ? f : f | B3E | root, o, 0);
        if (n <= 64) return;
    }
}
static void H16(const u8 *p, size_t st, size_t n, u8 *out) {
    V o[8];
    tree16(p, st, n, 0, B3R, o);
    for (int l = 0; l < 16; l++)
        for (int w = 0; w < 8; w++) ((u32 *)out)[8 * l + w] = ((u32 *)(o + w))[l];
}
static void grind(u8 *p, size_t n) {
    u32 sib[16][8];
    int d = 0;
    u64 ctr = 0;
    u8 *q = p;
    B b;
    memset(p + n - 8, 0, 8);
    for (; n > 1024; d++) {
        size_t l = left(n);
        tree(q, l, ctr, &b);
        chain(&b, sib[d]);
        q += l;
        n -= l;
        ctr += l / 1024;
    }
    tree(q, n, ctr, &b);
    if (b.len < 8 || b.len % 4) abort();
    V cv[8], m[16], o[8], hi[8];
    for (int i = 0; i < 8; i++) cv[i] = _mm512_set1_epi32(b.cv[i]);
    for (u32 c = 0;; c += 16) {
        for (int i = 0; i < 16; i++) m[i] = _mm512_set1_epi32(b.m[i]);
        m[b.len / 4 - 2] = _mm512_add_epi32(_mm512_set1_epi32(c), IOTA16);
        b3c16(cv, m, _mm512_set1_epi32(ctr), b.len, b.fl | (d ? 0 : B3R), o, hi);
        for (int j = d - 1; j >= 0; j--) {
            for (int i = 0; i < 8; i++) m[i] = _mm512_set1_epi32(sib[j][i]), m[8 + i] = o[i];
            b3c16(IV16, m, ZV, 64, B3P | (j ? 0 : B3R), o, hi);
        }
        int k = _mm512_testn_epi32_mask(hi[0], _mm512_set1_epi32((1u << GB) - 1));
        if (k) {
            u64 z = c + __builtin_ctz(k);
            memcpy(q + n - 8, &z, 8);
            return;
        }
    }
}
static u64 tag(int kind, int step, u32 pos) {
    return kind | (u64)R << 4 | (u64)step << 16 | (u64)pos << 32;
} // the number of live rows names the shape

// One round: hashes tag, digest, message and nonce. Output: digest (0..31), ground bits (32..), challenge (48..63),
// positions (64..).
static u8 *QB, OUT[64 + 16 * 512];
static int step(int i, u8 **pp, size_t n, int prover) {
    u64 t = tag(STEP, i, 0);
    memcpy(QB, &t, 8);
    memcpy(QB + 8, OUT, 32);
    memcpy(QB + 40, *pp, n + 8);
    if (prover) {
        grind(QB, n + 48);
        memcpy(*pp + n, QB + 40 + n, 8);
    }
    H(QB, n + 48, OUT, i > MR ? 64 + 16 * NQ : 64);
    *pp += n + 8;
    return !(*(u32 *)(OUT + 32) & ((1u << GB) - 1));
}
static E chal() {
    E x;
    memcpy(&x, OUT + 48, 16);
    return x;
}
static int position(int i) {
    u128 x;
    memcpy(&x, OUT + 64 + 16 * i, 16);
    return x % N0;
}
static u64 SALT; // stands for the index and the statement, which fix A
static void start(const u8 *root, E T) {
    u64 b[8] = {tag(STEP, 0, 0), SALT, T.a, T.b};
    memcpy(b + 4, root, 32);
    H(b, 64, OUT, 64);
}

static u64 *W, *A[2], *FW[2], *FA[2], *U;
static size_t SU;
static V *TB;
static u8 *ND[HT + 1], *PF;
static double tm[5];
static int width(int lv) { return (N0 + (1 << lv) - 1) >> lv; }
static void hash_tree() {
    static u8 b[16 * 128];
    for (int x = 0; x < N0; x += 16) H16((u8 *)(U + x * SU), 8 * SU, 8 + 8 * R, ND[0] + 32 * x);
    for (int l = 0; l < HT; l++)
        for (int x = 0; x < width(l + 1); x += 16) {
            for (int i = 0; i < 16; i++) {
                u64 t = tag(NODE, l + 1, x + i);
                memcpy(b + 128 * i, &t, 8);
                memcpy(b + 128 * i + 8, ND[l] + 64 * (x + i), 64);
            }
            H16(b, 128, 72, ND[l + 1] + 32 * x);
            if (x + 16 > width(l + 1)) memset(ND[l + 1] + 32 * width(l + 1), 0, 512);
        }
} // a missing child is 32 zero bytes
static void commit() {
    double t = now();
    V ix = _mm512_mullo_epi64(BQ(K0), _mm512_setr_epi64(0, 1, 2, 3, 4, 5, 6, 7));
    for (int r = 0; r < R; r += 8) {
        __mmask8 k = R - r > 7 ? 255 : (1 << (R - r)) - 1;
        for (int j = 0; j < K0; j++) TB[j] = _mm512_mask_i64gather_epi64(ZV, k, ix, W + (size_t)r * K0 + j, 8);
        encode(TB);
        for (int x = 0; x < N0; x++)
            if (k == 255)
                _mm512_stream_si512((V *)(U + x * SU + 1 + r), TB[x]);
            else
                _mm512_mask_storeu_epi64(U + x * SU + 1 + r, k, TB[x]);
    }
    _mm_sfence();
    for (int x = 0; x < N0; x++) U[x * SU] = tag(LEAF, 0, x);
    tm[0] = now() - t;
    t = now();
    hash_tree();
    tm[1] = now() - t;
}

// tables over F as two tables over K; a row beyond the live ones is zero
typedef struct {
    V a, b;
} E8;
typedef struct {
    P p, q, r;
} S;
AI E8 ld(u64 **t, int r, int n, int j) {
    return r < n ? (E8){VL(t[0] + (size_t)r * K0 + j), t[1] ? VL(t[1] + (size_t)r * K0 + j) : ZV} : (E8){ZV, ZV};
}
AI E8 ad(E8 x, E8 y) { return (E8){vx(x.a, y.a), vx(x.b, y.b)}; }
AI void dot(S *s, E8 x, E8 y) {
    mac(&s->p, x.a, y.a);
    mac(&s->q, x.b, y.b);
    mac(&s->r, vx(x.a, x.b), vx(y.a, y.b));
}
static E fin(S *s) {
    u64 p = sum8(s->p);
    return (E){p ^ km(X61, sum8(s->q)), p ^ sum8(s->r)};
}
AI E8 fold(E8 x, E8 y, const V *c) {
    E8 d = ad(x, y);
    P p = {ZV, ZV}, q = p;
    mac(&p, d.a, c[0]);
    mac(&p, d.b, c[2]);
    mac(&q, d.a, c[1]);
    mac(&q, d.b, c[3]);
    return (E8){vx(x.a, red8(p)), vx(x.b, red8(q))};
}
static void consts(E x, V *c) {
    c[0] = BQ(x.a);
    c[1] = BQ(x.b);
    c[2] = BQ(km(x.b, X61));
    c[3] = BQ(x.a ^ x.b);
}
static E inner(u64 **w, u64 **a, int n) {
    S s;
    memset(&s, 0, sizeof s);
    for (int r = 0; r < n; r++)
        for (int j = 0; j < K0; j += 8) dot(&s, ld(w, r, n, j), ld(a, r, n, j));
    return fin(&s);
}
static size_t bytes() { return 32 + 40 * MR + 16L * K0 + 8 + (size_t)NQ * (8 * R + 32 * HT); }

// lie 1: a prover with a false T, which alters f to meet the claim
static void open_(E T, int lie) {
    u8 *p = PF;
    memcpy(p, ND[HT], 32);
    start(p, T);
    p += 32;
    u64 *w[2] = {W, 0}, *a[2] = {A[0], A[1]};
    int n = R;
    S s0, s2;
    tm[2] = tm[3] = 0;
    double t = now();
    memset(&s0, 0, sizeof s0);
    s2 = s0;
    if (MR)
        for (int r = 0; r < n; r += 2)
            for (int j = 0; j < K0; j += 8) {
                E8 x = ld(w, r, n, j), y = ld(a, r, n, j);
                dot(&s0, x, y);
                dot(&s2, ad(x, ld(w, r + 1, n, j)), ad(y, ld(a, r + 1, n, j)));
            }
    for (int i = 1; i <= MR; i++) {
        E m[2] = {fin(&s0), fin(&s2)};
        memcpy(p, m, 32);
        tm[2] += now() - t;
        t = now();
        step(i, &p, 32, 1);
        tm[3] += now() - t;
        t = now();
        E xi = chal();
        T = ea(m[0], em(xi, ea(ea(T, m[1]), em(xi, m[1]))));
        V c[4];
        consts(xi, c);
        int h = (n + 1) / 2;
        memset(&s0, 0, sizeof s0);
        s2 = s0;
        for (int r = 0; r < h; r += 2)
            for (int j = 0; j < K0; j += 8) {
                E8 x[2], y[2];
                for (int k = 0; k < 2; k++) {
                    int q = 2 * (r + k);
                    x[k] = fold(ld(w, q, n, j), ld(w, q + 1, n, j), c);
                    y[k] = fold(ld(a, q, n, j), ld(a, q + 1, n, j), c);
                }
                for (int k = 0; k < 2 && r + k < h; k++) {
                    size_t o = (size_t)(r + k) * K0 + j;
                    VS(FW[0] + o, x[k].a);
                    VS(FW[1] + o, x[k].b);
                    VS(FA[0] + o, y[k].a);
                    VS(FA[1] + o, y[k].b);
                }
                dot(&s0, x[0], y[0]);
                dot(&s2, ad(x[0], x[1]), ad(y[0], y[1]));
            }
        memcpy(w, FW, 16);
        memcpy(a, FA, 16);
        n = h;
    }
    E *f = (E *)p;
    for (int j = 0; j < K0; j++) f[j] = (E){w[0][j], w[1] ? w[1][j] : 0};
    if (lie) f[0] = ea(f[0], em(ea(T, inner(w, a, 1)), ei((E){a[0][0], a[1][0]})));
    tm[2] += now() - t;
    t = now();
    step(MR + 1, &p, 16L * K0, 1);
    tm[3] += now() - t;
    t = now();
    for (int i = 0; i < NQ; i++) {
        int x = position(i);
        memcpy(p, U + x * SU + 1, 8 * R);
        p += 8 * R;
        for (int l = 0; l < HT; l++, p += 32) memcpy(p, ND[l] + 32 * ((x >> l) ^ 1), 32);
    }
    tm[4] = now() - t;
}

static double tA; // the time that the verifier spends on folding A, which depends on the index
static int verify(E T, size_t len) {
    if (len != bytes()) return 1;
    u8 *p = PF, *root = p;
    start(root, T);
    p += 32;
    static E eq[1 << 12];
    eq[0] = (E){1, 0};
    for (int i = 1; i <= MR; i++) {
        E m[2];
        memcpy(m, p, 32);
        if (!step(i, &p, 32, 0)) return 2;
        E xi = chal();
        T = ea(m[0], em(xi, ea(ea(T, m[1]), em(xi, m[1]))));
        for (int r = 0; r < 1 << (i - 1); r++) {
            E y = em(eq[r], xi);
            eq[r + (1 << (i - 1))] = y;
            eq[r] = ea(eq[r], y);
        }
    }
    E *f = (E *)p;
    if (!step(MR + 1, &p, 16L * K0, 0)) return 2;
    double t = now();
    static u64 fa[2][K0], fw[2][K0];
    memset(fa, 0, sizeof fa);
    for (int r = 0; r < R; r++) {
        V c[4];
        consts(eq[r], c);
        for (int j = 0; j < K0; j += 8) {
            E8 z = {ZV, ZV}, y = fold(z, ld(A, r, R, j), c);
            VS(fa[0] + j, vx(y.a, VL(fa[0] + j)));
            VS(fa[1] + j, vx(y.b, VL(fa[1] + j)));
        }
    }
    tA = now() - t;
    for (int j = 0; j < K0; j++)
        fw[0][j] = f[j].a, fw[1][j] = f[j].b, TB[j] = _mm512_setr_epi64(f[j].a, f[j].b, 0, 0, 0, 0, 0, 0);
    u64 *w[2] = {fw[0], fw[1]}, *a[2] = {fa[0], fa[1]};
    if (!ee(inner(w, a, 1), T)) return 3;
    encode(TB);
    for (int i = 0; i < NQ; i++) {
        int x = position(i);
        static u64 b[4200];
        b[0] = tag(LEAF, 0, x);
        memcpy(b + 1, p, 8 * R);
        p += 8 * R;
        E y = {0, 0};
        for (int r = 0; r < R; r++) y = ea(y, (E){km(eq[r].a, b[1 + r]), km(eq[r].b, b[1 + r])});
        if (memcmp(&y, TB + x, 16)) return 4;
        u8 d[32];
        H(b, 8 + 8 * R, d, 32);
        for (int l = 0; l < HT; l++, p += 32) {
            int s = x >> l & 1;
            b[0] = tag(NODE, l + 1, x >> (l + 1));
            memcpy(b + 1 + 4 * s, d, 32);
            memcpy(b + 1 + 4 * !s, p, 32);
            H(b, 72, d, 32);
        }
        if (memcmp(d, root, 32)) return 5;
    }
    return 0;
}

static u64 rs = 88172645463325252ULL;
static u64 rn() {
    rs ^= rs << 13;
    rs ^= rs >> 7;
    rs ^= rs << 17;
    return rs * 0x2545F4914F6CDD1DULL;
}
static E claim() {
    u64 *w[2] = {W, 0};
    return inner(w, A, R);
}
static void tests() {
    u8 d[32], in[3000];
    for (int i = 0; i < 3000; i++) in[i] = i % 251;
    printf("BLAKE3 of 0, 1,025 and 2,049 test bytes:");
    for (int i = 0; i < 3; i++) {
        H(in, i ? 1024 * i + 1 : 0, d, 32);
        printf(" %02x%02x%02x%02x", d[0], d[1], d[2], d[3]);
    }
    E T = claim(), F_ = ea(T, (E){rn(), rn()});
    size_t n = bytes();
    commit();
    open_(T, 0);
    printf("\nrows %d, bytes %zu\nverifier's code (0 accepts): honest %d, other claim %d, longer proof %d", R, n,
           verify(T, n), verify(F_, n), verify(T, n + 1));
    int acc = 0;
    for (int i = 0; i < 200; i++) {
        size_t x = i < 40 ? rn() % (32 + 40 * MR) : rn() % n;
        int b = 1 << rn() % 8;
        PF[x] ^= b;
        acc += !verify(T, n);
        PF[x] ^= b;
    }
    printf("\nflipped bits accepted %d/200\n", acc);
    open_(F_, 0);
    printf("false claim: honest messages %d", verify(F_, n));
    open_(F_, 1);
    printf(", last row altered to fit %d\n", verify(F_, n));
    for (int x = 0; x < N0; x += 4) U[x * SU + 1 + rn() % R] ^= 1;
    hash_tree();
    open_(T, 0);
    printf("a quarter of the columns off the code: %d\n", verify(T, n));
    // The tightest lie in the last round. The polynomial with all coefficients 1 is nonzero only at omega_0 and the
    // last 20,480 points. Commit to W, with 10,240 of those columns taken from W' = W + that polynomial, and open as
    // W'. The oracle decodes to W, and differs from the encoding of W' in 10,241 columns.
    static u64 col[N0];
    commit();
    for (int x = 0; x < N0; x++) col[x] = U[x * SU + 1];
    for (int j = 0; j < K0; j++) W[j] ^= 1;
    commit();
    for (int x = 0; x < N0 - 10240; x++) U[x * SU + 1] = col[x];
    hash_tree();
    F_ = claim();
    NQ = 4;
    GB = 0;
    acc = 0;
    for (int i = 0; i < 1000; i++) {
        SALT++;
        open_(F_, 0);
        acc += !verify(F_, bytes());
    }
    printf("tightest lie against 4 positions: false %d, accepted %d/1000, predicted %.0f\n", !ee(T, F_), acc,
           1000 * pow(1 - 10241. / N0, 4));
}

int main(int c, char **v) {
    R = atoi(v[1]);
    int reps = atoi(v[2]);
    while (1 << MR < R) MR++;
    points();
    for (int i = 0; i < 8; i++) IV16[i] = _mm512_set1_epi32(B3IV[i]);
    size_t n = (size_t)R * K0, h = (size_t)(R + 1) / 2 * K0;
    SU = (R + 8) / 8 * 8;
    W = big(8 * n);
    for (int i = 0; i < 2; i++) A[i] = big(8 * n), FW[i] = big(8 * h), FA[i] = big(8 * h);
    U = (u64 *)big(8 * SU * N0 + 64) + 7;
    TB = big(128L * K0);
    QB = big(16 * K0 + 64);
    PF = big(bytes() + 64);
    for (int l = 0; l <= HT; l++) ND[l] = big(32 * width(l) + 1024);
    for (size_t i = 0; i < n; i++) W[i] = rn(), A[0][i] = rn(), A[1][i] = rn();
    if (!reps) {
        tests();
        return 0;
    }
    E T = claim();
    double best[6] = {1e9}, sum = 0, tv = 1e9, ta = 0;
    int bad = 0;
    for (int i = 0; i < reps; i++) {
        SALT++;
        double t = now();
        commit();
        open_(T, 0);
        t = now() - t;
        sum += t;
        if (t < best[0]) best[0] = t, memcpy(best + 1, tm, 40);
        t = now();
        bad |= verify(T, bytes());
        t = now() - t;
        if (t < tv) tv = t, ta = tA;
    }
    double calls = n / 21.;
    printf(
        "rows %d (%.0f calls of 21 words) ok=%d bytes %zu | prove ms best %.1f mean %.1f, us/call best %.3f mean %.3f | encode %.1f hash %.1f sumcheck %.1f grind %.1f | verify ms %.1f, and %.1f to fold A\n",
        R, calls, !bad, bytes(), best[0], sum / reps, best[0] * 1e3 / calls, sum / reps * 1e3 / calls, best[1], best[2],
        best[3], best[4], tv - ta, ta);
}
