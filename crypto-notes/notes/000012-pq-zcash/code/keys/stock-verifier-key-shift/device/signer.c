/* A signer for a device with little memory. Keccak and parts of FIPS 204 are in arith.h. The options are:
   SH      masks are ML-DSA's, shifted right by SH bits (the scheme uses 1)
   AFL     the transformed matrix is in flash at 4 or 3 bytes per coefficient, or is regenerated (0)
   WB      bytes per coefficient of the accumulator, 4 or 3
   ROW     multiply by the matrix row by row, with 64-bit sums
   SR      regenerate the secret at each use
   PASSES  sign once, or sign twice and compare
   ACHK    check a hash of the stored matrix in each pass */
#include "arith.h"
#include AHDR
#define K MLDSA_K
#define L MLDSA_L
#define TAU MLDSA_TAU
#define CT MLDSA_CTILDEBYTES
#define ETA MLDSA_ETA
#define RB (K == 8 ? 3456 : 4080)
#define EB (4096 - ETA)
#define BETA (TAU * ETA)
#define G (1 << (19 - SH))
#define ZB (20 - SH)
#define OUTB (CT + L * 32 * ZB)
#define CH (255 / (2 * ETA))
#define NI __attribute__((noinline))
typedef uint32_t __attribute__((aligned(1), may_alias)) u32u;
typedef uint16_t __attribute__((aligned(1), may_alias)) u16u;
typedef struct {
    union {
        uint8_t w[K * 256 * WB + 4];
        int32_t wi[1];
    };
    union {
        int32_t p[256];
        uint8_t pb[1024];
    };
#if ROW
    int32_t yh[L][256];
#endif
#if !SR
    uint8_t s[(K + L) * 128];
#endif
    uint32_t tb[192];
    uint8_t e[128], mu[64], r2[64], ct[CT];
    uint16_t off[TAU];
    kctx h;
    const uint8_t *rho;
} st;
static inline int32_t ld(const uint8_t *w, int n) {
#if WB == 4
    return ((const int32_t *)w)[n];
#else
    return (int32_t)(*(const u32u *)(w + 3 * n) << 8) >> 8;
#endif
}
static inline void sto(uint8_t *w, int n, int32_t v) {
#if WB == 4
    ((int32_t *)w)[n] = v;
#else
    *(u16u *)(w + 3 * n) = v;
    w[3 * n + 2] = v >> 16;
#endif
}
#if AFL == 4
#define AG(a, n) AH[(a) * 256 + (n)]
#elif AFL == 3
#define AG(a, n) (int32_t)(*(const u32u *)(AH + (a) * 768 + 3 * (n)) & 0xFFFFFF)
#endif
static void seedn(st *x, const uint8_t *s, unsigned len, unsigned n, unsigned rate) {
    uint8_t t[2] = {n, n >> 8};
    k_init(&x->h, rate);
    k_abs(&x->h, s, len);
    k_abs(&x->h, t, 2);
    k_fin(&x->h);
}
/* o[n] = eta + s_n, ExpandS */
static NI void gen_s(st *x, uint8_t *o, unsigned j) {
    uint32_t b[2];
    unsigned n = 0;
    seedn(x, x->e, 64, j, 136);
    while (n < 256) {
        k_sq((uint8_t *)b, 8, &x->h);
        for (int i = 0; i < 16 && n < 256; i++) {
            unsigned t = (b[i >> 3] >> (4 * (i & 7))) & 15;
#if MLDSA_ETA == 2
            if (t < 15) {
                t = mod5(t);
                o[n++] = 4 - t;
            }
#else
            if (t < 9) o[n++] = 8 - t;
#endif
        }
    }
}
/* t = P|M|P with P=ETA+s, M=ETA-s */
static NI void ext(st *x, uint8_t *t, unsigned j) {
    uint32_t *u = (uint32_t *)t;
#if SR
    gen_s(x, t, j);
#else
    {
        const uint32_t *s = (uint32_t *)(x->s + 128 * j);
        for (int i = 0; i < 32; i++) {
            u[i] = s[i] & 0x0F0F0F0F;
            u[i + 32] = (s[i] >> 4) & 0x0F0F0F0F;
        }
    }
#endif
    for (int i = 0; i < 64; i++) {
        u[i + 64] = 0x01010101u * 2 * ETA - u[i];
        u[i + 128] = u[i];
    }
}
/* o[0..31] = (c*s)[b..b+31] + BETA */
static NI void cs32(const st *x, const uint8_t *t, uint16_t *o) {
    int i = 0;
    for (int c = 0; c < (TAU + CH - 1) / CH; c++) {
        uint32_t a[8] = {0};
        int e = i + CH > TAU ? TAU : i + CH;
        for (; i < e; i++) {
            const u32u *p = (const u32u *)(t + x->off[i]);
            a[0] += p[0];
            a[1] += p[1];
            a[2] += p[2];
            a[3] += p[3];
            a[4] += p[4];
            a[5] += p[5];
            a[6] += p[6];
            a[7] += p[7];
        }
        for (int n = 0; n < 8; n++) {
            uint32_t lo = (a[n] & 0xFF) | ((a[n] & 0xFF00) << 8), hi = ((a[n] >> 16) & 0xFF) | ((a[n] >> 24) << 16);
            uint32_t *q = (uint32_t *)o + 2 * n;
            if (c) {
                q[0] += lo;
                q[1] += hi;
            } else {
                q[0] = lo;
                q[1] = hi;
            }
        }
    }
}
static NI void mask(st *x, int32_t *p, unsigned n) {
    uint8_t *b = (uint8_t *)p + 384;
    seedn(x, x->r2, 64, n, 136);
    k_sq(b, 640, &x->h);
    for (int i = 0; i < 128; i++, b += 5) {
        uint32_t u = *(u32u *)b, v = *(u32u *)(b + 1);
        p[2 * i] = G - (int32_t)((u & 0xFFFFF) >> SH);
        p[2 * i + 1] = G - (int32_t)((v >> 12) >> SH);
    }
}
static NI void col(st *x, int j) {
    ntt(x->p);
    for (int i = 0; i < K; i++) {
        uint8_t *w = x->w + i * 256 * WB;
#if AFL
        for (int n = 0; n < 256; n++) {
            int32_t v = ld(w, n) + mont((int64_t)AG(i * L + j, n) * x->p[n]);
            sto(w, n, WB == 3 ? reduce(v) : v);
        }
#else
        uint8_t b[28];
        int n = 0;
        seedn(x, x->rho, 32, j | i << 8, 168);
        while (n < 256) {
            k_sq(b, 24, &x->h);
            for (int c = 0; c < 24 && n < 256; c += 3) {
                int32_t a = *(u32u *)(b + c) & 0x7FFFFF;
                if (a < MLDSA_Q) {
                    int32_t v = ld(w, n) + mont((int64_t)a * x->p[n]);
                    sto(w, n, WB == 3 ? reduce(v) : v);
                    n++;
                }
            }
        }
#endif
    }
}
/* row i of A*y, canonical, into p */
static NI void row(st *x, int i) {
#if ROW
    for (int n = 0; n < 256; n++) {
        int64_t a = 0;
        for (int j = 0; j < L; j++) a += (int64_t)AG(i * L + j, n) * x->yh[j][n];
        x->p[n] = mont(a);
    }
#else
    for (int n = 0; n < 256; n++) x->p[n] = reduce(ld(x->w + i * 256 * WB, n));
#endif
    intt(x->p);
}
static inline uint32_t big(int32_t a, int32_t B) {
    int32_t m = a >> 31;
    return (uint32_t)(B - 1 - ((a ^ m) - m));
} /* top bit set iff |a|>=B */
static void pack(uint8_t *o, const int32_t *p, int bits) {
    uint32_t a = 0;
    int c = 0;
    for (int n = 0; n < 256; n++) {
        uint32_t v = p[n];
        a |= v << c;
        c += bits;
        if (c >= 32) {
            *(u32u *)o = a;
            o += 4;
            c -= 32;
            a = c ? v >> (bits - c) : 0;
        }
    }
}
/* session RAM, set by dev_press: seed32 id8 dom16 sighash32 i2. The seed stands for the flash seed. */
static struct {
    uint8_t d[90], seen[4][16], n, open;
} S;
static const uint8_t VER[2] = {1, 0};
static NI void hb(kctx *h, const char *t, unsigned n) {
    uint8_t b[136] = {1, 136, 1, 0, 1, 8 * (n + 3), 'K', 'S', ' '};
    memcpy(b + 9, t, n);
    k_init(h, 136);
    k_abs(h, b, 136);
}
static NI void hp(kctx *h, const void *p, uint32_t n) {
    k_abs(h, (uint8_t *)&n, 4);
    k_abs(h, p, n);
}
static NI int neq(const uint8_t *a, const uint8_t *b, int n) {
    unsigned d = 0;
    while (n--) d |= a[n] ^ b[n];
    return d;
}
/* leaves x->h ready to squeeze the salt of ak and the host secret x_h */
static NI int load(st *x) {
    static const uint8_t a[3] = {K, L, 19 - SH};
    static const int32_t r[4] = {-RB, RB - 1, -EB, EB - 1};
    uint8_t pid[32];
    x->rho = RHO0;
#if ACHK && AFL
    k_init(&x->h, 168);
    k_abs(&x->h, RHO0, 32);
    k_abs(&x->h, (const uint8_t *)AH, K * L * 256 * AFL);
    k_fin(&x->h);
    k_sq(pid, 16, &x->h);
    if (neq(pid, AHASH, 16)) return 0;
#endif
    hb(&x->h, "pid", 3);
    hp(&x->h, a, 3);
    hp(&x->h, RHO0, 32);
    hp(&x->h, r, 16);
    hp(&x->h, S.d + 49, 4);
    k_finc(&x->h);
    k_sq(pid, 32, &x->h);
    hb(&x->h, "key", 3);
    hp(&x->h, S.d, 32);
    hp(&x->h, pid, 32);
    hp(&x->h, S.d + 32, 8);
    k_finc(&x->h);
    k_sq(x->e, 128, &x->h);
    return 1;
}
static NI uint32_t zrow(st *x, unsigned kap, int j, uint16_t *c) {
    uint32_t f = 0;
    uint8_t *t = (uint8_t *)x->tb;
    ext(x, t, j);
    mask(x, x->p, kap + j);
    for (int b = 0; b < 256; b += 32) {
        cs32(x, t + b, c);
        for (int n = 0; n < 32; n++) {
            int32_t z = x->p[b + n] + c[n] - BETA;
            f |= big(z, G - BETA);
            x->p[b + n] = G - z;
        }
    }
    return f >> 31;
}
static NI int attempt(st *x, unsigned kap) {
    uint16_t c[32] __attribute__((aligned(4)));
#if ROW
    for (int j = 0; j < L; j++) {
        mask(x, x->yh[j], kap + j);
        ntt(x->yh[j]);
    }
#else
    memset(x->w, 0, K * 256 * WB);
    for (int j = 0; j < L; j++) {
        mask(x, x->p, kap + j);
        col(x, j);
    }
#endif
    k_init(&x->h, 136);
    k_abs(&x->h, x->mu, 64);
    for (int i = 0; i < K; i++) {
        row(x, i);
        for (int n = 0; n < 256; n += 2) {
            int32_t a0, a1, b0, b1;
            a1 = split(&a0, lift(x->p[n]));
            b1 = split(&b0, lift(x->p[n + 1]));
            sto(x->w + i * 256 * WB, n, a0);
            sto(x->w + i * 256 * WB, n + 1, b0);
            x->pb[n / 2] = a1 | b1 << 4;
        }
        k_abs(&x->h, x->pb, 128);
    }
    k_fin(&x->h);
    k_sq(x->ct, CT, &x->h);
    in_ball(x->p, x->ct);
    for (int n = 0, m = 0; n < 256; n++)
        if (x->p[n]) x->off[m++] = 384 + 128 * x->p[n] - n;
    int ok = 1;
    for (int j = 0; j < L && ok; j++) {
        ok = !zrow(x, kap, j, c); /* z first */
#if ROW
        pack((uint8_t *)x->yh + j * 32 * ZB, x->p, ZB);
#endif
    }
    for (int i = 0; i < K && ok; i++) {
        uint32_t f = 0;
        ext(x, x->pb, L + i);
        for (int b = 0; b < 256; b += 32) {
            cs32(x, x->pb + b, c);
            for (int n = 0; n < 32; n++) f |= big(ld(x->w + i * 256 * WB, b + n) - (c[n] - BETA), MLDSA_GAMMA2 - BETA);
        }
        ok = !(f >> 31);
    }
#if ROW
    if (ok) memcpy(x->w + CT, x->yh, OUTB - CT);
    zeroize(x->yh, sizeof x->yh);
#else
    for (int j = 0; j < L && ok; j++) {
        ok = !zrow(x, kap, j, c);
        pack(x->w + CT + j * 32 * ZB, x->p, ZB);
    }
#endif
    if (ok)
        memcpy(x->w, x->ct, CT);
    else
        zeroize(x->w, sizeof x->w);
    zeroize(x->p, 1024);
    zeroize(x->tb, 768);
    zeroize(x->ct, CT);
    zeroize(x->off, sizeof x->off);
    zeroize(c, 64);
    return ok;
}
/* request q: i2 tr64 kd32 n1 salt64 ver2. One pass from wiped RAM; reply in x->w, tag out. */
static NI int pass(st *x, const uint8_t *q, uint8_t *tag) {
    static const uint8_t z[2] = {0, 0};
    zeroize(x, sizeof *x);
    if (!S.open || neq(q + 163, VER, 2) || neq(q, S.d + 88, 2) || neq(S.d + 40, (const uint8_t *)"key-shift", 9) ||
        S.d[53] != 10 * K + L || q[98] < 1 || q[98] > S.d[54] || !load(x))
        return 0;
#if !SR
    for (int j = 0; j < K + L; j++) {
        gen_s(x, x->pb, j);
        for (int n = 0; n < 128; n++) x->s[128 * j + n] = x->pb[n] | x->pb[n + 128] << 4;
    }
#endif
    hb(&x->h, "m", 1);
    hp(&x->h, S.d + 56, 32);
    hp(&x->h, q, 2);
    hp(&x->h, q + 98, 1);
    hp(&x->h, q + 66, 32);
    k_finc(&x->h);
    k_sq(x->r2, 32, &x->h);
    k_init(&x->h, 136);
    k_abs(&x->h, q + 2, 64);
    k_abs(&x->h, z, 2);
    k_abs(&x->h, S.d + 40, 16);
    k_abs(&x->h, x->r2, 32);
    k_fin(&x->h);
    k_sq(x->mu, 64, &x->h);
    hb(&x->h, "coin", 4);
    hp(&x->h, x->e + 64, 64);
    hp(&x->h, VER, 2);
    hp(&x->h, q + 99, 64);
    hp(&x->h, z, 0); /* mode 0: no device coins */
    k_finc(&x->h);
    k_sq(x->r2, 64, &x->h);
    k_init(&x->h, 136);
    k_abs(&x->h, x->r2, 64);
    k_abs(&x->h, x->mu, 64);
    k_fin(&x->h);
    k_sq(x->r2, 64, &x->h);
    int r = 0;
    for (unsigned j = 0; j < 65536 / L && !(r = attempt(x, j * L)); j++);
    if (r && PASSES > 1) {
        hb(&x->h, "tag", 3);
        hp(&x->h, x->r2, 64);
        hp(&x->h, x->w, OUTB);
        k_finc(&x->h);
        k_sq(tag, 16, &x->h);
    }
    return r;
}
static NI void scrub(void) {
    uint8_t b[1152];
    zeroize(b, sizeof b);
}
void dev_press(const uint8_t *in) {
    zeroize(&S, sizeof S);
    memcpy(S.d, in, 90);
    S.open = 1;
}
int dev_sign(uint8_t *out, const uint8_t *in) {
    st x;
    uint8_t q[165], t1[16], t2[16];
    int r = S.open && S.n < 4;
    memcpy(q, in, 165);
    if (r) {
        hb(&x.h, "seen", 4);
        hp(&x.h, q, 165);
        k_finc(&x.h);
        k_sq(t1, 16, &x.h);
        for (int i = 0; i < S.n; i++) r &= !!neq(t1, S.seen[i], 16);
    }
    if (r) {
        memcpy(S.seen[S.n++], t1, 16);
        r = pass(&x, q, t1);
    }
    if (r && PASSES > 1) r = pass(&x, q, t2) && !neq(t1, t2, 16);
    if (r) memcpy(out, x.w, OUTB);
    zeroize(&x, sizeof x);
    zeroize(q, 165);
    zeroize(t1, 16);
    zeroize(t2, 16);
    scrub();
    return r ? OUTB : 0;
}
static NI void as1(st *x) {
    uint8_t b[256];
    if (!ROW) memset(x->w, 0, K * 256 * WB);
    for (int j = 0; j < L; j++) {
        gen_s(x, b, j);
#if ROW
        for (int n = 0; n < 256; n++) x->yh[j][n] = b[n] - ETA;
        ntt(x->yh[j]);
#else
        for (int n = 0; n < 256; n++) x->p[n] = b[n] - ETA;
        col(x, j);
#endif
    }
}
static NI void trow(st *x, int i) {
    uint8_t b[256];
    row(x, i);
    gen_s(x, b, L + i);
    for (int n = 0; n < 256; n++) x->p[n] = lift(reduce(x->p[n] + b[n] - ETA));
}
/* export t (23 bits), the salt of ak and the host secret x_h; one pass */
int dev_export(uint8_t *out) {
    st x;
    if (!S.open || !load(&x)) return 0;
    k_sq(out + 736 * K, 128, &x.h);
    as1(&x);
    for (int i = 0; i < K; i++) {
        trow(&x, i);
        pack(out + 736 * i, x.p, 23);
    }
    zeroize(&x, sizeof x);
    scrub();
    return 736 * K + 128;
}
