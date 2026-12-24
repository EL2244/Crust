// Section G: short digests over F_p, p = 65521, with the pin over F_p[x]/(x^8 - 17). Products are exact in double
// precision.
#define P 65521
#define GEN 17     // a primitive root
#define KK 35841   // coefficients of u
#define KP 4481    // coefficients of u over F_{p^8}
#define NPOS 16380 // positions are cosets of the subgroup of this order
#define NLEAF 1260 // and so are the points of the leaves
typedef __m512d W;
typedef struct {
    Shape s;
    u32 n0, radix, t0, nd, k1, K;
} Params;
typedef struct {
    u16 u[8 * KP + 48], q[8 * KP], d[16384];
    Chain c;
} SBatch; // padding is zero
typedef struct {
    u64 nonce;
    Opening op[MAXT];
} SProof;
static Params params(Shape s, u32 n0, u32 radix, u32 t0) {
    u32 per = radix == 40 ? 3 : 2, nd = (n0 + per - 1) / per, k1 = (nd + 47) / 48;
    return (Params){s, n0, radix, t0, nd, k1, 747 + k1};
}

AI u32 mp(u32 a, u32 b) { return (u64)a * b % P; }
static u16 gpow[P - 1];
AI W red(W x) { // into about [-p/2, p/2]: adding 1.5 * 2^52 rounds x/p to an integer
    W m = _mm512_set1_pd(0x1.8p52);
    return _mm512_fnmadd_pd(_mm512_sub_pd(_mm512_fmadd_pd(x, _mm512_set1_pd(1. / P), m), m), _mm512_set1_pd(P), x);
}
AI W ld16(const u16 *p) { return _mm512_cvtepi32_pd(_mm256_cvtepu16_epi32(_mm_loadu_si128((void *)p))); }
AI void st16(u16 *p, W x) {
    x = _mm512_mask_add_pd(x, _mm512_cmp_pd_mask(x, _mm512_setzero_pd(), _CMP_LT_OQ), x, _mm512_set1_pd(P));
    _mm_storeu_si128((void *)p, _mm256_cvtepi32_epi16(_mm512_cvtpd_epi32(x)));
}

// A DFT whose length is a product of coprime factors, by the prime-factor algorithm, on eight sequences at once.
typedef struct {
    int n, nf, f[5];
    u16 *in, *out;
    double w[5][2][49];
} Dft;
static Dft dft_plan(int n) {
    Dft d = {n};
    int F_[] = {4, 9, 5, 7, 13};
    for (int i = 0; i < 5; i++)
        if (n % F_[i] == 0) d.f[d.nf++] = F_[i];
    d.in = malloc(2 * n);
    d.out = malloc(2 * n);
    for (int x = 0; x < n; x++) {
        int e = 0, o = 0;
        for (int i = 0, y = x; i < d.nf; y /= d.f[i++]) e = (e + y % d.f[i] * (n / d.f[i])) % n;
        for (int i = d.nf; i--;) o = o * d.f[i] + x % d.f[i];
        d.in[e] = x;
        d.out[x] = o;
    }
    for (int i = 0; i < d.nf; i++)
        for (int a = 0, r = d.f[i]; a <= r / 2; a++)
            for (int b = 0; b <= r / 2; b++) { // half the sum and half the difference of w^ab and w^-ab
                u32 x = gpow[(P - 1) / r * (a * b % r)], y = gpow[(P - 1) / r * ((r - a * b % r) % r)];
                d.w[i][0][7 * a + b] = mp(x + y, (P + 1) / 2);
                d.w[i][1][7 * a + b] = mp(x + P - y, (P + 1) / 2);
            }
    return d;
}
AI void dft_axis(W *a, int n, int r, int st, const double (*w)[49]) { // outputs k and r - k share their products
    for (int b = 0; b < n; b += r * st)
        for (int c = b; c < b + st; c++) {
            W x0 = a[c], s[7], d[7], z = x0;
            _Pragma("GCC unroll 6") for (int i = 1; i <= r / 2; i++) {
                W u = a[c + i * st], v = 2 * i < r ? a[c + (r - i) * st] : _mm512_setzero_pd();
                s[i] = _mm512_add_pd(u, v);
                d[i] = _mm512_sub_pd(u, v);
                z = _mm512_add_pd(z, s[i]);
            }
            a[c] = red(z);
            _Pragma("GCC unroll 6") for (int k = 1; k <= r / 2; k++) {
                W e = x0, o = _mm512_setzero_pd();
                _Pragma("GCC unroll 6") for (int i = 1; i <= r / 2; i++)
                    e = _mm512_fmadd_pd(s[i], _mm512_set1_pd(w[0][7 * k + i]), e),
                    o = _mm512_fmadd_pd(d[i], _mm512_set1_pd(w[1][7 * k + i]), o);
                a[c + k * st] = red(_mm512_add_pd(e, o));
                a[c + (r - k) * st] = red(_mm512_sub_pd(e, o));
            }
        }
}
static void dft(const Dft *d, W *a) {
    for (int i = 0, st = 1; i < d->nf; st *= d->f[i++]) switch (d->f[i]) {
        case 4: dft_axis(a, d->n, 4, st, d->w[i]); break;
        case 9: dft_axis(a, d->n, 9, st, d->w[i]); break;
        case 5: dft_axis(a, d->n, 5, st, d->w[i]); break;
        case 7: dft_axis(a, d->n, 7, st, d->w[i]); break;
        default: dft_axis(a, d->n, 13, st, d->w[i]);
        }
}
typedef struct {
    u32 a, b;
} P2; // a + b sqrt(17)
AI P2 m2(P2 x, P2 y) { return (P2){(mp(x.a, y.a) + mp(GEN, mp(x.b, y.b))) % P, (mp(x.a, y.b) + mp(x.b, y.a)) % P}; }
static Dft dpos, dleaf;
static u16 (*binom)[KK][8];
static P2 coset[512];
static W *work;
static void short_init(void) {
    gpow[0] = 1;
    for (int i = 1; i < P - 1; i++)
        if ((gpow[i] = mp(gpow[i - 1], GEN)) == 1) abort();
    dpos = dft_plan(NPOS);
    dleaf = dft_plan(NLEAF);
    binom = big(6 * sizeof *binom);
    work = big(64 * NPOS);
    for (int d = 0; d < KK; d++)
        for (int j = 0; j < 48; j++) // binom(d + j, j)
            binom[j / 8][d][j % 8] =
                !d || !j ? 1 : (binom[j / 8][d - 1][j % 8] + binom[(j - 1) / 8][d][(j - 1) % 8]) % P;
    coset[0] = (P2){1, 0};
    for (int c = 1; c < 512; c++)
        if (!(coset[c] = m2(coset[c - 1], (P2){1, 1})).b) abort();
}
AI u32 position(u32 i) { return gpow[(i / NPOS + (P - 1) / NPOS * (i % NPOS)) % (P - 1)]; }
static P2 leaf_point(const Params *p, u32 i) {
    u32 c = i / NLEAF;
    P2 h = {gpow[(P - 1) / NLEAF * (i % NLEAF)], 0};
    return m2(h, p->s.n > P ? coset[c] : (P2){gpow[c], 0});
}
// All symbols: derivative j has the coefficients binom(d + j, j) u_{d + j}.
static void symbols(const Params *p, const u16 *u, u16 (*sym)[48]) {
    for (u32 c = 0; c * NPOS < p->n0; c++)
        for (int jb = 0; jb < 6; jb++) {
            memset(work, 0, 64 * NPOS);
            for (u32 d = 0, e = 0, g = 0; d < KK; d++) {
                W x = _mm512_mul_pd(ld16(binom[jb][d]), ld16(u + d + 8 * jb)), *a = work + dpos.in[e];
                *a = c ? _mm512_fmadd_pd(red(x), _mm512_set1_pd(gpow[g]), *a) : _mm512_add_pd(x, *a);
                if (++e == NPOS) e = 0;
                if ((g += c) >= P - 1) g -= P - 1;
            }
            for (int i = 0; i < NPOS; i++) work[i] = red(work[i]);
            dft(&dpos, work);
            for (u32 i = 0; i < NPOS && c * NPOS + i < p->n0; i++) st16(sym[c * NPOS + i] + 8 * jb, work[dpos.out[i]]);
        }
}
AI const u16 *coefficient(const Params *p, const SBatch *b, u32 e) {
    return e < p->k1 ? b->d + 48 * e : b->u + 48 * (e - p->k1);
}
static void columns(const Params *p, const SBatch *b, u16 (*leaf)[48]) {
    static double s[NLEAF], t[NLEAF][2];
    for (u32 c = 0; c * NLEAF < p->s.n; c++) {
        P2 g = leaf_point(p, c * NLEAF), x = {1, 0};
        for (u32 e = 0; e < p->K; e++, x = m2(x, g)) s[e] = x.a, t[e][0] = mp(GEN, x.b), t[e][1] = x.b;
        for (int jb = 0; jb < 6; jb++) {
            memset(work, 0, 64 * NLEAF);
            for (u32 e = 0; e < p->K; e++) {
                W a = ld16(coefficient(p, b, e) + 8 * jb),
                  y = _mm512_castps_pd(_mm512_broadcast_f32x4(_mm_loadu_ps((float *)t[e])));
                work[dleaf.in[e]] =
                    red(_mm512_fmadd_pd(_mm512_permute_pd(a, 0x55), y, _mm512_mul_pd(a, _mm512_set1_pd(s[e]))));
            }
            dft(&dleaf, work);
            for (u32 i = 0; i < NLEAF; i++) st16(leaf[c * NLEAF + i] + 8 * jb, work[dleaf.out[i]]);
        }
    }
}
AI u32 digit_of(const Params *p, const u8 *answer) {
    u64 x;
    memcpy(&x, answer, 8);
    return x % p->radix;
}
static void digits(const Params *p, SBatch *b) {
    static u16(*sym)[48];
    static u8 *dig;
    if (!sym) sym = big(96 * 65536), dig = big(32 * 65536);
    u32 per = p->radix == 40 ? 3 : 2;
    symbols(p, b->u, sym);
    cells((u8 *)sym, p->n0, 0, G, p->s.set, dig);
    memset(b->d, 0, sizeof b->d);
    for (u32 i = p->n0; i--;) b->d[i / per] = b->d[i / per] * p->radix + digit_of(p, dig + 32 * i);
}
static int canonical(const void *limbs, int n) {
    u16 x;
    for (int i = 0; i < n; i++) {
        memcpy(&x, (u8 *)limbs + 2 * i, 2);
        if (x >= P) return 0;
    }
    return 1;
}
static void newton8(W *q, int k, const u16 *points,
                    u16 *values) { // four Newton steps at once, each one coefficient behind the last
    W M[4][8], s[4] = {0};
    double v[4][8] __attribute__((aligned(64)));
    for (int j = 0; j < 4; j++)
        for (int i = 0; i < 8; i++) {
            u16 r[8];
            for (int l = 0; l < 8; l++) r[l] = l >= i ? points[8 * j + l - i] : mp(GEN, points[8 * j + 8 + l - i]);
            M[j][i] = ld16(r);
        }
    for (int i = k - 1; i >= 0; i--) {
        for (int j = 0; j < 4; j++) _mm512_store_pd(v[j], s[j]);
        for (int j = 3; j >= 0; j--) {
            W a = j ? s[j - 1] : q[i], b = _mm512_setzero_pd();
            for (int l = 0; l < 8; l += 2)
                a = _mm512_fmadd_pd(_mm512_set1_pd(v[j][l]), M[j][l], a),
                b = _mm512_fmadd_pd(_mm512_set1_pd(v[j][l + 1]), M[j][l + 1], b);
            s[j] = red(_mm512_add_pd(a, b));
        }
        if (i) q[i + 3] = s[3];
    }
    memmove(q, q + 4, 64 * (k - 4));
    memset(q + k - 4, 0, 256);
    for (int j = 0; j < 4; j++) st16(values + 8 * j, s[j]);
}
static void short_pin(const Params *p, const Trees *t, const u16 *u,
                      SBatch *b) { // takes the least nonce with no rejected point
    static W q[KP + 4];
    const Shape *s = &p->s;
    int R = root_cells(s), r, rejected;
    for (b->c.nonce = 0;; b->c.nonce++) {
        chain_roots(s, t, &b->c);
        for (int i = 0; i < KP; i++) q[i] = ld16(u + 8 * i);
        for (r = rejected = 0; r < s->o && (!(rejected |= !canonical(b->c.out[R + r - 1], 32)) || lazy == 3); r++) {
            memcpy(b->c.in[R + r], b->c.out[R + r - 1], 32);
            newton8(q, KP - 4 * r, (u16 *)b->c.out[R + r - 1], (u16 *)(b->c.in[R + r] + 32));
            chain_cell(s, &b->c, R + r, b->c.out[R + r]);
        }
        if (r == s->o && rejected == (lazy == 3)) break;
    }
    for (int i = 0; i < KP; i++) st16(b->q + 8 * i, q[i]);
}
static void short_trees(const Params *p, Trees *t, const SBatch *b) {
    columns(p, b, (void *)t->leaves);
    trees_hash(&p->s, t);
}
static void short_wallet(const Params *p, Trees *t, SBatch *b) {
    digits(p, b);
    short_trees(p, t, b);
    short_pin(p, t, b->u, b);
}
static void short_aggregate(const Params *p, const Trees *t, const SBatch *b, SProof *pf) {
    u8 d[32];
    Challenge c;
    batch_digest(b, sizeof *b, d);
    for (pf->nonce = 0; c = challenge(d, p->s.set, pf->nonce),
        !(c.zero % (1 << GRIND)) == (lazy == 1) || canonical(c.word + 110, 8) == (lazy == 2);)
        pf->nonce++;
    for (int i = 0; i < p->s.t; i++) open_leaf(&p->s, t, i, c.word[i] % p->s.size[i], pf->op + i);
}
typedef struct {
    u16 l[8];
} P8;
static P8 mad8(P8 a, P8 b, const void *c) { // a b + c
    u64 x[15] = {0};
    P8 r;
    memcpy(&r, c, 16);
    for (int i = 0; i < 8; i++)
        for (int j = 0; j < 8; j++) x[i + j] += (u64)a.l[i] * b.l[j];
    for (int i = 0; i < 8; i++) r.l[i] = (r.l[i] + x[i] + (i < 7 ? GEN * x[i + 8] : 0)) % P;
    return r;
}
static P8 horner8(const u16 *p, P8 z) {
    P8 a = {{0}};
    for (int i = KP; i--;) a = mad8(a, z, p + 8 * i);
    return a;
}
// Every check is made from the definitions.
static int short_verify(const Params *p, const SBatch *b, const SProof *pf) {
    const Shape *s = &p->s;
    u8 d[64];
    int R = root_cells(s);
    u32 per = p->radix == 40 ? 3 : 2;
    static u16 f[KK];
    int pad = 0;
    for (u32 i = KK; i < 8 * KP + 48; i++) pad |= b->u[i];
    for (u32 i = p->nd; i < 16384; i++) pad |= b->d[i];
    NEED(!pad, "padding");
    NEED(canonical(b->u, KK) && canonical(b->q, 8 * KP) && canonical(b->d, p->nd), "types");
    batch_digest(b, sizeof *b, d);
    Challenge c = challenge(d, s->set, pf->nonce);
    NEED(c.zero % (1 << GRIND) == 0, "grinding");
    NEED(canonical(c.word + 110, 8), "rejected z");
    if (!check_chain(s, &b->c)) return 0;
    for (int r = 0; r < s->o; r++) {
        NEED(canonical(b->c.in[R + r] + 32, 32), "canonical value");
        NEED(canonical(b->c.out[R + r - 1], 32), "rejected point");
    }
    for (int i = 0; i < s->t; i++) {
        u32 j = c.word[i] % s->size[i];
        if (!check_path(s, i, j, pf->op + i, root_of(&b->c, i))) return 0;
        P2 x = leaf_point(p, s->first[i] + j);
        u16 l[48];
        memcpy(l, pf->op[i].leaf, 96);
        for (int a = 0; a < 48; a += 2) {
            P2 y = {0, 0};
            for (u32 e = p->K; e--;) {
                const u16 *k = coefficient(p, b, e) + a;
                y = m2(y, x);
                y.a = (y.a + k[0]) % P;
                y.b = (y.b + k[1]) % P;
            }
            NEED(y.a == l[a] % P && y.b == l[a + 1] % P, "column");
        }
    }
    for (u32 i = 0; i < p->t0; i++) {
        u32 at = c.word[32 + i] % p->n0, x = position(at), e = b->d[at / per];
        u16 y[48];
        memcpy(f, b->u, sizeof f);
        for (int j = 0; j < 48; j++) {
            u32 a = 0;
            for (int k = KK - 1; k >= j; k--) f[k] = a = (a * x + f[k]) % P;
            y[j] = a;
        }
        NEED(e < (per == 3 ? 64000 : 65025), "packing");
        for (u32 k = at % per; k--;) e /= p->radix;
        cell(y, at, G, s->set, d);
        NEED(e % p->radix == digit_of(p, d), "digit");
    }
    P8 z, v;
    memcpy(&z, c.word + 110, 16);
    v = horner8(b->q, z);
    for (int j = 4 * s->o; j--;) {
        P8 a;
        memcpy(&a, b->c.out[R + j / 4 - 1] + 16 * (j % 4), 16);
        for (int l = 0; l < 8; l++) a.l[l] = (z.l[l] + 2 * P - a.l[l]) % P;
        v = mad8(v, a, b->c.in[R + j / 4] + 32 + 16 * (j % 4));
    }
    P8 w = horner8(b->u, z);
    NEED(!memcmp(&v, &w, 16), "pin");
    return 1;
}
