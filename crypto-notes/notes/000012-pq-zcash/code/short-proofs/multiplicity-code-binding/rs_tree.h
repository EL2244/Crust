// Section F: the Reed-Solomon tree over GF(2^32), with w = 1, and the pin over GF(2^128).
#define RK 747  // coefficients of each of the 24 polynomials
#define RP 4480 // coefficients of u over GF(2^128)
typedef struct {
    F u[RP + 8], q[RP];
    Chain c;
} RBatch; // u (the padding is zero), the last quotient and the chain
typedef struct {
    u64 nonce;
    Opening op[MAXT];
} RProof;

// GF(2^32) = GF(2)[X]/(X^32 + X^7 + X^3 + X^2 + 1). Points and basis are those of the additive NTT, in a Cantor basis.
AI u64 r32(u64 c) {
    for (int i = 0; i < 2; i++) {
        u64 h = c >> 32;
        c = (u32)c ^ h ^ h << 2 ^ h << 3 ^ h << 7;
    }
    return c;
}
AI u64 m32(u64 a, u64 b) {
    return r32(_mm_cvtsi128_si64(_mm_clmulepi64_si128(_mm_cvtsi64_si128(a), _mm_cvtsi64_si128(b), 0)));
}
AI V vm32(V a, V t) {
    V c = _mm512_unpacklo_epi64(_mm512_clmulepi64_epi128(a, t, 0), _mm512_clmulepi64_epi128(a, t, 1)),
      lo = _mm512_set1_epi64(0xffffffff);
    for (int i = 0; i < 2; i++) {
        V h = _mm512_srli_epi64(c, 32);
        c = vx3(vx3(_mm512_and_si512(c, lo), h, _mm512_slli_epi64(h, 2)), _mm512_slli_epi64(h, 3),
                _mm512_slli_epi64(h, 7));
    }
    return c;
}
static u32 om32[1 << 15];
static void rs_init(void) {
    u32 img[32] = {0}, pre[32], b = 1;
    for (int i = 1; i < 32; i++) {
        u32 p = 1u << i, v = m32(p, p) ^ p;
        while (v && img[31 - __builtin_clz(v)]) {
            int j = 31 - __builtin_clz(v);
            v ^= img[j];
            p ^= pre[j];
        }
        if (v) img[31 - __builtin_clz(v)] = v, pre[31 - __builtin_clz(v)] = p;
    }
    for (int i = 0; i < 15; i++) {
        for (u32 x = 0; x < 1u << i; x++) om32[x | 1u << i] = om32[x] ^ b;
        u32 v = b, p = 0;
        while (v) {
            int j = 31 - __builtin_clz(v);
            if (!img[j]) abort();
            v ^= img[j];
            p ^= pre[j];
        }
        b = p;
    }
}
static void ntt32(V *a, int l, u32 base) { // rows of three vectors
    if (!l) return;
    u32 h = 3u << (l - 1);
    V t = _mm512_set1_epi64(om32[base >> (l - 1)]);
    for (u32 i = 0; i < h; i++) a[i] = vx(a[i], vm32(a[h + i], t)), a[h + i] = vx(a[h + i], a[i]);
    ntt32(a, l - 1, base);
    ntt32(a + h, l - 1, base + (1u << (l - 1)));
}
static void rs_encode(const Shape *s, const F *u, u8 *leaves) { // coefficient r of polynomial j is word 24 r + j of u
    static V c[3072], a[3072];
    for (int i = 0; i < 3072; i++)
        c[i] =
            i < 3 * RK ? _mm512_cvtepu32_epi64(_mm256_loadu_si256((void *)((u8 *)u + 32 * i))) : _mm512_setzero_si512();
    for (u32 b = 0; b < s->n; b += 1024) {
        memcpy(a, c, sizeof a);
        ntt32(a, 10, b);
        for (int i = 0; i < 3072; i++)
            _mm256_storeu_si256((void *)(leaves + 96 * (size_t)b + 32 * i), _mm512_cvtepi64_epi32(a[i]));
    }
}
static int rs_column(const F *u, u32 x, const u8 *leaf) { // from the definition
    u32 s[10], col[24] = {0};
    s[0] = om32[x];
    for (int b = 1; b < 10; b++) s[b] = m32(s[b - 1], s[b - 1]) ^ s[b - 1];
    for (int r = 0; r < RK; r++) {
        u32 B = 1;
        for (int b = 0; b < 10; b++)
            if (r >> b & 1) B = m32(B, s[b]);
        for (int j = 0; j < 24; j++) col[j] ^= m32(B, ((u32 *)u)[24 * r + j]);
    }
    return !memcmp(col, leaf, 96);
}
// Four Newton steps at once: lane j runs one coefficient behind lane j - 1. q has k coefficients, and is replaced by
// its quotient.
static void newton128(F *q, int k, const u8 *points, u8 *values) {
    V a = VL(points), s = _mm512_setzero_si512();
    for (int i = k - 1; i >= 0; i--) {
        s = vx(vm(a, s), _mm512_alignr_epi64(s, _mm512_broadcast_i32x4(q[i]), 6));
        if (i) q[i + 3] = _mm512_extracti32x4_epi32(s, 3);
    }
    memmove(q, q + 4, 16 * (k - 4));
    memset(q + k - 4, 0, 64);
    VS(values, s);
}
static void rs_pin(const Shape *s, const F *u, RBatch *b) {
    static F q[RP + 4];
    int R = root_cells(s);
    memcpy(q, u, 16 * RP);
    for (int r = 0; r < s->o; r++) {
        memcpy(b->c.in[R + r], b->c.out[R + r - 1], 32);
        newton128(q, RP - 4 * r, b->c.out[R + r - 1], b->c.in[R + r] + 32);
        chain_cell(s, &b->c, R + r, b->c.out[R + r]);
    }
    memcpy(b->q, q, 16 * RP);
}
static void rs_wallet(const Shape *s, Trees *t, RBatch *b) {
    rs_encode(s, b->u, t->leaves);
    trees_hash(s, t);
    chain_roots(s, t, &b->c);
    rs_pin(s, b->u, b);
}
static int lazy; // for the tests: 1 takes a challenge without the zero bits, 2 one with a rejected z, 3 a chain with a
                 // rejected point
static void rs_aggregate(const Shape *s, const Trees *t, const RBatch *b, RProof *p) {
    u8 d[32];
    Challenge c;
    batch_digest(b, sizeof *b, d);
    for (p->nonce = 0; c = challenge(d, s->set, p->nonce), !(c.zero % (1 << GRIND)) == (lazy == 1);) p->nonce++;
    for (int i = 0; i < s->t; i++) open_leaf(s, t, i, c.word[i] % s->size[i], p->op + i);
}
static F horner128(const F *p, int k, F z) {
    F a = F0;
    while (k--) a = fx(fm(a, z), p[k]);
    return a;
}
static int rs_verify(const Shape *s, const RBatch *b, const RProof *p) {
    u8 d[32];
    batch_digest(b, sizeof *b, d);
    Challenge c = challenge(d, s->set, p->nonce);
    int R = root_cells(s);
    for (int i = RP; i < RP + 8; i++) NEED(fz(b->u[i]), "padding");
    NEED(c.zero % (1 << GRIND) == 0, "grinding");
    if (!check_chain(s, &b->c)) return 0;
    for (int i = 0; i < s->t; i++) {
        u32 j = c.word[i] % s->size[i];
        if (!check_path(s, i, j, p->op + i, root_of(&b->c, i))) return 0;
        NEED(rs_column(b->u, s->first[i] + j, p->op[i].leaf), "column");
    }
    F z = _mm_loadu_si128((void *)(c.word + 100)), v = horner128(b->q, RP, z);
    for (int j = 4 * s->o; j--;)
        v = fx(_mm_loadu_si128((void *)(b->c.in[R + j / 4] + 32 + 16 * (j % 4))),
               fm(v, fx(z, _mm_loadu_si128((void *)(b->c.out[R + j / 4 - 1] + 16 * (j % 4))))));
    NEED(fe(v, horner128(b->u, RP, z)), "pin");
    return 1;
}
