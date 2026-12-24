/* Inputs near the edges, for diff.c. AWS-LC's numbers only craft them. */
/* rnd steps as xoroshiro128 does (Blackman and Vigna); mix is SplitMix64 (Steele, Lea and Flood; Vigna). */
static uint64_t st[2];
static uint64_t rnd(void) {
    uint64_t a = st[0], b = st[1], r = a + b;
    b ^= a;
    st[0] = (a << 24 | a >> 40) ^ b ^ b << 16;
    st[1] = b << 37 | b >> 27;
    return r * 0x9e3779b97f4a7c15 >> 7 ^ r;
}
static uint64_t mix(uint64_t x) {
    x += 0x9e3779b97f4a7c15;
    x = (x ^ x >> 30) * 0xbf58476d1ce4e5b9;
    x = (x ^ x >> 27) * 0x94d049bb133111eb;
    return x ^ x >> 31;
}
static int below(int n) { return (int)((rnd() >> 16) % (uint64_t)n); }
static int bits, size, wide;
static EC_GROUP *groups[2], *g;
static BIGNUM *primes[2], *p;
static const BIGNUM *n;
static BN_CTX *ctx;
static uint8_t *pool[2];
static long pooled[2];
#define NEW BN_CTX_get(ctx)
static void put(uint8_t *b, const BIGNUM *x) {
    if (!BN_bn2binpad(x, b, size)) abort();
}
static void nudge(BIGNUM *x, int by) {
    if (by < 0) BN_sub_word(x, -by);
    else BN_add_word(x, by);
    if (BN_is_negative(x)) BN_set_negative(x, 0);
}
static void from_bits(BIGNUM *x, const uint8_t *bit, int count) {
    uint8_t b[80] = {0};
    for (int i = 0; i < count; i++) b[79 - i / 8] |= bit[i] << i % 8;
    BN_bin2bn(b, 80, x);
}
static int inv(BIGNUM *z, const BIGNUM *x, const BIGNUM *q) {
    BIGNUM *t = NEW;
    BN_nnmod(t, x, q, ctx);
    if (BN_is_zero(t)) return BN_one(z), 0;
    BN_mod_inverse(z, t, q, ctx);
    return 1;
}
static const int shape[2][4] = {{4, 6, 8, 64}, {6, 8, 8, 87}}, more[] = {4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 20, 22, 24, 41, 44, 48, 88, 96};
static int columns_(void) { return below(2) ? shape[wide][below(4)] : more[below(20)]; }
/* teeth: a sum of ±2^(c·v) over neighbouring v, times a power of two: what tables and columns hold */
static void teeth(BIGNUM *x) {
    int c = columns_(), all = (bits + c - 1) / c, from = below(3) ? below(all) : 0, count = 1 + below(below(2) ? 9 : all);
    BIGNUM *t = NEW;
    BN_zero(x);
    for (int v = from; v < all && v < from + count; v++) {
        BN_zero(t);
        BN_set_bit(t, c * v);
        if (below(2)) BN_add(x, x, t);
        else BN_sub(x, x, t);
    }
    if (below(2)) BN_lshift(x, x, below(c));
    if (!below(3)) BN_set_word(t, 2 << below(4)), BN_add(x, x, t);
    BN_nnmod(x, x, n, ctx);
}
/* edgy: a number of at most size bytes, next to what may go wrong modulo q; not always below q */
static BIGNUM *edgy(const BIGNUM *q) {
    BIGNUM *x = NEW, *t = NEW;
    uint8_t bit[640] = {0};
    int kind = below(32);
    if (kind < 1) BN_set_word(x, below(4) ? below(9) : below(70000));
    else if (kind < 3) BN_copy(x, below(5) ? q : below(2) ? n : p), nudge(x, below(4) ? -1 - below(8) : below(8) - 2);
    else if (kind < 5) BN_zero(x), BN_set_bit(x, below(bits)), nudge(x, below(2) ? 0 : below(7) - 3);
    else if (kind < 7) BN_zero(t), BN_set_bit(t, below(bits)), BN_sub(x, q, t), nudge(x, below(2) ? 0 : below(7) - 3);
    else if (kind < 10) {
        for (int i = 0, most = 2 + below(130); i < bits;) {
            int v = below(2), r = below(5) == 0;
            for (int k = 1 + below(most); k-- && i < bits; i++) bit[i] = r ? rnd() >> 20 & 1 : v;
        }
        from_bits(x, bit, bits);
    } else if (kind < 15) {
        static const int widths[] = {8, 16, 24, 26, 29, 30, 31, 32, 48, 52, 58, 60, 62, 64, 3, 4, 5, 6, 7, 10, 12, 28, 44, 50, 51, 56, 57};
        int w = widths[below(27)], odd = 1 + below(9), same = below(8), shift = below(4) ? 0 : below(w);
        for (int i = -shift; i < bits; i += w) {
            uint64_t m = ~0ull >> (64 - w), h = m / 2, v[8] = {0, m, 1, m - 1, h, h + 1, rnd() & m, (m - (rnd() & 255)) & m},
                     l = v[below(odd) ? same : below(8)];
            for (int k = 0; k < w; k++)
                if (i + k >= 0 && i + k < bits) bit[i + k] = l >> k & 1;
        }
        from_bits(x, bit, bits);
    } else if (kind < 17) {
        BN_set_word(t, 1 + below(below(2) ? 8 : 300));
        inv(x, t, q);
        BN_mul_word(x, 1 + below(below(2) ? 4 : 300));
        BN_nnmod(x, x, q, ctx);
        if (below(2)) BN_sub(x, q, x);
    } else if (kind < 18) {
        BN_copy(x, q);
        BN_div_word(x, 2 + below(6));
        BN_mul_word(x, 1 + below(2));
        nudge(x, below(7) - 3);
    } else if (kind < 21) { /* the signs of a comb in a pattern: k/2 + (2^places − n)/2 − 2^c */
        int c = columns_(), places = (bits + c - 1) / c * c, how = below(4), period = 1 + below(12);
        uint64_t a = rnd(), b = rnd(), flip = below(2);
        for (int i = 0; i < places; i++) {
            int col = i % c, tooth = i / c;
            bit[i] = (how == 0   ? a >> col % 64
                      : how == 1 ? a >> tooth % period
                      : how == 2 ? (a >> col % 64) ^ (b >> tooth % period)
                                 : tooth == (int)((a >> col % 32) % 70)) &
                     1;
            bit[i] ^= flip;
        }
        for (int i = bits; i < places; i++) bit[i] = i == places - 1 ? !bit[bits - 1] : bit[bits - 1];
        if (!below(3)) bit[below(bits)] ^= 1;
        from_bits(x, bit, places);
        BN_zero(t);
        BN_set_bit(t, places);
        BN_sub(t, t, n);
        BN_rshift1(t, t);
        BN_sub(x, x, t);
        BN_zero(t);
        if (below(4)) BN_set_bit(t, c);
        BN_add(x, x, t);
        if (below(6)) BN_lshift1(x, x);
        BN_nnmod(x, x, n, ctx);
    } else if (kind < 22) teeth(x);
    else if (kind < 24) inv(x, edgy(q), q);
    else if (kind < 26) {
        static const int by[] = {1, 2, 3, 16, 32, 48, 52, 64, 383, 384, 575, 576, 768, 1152};
        BN_zero(t);
        BN_set_bit(t, by[below(14)]);
        if (below(2)) inv(t, t, q);
        BN_mod_mul(x, edgy(q), t, q, ctx);
    } else if (kind < 27) BN_sub(x, p, n), nudge(x, below(9) - 4);
    else if (kind < 28) {
        BN_nnmod(t, edgy(q), q, ctx);
        BN_sub(x, q, t);
    } else if (kind < 29) {
        BN_add(x, edgy(q), edgy(q));
        BN_nnmod(x, x, q, ctx);
    } else {
        uint8_t b[66];
        for (int i = 0; i < size; i++) b[i] = rnd() >> 24;
        if (wide && below(40)) b[0] &= 1;
        BN_bin2bn(b, size, x);
    }
    if (BN_num_bytes(x) > size) BN_mask_bits(x, 8 * size);
    return x;
}
static BIGNUM *scalar(void) {
    BIGNUM *x = edgy(n);
    BN_nnmod(x, x, n, ctx);
    if (BN_is_zero(x)) BN_one(x);
    return x;
}
static int coords(BIGNUM *x, BIGNUM *y, const EC_POINT *q) {
    int ok = EC_POINT_get_affine_coordinates(g, q, x, y, ctx);
    if (!ok) ERR_clear_error();
    return ok;
}
static int put_point(uint8_t *xy, const EC_POINT *q) {
    BIGNUM *x = NEW, *y = NEW;
    int ok = coords(x, y, q);
    if (!ok) BN_zero(x), BN_zero(y);
    put(xy, x), put(xy + size, y);
    return ok;
}
/* a point with x next to the given number */
static void lift(EC_POINT *q, BIGNUM *x, int step) {
    for (;;) {
        BN_nnmod(x, x, p, ctx);
        if (EC_POINT_set_compressed_coordinates_GFp(g, q, x, below(2), ctx)) return;
        ERR_clear_error();
        nudge(x, step);
        if (BN_is_zero(x) && step < 0) step = 1;
    }
}
/* a point of the curve whose x or y has an edge form, or that is an edge multiple of G */
static void edge_point(EC_POINT *q) {
    int kind = below(16);
    if (kind < 8) lift(q, kind ? edgy(p) : edgy(n), below(2) ? 1 : -1);
    else if (kind < 9) {
        BIGNUM *x = NEW;
        BN_zero(x);
        lift(q, x, 1);
    } else if (kind < 12) {
        uint8_t b[133] = {4};
        memcpy(b + 1, pool[wide] + 2 * size * below(pooled[wide]), 2 * size);
        if (!EC_POINT_oct2point(g, q, b, 1 + 2 * size, ctx)) abort();
    } else EC_POINT_mul(g, q, scalar(), 0, 0, ctx);
}
static void divide(EC_POINT *q, const BIGNUM *m) {
    BIGNUM *i = NEW;
    inv(i, m, n);
    EC_POINT_mul(g, q, 0, q, i, ctx);
}
static void spoil_point(uint8_t *xy) {
    BIGNUM *x = NEW;
    int half = below(2) * size, kind = below(7);
    BN_bin2bn(xy + half, size, x);
    if (kind == 0) {
        BN_add(x, x, p);
        if (BN_num_bytes(x) <= size) put(xy + half, x);
        else put(xy + half, p);
    }
    if (kind == 1) xy[below(2 * size)] ^= 1 << below(8);
    if (kind == 2) memset(xy + half, 0, size);
    if (kind == 3) memset(xy, 0, 2 * size);
    if (kind == 4) put(xy + half, edgy(p));
    if (kind == 5) nudge(x, below(2) ? 1 : -1), put(xy + half, x);
    if (kind == 6) put(xy, edgy(p)), put(xy + size, edgy(p));
}
/* a digest that stands for e modulo n */
static int digest_for(uint8_t *d, const BIGNUM *value) {
    BIGNUM *e = NEW;
    BN_nnmod(e, value, n, ctx);
    for (int i = 0; i < 200; i++) d[i] = below(2) ? rnd() >> 24 : 255;
    int least = BN_num_bytes(e);
    if (least < size && below(2)) {
        int length = least + below(size - least);
        BN_bn2binpad(e, d, length);
        return length;
    }
    if (below(2) && BN_add(e, e, n) && BN_num_bits(e) > (unsigned)bits) BN_sub(e, e, n);
    BN_lshift(e, e, 8 * size - bits);
    put(d, e);
    if (wide) d[size - 1] |= below(2) ? 127 : below(128);
    return below(3) ? size : size + below(200 - size);
}
static int any_digest(uint8_t *d) {
    static const int usual[] = {20, 28, 32, 48, 64, 65, 66, 67, 47, 49, 0, 1};
    int kind = below(4);
    if (kind == 0) return digest_for(d, edgy(n));
    for (int i = 0, v = 0, runs = below(3) * 9; i < 200; i++) d[i] = v = runs && below(runs) ? v : below(3) && runs ? -below(2) : (int)(rnd() >> 24);
    return kind == 1 ? below(200) : usual[below(12)];
}
