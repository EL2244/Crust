/* diff SEED SECONDS OUT LIBRARY[:CPU[:METHOD]]...
 * Gives the same inputs to every library under test and to the reference ./ref.so, writes counts to OUT and
 * differences to OUT.wrong, and fails if a library differs. CPU is a CPU feature word, d (as detected), n (no routines) or p (portable);
 * without it the library runs under all words of tests/choices.h. Input number i follows from SEED and i alone.
 * Environment: EXTRAS is the percentage of further calls (10); HUNT=1 stops at the first difference, crash or
 * hang; ONLY=i runs one input. */
#define _GNU_SOURCE
#include <dlfcn.h>
#include <openssl/bn.h>
#include <openssl/ec.h>
#include <openssl/err.h>
#include <openssl/obj_mac.h>
#include <time.h>
#include <unistd.h>
#include "fastp.h"
static unsigned (*cpu_now)(void);
#define fastp_cpu cpu_now
#include "choices.h"
#undef fastp_cpu
#include "inputs.h"
#ifndef RTLD_DEEPBIND
#define RTLD_DEEPBIND 0
#endif
typedef const uint8_t *B;
static struct ref {
    int (*point)(int, B), (*public)(int, uint8_t *, B), (*ecdh)(int, uint8_t *, B, B), (*sign)(int, uint8_t *, B, B, B, size_t),
        (*verify)(int, B, B, size_t, B);
    const char *(*version)(void);
    int (*mul)(int, uint8_t *, B, B), (*lift)(int, uint8_t *, B), (*claim)(int, B);
} ref;
enum { PUB, ECDH, PEER, ECDHP, SIGN, VERIFY, KEY, VERIFYP, POINT, MUL, KEYS8, SIGN8, LIFT, MULTS, VERIFYM, EVEN, CLAIM, CLAIMS, OPS };
static const char *const names[] = {"public_key",       "ecdh",        "prepare_peer", "ecdh_prepared", "sign",  "verify",     "prepare_key",
                                    "verify_prepared",  "check_point", "multiply",     "public_keys8",  "sign8", "decompress", "multiples",
                                    "verify_multiples", "verify_even", "check_claim",  "check_claims"};
static struct subject {
    const char *lib;
    unsigned cpu, method;
    fastp_extra *e[2];
    fastp_curve *c[2];
    fastp_key *key[2];
    fastp_peer *peer[2];
    long count[2][OPS][2], wrong;
    __typeof(fastp_init_with) *init;
    __typeof(fastp_extend) *extend;
    __typeof(fastp_check_point) *cp;
    __typeof(fastp_multiply) *mul;
    __typeof(fastp_public_keys8) *k8;
    __typeof(fastp_sign8) *s8;
    __typeof(fastp_decompress) *lift;
    __typeof(fastp_multiples) *ms;
    __typeof(fastp_verify_multiples) *vm;
    __typeof(fastp_verify_even) *ve;
    __typeof(fastp_check_claim) *cc;
    __typeof(fastp_check_claims) *cs;
    __typeof(fastp_public_key) *public;
    __typeof(fastp_ecdh) *ecdh;
    __typeof(fastp_sign) *sign;
    __typeof(fastp_verify) *verify;
    __typeof(fastp_prepare_key) *pk;
    __typeof(fastp_verify_prepared) *vp;
    __typeof(fastp_prepare_peer) *pp;
    __typeof(fastp_ecdh_prepared) *ep;
} subjects[400];
static int count, hunt;
static long input, inputs[2][OPS][2], seed;
static const char *class;
static fastp_work *work;
static FILE *wrongs;
static struct {
    const char *name;
    long n[2];
} classes[128];
static void tally(int refused) {
    int i = 0;
    while (classes[i].name && strcmp(classes[i].name, class)) i++;
    classes[i].name = class;
    classes[i].n[refused]++;
}
static void wrong(struct subject *s, int op, const char *how) {
    s->wrong++;
    if (s->wrong < 20)
        fprintf(wrongs, "WRONG %s cpu %u method %u P-%d %s %s class %s seed %ld input %ld\n", s->lib, s->cpu, s->method, bits, names[op], how, class,
                seed, input),
            fflush(wrongs);
    if (hunt) _exit(1);
}
/* ASK puts the reference's result into want and gives 0 (accepted) or 1 (refused).
 * EACH makes the call on every library and compares status, output and the byte behind it. */
#define ASK(op, f, ...) \
    ({ \
        int a = ref.f(bits, want, __VA_ARGS__); \
        if (a) memset(want, 0, 132); \
        inputs[wide][op][a]++, tally(a); \
        a; \
    })
#define ASK0(op, f, ...) \
    ({ \
        int a = ref.f(bits, __VA_ARGS__); \
        inputs[wide][op][a]++, tally(a); \
        a; \
    })
#define EACH(op, status, len, call) \
    for (struct subject *s = subjects; s < subjects + count; s++) { \
        uint8_t *out = space + (input & 7); \
        memset(space, 7, len + 16); \
        if (hunt) alarm(5); \
        int got = call; \
        s->count[wide][op][status]++; \
        if (got != status) wrong(s, op, got ? "refuses" : "accepts"); \
        else if (memcmp(out, want, len) || out[len] != 7) wrong(s, op, "bytes"); \
    }
#define C s->c[wide], work
static uint8_t want[132 * 48], space[132 * 48 + 16], mults[132 * 6];
static int nmults, extras;
static fastp_room *room;
#define E s->c[wide], s->e[wide], work
/* a seed for the random scale: random, or runs of zeros and ones */
static void seed_of(uint8_t *z) {
    int k = below(6), v = -below(2);
    for (int i = 0; i < 32; i++) z[i] = k < 3 ? rnd() >> 24 : k == 3 ? v : (v = below(9) ? v : -below(2));
    if (k == 3) z[below(32)] ^= below(2) << below(8);
}
static void keygen(void) {
    uint8_t d[66];
    class = "key";
    put(d, edgy(n));
    int a = ASK(PUB, public, d);
    EACH(PUB, a, 2 * size, s->public(C, out, d));
}
/* ECDH, with and without stored peer tables; the point, the result or an entry of a table has an edge form */
static void exchange(int prepared) {
    EC_POINT *q = EC_POINT_new(g);
    BIGNUM *d = edgy(n), *m = NEW;
    uint8_t secret[66], xy[132], z[32];
    int kind = below(8);
    edge_point(q);
    class = "ecdh, edge point";
    if (kind < 2) divide(q, d), class = "ecdh, edge result";
    if (kind == 2) teeth(m), divide(q, m), class = "ecdh, edge entry of a table";
    if (kind == 3) divide(q, scalar()), class = "ecdh, other point";
    put_point(xy, q);
    if (!below(10)) spoil_point(xy), class = "ecdh, spoilt point";
    seed_of(z);
    if (prepared) {
        int a = ASK0(PEER, point, xy);
        EACH(PEER, a, 0, s->pp(C, s->peer[wide], xy, z));
    }
    for (int i = 0; i < (prepared ? 6 : 1); i++) {
        put(secret, i ? edgy(n) : d);
        int a = ASK(prepared ? ECDHP : ECDH, ecdh, secret, xy);
        if (!i) {
            EACH(ECDH, a, size, s->ecdh(C, out, secret, xy, z));
        }
        if (!i && extras && !below(3)) {
            int b = ASK(MUL, mul, secret, xy);
            EACH(MUL, b, 2 * size, s->mul(E, out, secret, xy, z));
            b = ASK0(POINT, point, xy);
            EACH(POINT, b, 0, s->cp(C, xy));
            if (prepared) ASK(ECDHP, ecdh, secret, xy);
        }
        if (prepared) {
            EACH(ECDHP, a, size, s->ep(C, out, secret, s->peer[wide]));
        }
    }
    EC_POINT_free(q);
}
static void r_of(BIGNUM *r, const BIGNUM *k) {
    EC_POINT *q = EC_POINT_new(g);
    EC_POINT_mul(g, q, k, 0, 0, ctx);
    if (!coords(r, 0, q)) BN_one(r);
    BN_nnmod(r, r, n, ctx);
    EC_POINT_free(q);
}
/* a number on which the inversion needs many steps */
static void slow_number(BIGNUM *x) {
    static char lines[100][300];
    static int have = -1;
    if (have < 0) {
        FILE *f = fopen("slow.txt", "r");
        for (have = 0; have < 100 && fgets(lines[have], 300, f);) have += lines[have][0] != '#';
    }
    for (int i = 0; i < 500; i++) {
        char *l = lines[below(have)];
        char h[200];
        if (sscanf(l, "%199s", h) == 1 && (strlen(h) > 100) == wide) {
            BN_hex2bn(&x, h);
            BN_nnmod(x, x, n, ctx);
            return;
        }
    }
    abort();
}
static void signing(void) {
    BIGNUM *d = edgy(n), *k = edgy(n), *r = NEW, *t = NEW;
    uint8_t secret[66], nonce[66], e[200];
    int kind = below(8), length = any_digest(e);
    class = "sign";
    if (!below(30)) slow_number(k), below(2) ? BN_mod_add(k, k, k, n, ctx) : 0;
    if (kind < 4) r_of(r, k);
    if (kind == 0 || kind == 1) inv(t, r, n), BN_mod_mul(d, t, edgy(n), n, ctx), class = "sign, edge r·d";
    if (kind == 1 || kind == 2) {
        BN_mod_mul(t, edgy(n), k, n, ctx), BN_mod_mul(r, r, d, n, ctx), BN_mod_sub(t, t, r, n, ctx), length = digest_for(e, t),
                                                                                                     class = "sign, edge s";
    }
    if (kind == 3) {
        BN_mod_mul(r, r, d, n, ctx);
        if (below(4)) BN_copy(t, edgy(n));
        else BN_zero(t);
        BN_mod_sub(t, t, r, n, ctx), length = digest_for(e, t), class = "sign, edge e + r·d";
    }
    put(secret, d), put(nonce, k);
    int a = ASK(SIGN, sign, secret, nonce, e, length);
    EACH(SIGN, a, 2 * size, s->sign(C, out, secret, nonce, e, length));
}
/* all forms of verification on one signature, which is sometimes spoilt first */
static void check(B xy, uint8_t *e, int length, BIGNUM *r, BIGNUM *s_, int prepared, int plain) {
    uint8_t rs[132];
    int kind = below(40);
    BIGNUM *h = below(2) ? r : s_;
    if (kind == 0 && BN_cmp(h, n) < 0) BN_sub(h, n, h);
    if (kind == 1 && BN_add(h, h, n) && BN_num_bytes(h) > size) BN_sub(h, h, n);
    if (kind == 2) BN_zero(h);
    if (kind == 3) BN_copy(h, edgy(n));
    if (kind == 4) nudge(h, below(2) ? 1 : -1);
    put(rs, r), put(rs + size, s_);
    if (kind == 5) rs[below(2 * size)] ^= 1 << below(8);
    if (kind == 6 && length) e[below(length)] ^= 1 << below(8);
    if (kind == 7 && length >= size) e[size - 1] ^= 1 << below(8);
    if (kind == 8) length = below(2) ? length + (length < 200) : length - (length > 0);
    if (kind < 9) class = "verify, spoilt";
    int a = ASK0(plain ? VERIFY : VERIFYP, verify, xy, e, length, rs);
    if (plain) {
        EACH(VERIFY, a, 0, s->verify(C, xy, e, length, rs));
    }
    if (extras && !below(3)) {
        inputs[wide][EVEN][a]++;
        EACH(EVEN, a, 0, s->ve(E, xy, e, length, rs));
    }
    if (extras && plain && !below(5)) {
        static const int counts[] = {2, 3, 6};
        nmults = counts[below(3)];
        int b = 0;
        const char *was = class;
        class = "multiples";
        memcpy(mults, xy, 2 * size);
        for (int j = 1; j < nmults && !b; j++) {
            uint8_t pw[66] = {0};
            int k = j * (6 / nmults) * (wide ? 87 : 64);
            pw[size - 1 - k / 8] = 1 << k % 8;
            b = ASK(MULTS, mul, pw, xy);
            memcpy(mults + 2 * size * j, want, 2 * size);
        }
        if (b) memset(want, 0, sizeof mults);
        else memcpy(want, mults, sizeof mults);
        EACH(MULTS, b, 2 * size * nmults, s->ms(E, out, xy, nmults));
        class = was;
        if (b)
            for (int j = 1; j < nmults; j++) memcpy(mults + 2 * size * j, xy, 2 * size);
        inputs[wide][VERIFYM][a]++;
        EACH(VERIFYM, a, 0, s->vm(E, mults, nmults, e, length, rs));
    }
    if (prepared) {
        EACH(VERIFYP, a, 0, s->vp(C, s->key[wide], e, length, rs));
    }
}
static int prepare(B xy) {
    int a = ASK0(KEY, point, xy);
    EACH(KEY, a, 0, s->pk(C, s->key[wide], xy));
    return 1;
}
/* the key is made for a chosen sum R */
static void chosen(int prepared) {
    EC_POINT *R = EC_POINT_new(g), *q = EC_POINT_new(g);
    BIGNUM *x = NEW, *r = NEW, *s = NEW, *u = scalar(), *v = scalar(), *t = NEW;
    uint8_t xy[132], e[200];
    int kind = below(10);
    class = "verify, edge R";
    if (kind < 2) {
        BN_sub(t, p, n);
        BN_nnmod(x, edgy(p), t, ctx);
        if (kind) BN_add(x, x, n);
        lift(R, x, 1);
        class = kind ? "verify, x of R from n on" : "verify, x of R below p − n";
    } else edge_point(R);
    coords(x, 0, R);
    BN_nnmod(r, x, n, ctx);
    if (kind == 2) {
        BN_add(t, x, p);
        BN_sub(t, t, n);
        if (BN_cmp(t, n) < 0) BN_copy(r, t), class = "verify, r + n = x + p";
    }
    if (BN_is_zero(r)) BN_one(r);
    if (below(2)) {
        if (!below(20)) slow_number(u);
        inv(t, u, n);
        BN_copy(s, u);
        BN_mod_mul(v, r, t, n, ctx);
        if (below(8)) BN_mod_mul(u, edgy(n), t, n, ctx);
        else BN_zero(u);
    } /* edge s and e */
    else
        inv(t, v, n), BN_mod_mul(s, r, t, n, ctx);
    BN_mod_mul(t, u, s, n, ctx);
    int length = digest_for(e, t);
    BN_sub(u, n, u);
    EC_POINT_mul(g, q, u, R, BN_value_one(), ctx);
    divide(q, v);
    put_point(xy, q);
    if (!below(20)) spoil_point(xy), class = "verify, spoilt point";
    if (prepared) prepare(xy);
    check(xy, e, length, r, s, prepared, 1);
    EC_POINT_free(R), EC_POINT_free(q);
}
/* the private key is known, and multiples of G and of the key may meet */
static void known(int prepared) {
    BIGNUM *d = scalar(), *t = NEW;
    EC_POINT *q = EC_POINT_new(g);
    uint8_t xy[132], e[200];
    int dk = below(8);
    if (dk == 0) teeth(d);
    if (dk == 1) teeth(d), teeth(t), inv(t, t, n), BN_mod_mul(d, d, t, n, ctx);
    if (dk == 2) BN_set_word(d, 1 + below(4)), below(2) ? BN_sub(d, n, d) : 0;
    if (BN_is_zero(d)) BN_one(d);
    EC_POINT_mul(g, q, d, 0, 0, ctx);
    put_point(xy, q);
    class = "verify, key";
    if (prepared) prepare(xy);
    for (int i = 0; i < (prepared ? 8 : 1); i++) {
        BN_CTX_start(ctx);
        BIGNUM *u = scalar(), *v = scalar(), *k = NEW, *r = NEW, *s = NEW, *w = NEW;
        int kind = below(12), length;
        if (kind < 3) {
            length = any_digest(e);
            uint8_t a[66], b[66], rs[132];
            put(a, d), put(b, u);
            class = "verify, as signed";
            if (ref.sign(bits, rs, a, b, e, length)) memset(rs, 1, 132);
            BN_bin2bn(rs, size, r), BN_bin2bn(rs + size, size, s);
        } else {
            class = "verify, edge u and v";
            BN_mod_mul(w, v, d, n, ctx);
            if (kind == 3) BN_copy(u, w), class = "verify, equal multiples";
            if (kind == 4) BN_sub(u, n, w), class = "verify, opposite multiples";
            if (kind == 5) BN_zero(u), class = "verify, e = 0";
            if (kind == 6 || kind == 7) {
                if (kind == 6) BN_set_word(k, 1 + below(below(2) ? 9 : 70000));
                else teeth(k);
                if (below(2)) BN_sub(k, n, k);
                if (below(2)) BN_mod_add(u, w, k, n, ctx);
                else BN_mod_sub(u, k, w, n, ctx);
                class = "verify, multiples that nearly meet";
            }
            if (kind == 8) {
                BN_copy(u, v);
                if (below(2)) BN_sub(u, n, u);
                if (below(2)) nudge(u, 1 << below(9));
                class = "verify, u next to ±v";
            }
            BN_mod_add(k, u, w, n, ctx);
            if (BN_is_zero(k)) {
                if (below(2)) BN_copy(r, scalar());
                else r_of(r, below(2) ? w : BN_lshift1(k, w) ? k : k);
            } else r_of(r, k);
            inv(s, v, n);
            BN_mod_mul(s, s, r, n, ctx);
            BN_mod_mul(u, u, s, n, ctx);
            length = digest_for(e, u);
        }
        if (prepared && i == 7 && !below(4)) spoil_point(xy), class = "verify, key replaced by a spoilt one", prepare(xy);
        check(xy, e, length, r, s, prepared, !i);
        BN_CTX_end(ctx);
    }
    EC_POINT_free(q);
}
/* column j of the comb for x/2: c columns, with the start or without */
static void column(BIGNUM *z, const BIGNUM *x, int c, int started, int j) {
    BN_CTX_start(ctx);
    BIGNUM *u = NEW, *t = NEW;
    int all = (bits + c - 1) / c;
    BN_copy(u, x);
    if (BN_is_odd(u)) BN_add(u, u, n);
    BN_rshift1(u, u);
    BN_zero(t);
    BN_set_bit(t, all * c);
    BN_sub(t, t, n);
    BN_rshift1(t, t);
    BN_add(u, u, t);
    if (started) BN_zero(t), BN_set_bit(t, c), BN_sub(u, u, t);
    BN_zero(z);
    for (int v = 0; v < all; v++) {
        BN_zero(t);
        BN_set_bit(t, c * v);
        if (BN_is_bit_set(u, c * v + j)) BN_add(z, z, t);
        else BN_sub(z, z, t);
    }
    BN_nnmod(z, z, n, ctx);
    BN_CTX_end(ctx);
}
/* the key is made so that a column of G meets one of the key in verify, which then falls back */
static void collide(void) {
    BIGNUM *u = scalar(), *v = scalar(), *d = NEW, *A = NEW, *B = NEW, *t = NEW, *k = NEW, *r = NEW, *s = NEW;
    uint8_t xy[132], e[200];
    int c = wide || below(2) ? 8 : 6, once = wide ? 87 : 64, j = below(c), kind = below(8);
    if (kind < 6 && !below(4)) BN_zero(u);
    column(A, u, c, 0, j), column(B, v, once, 1, j);
    if (kind < 3) {
        inv(d, B, n), BN_mod_mul(d, d, A, n, ctx);
        if (below(2)) BN_sub(d, n, d);
        class = BN_is_zero(u) ? "verify, columns meet, e = 0" : "verify, columns meet";
    } else if (kind < 6) { /* a step fails: R = T or 2R + T = 0, for R from the columns above j */
        BIGNUM *a = NEW, *b = NEW;
        BN_zero(a), BN_set_word(b, 2);
        for (int i = once - 1; i > j; i--) {
            column(t, v, once, 1, i);
            BN_mod_add(b, b, b, n, ctx), BN_mod_add(b, b, t, n, ctx);
            if (i < c) column(t, u, c, 0, i), BN_mod_add(a, a, a, n, ctx), BN_mod_add(a, a, t, n, ctx);
        }
        if (below(2)) BN_mod_sub(a, a, A, n, ctx), BN_mod_sub(b, b, B, n, ctx);
        else BN_mod_add(a, a, a, n, ctx), BN_mod_add(a, a, A, n, ctx), BN_mod_add(b, b, b, n, ctx), BN_mod_add(b, b, B, n, ctx);
        inv(d, b, n), BN_mod_mul(d, d, a, n, ctx), BN_sub(d, n, d);
        class = BN_is_zero(u) ? "verify, a step fails, e = 0" : "verify, a step fails";
    } else { /* all columns of G are ±A, so u = m·A; v = ±m·B for its own column B; then [u]G = ±[v]Q */
        class = "verify, edge u and v";
        for (int tries = 0, found = 0; tries < 8 && !found; tries++) {
            uint8_t bit[640] = {0};
            int sigma = wide ? 128 : below(1 << c), m = 0, all = (bits + c - 1) / c;
            j = below(c);
            for (int i = 0; i < c; i++) m += (sigma >> i & 1 ? 1 : -1) << i;
            for (int x = 0; x < all; x++)
                for (int i = 0, sign = below(2); i < c; i++) bit[c * x + i] = (sigma >> i & 1) ^ sign;
            from_bits(u, bit, all * c);
            BN_lshift1(u, u);
            BN_zero(t);
            BN_set_bit(t, all * c);
            BN_sub(u, u, t);
            BN_add_word(u, 1);
            BN_nnmod(u, u, n, ctx);
            for (int x = 0, from = below(64); x < 128 && !found; x++) {
                BN_zero(B);
                for (int y = 0; y < 6; y++) {
                    BN_zero(t);
                    BN_set_bit(t, once * y);
                    if ((x + from) >> y & 1) BN_add(B, B, t);
                    else BN_sub(B, B, t);
                }
                BN_nnmod(B, B, n, ctx);
                BN_copy(v, B);
                BN_mul_word(v, abs(m));
                BN_nnmod(v, v, n, ctx);
                if (x & 64) BN_sub(v, n, v);
                column(t, v, once, 1, j);
                found = !BN_cmp(t, B);
            }
            if (found) class = "verify, columns meet, equal or opposite multiples";
        }
        inv(d, v, n), BN_mod_mul(d, d, u, n, ctx);
        if (!below(3)) BN_sub(d, n, d);
    }
    BN_nnmod(d, d, n, ctx);
    if (BN_is_zero(d)) BN_one(d);
    EC_POINT *q = EC_POINT_new(g);
    EC_POINT_mul(g, q, d, 0, 0, ctx);
    put_point(xy, q);
    EC_POINT_free(q);
    BN_mod_mul(t, v, d, n, ctx), BN_mod_add(k, u, t, n, ctx);
    if (BN_is_zero(k)) {
        BN_copy(k, t);
        if (below(2)) BN_lshift1(k, k);
    }
    r_of(r, k);
    inv(s, v, n);
    BN_mod_mul(s, s, r, n, ctx);
    BN_mod_mul(u, u, s, n, ctx);
    int length = digest_for(e, u);
    check(xy, e, length, r, s, below(16) ? 0 : prepare(xy), 1);
}
/* eight keys or signatures in one call */
static void eight(int sign) {
    static uint8_t d[8 * 66], k[8 * 66], e[8 * 200], all[8 * 132];
    int bad = 0, spoil = below(6) ? -1 : below(8), same = below(8),
        length = sign ? (below(2) ? (int[]){32, 48, 64, 65, 0, 1, 47, 49}[below(8)] : below(66)) : 0;
    class = sign ? "sign8" : "keys8";
    for (int i = 0; i < 8; i++) {
        BN_CTX_start(ctx);
        BIGNUM *a = i == spoil ? edgy(n) : scalar(), *b = i == spoil ? edgy(n) : scalar();
        if (i == spoil && below(2)) {
            BIGNUM *v = below(2) ? a : b;
            if (below(2)) BN_zero(v);
            else BN_copy(v, n), nudge(v, below(3));
        }
        put(d + size * i, a), put(k + size * i, b);
        if (i && same < 2) memcpy((sign ? k : d) + size * i, sign ? k : d, size);
        if (i && same == 2) {
            BN_bin2bn(sign ? k : d, size, a);
            if (BN_cmp(a, n) < 0 && (i & 1)) BN_sub(a, n, a);
            put((sign ? k : d) + size * i, a);
        }
        uint8_t t[200];
        for (int j = 0; j < length; j++) t[j] = below(3) ? rnd() >> 24 : -below(2);
        if (sign && length >= size && !below(3)) {
            BIGNUM *v = edgy(n);
            if (below(2)) {
                BN_add(v, v, n);
                BN_mask_bits(v, 8 * size);
            }
            put(t, v);
        }
        if (sign && length >= size - 1 && !below(3)) {
            BIGNUM *r = NEW, *u = NEW;
            BN_bin2bn(k + size * i, size, u);
            r_of(r, u);
            BN_bin2bn(t, length < size ? length : size, u);
            if (inv(r, r, n)) {
                BIGNUM *v = i == spoil ? NEW : scalar();
                if (i == spoil) BN_zero(v);
                BN_mod_sub(v, v, u, n, ctx);
                BN_mod_mul(v, v, r, n, ctx);
                put(d + size * i, v);
            }
        }
        memcpy(e + length * i, t, length);
        int a_ = sign ? ASK(SIGN8, sign, d + size * i, k + size * i, e + length * i, length) : ASK(KEYS8, public, d + size * i);
        memcpy(all + 2 * size * i, want, 2 * size);
        bad |= a_;
        BN_CTX_end(ctx);
    }
    if (bad) memset(all, 0, sizeof all);
    memcpy(want, all, sizeof all);
    if (sign) {
        EACH(SIGN8, bad, 16 * size, s->s8(E, out, d, k, e, length));
    } else {
        EACH(KEYS8, bad, 16 * size, s->k8(E, out, d));
    }
}
static void lifting(void) {
    static uint8_t c[48 * 67], all[48 * 132];
    int cnt = below(3) ? 1 + below(18) : below(48), bad = 0, spoil = below(4) ? -1 : below(cnt + 1);
    class = "decompress";
    EC_POINT *q = EC_POINT_new(g);
    for (int i = 0; i < cnt; i++) {
        BN_CTX_start(ctx);
        uint8_t xy[132], *o = c + (size + 1) * i;
        if (i && !below(8)) memcpy(o, c, size + 1), o[0] ^= below(2);
        else {
            edge_point(q);
            put_point(xy, q);
            o[0] = 2 + below(2);
            memcpy(o + 1, xy, size);
        }
        if (i == spoil) {
            int k = below(5);
            class = "decompress, spoilt";
            if (k == 0) o[0] = (uint8_t[]){0, 1, 4, 6, 7, 130, 255, 18}[below(8)];
            if (k == 1) put(o + 1, edgy(p));
            if (k == 2) o[1 + below(size)] ^= 1 << below(8);
            if (k == 3) {
                BIGNUM *x = NEW;
                BN_bin2bn(o + 1, size, x);
                BN_add(x, x, p);
                put(o + 1, BN_num_bytes(x) <= size ? x : p);
            }
            if (k == 4) o[0] ^= 2 << below(7);
        }
        int a = ASK(LIFT, lift, o);
        memcpy(all + 2 * size * i, want, 2 * size);
        bad |= a;
        BN_CTX_end(ctx);
    }
    EC_POINT_free(q);
    if (bad) memset(all, 0, sizeof all);
    memcpy(want, all, sizeof all);
    EACH(LIFT, bad, 2 * size * cnt, s->lift(E, out, c, cnt));
}
static void special(BIGNUM *x) {
    int k = below(8);
    if (k < 2) {
        BN_zero(x), BN_set_bit(x, 41 * below(8) + below(2));
    } else if (k == 2) BN_set_word(x, 1 + below(5));
    else if (k == 3) teeth(x);
    else BN_copy(x, scalar());
    if (below(3) == 0) BN_sub(x, n, x);
    BN_nnmod(x, x, n, ctx);
    if (BN_is_zero(x)) BN_one(x);
}
/* one claim or a batch: shared keys, points that meet, false claims that cancel, degenerate weights where at most one claim is false */
static void claims(int many) {
    static uint8_t c[200 * 6 * 66], z[200 * 16];
    static BIGNUM *a[200], *r[200];
    int cnt = !many      ? 1
              : below(4) ? 1 + below(24)
              : below(4) ? below(90)
                         : below(200),
        how = below(10), keys = below(3), odd = below(4) == 0, falses = 0, bad = 0;
    int f1 = how < 3 && cnt ? below(cnt) : -1, f2 = how == 0 && cnt > 1 ? below(cnt) : -1;
    EC_POINT *q = EC_POINT_new(g);
    class = many ? "claims" : "claim";
    BIGNUM *delta = scalar(), *s_ = NEW, *h = NEW, *t = NEW;
    for (int i = 0; i < cnt; i++) {
        if (!a[i]) a[i] = BN_new(), r[i] = BN_new();
        BN_CTX_start(ctx);
        uint8_t *o = c + 6 * size * i;
        int from = below(i + 1), reuse = 0;
        if (i && (keys == 0 || (keys == 1 && below(2))))
            BN_copy(a[i], a[from < i ? from : 0]), memcpy(o, c + 6 * size * (from < i ? from : 0), 2 * size), reuse = 1;
        else if (odd) special(a[i]);
        else BN_copy(a[i], scalar());
        if (odd) special(r[i]);
        else BN_copy(r[i], scalar());
        if (odd && !below(4)) {
            BN_copy(r[i], below(2) ? a[from] : r[from]);
            if (below(2)) BN_sub(r[i], n, r[i]);
            if (!below(4)) BN_mod_add(r[i], r[i], r[i], n, ctx);
        }
        if (odd && !reuse && i && !below(6)) BN_sub(a[i], n, a[from < i ? from : 0]);
        BN_nnmod(h, edgy(n), n, ctx);
        if (!below(30)) BN_zero(h);
        if (!below(30) && !BN_is_zero(h)) {
            BN_mod_mul(t, h, a[i], n, ctx);
            BN_sub(r[i], n, t);
            if (below(2)) BN_copy(r[i], t);
        } /* s = 0, or R = [h]A */
        else if (!below(6)) {
            BN_mod_mul(t, h, a[i], n, ctx);
            BN_mod_sub(t, edgy(n), t, n, ctx);
            if (!BN_is_zero(t)) BN_copy(r[i], t);
        }
        BN_mod_mul(s_, h, a[i], n, ctx), BN_mod_add(s_, s_, r[i], n, ctx);
        if (i == f1 && f2 >= 0 && f1 != f2) BN_mod_add(s_, s_, delta, n, ctx), class = "claims, two that cancel";
        if (i == f2 && f1 != f2) BN_mod_sub(s_, s_, delta, n, ctx);
        if (!reuse || i == f1 + 1) EC_POINT_mul(g, q, a[i], 0, 0, ctx), put_point(o, q);
        EC_POINT_mul(g, q, r[i], 0, 0, ctx), put_point(o + 2 * size, q);
        put(o + 4 * size, s_), put(o + 5 * size, h);
        if (i && odd && !below(10)) memcpy(o, c + 6 * size * (i - 1), 6 * size), BN_copy(a[i], a[i - 1]), BN_copy(r[i], r[i - 1]);
        if (i == f1 && (f2 < 0 || f1 == f2)) {
            int k = below(11);
            class = many ? "claims, one spoilt" : "claim, spoilt";
            if (k == 0) spoil_point(o);
            if (k == 1) spoil_point(o + 2 * size);
            if (k == 2) o[4 * size + below(2 * size)] ^= 1 << below(8);
            if (k == 3) {
                BIGNUM *x = below(2) ? s_ : h;
                BN_add(t, x, n);
                put(o + (x == h ? 5 : 4) * size, BN_num_bytes(t) <= size ? t : n);
            }
            if (k == 8) {
                BN_mod_mul(t, h, a[i], n, ctx);
                put(o + 4 * size, t);
            }
            if (k == 9) memset(o + 4 * size, 0, 2 * size);
            if (k == 10) {
                memset(o + 5 * size, 0, size);
                put(o + 4 * size, r[i]);
                spoil_point(o);
            }
            if (k == 4) {
                EC_POINT_invert(g, q, ctx);
                put_point(o + 2 * size, q);
            }
            if (k == 5) {
                BN_sub(t, n, s_);
                put(o + 4 * size, t);
            }
            if (k == 6) {
                BN_sub(t, n, h);
                put(o + 5 * size, t);
            }
            if (k == 7) {
                nudge(s_, below(2) ? 1 : -1);
                put(o + 4 * size, s_);
            }
        }
        int v = ASK0(many ? CLAIMS : CLAIM, claim, o);
        bad |= v, falses += v;
        BN_CTX_end(ctx);
    }
    EC_POINT_free(q);
    int zk = falses > 1 ? 0 : below(6);
    for (int i = 0; i < 16 * cnt; i++) z[i] = zk < 3 ? rnd() >> 24 : zk == 3 ? 0 : zk == 4 ? 255 : i < 16 ? -below(2) : z[i - 16];
    if (many) {
        EACH(CLAIMS, bad, 0, s->cs(E, room, c, z, cnt));
    } else {
        EACH(CLAIM, bad, 0, s->cc(E, c));
    }
}
static void *open_(const char *f) {
    void *h = dlopen(f, RTLD_NOW | RTLD_LOCAL | RTLD_DEEPBIND);
    if (!h) puts(dlerror()), exit(2);
    return h;
}
static void report(const char *name) {
    char t[300];
    snprintf(t, 300, "%s.tmp", name);
    FILE *f = fopen(t, "w");
    fprintf(f, "ref %s\n", ref.version());
    fprintf(f, "sessions %ld\n", input);
    for (int w = 0; w < 2; w++)
        for (int o = 0; o < OPS; o++) {
            fprintf(f, "input P-%d %s %ld %ld\n", w ? 521 : 384, names[o], inputs[w][o][0], inputs[w][o][1]);
            for (int i = 0; i < count; i++)
                fprintf(f, "result %s %u P-%d %s %ld %ld %u\n", subjects[i].lib, subjects[i].cpu, w ? 521 : 384, names[o], subjects[i].count[w][o][0],
                        subjects[i].count[w][o][1], subjects[i].method);
        }
    for (int i = 0; i < count; i++) fprintf(f, "wrong %s %u %ld\n", subjects[i].lib, subjects[i].cpu, subjects[i].wrong);
    for (int i = 0; classes[i].name; i++) fprintf(f, "class %ld %ld %s\n", classes[i].n[0], classes[i].n[1], classes[i].name);
    fclose(f), rename(t, name);
}
int main(int argc, char **argv) {
    seed = atol(argv[1]);
    hunt = getenv("HUNT") ? atoi(getenv("HUNT")) : 0;
    char name[300];
    snprintf(name, 300, "%s.wrong", argv[3]);
    wrongs = fopen(name, "w");
    void *h = open_("./ref.so");
    ref = (struct ref){dlsym(h, "ref_point"),   dlsym(h, "ref_public"), dlsym(h, "ref_ecdh"), dlsym(h, "ref_sign"), dlsym(h, "ref_verify"),
                               dlsym(h, "ref_version"), dlsym(h, "ref_mul"),    dlsym(h, "ref_lift"), dlsym(h, "ref_claim")};
    extras = getenv("EXTRAS") ? atoi(getenv("EXTRAS")) : 10;
    room = calloc(1, sizeof *room);
    ctx = BN_CTX_new();
    work = (void *)((char *)calloc(1, sizeof *work + 64) + seed % 8 * 8);
    for (int w = 0; w < 2; w++) {
        groups[w] = EC_GROUP_new_by_curve_name(w ? NID_secp521r1 : NID_secp384r1);
        EC_GROUP_get_curve_GFp(groups[w], primes[w] = BN_new(), 0, 0, ctx);
        FILE *f = fopen(w ? "y521.bin" : "y384.bin", "rb");
        pooled[w] = fread(pool[w] = malloc(1 << 20), w ? 132 : 96, 5000, f);
        if (pooled[w] < 100) return 2;
    }
    for (int i = 4; i < argc; i++) {
        char *colon = strchr(argv[i], ':');
        if (colon) *colon = 0;
        h = open_(argv[i]);
        unsigned cpus[32];
        cpu_now = dlsym(h, "fastp_cpu");
        char *two = colon ? strchr(colon + 1, ':') : 0;
        unsigned all = cpu_now();
        int k = colon ? (cpus[0] = colon[1] == 'd'   ? all
                                   : colon[1] == 'n' ? all & ~FASTP_TUNED
                                   : colon[1] == 'p' ? all & 24
                                                     : atoi(colon + 1),
                         1)
                      : choices(cpus);
        for (int j = 0; j < k; j++) {
            struct subject *s = &subjects[count++];
            s->lib = argv[i], s->cpu = cpus[j], s->method = two ? strtoul(two + 1, 0, 0) : 0;
#define S(f, n) s->f = dlsym(h, "fastp_" n)
            S(init, "init_with"), S(extend, "extend"), S(cp, "check_point"), S(mul, "multiply"), S(k8, "public_keys8");
            S(s8, "sign8"), S(lift, "decompress"), S(ms, "multiples"), S(vm, "verify_multiples"), S(ve, "verify_even");
            S(cc, "check_claim"), S(cs, "check_claims"), S(public, "public_key"), S(ecdh, "ecdh"), S(sign, "sign");
            S(verify, "verify"), S(pk, "prepare_key"), S(vp, "verify_prepared"), S(pp, "prepare_peer"), S(ep, "ecdh_prepared");
            for (wide = 0; wide < 2; wide++) {
                s->c[wide] = aligned_alloc(64, sizeof(fastp_curve)), s->key[wide] = calloc(1, sizeof(fastp_key)),
                s->peer[wide] = calloc(1, sizeof(fastp_peer));
                class = "init";
                bits = wide ? 521 : 384;
                if (hunt) alarm(5);
                if (s->init(s->c[wide], work, bits, s->cpu, s->method) || s->extend(s->c[wide], s->e[wide] = calloc(1, sizeof(fastp_extra))))
                    return printf("init %s %u %u\n", s->lib, s->cpu, s->method), 3;
            }
        }
    }
    long end = time(0) + atol(argv[2]), last = time(0);
    long only = getenv("ONLY") ? atol(getenv("ONLY")) : -1;
    for (input = only < 0 ? 0 : only; time(0) < end; input++) {
        st[0] = mix(seed * 0x100000001b3 + 1), st[1] = mix(st[0] ^ mix(input));
        rnd();
        wide = below(2), bits = wide ? 521 : 384, size = wide ? 66 : 48, g = groups[wide], p = primes[wide], n = EC_GROUP_get0_order(g);
        BN_CTX_start(ctx);
        int k = below(100);
        if (below(100) < extras) {
            if (k < 15) eight(0);
            else if (k < 35) eight(1);
            else if (k < 55) lifting();
            else claims(k >= 85);
        } else if (k < 20) keygen();
        else if (k < 40) exchange(k < 22);
        else if (k < 66) signing();
        else if (k < 80) chosen(k < 67);
        else if (k < 85) collide();
        else known(k < 87);
        BN_CTX_end(ctx);
        if (only >= 0) break;
        if (time(0) > last + 30) last = time(0), report(argv[3]);
    }
    alarm(0);
    report(argv[3]);
    long bad = 0;
    for (int i = 0; i < count; i++) bad += subjects[i].wrong;
    return bad != 0;
}
