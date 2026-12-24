// Both binding schemes at full size. "bind" runs the tests and counts the verifier's calls; "bind time" measures the
// wallet's work.
#include "model.h"
#include "rs_tree.h"
#include "short_digests.h"

static int failures;
static void expect(const char *what, int got, int want) {
    printf("%-78s %s%s\n", what, got ? "accepted" : "refused: ", got ? "" : why);
    if (got != want) failures++, printf("  UNEXPECTED\n");
}
// A forgery that only the named check stops: the verifier refuses it there, and accepts it with that check switched
// off.
#define FORGERY(what, check, verify)                                                         \
    do {                                                                                     \
        off = check;                                                                         \
        int a_ = verify;                                                                     \
        off = 0;                                                                             \
        int b_ = verify;                                                                     \
        expect(what, b_, 0);                                                                 \
        if (!a_ || b_ || strcmp(why, check)) failures++, printf("  NOT THIS CHECK ALONE\n"); \
    } while (0)
static RBatch r, r2;
static RProof rp;
static SBatch b, b2;
static SProof sp;
static struct {
    int lam, blow;
    u32 n0, radix;
    int c1, h1, c2, h2, t0, o, v;
} ROW[] = {{104, 16, 10458, 255, 4, 3, 17, 4, 68, 13, 193},  {104, 32, 13446, 255, 2, 5, 12, 6, 47, 11, 161},
           {104, 64, 17928, 255, 1, 6, 11, 7, 36, 11, 148},  {104, 256, 26892, 40, 1, 8, 8, 9, 33, 10, 137},
           {104, 1024, 35856, 40, 7, 10, 1, 11, 28, 9, 130}, {84, 16, 8964, 255, 3, 4, 11, 5, 59, 13, 160},
           {84, 24, 13446, 255, 14, 5, 0, 0, 41, 11, 143},   {84, 32, 14940, 255, 2, 5, 10, 6, 36, 11, 135},
           {84, 48, 17928, 40, 3, 6, 7, 7, 37, 9, 128},      {84, 64, 26892, 40, 1, 6, 9, 7, 29, 9, 122},
           {84, 128, 35856, 40, 1, 7, 8, 8, 25, 7, 117},     {84, 256, 35856, 40, 3, 8, 5, 9, 24, 8, 113},
           {84, 1024, 47808, 40, 7, 10, 0, 0, 20, 7, 108}};
static Params row(int i) {
    return params(shape(2 + i, ROW[i].c1, ROW[i].h1, ROW[i].c2, ROW[i].h2, ROW[i].o), ROW[i].n0, ROW[i].radix,
                  ROW[i].t0);
}
static void fill_r(RBatch *x) {
    for (int i = 0; i < RP; i++) x->u[i] = _mm_set_epi64x(rnd(), rnd());
}
static void fill_s(SBatch *x) {
    for (int i = 0; i < KK; i++) x->u[i] = rnd() % P;
}
static int rs(const Shape *s, const Trees *t, const RBatch *x) {
    rs_aggregate(s, t, x, &rp);
    return rs_verify(s, x, &rp);
}
static int sd(const Params *p, const Trees *t, const SBatch *x) {
    short_aggregate(p, t, x, &sp);
    return short_verify(p, x, &sp);
}

static void rs_tests(void) {
    Shape s = shape(1, 17, 6, 5, 7, 21);
    Trees t = trees_alloc(&s, s.n + 1024), t2 = trees_alloc(&s, s.n + 1024);
    int R = root_cells(&s), last = R + s.o - 1;
    printf("Reed-Solomon tree and pin: %u leaves in %d strata, %d pin calls\n", s.n, s.t, s.o);
    fill_r(&r);
    rs_wallet(&s, &t, &r);
    rs_aggregate(&s, &t, &r, &rp);
    calls = 0;
    expect("honest wallet", rs_verify(&s, &r, &rp), 1);
    printf("calls %ld\n", calls);
    failures += calls != 191;
    r2 = r;
    r2.u[7] = fx(r2.u[7], F1);
    expect("one bit of u changed after the challenge", rs(&s, &t, &r2), 0);
    printf("Forgeries that only the named check stops\n");
    r2 = r;
    r2.q[9] = fx(r2.q[9], F1);
    FORGERY("one bit of the last quotient changed", "pin", rs(&s, &t, &r2));
    r2 = r;
    r2.c.out[last][40] ^= 1;
    FORGERY("one bit of the wallet's challenge changed", "answer", rs(&s, &t, &r2));
    r2 = r;
    r2.c.in[last][0] ^= 1;
    chain_cell(&s, &r2.c, last, r2.c.out[last]);
    FORGERY("a challenge cell that does not hold the digest of the cell before", "link", rs(&s, &t, &r2));
    r2 = r;
    r2.c.prefix[0] ^= 1;
    FORGERY("another prefix", "link", rs(&s, &t, &r2));
    r2 = r;
    r2.u[RP] = F1;
    rs_wallet(&s, &t2, &r2);
    FORGERY("a wallet whose u has nonzero padding", "padding", rs(&s, &t2, &r2));
    lazy = 1;
    FORGERY("a challenge without the zero bits", "grinding", rs(&s, &t, &r));
    lazy = 0;
    r2 = r;
    fill_r(&r2);
    rs_wallet(&s, &t2, &r2);
    rs_pin(&s, r.u, &r2);
    FORGERY("trees of u', pin answered for u: the batch holds u'", "pin", rs(&s, &t2, &r2));
    memcpy(r2.u, r.u, sizeof r.u);
    FORGERY("the same: the batch holds u", "column", rs(&s, &t2, &r2));
    FORGERY("the same, with the leaves and paths of u", "root", rs(&s, &t, &r2));
    memcpy(t2.leaves, t.leaves, 96 * s.n);
    FORGERY("the same, with the leaves of u and the paths of u'", "path", rs(&s, &t2, &r2));
    fill_r(&r2);
    rs_encode(&s, r2.u, t2.leaves);
    memcpy(r2.u, r.u, sizeof r.u);
    for (u32 i = 0; i < s.n; i += 2) memcpy(t2.leaves + 96 * i, t.leaves + 96 * i, 96);
    trees_hash(&s, &t2);
    chain_roots(&s, &t2, &r2.c);
    rs_pin(&s, r.u, &r2);
    FORGERY("half the leaves from u and half from u', pin for u: the batch holds u", "column", rs(&s, &t2, &r2));
}
static void short_tests(void) {
    printf("\nShort digests: an honest wallet in each row of the table\n");
    for (int i = 0; i < 13; i++) {
        Params p = row(i);
        Trees t = trees_alloc(&p.s, p.s.n + NLEAF);
        fill_s(&b);
        short_wallet(&p, &t, &b);
        short_aggregate(&p, &t, &b, &sp);
        calls = 0;
        int ok = short_verify(&p, &b, &sp);
        printf("lambda' %d, blow-up %d: %s, calls %ld\n", ROW[i].lam, ROW[i].blow, ok ? "accepted" : why, calls);
        failures += !ok || calls != ROW[i].v;
        trees_free(&p.s, &t, p.s.n + NLEAF);
    }
    printf("\nFaults, in the row of 161 calls\n");
    Params p = row(1);
    Trees t = trees_alloc(&p.s, p.s.n + NLEAF), t2 = trees_alloc(&p.s, p.s.n + NLEAF);
    int R = root_cells(&p.s), last = R + p.s.o - 1;
    u32 low;
    do {
        fill_s(&b);
        b.u[7] = 0;
        short_wallet(&p, &t, &b);
        for (low = 0; low < p.nd && b.d[low] > 14;) low++;
    } while (low == p.nd); // u_7 and one element of D have a second encoding
    expect("honest wallet", sd(&p, &t, &b), 1);
    b2 = b;
    b2.u[7] = 1;
    expect("one element of u changed after the challenge", sd(&p, &t, &b2), 0);
    digits(&p, &b2);
    expect("the same, with the digits recomputed", sd(&p, &t, &b2), 0);
    printf("Forgeries that only the named check stops\n");
#define TRY(what, check, tr) FORGERY(what, check, sd(&p, &tr, &b2))
#define REBUILD short_trees(&p, &t2, &b2), short_pin(&p, &t2, b2.u, &b2)
    b2 = b;
    b2.q[9] = (b2.q[9] + 1) % P;
    TRY("one limb of the last quotient changed", "pin", t);
    b2 = b;
    b2.u[7] = P;
    TRY("a zero limb of u written as p", "types", t);
    b2 = b;
    b2.q[8 * KP - 1] = P;
    TRY("a zero limb of the last quotient written as p", "types", t);
    b2 = b;
    b2.d[low] += P;
    TRY("an element of D with p added", "types", t);
    b2 = b;
    b2.u[KK] = 1;
    REBUILD;
    TRY("trees and pin of a u with nonzero padding", "padding", t2);
    b2 = b;
    b2.d[p.nd] = 1;
    REBUILD;
    TRY("trees of a D with nonzero padding", "padding", t2);
    b2 = b;
    b2.c.out[last][40] ^= 1;
    TRY("one bit of the wallet's challenge changed", "answer", t);
    b2 = b;
    b2.c.in[last][0] ^= 1;
    chain_cell(&p.s, &b2.c, last, b2.c.out[last]);
    TRY("a challenge cell that does not hold the digest of the cell before", "link", t);
    b2 = b;
    b2.c.prefix[0] ^= 1;
    TRY("another prefix", "link", t);
    b2 = b;
    lazy = 1;
    TRY("a challenge without the zero bits", "grinding", t);
    lazy = 2;
    TRY("a challenge whose z is rejected", "rejected z", t);
    lazy = 3;
    short_pin(&p, &t, b2.u, &b2);
    lazy = 0;
    TRY("a chain with a rejected point", "rejected point", t);
    fill_s(&b2);
    digits(&p, &b2);
    memcpy(b2.u, b.u, sizeof b.u);
    REBUILD;
    TRY("trees and pin of u, over the digits of u'", "digit", t2);
    b2 = b;
    for (u32 i = 0; i < p.nd; i++)
        if (b2.d[i] < P - 65025) b2.d[i] += 65025;
    for (int i = 0; i < 99 && (b2.c.prefix[0]++, REBUILD, sd(&p, &t2, &b2));)
        i++; // until the challenge reads one of these elements
    TRY("elements of D with 255^2 added, which leaves their digits", "packing", t2);
    fill_s(&b2);
    digits(&p, &b2);
    short_trees(&p, &t2, &b2);
    short_pin(&p, &t2, b.u, &b2);
    TRY("digits and trees of u', pin answered for u: the batch holds u'", "pin", t2);
    memcpy(b2.u, b.u, sizeof b.u);
    memcpy(b2.d, b.d, sizeof b.d);
    TRY("the same: the batch holds u and its digits", "column", t2);
    TRY("the same, with the leaves and paths of u", "root", t);
    memcpy(t2.leaves, t.leaves, 96 * p.s.n);
    TRY("the same, with the leaves of u and the paths of u'", "path", t2);
    memset(b2.u, 0, sizeof b.u);
    short_wallet(&p, &t2, &b2);
    u16 big_ = P;
    memcpy(b2.c.in[last] + 32, &big_, 2);
    chain_cell(&p.s, &b2.c, last, b2.c.out[last]);
    TRY("the zero word, with one zero limb of a pin value written as p", "canonical value", t2);
    p = row(0);
    t = trees_alloc(&p.s, p.s.n + NLEAF);
    b2 = b;
    digits(&p, &b2);
    short_trees(&p, &t, &b2);
    filler = 1;
    short_pin(&p, &t, b2.u, &b2);
    filler = 0;
    TRY("in the row of 193 calls, 21 roots and a nonzero 22nd slot", "empty slot", t);
}

static int cmp(const void *a, const void *c) { return *(double *)a > *(double *)c ? 1 : -1; }
#define MEDIAN(res, body)                 \
    {                                     \
        double T_[15];                    \
        for (int r_ = 0; r_ < 15; r_++) { \
            double t_ = now();            \
            body;                         \
            T_[r_] = now() - t_;          \
        }                                 \
        qsort(T_, 15, 8, cmp);            \
        res = T_[7];                      \
    }
static void timing(void) {
    double a, c, d, e, f;
    u8 *in = big(96 << 12), *out = big(32 << 12);
    MEDIAN(a, for (int i = 0; i < 16; i++) cells(in, 4080, i, G, 0, out));
    printf("hash in a batch, ns %.2f\n", a * 1e6 / 16 / 4080);
    Shape s = shape(1, 17, 6, 5, 7, 21);
    Trees t = trees_alloc(&s, s.n + 1024);
    fill_r(&r);
    MEDIAN(a, rs_encode(&s, r.u, t.leaves));
    MEDIAN(c, trees_hash(&s, &t));
    MEDIAN(d, (chain_roots(&s, &t, &r.c), rs_pin(&s, r.u, &r)));
    printf("Reed-Solomon 104 32 ms: leaves %.2f trees %.2f chain %.2f wallet %.2f\n", a, c, d, a + c + d);
    for (int i = 0; i < 13; i++) {
        Params p = row(i);
        t = trees_alloc(&p.s, p.s.n + NLEAF);
        fill_s(&b);
        MEDIAN(a, digits(&p, &b));
        MEDIAN(c, columns(&p, &b, (void *)t.leaves));
        MEDIAN(d, trees_hash(&p.s, &t));
        MEDIAN(e, (b.c.prefix[0]++, short_pin(&p, &t, b.u, &b)));
        MEDIAN(f, (b.c.prefix[0]++, short_wallet(&p, &t, &b)));
        printf("short digests %d %d ms: digits %.2f leaves %.2f trees %.2f chain %.2f wallet %.2f\n", ROW[i].lam,
               ROW[i].blow, a, c, d, e, f);
    }
    u8 dg[32];
    MEDIAN(a, batch_digest(r.u, 71680, dg));
    printf("plain chain over u, ms %.3f\n", a);
}
int main(int c, char **v) {
    rs_init();
    short_init();
    if (c > 1) return timing(), 0;
    rs_tests();
    short_tests();
    printf("\n%d failures\n", failures);
    return failures != 0;
}
