/* delivery/trial-decapsulation: a batch of 16 records of one kind, the kinds being those of test.cpp.
 * The argument gives the public shape as five numbers, by default 2-8-1-1-0: words of text, keys per root, roots,
 * accounts per root, and 1 for a long list of pairs.
 * Other shapes get the first four kinds only.  A sixth number fixes the kind, so that only the key varies.  The key tables, the records and the pairs are secret. */
#define main test_main
#include "test.cpp"
#undef main
extern "C" {
#include "adapter.h"
}
enum { RECORDS = 16, STRIDE = 72 * 32, PAIRS = 43 * 16 };
static Acct account;
static long tables;
static int fixed = -1;

PREPARE(build) {
    const W *key = (const W *)(in + 1);
    memcpy(&s0, key + 1, 8), s0 |= 1;
    vector<W> au, vr;
    R.clear();
    for (int i = 0; i <= na * nv; i++) {
        au.push_back(H(1, {*key, N(i)}));
        if (i % nv == 0) vr.push_back(H(2, {*key, N(i)}));
        R.emplace_back(fmt, g, t, &au[i], vr[i / nv]);
    }
    Acct a;
    EXPECT(open(a, fmt, g, t, 1, CHAIN, na, &au[0], &vr[0], nv) && a.sz <= tables);
    memcpy(work, a.A, a.sz);
    int kind = fixed < 0 ? in[0] : fixed;
    W *pairs = (W *)(work + tables + RECORDS * STRIDE);
    for (int i = 0; i < (lg ? 2 * PAIRS : 0); i++) pairs[i] = rw();
    for (int i = 0; i < RECORDS; i++) {
        In x;
        x.pr = pairs, x.o = 16 * i;
        for (u64 s = s0; rn(), rn() % 16 != 15 || !(s0 = s); s = s0) {} // so that mk draws a body of 16 pairs
        mk(x, kind);
        memcpy(work + tables + i * STRIDE, x.e, STRIDE);
        if (!lg) memcpy(pairs + 32 * i, x.p_, sizeof x.p_);
        Ent e = {(u8 *)x.e, (u8 *)x.pr, lg ? x.n : 16};
        Row r[2];
        entries(a, &e, 1, r, r + 1);
        bool either = kind == 15 || kind == 16 || kind == 21; // kinds that a reader accepts in part
        if (!MUT && !either) EXPECT(r[0].ok == (kind == 0 || kind == 4) && r[1].ok == (kind >= 3 && kind <= 5));
    }
    account = a;
    free((u8 *)a.A - 64);
    memset(secret, 1, op->work_len);
}
RUN(scan) {
    ncmp = nkec = nover = 0; // counters of calls, which would make the public state of two runs differ
    Acct &a = account;
    auto moved = [&](void *p) { return (u8 *)work + ((u8 *)p - (u8 *)a.A); };
    a.w = (Cell *)moved(a.w), a.S = moved(a.S), a.o = (W *)moved(a.o), a.A = (Cell *)work;
    Ent e[RECORDS];
    for (int i = 0; i < RECORDS; i++)
        e[i] = {work + tables + i * STRIDE, work + tables + RECORDS * STRIDE + (lg ? 0 : 1024 * i), lg ? PAIRS - 3u : 16u};
    int done = entries(a, e, RECORDS, (Row *)out, (Row *)out + RECORDS);
    if (fixed >= 0) memcpy(out, work, 32); // the tools want outputs that differ
    return !done;
}

static struct ct_op ops[] = {{SET, "scan",
    "Case:valid|junk|to-another|sent|self-public|self-inner|u-changed|v-changed|u-zero|copied-c|copied-entry|wrong-class|wrong-format|"
    "place-out|other-key|other-place|word-flipped|other-j|zeros|ones|u-small|other-cm|under-J,Key:32,coins:32",
    2 * RECORDS * sizeof(Row), 0, 0, build, scan}};
static const struct ct_lib lib = {CT_ABI, "scanner", 1, ops};
const struct ct_lib *ct_open(const char *arg) {
    static char name[64] = "scan";
    t = 2, g = 8, na = nv = 1;
    if (*arg && sscanf(arg, "%d-%d-%d-%d-%d-%d", &t, &g, &na, &nv, &lg, &fixed) < 5) return 0;
    if (*arg) snprintf(name, sizeof name, "scan-%s", arg), ops[0].inputs = "Case:valid|junk|to-another|sent,Key:32,coins:32";
    if (fixed >= 0) ops[0].inputs = "case:fixed|unused,Key:32,coins:32";
    int n = g * na + 7 >> 3;
    tables = 32L * n * (5 * 512 + 8 * NW) + 8L * n * (128 * SK + 64) + 256 * na; // as in open_
    ops[0].name = name, ops[0].work_len = tables + RECORDS * STRIDE + 64 * (lg ? PAIRS : 16 * RECORDS);
    CHAIN = N(7);
    return &lib;
}
