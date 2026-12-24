// The protocols of Sections D and F at profile P1, both parties in one process. Not constant-time.
// warden test | warden run MESSAGES NU LOG_N J T COMPRESSIONS RUNS
#include "iop.h"
#include <stdio.h>
#include <sys/random.h>
#include <time.h>
typedef struct {
    u8 *p;
    size_t n, r;
    int bad;
} Buf;
static Buf buf(size_t cap) { return (Buf){mem(cap), 0, 0, 0}; }
static void put(Buf *b, const void *p, size_t n) {
    memcpy(b->p + b->n, p, n);
    b->n += n;
}
static void get(Buf *b, void *p, size_t n) {
    if (b->r + n > b->n) {
        b->bad = 1;
        memset(p, 0, n);
        return;
    }
    memcpy(p, b->p + b->r, n);
    b->r += n;
}
static double now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec + 1e-9 * t.tv_nsec;
}
static void os_random(void *p, size_t n) {
    for (size_t o = 0; o < n;) o += getrandom((u8 *)p + o, n - o, 0);
}

static void coin(F *c, const F *r) { // the element of Coin with free coordinates r; the wires of c are kept
    memcpy(c + ALPHA, r, 32 * (2 * P.nu + 4));
    r += 2 * P.nu + 4;
    for (int u = 0; u < A8; u++) c[PI + 2 * u] = r[u], c[PI + 2 * u + 1] = frob(r[u], 1 << u);
    memcpy(c + P.k, r + A8, 32 * (P.b + P.K));
}
static F *novel(const F *f) {
    F *a = mem(32ull << P.lgk);
    memcpy(a, f, 32 * P.K);
    to_novel(a, P.lgk);
    return a;
}
static void encode(F *U, const F *c) {
    size_t W = 1ull << P.lgk;
    F *w = mem(32 * W);
    for (int s = 0; s < 2; s++) {
        F *a = novel(c + s * P.K);
        for (size_t o = 0; o < P.n; o += W) {
            memcpy(w, a, 32 * W);
            fft(w, P.lgk, P.n + o);
            for (size_t p = 0; p < W; p++) U[2 * (o + p) + s] = w[p];
        }
        free(a);
    }
    free(w);
}
static F *values(const F *f, const u64 *blk, int nb, int j) { // f on the sorted blocks blk of 2^j points
    F *a = novel(f), *tmp = mem(32ull << P.lgk), *out = mem((32ull * nb) << j), *o = out;
    u64 at[512];
    for (int i = 0; i < nb; i++) at[i] = P.n + (blk[i] << j);
    for (int i = 0, e; i < nb; i = e) {
        for (e = i; e < nb && at[e] >> P.lgk == at[i] >> P.lgk;) e++;
        o = fft_blocks(o, a, P.lgk, at[i] >> P.lgk << P.lgk, j, at + i, e - i, tmp);
    }
    free(a);
    free(tmp);
    return out;
}
static F ood(const Dg *rt) {
    u32 b[16] = {0}, o[8];
    memcpy(b, rt, 32);
    for (u64 i = 0;; i++) {
        H(o, tagcv[OOD], b, i);
        F z = ld(o), s = z;
        for (int l = 0; l < P.lgn; l++) s = add(sq(s), s);
        if (!iszero(z) && !same(s, ONE)) return z;
    }
}
// Trees are heaps: node v has children 2v and 2v+1, point p is node n+p and block i is node N+i.
static Dg block(int t, size_t i, const F *U, Dg *h) { // h: the block's own heap
    size_t B = 1ull << P.j;
    for (size_t p = 0; p < B; p++) H(h + B + p, tagcv[LEAF + t], U + 2 * p, i * B + p);
    for (size_t v = B; --v;) {
        int d = 63 - __builtin_clzll(v);
        H(h + v, tagcv[NODE + t], h + 2 * v, ((P.N + i - 1) << d) + v);
    }
    return h[1];
}
static void upper(int t, Dg *h) {
    for (size_t v = P.N; --v;) H(h + v, tagcv[NODE + t], h + 2 * v, v);
}
static Dg cap(size_t i, const Dg *d, const u64 *tk, const u64 *s) {
    u64 in[16] = {0};
    Dg o;
    hankel(in, (const u64 *)d, tk + 12, tk, s, 4, SALT);
    memcpy(in + 4, s, 8 * SALT);
    H(&o, tagcv[CAP], in, 2 * i);
    H(&o, o.w, in + 8, 2 * i + 1);
    return o;
}
static void caps(Dg *h, u64 *hd, const Dg *d, const u64 *co2) { // co2 = (T, k0, s)
    for (size_t i = 0; i < P.N; i++) h[P.N + i] = cap(i, d + i, co2, co2 + TK + SALT * i);
    upper(1, h);
    memcpy(hd, co2, 8 * TK);
    memcpy(hd + TK, h + 1, 32);
}
// Merged upper paths for sorted blocks. With a heap it writes the siblings; without, it reads them and returns the
// root.
static Dg climb(int t, const u64 *blk, const Dg *leaf, int n, Buf *b, const Dg *h) {
    u64 id[512] = {0};
    Dg d[512], in[2];
    for (int i = 0; i < n; i++) {
        id[i] = P.N + blk[i];
        if (!h) d[i] = leaf[i];
    }
    while (id[0] > 1) {
        int o = 0;
        for (int i = 0; i < n; i++, o++) {
            u64 v = id[i];
            int both = i + 1 < n && id[i + 1] == (v ^ 1);
            if (h) {
                if (!both) put(b, h + (v ^ 1), 32);
            } else {
                in[v & 1] = d[i];
                if (both)
                    in[1] = d[i + 1];
                else
                    get(b, in + (~v & 1), 32);
                H(d + o, tagcv[NODE + t], in, v / 2);
            }
            id[o] = v / 2;
            i += both;
        }
        n = o;
    }
    return d[0];
}
static int cmp(const void *a, const void *b) {
    u64 x = *(u64 *)a, y = *(u64 *)b;
    return (x > y) - (x < y);
}
static int distinct(u64 *o, const u64 *J, int j) {
    int n = 0;
    u64 s[512];
    for (int i = 0; i < P.t; i++) s[i] = J[i] >> j;
    qsort(s, P.t, 8, cmp);
    for (int i = 0; i < P.t; i++)
        if (!n || o[n - 1] != s[i]) o[n++] = s[i];
    return n;
}
static int find(const u64 *a, u64 x) {
    int i = 0;
    while (a[i] != x) i++;
    return i;
}
static void positions(u64 *J, Tr t, const u8 *xi) {
    u32 w[8];
    absorb(&t, xi, 64);
    for (int i = 0; i < P.t; i++) {
        if (i % 8 == 0) st(w, squeeze(&t, i / 8));
        J[i] = w[i % 8] & (P.n - 1);
    }
}

static int verify(const u32 *x, Buf *b) {
    u64 hd[TK + 4], J[512], pt[512], blk[512], s[SALT];
    u8 xi[64];
    u32 ctr;
    F lam, *msg = mem(32 * (P.el + P.K)), u[2];
    Tr tr;
    Dg c[512], in[2];
    u8 seen[512] = {0};
    oracle(x);
    b->r = b->bad = 0;
    get(b, hd, sizeof hd);
    get(b, msg, 32 * (P.el + P.K));
    get(b, xi, 64);
    get(b, &ctr, 4);
    int ok = !ctr && iop_check(hd, x, msg, &tr, &lam);
    if (ok) {
        positions(J, tr, xi);
        int np = distinct(pt, J, 0), nb = distinct(blk, J, P.j);
        F *q = values(msg + P.el, pt, np, 0);
        for (int i = 0; i < P.t; i++) {
            Dg d;
            u64 v = P.n + J[i];
            get(b, u, 64);
            ok &= same(q[find(pt, J[i])], add(u[1], mul(lam, u[0])));
            H(&d, tagcv[LEAF + 1], u, J[i]);
            for (int l = 0; l < P.j; l++, v /= 2) {
                in[v & 1] = d;
                get(b, in + (~v & 1), 32);
                H(&d, tagcv[NODE + 1], in, v / 2);
            }
            get(b, s, sizeof s);
            d = cap(J[i] >> P.j, &d, hd, s);
            int k = find(blk, J[i] >> P.j);
            if (seen[k]++)
                ok &= !memcmp(&d, c + k, 32);
            else
                c[k] = d;
        }
        Dg rt = climb(1, blk, c, nb, b, 0);
        ok &= !memcmp(&rt, hd + TK, 32) && !b->bad && b->r == b->n;
        free(q);
    }
    free(msg);
    return ok;
}

// BLAKE2b-512 of (x, tag, data); the tag is 0 for key, 1 + i for coin and 4 + i for com
static void wide(u64 *o, const u32 *x, u64 tag, const void *p, size_t n) {
    u64 m[16];
    size_t at = 0, tot = n + 40, fill = 40;
    memcpy(o, IV2, 64);
    o[0] ^= 0x01010040;
    memcpy(m, x, 32);
    m[4] = tag;
    for (;;) {
        size_t k = n - at < 128 - fill ? n - at : 128 - fill;
        memcpy((u8 *)m + fill, (u8 *)p + at, k);
        memset((u8 *)m + fill + k, 0, 128 - fill - k);
        at += k;
        ct->b2++;
        b2_block(o, m, at + 40, at + 40 == tot);
        if (at == n) return;
        fill = 0;
    }
}
enum { CT = 28, CS = 13, COM = CT + 24 }; // words of the second cap key, of its salts and of com
static size_t colen(int i) { return i == 0 ? 32 * P.coins : i == 1 ? 8 * (TK + SALT * P.N) : 64; }
static void seal(u64 *C, const u64 *com, int i, const u8 *op) { // op = (co_i, salt)
    u64 d[8], in[8 + CS];
    wide(d, xh, 1 + i, op, colen(i));
    memcpy(in + 8, op + colen(i), 8 * CS);
    hankel(in, d, com + 20, com, in + 8, 8, CS);
    wide(C, xh, 4 + i, in, sizeof in);
}

typedef struct {
    int eight, have;
    u32 sd[8], x[16];
    u64 com[COM], id[8 + COM], hd[TK + 4];
    F *c, *c1, *U, *U1, *msg;
    Dg *t0, *d, *t1;
    Tr tr;
    int good;
} Maker;
static void keypair(const u32 *sd, u32 *key, const u32 *pk, u32 *out) {
    static const u32 z[8];
    wide((u64 *)key, z, 0, sd, 32);
    circuit(key, pk, out);
}
static void pair(Maker *m) {
    u32 key[16], o[8];
    F *r = mem(32 * P.coins);
    keypair(m->sd, key, m->x, o);
    ct->b3 += P.comps;
    for (size_t u = 0; u < P.nw; u++) {
        F w = ZERO;
        for (int i = 0; i < 256; i++) w = add(w, pick(wbit[256 * u + i], omega[i]));
        m->c[u] = w;
    }
    ct->add += 256 * P.nw;
    if (m->eight) {
        Tr t = {{0}, 0};
        memcpy(t.cv, tagcv[RND], 32);
        absorb(&t, m->sd, 32);
        absorb(&t, m->com, 8 * COM);
        u32 z[16] = {0}, y[8];
        for (size_t i = 0; i < P.coins; i++) H(y, t.cv, z, ~i), r[i] = ld(y);
    } else
        os_random(r, 32 * P.coins);
    coin(m->c, r);
    free(r);
}
#define ONCE(k) if (!(m->have >> k & 1) && (m->have |= 1 << k))
static void tree0(Maker *m) {
    ONCE(1) {
        Dg h[512];
        encode(m->U, m->c);
        for (size_t i = 0; i < P.N; i++) m->t0[P.N + i] = block(0, i, m->U + (2 * i << P.j), h);
        upper(0, m->t0);
    }
}
static int bend; // tests: q gains Y^k (Y + zeta), which neither the sum check nor the check at zeta sees
// Message 2i+1. op[l] is the l-th opening with eight messages; with seven it is g, hd or the list of blocks.
// The cache belongs to one (x, com). It stands for the openings already used, and the newest one is checked in every
// call.
static int answer(Maker *m, int i, u8 **op, Buf *b) {
    u64 J[512], blk[512], C[8];
    int nb;
    if (m->eight && (memcmp(m->id, m->x, 64) || memcmp(m->id + 8, m->com, 8 * COM)))
        m->have = 0, memcpy(m->id, m->x, 64), memcpy(m->id + 8, m->com, 8 * COM);
    ONCE(0) oracle(m->x), pair(m);
    if (i) m->have &= ~(1 << (7 + i));
    for (int l = 0; l < i && m->eight; l++) ONCE(8 + l) {
            seal(C, m->com, l, op[l]);
            if (memcmp(C, m->com + CT + 8 * l, 64)) return m->have = 0;
        }
    if (i == 0) {
        tree0(m);
        F z = ood(m->t0 + 1), y[2] = {horner(m->c, P.K, z), horner(m->c + P.K, P.K, z)};
        put(b, m->t0 + 1, 32);
        put(b, y, 64);
        return 1;
    }
    if (i < 3 || m->eight) ONCE(2) {
            Dg h[512];
            F *r = mem(32 * P.coins);
            memcpy(r, op[0], 32 * P.coins);
            memset(m->c1, 0, 32 * P.nw);
            coin(m->c1, r);
            free(r);
            for (size_t p = 0; p < 2 * P.K; p++) m->c1[p] = add(m->c1[p], m->c[p]);
            encode(m->U1, m->c1);
            for (size_t p = 0; p < P.N; p++) m->d[p] = block(1, p, m->U1 + (2 * p << P.j), h);
        }
    if (i == 1) {
        put(b, m->d, 32 * P.N);
        return 1;
    }
    ONCE(3) {
        if (m->eight)
            caps(m->t1, m->hd, m->d, (u64 *)op[1]);
        else
            memcpy(m->hd, op[1], sizeof m->hd);
        m->good = iop_prove(m->hd, m->x, m->c1, m->msg, &m->tr);
        if (bend) {
            F lam, *q = m->msg + P.el + P.k;
            tree0(m);
            q[0] = add(q[0], ood(m->t0 + 1));
            q[1] = add(q[1], ONE);
            iop_check(m->hd, m->x, m->msg, &m->tr, &lam);
        }
    }
    if (!m->good) return 0;
    if (i == 2) {
        put(b, m->msg, 32 * (P.el + P.K));
        return 1;
    }
    if (m->eight)
        positions(J, m->tr, op[2]), nb = distinct(blk, J, P.j);
    else
        for (nb = 0; nb < P.t && (blk[nb] = op[2][3 * nb] | op[2][3 * nb + 1] << 8 | op[2][3 * nb + 2] << 16) < P.N;
             nb++)
            if (nb && blk[nb] <= blk[nb - 1]) return 0;
    if (!nb) return 0;
    tree0(m);
    for (int k = 0; k < nb; k++) put(b, m->U + (2 * blk[k] << P.j), 64 << P.j);
    climb(0, blk, 0, nb, b, m->t0);
    return 1;
}

static Count cm, cw, cv;
static double tm_, tw, tdraw;
static size_t up, down, drawn;
static int cache = 1, rdseed;
// tests: the maker flips a bit of one message; the host alters an opening, asks again with another nonce or commitment,
// or checks nothing
static int lie = -1, alter = -1, again, blind;
static size_t lie_at;
static void draw(void *p, size_t n) {
    double t = now();
    drawn += n;
    if (rdseed)
        for (size_t i = 0; i < n / 8; i++)
            while (!_rdseed64_step((unsigned long long *)p + i));
    else
        os_random(p, n);
    tdraw += now() - t;
}
static int call(Maker *m, int i, u8 **op, Buf *b, size_t sent) {
    double t = now();
    ct = &cm;
    if (!cache) m->have = 0;
    b->n = b->r = b->bad = 0;
    int ok = answer(m, i, op, b);
    if (lie == i && ok)
        for (size_t at = lie_at % (i == 1 ? 32 : b->n); at < b->n; at += i == 1 ? 32 : b->n)
            b->p[at] ^= 1; // in message 3, of every digest
    up += sent;
    down += b->n;
    ct = &cw;
    t = now() - t;
    tm_ += t;
    tw -= t;
    return ok;
}
static int session(Maker *m, Buf *rel) { // the warden
    int e = m->eight, ok = 0, B = 1 << P.j;
    u8 *co[3], *op[3], names[1536];
    u64 hd[TK + 4], J[512], blk[512];
    size_t len[3];
    for (int i = 0; i < 3; i++) len[i] = colen(i) + 8 * CS * e, draw(op[i] = co[i] = mem(len[i]), len[i]);
    if (e) draw(m->com, 8 * CT);
    double t0 = now();
    ct = &cw;
    if (!e) m->have = 0;
    rel->n = 0;
    oracle(m->x);
    Buf b = buf(32 * (P.N + P.el + P.K + (2 * B + 32) * P.t));
    F *g = mem(64 * P.K), *msg = mem(32 * (P.el + P.K)), y0[2], lam, *U = mem(64 * B * P.t), *v[3] = {0};
    Dg rt0, *d = mem(32 * P.N), *t1 = mem(64 * P.N), r0[512], *h = mem(64 * B * P.t);
    Tr tr;
    if (e)
        for (int i = 0; i < 3; i++) seal(m->com + CT + 8 * i, m->com, i, op[i]);
    if (alter >= 0) op[alter][lie_at % len[alter]] ^= 1;
    size_t sent = 8 * COM * e;
#define CALL(i, n) (sent = (cache ? 0 : sent) + (n), call(m, i, op, &b, sent))
    if (!call(m, 0, op, &b, sent)) goto out;
    get(&b, &rt0, 32);
    get(&b, y0, 64);
    F z = ood(&rt0);
    coin(g, (F *)co[0]);
    if (!CALL(1, len[0])) goto out;
    get(&b, d, 32 * P.N);
    caps(t1, hd, d, (u64 *)co[1]);
    if (!e) op[1] = (u8 *)hd;
    if (!CALL(2, e ? len[1] : sizeof hd)) goto out;
    get(&b, msg, 32 * (P.el + P.K));
    const F *q = msg + P.el;
    if (!iop_check(hd, m->x, msg, &tr, &lam) && !blind) goto out;
    if (!same(horner(q, P.K, z), add(add(y0[1], horner(g + P.K, P.K, z)), mul(lam, add(y0[0], horner(g, P.K, z))))) &&
        !blind)
        goto out;
    positions(J, tr, co[2]);
    int nb = distinct(blk, J, P.j);
    if (!e) {
        memset(names, 255, sizeof names);
        for (int k = 0; k < nb; k++) memcpy(names + 3 * k, blk + k, 3);
        op[2] = names;
    }
    if (!CALL(3, e ? len[2] : 3 * nb)) goto out;
    get(&b, U, 64 * B * nb);
    v[0] = values(g, blk, nb, P.j);
    v[1] = values(g + P.K, blk, nb, P.j);
    v[2] = values(q, blk, nb, P.j);
    ok = 1;
    for (int k = 0; k < nb; k++) {
        F *u = U + 2 * B * k;
        r0[k] = block(0, blk[k], u, h + 2 * B * k);
        for (int p = 0; p < B; p++) {
            u[2 * p] = add(u[2 * p], v[0][B * k + p]);
            u[2 * p + 1] = add(u[2 * p + 1], v[1][B * k + p]);
            ok &= same(v[2][B * k + p], add(u[2 * p + 1], mul(lam, u[2 * p])));
        }
        Dg r1 = block(1, blk[k], u, h + 2 * B * k);
        ok &= !memcmp(&r1, d + blk[k], 32);
    }
    Dg rt = climb(0, blk, r0, nb, &b, 0);
    ok &= !memcmp(&rt, &rt0, 32) && !b.bad && b.r == b.n;
    if (again == 1) {
        co[2][0] ^= 1;
        ok = call(m, 3, op, &b, 0);
        goto out;
    }
    if (again == 2) {
        m->com[CT] ^= 1;
        ok = call(m, 0, op, &b, 0) && !memcmp(b.p, &rt0, 32);
        goto out;
    }
    if (ok || blind) {
        ok = 1;
        u32 zero = 0;
        put(rel, hd, sizeof hd);
        put(rel, msg, 32 * (P.el + P.K));
        put(rel, co[2], 64);
        put(rel, &zero, 4);
        for (int i = 0; i < P.t; i++) {
            int k = find(blk, J[i] >> P.j), p = J[i] & (B - 1);
            put(rel, U + 2 * (B * k + p), 64);
            for (int w = B + p; w > 1; w /= 2) put(rel, h + 2 * B * k + (w ^ 1), 32);
            put(rel, (u64 *)co[1] + TK + SALT * blk[k], 8 * SALT);
        }
        climb(1, blk, 0, nb, rel, t1);
    }
out:
    for (int i = 0; i < 3; i++) free(co[i]), free(v[i]);
    free(b.p);
    free(g);
    free(msg);
    free(U);
    free(d);
    free(t1);
    free(h);
    tw += now() - t0;
    return ok;
}
static Maker *setup(int eight, int nu, int lgn, int j, int t, int comps) {
    params(nu, lgn, j, t, comps);
    gate = mem(P.g + 2);
    wbit = mem(1ull << nu);
    Maker *m = mem(sizeof *m);
    u32 key[16];
    m->eight = eight;
    m->c = mem(64 * P.K);
    m->c1 = mem(64 * P.K);
    m->U = mem(64 * P.n);
    m->U1 = mem(64 * P.n);
    m->msg = mem(32 * (P.el + P.K));
    m->t0 = mem(64 * P.N);
    m->t1 = mem(64 * P.N);
    m->d = mem(32 * P.N);
    os_random(m->sd, 32);
    os_random(m->x + 8, 32);
    keypair(m->sd, key, 0, m->x);
    return m;
}
static void show(const char *who, Count c, int n) {
    printf(
        "  %s: BLAKE3 %lu, BLAKE2b %lu, products %lu, squarings %lu, products by x %lu, additions %lu, 64-bit products %lu, transpositions %lu\n",
        who, c.b3 / n, c.b2 / n, c.mul / n, c.sq / n, c.mulx / n, c.add / n, c.cap / n, c.tr / n);
}
static int dcmp(const void *a, const void *b) {
    double x = *(double *)a, y = *(double *)b;
    return (x > y) - (x < y);
}
static double med(double *a, int n) {
    qsort(a, n, 8, dcmp);
    return a[n / 2];
}

int main(int argc, char **argv) {
    static Count c0;
    ct = &c0;
    field_init();
    if (argc > 8) {
        int a[7];
        for (int i = 0; i < 7; i++) a[i] = atoi(argv[2 + i]);
        Maker *m = setup(a[0] == 8, a[1], a[2], a[3], a[4], a[5]);
        Buf rel = buf(32 * (P.K + 64 * P.t) + 4096);
        int n = a[6];
        double T[4][99];
        size_t bytes = 0;
        rdseed = 1;
        for (cache = 1; cache >= !m->eight; cache--) {
            cm = cw = cv = (Count){0};
            up = down = drawn = bytes = 0;
            for (int i = 0; i < n; i++) {
                tm_ = tw = tdraw = 0;
                if (!session(m, &rel)) return 1;
                double t = now();
                ct = &cv;
                if (!verify(m->x, &rel)) return 1;
                T[0][i] = tm_;
                T[1][i] = tw;
                T[2][i] = now() - t;
                T[3][i] = tdraw;
                bytes += rel.n;
            }
            printf(
                "%d messages%s, nu %d, n 2^%d, j %d, t %d, K %zu, %d compressions, %zu gates; counts are means and times medians of %d sessions\n",
                a[0], cache ? "" : ", no cache", P.nu, P.lgn, P.j, P.t, P.K, P.comps, P.g, n);
            printf("  bytes: release %zu, to the maker %zu, from the maker %zu, true randomness %zu\n", bytes / n,
                   up / n, down / n, drawn / n);
            show("maker", cm, n);
            show("warden", cw, n);
            show("verifier", cv, n);
            printf("  ms: maker %.1f, warden %.1f, verifier %.1f, RDSEED %.1f\n", 1e3 * med(T[0], n),
                   1e3 * med(T[1], n), 1e3 * med(T[2], n), 1e3 * med(T[3], n));
        }
        return 0;
    }
    u32 in[16], o[8];
    u64 w[8];
    params(14, 11, 0, 79, 1);
    gate = mem(P.g + 2);
    wbit = mem(1 << 14);
    for (int i = 0; i < 64; i++) ((u8 *)in)[i] = i;
    circuit(in, 0, o);
    printf("BLAKE3 of the bytes 0..63, by the circuit: ");
    for (int i = 0; i < 32; i++) printf("%02x", ((u8 *)o)[i]);
    b3(o, IV, in, 0, 11);
    printf("\nby b3: ");
    for (int i = 0; i < 32; i++) printf("%02x", ((u8 *)o)[i]);
    wide(w, in, 0x2726252423222120, in + 10, 24);
    printf("\nBLAKE2b-512 of the same: ");
    for (int i = 0; i < 64; i++) printf("%02x", ((u8 *)w)[i]);
    printf("\nAND gates of one compression: %zu\n", gi);
    static const int S[4][6] = {
        {8, 14, 11, 0, 79, 1}, {7, 14, 11, 0, 79, 1}, {8, 14, 11, 1, 100, 1}, {7, 17, 13, 3, 108, 12}};
    for (int s = 0; s < 4; s++) {
        Maker *m = setup(S[s][0] == 8, S[s][1], S[s][2], S[s][3], S[s][4], S[s][5]);
        Buf rel = buf(1 << 20);
        int n = 0, k = 0;
        for (int i = 0; i < 20; i++) cache = !(m->eight && i & 1), n += session(m, &rel) && verify(m->x, &rel);
        cache = 1;
        printf("%d messages, nu %d, j %d: honest sessions released and verified %d of 20", S[s][0], P.nu, P.j, n);
        for (int i = 0; i < 300; i++) {
            size_t at;
            os_random(&at, 8);
            at %= 8 * rel.n;
            rel.p[at / 8] ^= 1 << at % 8;
            k += verify(m->x, &rel);
            rel.p[at / 8] ^= 1 << at % 8;
        }
        printf("; one bit of the release flipped, verified %d of 300", k);
        m->x[8] ^= 1;
        printf("; another message, verified %d", verify(m->x, &rel));
        m->x[8] ^= 1;
        for (lie = 0; lie < 4; lie++) {
            n = 0;
            for (int i = 0; i < 50; i++) os_random(&lie_at, 8), n += session(m, &rel);
            printf("; one bit of %smessage %d flipped, released %d of 50", lie == 1 ? "each digest in " : "",
                   2 * lie + 1, n);
        }
        lie = -1;
        n = 0;
        for (int i = 0; i < 20; i++) {
            m->x[i % 8] ^= 1u << i;
            n += session(m, &rel);
            m->x[i % 8] ^= 1u << i;
        }
        printf("; false statement, released %d of 20", n);
#define TRY(what, set, test, unset) \
    n = 0;                          \
    for (int i = 0; i < 20; i++) {  \
        set;                        \
        n += test;                  \
        unset;                      \
    }                               \
    printf("; " what " %d of 20", n);
        TRY("q off the table, released", bend = 1, session(m, &rel), bend = 0)
        if (m->eight) {
            for (alter = 0; alter < 3; alter++) {
                TRY("an opening altered, released", os_random(&lie_at, 8), session(m, &rel), )
            }
            alter = -1;
            TRY("a second nonce, answered", again = 1, session(m, &rel), again = 0)
            TRY("a second commitment, the same root", again = 2, session(m, &rel), again = 0)
        }
        printf("\n  a warden that checks nothing");
        blind = 1;
        TRY("false statement, verified", m->x[i % 8] ^= 1u << i, !session(m, &rel) || verify(m->x, &rel),
            m->x[i % 8] ^= 1u << i)
        TRY("q off the table, verified", bend = 1, !session(m, &rel) || verify(m->x, &rel), bend = 0)
        if (!m->eight) {
            TRY("false digests, verified", lie = 1, !session(m, &rel) || verify(m->x, &rel), lie = -1)
        }
        blind = 0;
        size_t at = 8 * TK + 32 + 32 * (P.el + P.K) + 64,
               each = 64 + 32 * P.j + 8 * SALT; // the counter, and after it the positions
        printf("\n  an honest release");
        TRY("counter not zero, verified", session(m, &rel); rel.p[at + i % 4] = 1, verify(m->x, &rel), )
        TRY("a byte more or less, verified", session(m, &rel); rel.n += i & 1 ? 1 : -1, verify(m->x, &rel), )
        n = 0;
        session(m, &rel);
        for (int i = 0; i < P.t; i++) {
            u8 *s = rel.p + at + 4 + each * (i + 1) - 1;
            *s ^= 1;
            n += verify(m->x, &rel);
            *s ^= 1;
        }
        printf("; the salt at one position changed, verified %d of %d\n", n, P.t);
    }
}
