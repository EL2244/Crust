// circuit.cpp: constraints and witness rows of the lift proof
// A strip holds PER lines of seven places each: a place of glue rows, then the calls af, ac and four times
// wn. With ENC, places 28 to 31 squeeze one block of the stream for each line, and a last block of rows holds
// the call on ke and nu.
#include "../list_rows.h"
#include "lines.h"
Witness *W_lift;
Statement *X_lift;
namespace rows {
enum { pubD = 0, pubCE = 4 * LINES, pubNU = 11 * LINES, pubTG = pubNU + 2, NPX = ENC ? pubTG + 4 : 4 * LINES };
// glue rows of a line. MAIN: lanes 0-7 the output of af, 8-11 sl, 16-23 ot, 24 l and nonce. HOT: the one-hot
// vector in lanes 0-3, its prefix parities in 8-12, their product in 16-19. PADROW: the sponge state after
// the line's squeeze. STATE (first line only): the state before it
enum { MAIN, HOT, PADROW, STATE };
enum { L_BIT = 1536, NONCE_BIT = 1568, STREAM = 28 };
static void state_in(int c, int g, int s, int i,
                     const char *f) { // all 25 lanes of a glue row are the input of call i
    for (int k = 0; k < 3; k++) lw(c, g, s, 8 * k, i, 10 + k, f);
    lw(c, g, s, 24, i, 9, f, 1, 3);
}
static void state_out(int c, int i, int g, int s, const char *f) { // and the output
    out8(c, i, i, 13, f);
    Tm(c, i, 3, yOd, i, 14, 0, f);
    Tm(c, i, 3, yOe, i, 15, 0, f);
    Tm(c, i, 3, yOf, i, 15, 0, f);
    Tm(c, i, 3, yOg, i, 9, 4, f);
    for (int k = 0; k < 3; k++) lw(c, g, s, 8 * k, i, 13 + k, f);
    lw(c, g, s, 24, i, 9, f, 1, 4);
}
static void classes() {
    int c = 0;
    for (int q = 0; q < PER; q++) {
        int g = 7 * q, af = g + 1, ac = g + 2, wn = g + 3;
        // check 1: af(ot, ca; nonce) is the digest
        in_(c, af, ENC ? "ot" : 0, 0, TAG(AF, 0), "af number");
        if (ENC) lw(c, g, MAIN, 16, af, 10, "ot");
        Lo(c, g, MAIN, af, 12, {CP(NONCE_BIT, 0, 32)}, "af number");
        out8(c, af, af, 13, "af out");
        lw(c, g, MAIN, 0, af, 13, "af out");
        // check 2: ac(sl, rt; l) is that ca. The salt has 32 bytes
        in_(c, ac, "sl", 0, TAG(AC, 0), "ac number");
        lw(c, g, MAIN, 8, ac, 10, "sl", 4);
        Lo(c, g, MAIN, ac, 12, {CP(L_BIT, 0, 32)}, "ac number");
        Tm(c, af, 0, yIb, ac, 13, 0, "ca");
        out8(c, ac, ac, 13, "ca");
        // check 3: four calls wn lead from rt to the chosen word of the table
        Tm(c, ac, 0, yIb, wn, 10, 0, "path");
        for (int j = 0; j < 4; j++) {
            climb(c, wn + j, g, L_BIT + j, TAG(WN, j + 1), "path", "wn tag", "side");
            if (j) out8(c, wn + j - 1, wn + j, 10, "path");
        }
        out8(c, wn + 3, wn + 3, 13, "table");
        Lo(c, g, HOT, wn + 3, 13, {{0, 0, 256, 3}}, "table");
        androw(c, g, HOT, "hot and");
        Lo(c, g, HOT, g, 9, {PRE(0, 0, 257), CP(512, 0, 257)}, "hot prefix");
        Lo(c, g, HOT, g, 10, {CP(1024, 0, 256)}, "hot zero");
        Lo(c, g, HOT, g, 11, {CP(768, 0, 1)}, "hot parity");
        Ko(c, g, 11, 0, 1, "hot parity");
        // check 4: l less its four low bits is lo + 16 iota, read from a second public table
        Lo(c, g, HOT, g, 12, {{0, 1, 256, 3}}, "l");
        Lo(c, g, MAIN, g, 12, {CP(L_BIT + 4, 4, 28)}, "l");
        if (ENC) {
            int i = STREAM + q;
            in_(c, i, "stream", "stream", 0, "stream");
            if (q)
                carry(c, i, "stream", "stream", "stream");
            else
                state_in(c, g, STATE, i, "stream");
            state_out(c, i, g, PADROW, "pad");
        }
    }
    if (ENC) { // the key call: row 0 of place 0 goes in, row 1 comes out. Only strip 0 is used
        in_(1, 1, "key in", "key in", 0, "key in");
        state_in(1, 0, 0, 1, "key in");
        state_out(1, 1, 0, 1, "key out");
    }
    for (int h = 0; h < BETA; h++) memset(CI.cls[h], h >= BLOCKS, 64);
}
static Cell glue(int i, int s) { return {i / 256, i % 64, 7 * (i / 64 % 4), s}; }
static Cell key(int s) { return {BLOCKS, 0, 0, s}; }
// the stream runs through the strips in order, and within a strip through its lines
static Cell before(int h, int a) {
    return a ? glue(256 * h + 64 * (PER - 1) + a - 1, PADROW) : h ? before(h - 1, 64) : key(1);
}
static void cross() {
    u32 row = 0; // equation 64 row + a concerns strip a
    for (int i0 = 0; i0 < LINES; i0 += 64, row += ENC ? 11 : 4)
        for (int a = 0, i = i0; a < 64; a++, i++) {
            Cell m = glue(i, MAIN), p = glue(i, PADROW);
            for (int t = 0; t < 4; t++)
                Q("d1", 64 * (row + t) + a).a(m, CP(128 * t, 0, t < 3 ? 128 : 112)).pub(pubD + 4 * i + t).end();
            for (int t = 0; t < 7 * ENC; t++) { // ce = pad + (ot, sl, l and nonce), 104 bytes
                int n = t < 6 ? 2 : 1;
                Q("ce", 64 * (row + 4 + t) + a)
                    .w(p, 2 * t, n)
                    .w(m,
                       t < 4   ? 16 + 2 * t
                       : t < 6 ? 2 * t
                               : 24,
                       n)
                    .pub(pubCE + 7 * i + t)
                    .end();
            }
        }
    for (int h = 0; h < BLOCKS * ENC; h++, row += 13)
        for (int a = 0; a < 64; a++)
            for (int t = 0; t < 13; t++)
                Q("stream link", 64 * (row + t) + a)
                    .w(glue(256 * h + a, STATE), 2 * t, t < 12 ? 2 : 1)
                    .w(before(h, a), 2 * t, t < 12 ? 2 : 1)
                    .end();
    pool = 64 * row;
    if (!ENC) return;
    for (int t = 2; t < 13; t++) { // the key call reads ke, nu, zeros and the tag st with number 1
        Q q(t < 4 ? "nu" : "key fill");
        q.w(key(0), 2 * t, t < 12 ? 2 : 1);
        if (t < 4) q.pub(pubNU + t - 2);
        q.k(t == 8 ? PAD(22, 1) : 0).end();
    }
    for (int t = 0; t < 4; t++) Q("tg").w(key(1), 2 * t).pub(pubTG + t).end();
    for (int t = 0; t < 4; t += 2) // ke also lies under the read symbol
        Q("key layout").w(key(0), t).omega();
}
} // namespace rows
void pubs(const Stm *, u64 (*w)[2]) {
    if (!X_lift) return (void)memset(w, 0, 16 * NPX);
    memcpy(w, X_lift, 16 * NPX);
    memcpy(TAB, X_lift->tab, sizeof X_lift->tab);
    for (int j = 0; j < 256; j++) TAB[1][j][0] = X_lift->lo + 16 * j;
}
void circ_init(const u64 *) {
    static_assert(BETA == BLOCKS + ENC && LINES % 256 == 0, "shape");
    build_tables(classes, cross, NPX);
}
// for the tests: lie number LIE is told on line LIE_AT, and all later values follow it
int LIE, LIE_AT;
#define Z(k) (u64)(LIE == (k) && LIE_AT == i)
void fill(const Stm *s, const Wit *w, Ports *p) {
    S_ = s, W_ = w, P_ = p;
    pubs(s, PUB);
    memset(p, 0, sizeof *p);
    memset(RW, 0, NGR * sizeof *RW);
    u64 A[25], x[8], ca[8];
    for (int i = 0; i < LINES; i++) {
        const Line &t = W_lift->t[i];
        Cell m = glue(i, MAIN), e = glue(i, HOT);
        int g = m.i;
        u64 iota = (t.l - X_lift->lo) >> 4 & 255, par = 0;
        LN(e, iota / 64) = 1ULL << iota % 64;
        if (Z(1) | Z(2) | Z(3)) LN(e, (iota / 64 + 1) % 4) = 3; // two more ones
        if (Z(4)) LN(e, iota / 64) = 0;
        for (int j = 0; j < 5; j++) {
            u64 v = LN(e, j), y = pxor(v) ^ par;
            par = -(y >> 63);
            y ^= v;
            if (Z(2)) y &= ~v;
            LN(e, 8 + j) = j < 4 ? y : y & 1;
            LN(e, 16 + j) = Z(3) ? 0 : v & y;
        }
        u64 l = (t.l & 15) ^ Z(5) << 9;
        for (int j = 0; j < 256; j++)
            if (LN(e, j / 64) >> j % 64 & 1) l ^= TAB[1][j][0];
        LN(m, 24) = (l & msk(32)) | t.nonce << 32;
        put(m, 8, t.sl, 4);
        put(m, 16, t.ot);
        u64 sl[8] = {t.sl[0] ^ Z(6), t.sl[1], t.sl[2], t.sl[3], 0, Z(7)};
        memcpy(x, t.rt, 64);
        x[0] ^= Z(8);
        call(A, m, g + 2, sl, x, TAG(AC, (l & msk(32)) ^ Z(9) << 5 ^ Z(10) << 40));
        memcpy(ca, A, 64);
        ca[1] ^= Z(11);
        memcpy(x, t.ot, 64);
        x[2] ^= Z(12);
        call(A, m, g + 1, x, ca, TAG(AF, t.nonce ^ Z(13) ^ Z(14) << 33));
        A[3] ^= Z(15);
        put(m, 0, A);
        memcpy(A, t.rt, 64);
        for (int j = 0; j < 4; j++) {
            u64 z = (t.l >> j & 1) ^ Z(16 + j);
            A[3] ^= Z(20 + j);
            call(A, m, g + 3 + j, z ? t.up[j] : A, z ? A : t.up[j], TAG(WN, (j + 1) ^ Z(24) << 4), 1, z << 63);
        }
        if (LIE && LIE_AT == i) // the table that the lie claims
            for (int j = 0; j < 8; j++) {
                u64 v = A[j];
                for (int k = 0; k < 256; k++)
                    if (k != iota && LN(e, k / 64) >> k % 64 & 1) v ^= TAB[0][k][j];
                X_lift->tab[iota][j] = v;
            }
    }
    if (!ENC) return;
    for (int a = 63, i = LIE_AT; a >= 0; a--) { // strip 0 last, so that A ends as its output
        Cell in = {BLOCKS, a, 0, 0}, out = {BLOCKS, a, 0, 1};
        memset(A, 0, 200);
        if (!a) {
            memcpy(A, W_lift->ke, 32);
            memcpy(A + 4, X_lift->nu, 32);
            A[5] ^= Z(25), A[9] ^= Z(26), A[16] = PAD(22, 1 ^ Z(27) << 1);
        }
        put(in, 0, A, 25);
        A[1] ^= !a && Z(28);
        half(A, BLOCKS, a, 1);
        A[20] ^= !a && Z(29);
        put(out, 0, A, 25);
    }
    for (int h = 0; h < BLOCKS; h++)
        for (int a = 0; a < 64; a++)
            for (int q = 0; q < PER; q++) {
                int i = 256 * h + 64 * q + a;
                A[21] ^= !q && Z(30);
                if (!q) put(glue(i, STATE), 0, A, 25);
                A[22] ^= Z(31);
                half(A, h, a, STREAM + q);
                u64 lie = Z(32);
                A[2] ^= lie;
                put(glue(i, PADROW), 0, A, 25);
                A[2] ^= lie && q < PER - 1;
            }
    for (auto &f : PG2) f();
    int i = LIE_AT;
    RW[GR(1, 0, 0)][25][0] ^= Z(33) << TH_;
}
void RW_flip(int h, int a) { RW[GR(h, 2, 1)][3][a] ^= 1; } // one bit of the state inside a call ac
void follow() {                                            // the statement takes the values in the rows
    for (int i = 0; i < LINES; i++) {
        Cell m = glue(i, MAIN), p = glue(i, PADROW);
        for (int j = 0; j < 8; j++) X_lift->d1[i][j] = LN(m, j) & msk(j < 7 ? 64 : 48);
        for (int j = 0; j < 13 * ENC; j++) X_lift->ce[i][j] = LN(p, j) ^ LN(m, j < 8 ? 16 + j : j < 12 ? j : 24);
    }
    for (int j = 0; j < 8 * ENC; j++) X_lift->tg[j] = LN(key(1), j);
}
