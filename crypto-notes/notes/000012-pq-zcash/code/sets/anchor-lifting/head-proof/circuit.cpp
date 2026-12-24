// circuit.cpp: tables, fill and bit checker of the head proof
#include "../list_rows.h"
#include "lines.h"
PW_ *PWT;
PX_ *PXS;
namespace rows {
enum { uD = 0, uN = 4 * GN, uX = 5 * GN, uF = 7 * GN, NPX = 13 * GN };
static void classes() {
    int c = 0;
    for (int b = 0; b < 26; b += 13) { // glue b: row 0 key|nx y0 y1 num, 1 B' B d1 nonce, 2 link switch, 3 ca,
                                       // chain in, out; (26, 0) names
        in_(c, b + 1, "d key, nx", "d y0", 0, "d state");
        lw(c, b, 0, 0, b + 1, 10, "d key, nx");
        lw(c, b, 0, 8, b + 1, 11, "d y0");
        in_(c, b + 2, "d y1", 0, 0, "d state");
        carry(c, b + 2, "d y1", 0, "d state");
        lw(c, b, 0, 16, b + 2, 10, "d y1");
        in_(c, b + 3, "d B", "d B'", 0, "d state");
        carry(c, b + 3, "d B", "d B'", "d state");
        lw(c, b, 1, 8, b + 3, 10, "d B");
        lw(c, b, 1, 0, b + 3, 11, "d B'");
        in_(c, b + 4, "d ca", 0, PT_(10, 0), "d state");
        carry(c, b + 4, "d ca", 0, "d state");
        lw(c, b, 3, 0, b + 4, 10, "d ca");
        for (int j = 0; j < 3; j++)
            climb(c, b + 5 + j, b, 1548 + j, PT_(11, (u64)(j + 1) << 32), "climb", "climb tag", "place"),
                out8(c, b + 4 + j, b + 5 + j, 10, "climb");
        Lo(c, b, 1, b + 7, 12, {CP(1536, 0, 32)}, "climb tag");
        out8(c, b + 7, b + 7, 13, "top out");
        lw(c, b, 1, 16, b + 7, 13, "top out");
        androw(c, b, 2, "link and");
        Lo(c, b, 2, b, 6, {LL(0, 0, 8)}, "link bit");
        Lo(c, b, 0, b, 6, {BC(1569, 0, 512)}, "link bit");
        for (int j = 0; j < 3; j++) {
            int i = b + 8 + j;
            in_(c, i, "name in", "name in", PAD(12, 0), "tag");
            lw(c, b, j > 1, j > 1 ? 8 : 8 + 8 * j, i, 10, "name in");
            out8(c, i, i, 13, "name out", 2);
            lw(c, 26, 0, b / 13 * 12 + 4 * j, i, 13, "name out", 4);
        }
        in_(c, b + 11, "chain in", "port in", 0, "port state");
        lw(c, b, 3, 8, b + 11, 10, "chain in");
        lw(c, b, 0, 8, b + 11, 11, "port in");
        in_(c, b + 12, "port in", "port in", PT_(13, 0), "port state");
        carry(c, b + 12, "port in", "port in", "port state");
        lw(c, b, 0, 16, b + 12, 10, "port in");
        lw(c, b, 1, 8, b + 12, 11, "port in");
        out8(c, b + 12, b + 12, 13, "chain out");
        lw(c, b, 3, 16, b + 12, 13, "chain out");
    }
    for (c = 1; c < 3; c++)
        for (int b = 0; b < 6 * (c < 2 ? 5 * (NU_ > 4) : NU_ % 5);
             b += 6) { // glue b: row 0 rt ca sl bits, row 1 the one-hot
            in_(c, b + 1, "ac sl", "ac rt", PT_(16, 0), "ac number");
            lw(c, b, 0, 16, b + 1, 10, "ac sl", 4); // the salt has 32 bytes
            lw(c, b, 0, 0, b + 1, 11, "ac rt");
            Lo(c, b, 0, b + 1, 12, {CP(1536, 0, 4)}, "ac number");
            Lo(c, b, 1, b + 1, 12, {{0, 1, 256, 3}}, "ac number");
            out8(c, b + 1, b + 1, 13, "ac out");
            lw(c, b, 0, 8, b + 1, 13, "ac out");
            for (int j = 0; j < 4; j++) {
                climb(c, b + 2 + j, b, 1536 + j, PT_(17, j + 1), "root climb", "tag", "root place");
                if (j)
                    out8(c, b + 1 + j, b + 2 + j, 10, "root climb");
                else
                    lw(c, b, 0, 0, b + 2, 10, "root climb");
            }
            out8(c, b + 5, b + 5, 13, "table");
            Lo(c, b, 1, b + 5, 13, {{0, 0, 256, 3}}, "table");
            androw(c, b, 1, "hot and");
            Lo(c, b, 1, b, 9, {PRE(0, 0, 257), CP(512, 0, 257)}, "hot in");
            Lo(c, b, 1, b, 10, {CP(1024, 0, 256)}, "hot zero");
            Lo(c, b, 1, b, 11, {CP(768, 0, 1)}, "hot parity");
            Ko(c, b, 11, 0, 1, "hot parity");
        }
    for (int h = 0; h < BETA; h++) memset(CI.cls[h], h < B0_ ? 0 : h - B0_ < NU_ / 5 ? 1 : 2, 64);
}
struct Wd {
    Cell c;
    int l;
};
typedef std::vector<Wd> Wr;
static Cell S(int i, int s) { return {i / 128, i % 64, 13 * (i / 64 & 1), s}; }
static Cell A_(int i, int s) { return {B0_ + i / 320, i % 64, 6 * (i / 64 % 5), s}; }
static Cell Nm(int i) { return {i / 128, i % 64, 26, 0}; }
static u32 rowe;
static void eqw(const char *f, int a, u32 r, const Wr &w, int pub = -1, int port = -1) {
    for (int t = 0; t < 4; t++) {
        Q q(f, 64 * (r + t) + a);
        for (auto &x : w) q.w(x.c, x.l + 2 * t);
        if (pub >= 0) q.pub(pub + t);
        if (port >= 0) q.port(port + t);
        q.end();
    }
}
static void cross() {
    for (int i0 = 0; i0 < GN; i0 += 64, rowe += 29)
        for (int i = i0; i < i0 + 64; i++) {
            int a = i % 64, p = (i + GN - 1) % GN;
            for (int t = 0; t < 4; t++)
                Q("d1", 64 * (rowe + t) + a)
                    .a(S(i, 1), CP(1024 + 128 * t, 0, t < 3 ? 128 : 112))
                    .pub(uD + 4 * i + t)
                    .end();
            Q("number", 64 * (rowe + 4) + a).a(S(i, 0), CP(1536, 0, 34)).pub(uN + i).end();
            eqw("link carry", a, rowe + 5, {{S(i, 2), 8}, {S(i, 1), 0}, {S(p, 2), 8}, {S(p, 2), 16}, {S(p, 1), 0}});
            eqw("link", a, rowe + 9, {{S(p, 1), 8}, {S(i, 1), 0}, {S(i, 2), 16}});
            for (int t = 0; t < 2; t++)
                Q("nx", 64 * (rowe + 13 + t) + a).w(S(i, 0), 4 + 2 * t).pub(uX + 2 * i + t).end();
            for (int j = 0; j < 6; j++) {
                int z = ~j & 1, o = 768 * (i / 64 & 1) + 128 * j;
                Q q("nf, a", 64 * (rowe + 15 + j) + a);
                q.a(Nm(i), CP(o + z, z, 128 - z));
                if (z) // bit 0 of a name is the complement of bit 1
                    q.a(Nm(i), CP(o + 1, 0, 1)).k(1);
                q.pub(uF + 6 * i + j).end();
            }
            eqw("ca", a, rowe + 21, {{S(i, 3), 0}, {A_(i, 0), 8}});
            eqw("chain", a, rowe + 25, i ? Wr{{S(i, 3), 8}, {S(p, 3), 16}} : Wr{{S(0, 3), 8}});
        }
    for (int t = 0; t < 4; t++) Q("port", 64 * rowe + t).w(S(GN - 1, 3), 16 + 2 * t).port(tB + t).end();
    pool = 64 * rowe + 4;
}
} // namespace rows
void pubs(const Stm *, u64 (*w)[2]) {
    if (!PXS) return (void)memset(w, 0, 16 * NPX);
    memcpy(w, PXS, 16 * NPX);
    memcpy(TAB, PXS->tab, 16384);
    for (int j = 0; j < 256; j++) TAB[1][j][0] = PXS->lo + 16 * j;
}
void circ_init(const u64 *) {
    static_assert(BETA == B0_ + (NU_ + 4) / 5, "");
    build_tables(classes, cross, NPX);
}
int LIE, LIX;
#define Z(k) (u64)(LIE == (k) && LIX == i)
void fill(const Stm *s, const Wit *w, Ports *p) {
    S_ = s;
    W_ = w;
    P_ = p;
    pubs(s, PUB);
    memset(p, 0, sizeof *p);
    memset(RW, 0, NGR * sizeof *RW);
    u64 A[25], c[8] = {}, ch[8] = {}, x[8], ca[8];
    for (int i = 0; i < GN; i++) {
        Tk t = PWT->t[i];
        Cell g = A_(i, 0), e = A_(i, 1);
        int b = g.i;
        u64 q = t.l - PXS->lo >> 4 & 255, cy = 0;
        put(g, 0, t.rt);
        put(g, 16, t.sl, 4);
        t.sl[5] ^= Z(51);
        LN(g, 24) = t.l & 15;
        LN(e, q / 64) = 1ULL << q % 64;
        if (Z(1) | Z(2) | Z(3)) LN(e, (q / 64 + 1) % 4) = 3;
        if (Z(4)) LN(e, q / 64) = 0;
        for (int j = 0; j < 5; j++) {
            u64 v = LN(e, j), y = pxor(v) ^ cy;
            cy = -(y >> 63);
            y ^= v;
            if (Z(2)) y &= ~v;
            LN(e, 8 + j) = j < 4 ? y : y & 1;
            LN(e, 16 + j) = Z(3) ? 0 : v & y;
        }
        memcpy(x, t.rt, 64);
        x[0] ^= Z(5);
        u64 l = t.l & 15 ^ Z(6) << 9;
        for (int j = 0; j < 256; j++)
            if (LN(e, j / 64) >> j % 64 & 1) l ^= TAB[1][j][0];
        call(A, g, b + 1, t.sl, x, PT_(16, l));
        A[1] ^= Z(7);
        put(g, 8, A);
        memcpy(ca, A, 64);
        memcpy(A, t.rt, 64);
        for (int j = 0; j < 4; j++) {
            u64 z = t.l >> j & 1 ^ Z(8 + j);
            A[3] ^= Z(12 + j);
            call(A, g, b + 2 + j, z ? t.up[j] : A, z ? A : t.up[j], PT_(17, j + 1 ^ Z(16) << 4), 1, z << 63);
        }
        if (LIE && LIX == i)
            for (int j = 0; j < 8; j++) {
                u64 v = A[j];
                for (int k = 0; k < 256; k++)
                    if (k != q && LN(e, k / 64) >> k % 64 & 1) v ^= TAB[0][k][j];
                PXS->tab[q][j] = v;
            } // the table that the lie claims
        g = S(i, 0);
        Cell r = S(i, 1), o = S(i, 3);
        b = g.i;
        u64 nu = PXS->num[i][0] ^ Z(17) << 12;
        memcpy(x, t.key, 32);
        memcpy(x + 4, PXS->nx[i], 32);
        x[5] ^= Z(18);
        ca[2] ^= Z(19);
        put(g, 0, x);
        put(g, 8, t.y[0], 16);
        LN(g, 24) = nu & msk(34);
        put(r, 0, t.Bp);
        put(r, 8, t.B);
        LN(r, 24) = t.nonce & msk(32);
        put(o, 0, ca);
        if (nu >> 33 & 1) memcpy(c, t.Bp, 64);
        Tk u = t;
        x[6] ^= Z(20);
        u.y[0][1] ^= Z(21);
        u.y[1][2] ^= Z(22);
        u.B[3] ^= Z(23);
        u.Bp[4] ^= Z(24);
        ca[5] ^= Z(25);
        call(A, g, b + 1, x, u.y[0], Z(26));
        A[20] ^= Z(27);
        call(A, g, b + 2, u.y[1], t.yc, 0, 0);
        call(A, g, b + 3, u.B, u.Bp, 0, 0);
        call(A, g, b + 4, ca, t.cr, PT_(10, Z(28)), 0);
        for (int j = 0; j < 3; j++) {
            u64 z = nu >> 12 + j & 1 ^ Z(29 + j);
            A[7] ^= Z(32 + j);
            call(A, g, b + 5 + j, z ? t.sib[j] : A, z ? A : t.sib[j],
                 PT_(11, (u64)(j + 1) << 32 | (j > 1 ? LN(r, 24) : 0)) ^ Z(35) << 33, 1, z << 63);
        }
        A[2] ^= Z(36);
        put(r, 16, A);
        for (int j = 0; j < 3; j++) {
            memcpy(x, j > 1 ? t.B : t.y[j], 64);
            x[1] ^= Z(37 + j);
            call(A, g, b + 8 + j, x, 0, PAD(12, Z(40)));
            A[1] ^= Z(41);
            put(Nm(i), b / 13 * 12 + 4 * j, A, 4);
        }
        ch[0] ^= Z(42);
        put(o, 8, ch);
        ch[1] ^= Z(43);
        t.y[0][0] ^= Z(44);
        t.B[0] ^= Z(45);
        call(A, g, b + 11, ch, t.y[0], 0);
        A[19] ^= Z(46);
        call(A, g, b + 12, t.y[1], t.B, PT_(13, 0), 0);
        A[0] ^= Z(47);
        put(o, 16, A);
        memcpy(ch, A, 64);
    }
    for (int i = 0; i < GN; i++) {
        Cell a = S(i, 2);
        u64 f = -(PXS->num[i][0] >> 33 & 1 ^ Z(48));
        c[0] ^= Z(49);
        for (int j = 0; j < 8; j++) {
            u64 y = PWT->t[i].Bp[j] ^ c[j], z = f & y ^ (j ? 0 : Z(50));
            LN(a, j) = f;
            LN(a, 8 + j) = y;
            LN(a, 16 + j) = z;
            c[j] ^= z;
        }
    }
    memcpy(p->B, ch, 64);
}
void p_sync() {
    for (int i = 0; i < GN; i++)
        for (int j = 0; j < 12; j++) {
            if (j < 8) PXS->d1[i][j] = LN(S(i, 1), 16 + j) & msk(j < 7 ? 64 : 48);
            u64 x = LN(Nm(i), 12 * (i / 64 & 1) + j);
            PXS->nf[i][j] = j % 4 ? x : (x & ~1ULL) | (~x >> 1 & 1);
        }
}
