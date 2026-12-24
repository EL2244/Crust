// circuit.cpp: tables, fill and bit checker of the payment relation (n = 2) with half steps: row i holds files i and i
// + K at even and odd places
#include "builder.h"
#include "cells.h"
u64 TAB[2][256][8];
namespace rows {
constexpr int AR = 12, NBOX = BP * (aW - aX), RB = KS / 64;
static int nbox, nand;
static u8 SEL[NBOX];
static Cell bx(int k, int s = 0) { return {HB, aX + k / BP, 2 * (k % BP), s}; }
static void box(int k) {
    Cell c = bx(k), d = bx(k, 3);
    u64 A[25] = {}, m = -(u64)SEL[k];
    for (int l = 0; l < 17; l++) A[l] = LN(c, l);
    for (int l = 0; l < 8; l++) LN(d, l) = A[l] ^ (m & (A[l] ^ A[8 + l]));
    half(A, HB, c.a, c.i + 1, m << 63);
    for (int l = 0; l < 8; l++) LN(c, 17 + l) = A[l];
}
static int nb() {
    if (nbox == NBOX) DIE("boxes") return nbox++;
}
static void run(int k) {
    PG.push_back([k] { box(k); });
}
struct Al {
    Cell c;
    int u, r;
};
static Cell arow(int r) {
    if (r >= 24) DIE("and rows") int k = r % AR;
    return {HB, aA + r / AR, k < 8 ? 1 + k / 4 * 2 : k - 8 & 2, k < 8 ? k % 4 : k % 2 * 3};
}
static Al al(int n) {
    if ((nand & 7) + n > 8) nand = (nand + 7) & ~7;
    int r = nand >> 3;
    Al a = {arow(r), nand & 7, r};
    nand += n;
    return a;
}
static u8 AUSE[64][8];
static void mul(Al g, int n) {
    for (int j = 0; j < n; j++) AUSE[g.r][g.u + j] = 1;
    PG.push_back([g, n] {
        for (int j = g.u; j < g.u + n; j++) LN(g.c, 16 + j) = LN(g.c, j) & LN(g.c, 8 + j);
    });
}
static void cpw(const char *f, Cell d, int l, Cell s, int m, int n) {
    for (int t = 0; t < n; t++) Q(f).w(d, l + 2 * t).is().w(s, m + 2 * t).def();
}
static void zw(Cell d, int l, int n) {
    for (int t = 0; t < n; t++) Q("zero fill").w(d, l + 2 * t).is().def();
}
static void pw(const char *f, Cell d, int l, int i, int n, int port = 0) {
    for (int t = 0; t < n; t++) {
        Q q(f);
        q.w(d, l + 2 * t).is();
        if (port)
            q.port(i + t);
        else
            q.pub(i + t);
        q.def();
    }
}
static void tag(Cell d, int t, u64 w, const char *f = "tag") { Q(f).w(d, 16, 1).is().k(PAD(t, w)).def(); }
static void vtag(Cell d) { Q("value range").a(d, CP(1075, 51, 13)).is().k(PAD(7, 0)).def(); }
static void set(Cell d, int p, int n, size_t o, const char *nm) {
    wfree(d, p, n, nm);
    PG.push_back([=] {
        const u64 *s = (const u64 *)((const u8 *)W_ + o);
        for (int j = 0; j < n; j += 64) {
            int m = std::min(64, n - j);
            xorb(&LN(d, 0), 64, p + j, m, s[j / 64] & msk(m));
        }
    });
}
static void gate(Al g, int n, Cell re, int neg, const char *z) {
    for (int t = 0; t < n; t += 2) {
        int m = std::min(2, n - t);
        Q("real bit").w(g.c, g.u + t, m).is().a(re, BC(512, 0, 64 * m)).k(-(u64)neg).def();
    }
    mul(g, n);
    if (z)
        for (int t = 0; t < n; t += 2) Q(z).w(g.c, 16 + g.u + t, std::min(2, n - t)).end();
}
typedef std::function<void(Q &)> Op;
// the sum on bits 0..n-1
static Op add(Op x, Op y, const char *f = "adder in", int n = 64, int d = 0) {
    Al g = al(1);
    Piece p = PRE(1024 + 64 * g.u, 0, 64);
    u32 e[2];
    for (int k = 0; k < 2; k++) {
        Q q(f);
        q.w(g.c, 8 * k + g.u, 1).a(g.c, p).is();
        (k ? y : x)(q);
        q.end();
        e[k] = q.e;
    }
    u32 a = e[0], b = e[1];
    PG.push_back([=] {
        u64 x = ev(a, 1, 0), y = ev(b, 1, 0), c = (x + y) ^ x ^ y;
        LN(g.c, g.u) = x ^ c;
        LN(g.c, 8 + g.u) = y ^ c;
    });
    mul(g, 1);
    return
        [=](Q &q) { q.a(g.c, CP(64 * g.u, d, n)).a(g.c, CP(512 + 64 * g.u, d, n)).a(g.c, PRE(1024 + 64 * g.u, d, n)); };
}
static Op num(Cell c, int p, int n) {
    return [=](Q &q) { q.a(c, CP(p, 0, n)); };
}
static Op pb(int i) {
    return [=](Q &q) { q.pub(i); };
}
static void same(const char *f, Op a, Op b) {
    Q q(f);
    a(q);
    q.is();
    b(q);
    q.end();
}
#define OW(f) offsetof(Wit, f)
#define OI(f) (o + offsetof(Inp, f))
constexpr int CO = 17; // first Out lane of the call cm
static void cw(const char *f, Cell d, int l, Cell cm, int b = 0) {
    for (int t = 0; t < 4; t++) {
        Q q(f);
        int p = 128 * t, n = std::min(128, BO - p), e = std::max(0, BO + b - p);
        if (!b)
            q.w(d, l + 2 * t);
        else {
            if (n > 0) q.a(d, CP(p, 0, n));
            if (e < 128) q.a(d, CP(p + e, e, 128 - e));
        }
        q.is();
        if (n > 0) q.a(cm, CP(64 * CO + p, 0, n));
        q.k(0, (u64)(t > 2) << 60).def();
    }
}
static Al HK_[2][2], HBt, HP;
static Cell YB[NI_], PB0[NI_], VO[NI_];
static Cell SM_[2], DP, PE;
#include "reads.h"
static Q &lmul(Q &q, Cell c, int l, int k) {
    for (int i = 0; i < 4; i++) q.a(c, {u16(64 * (l + (i & 1))), u16(64 * (i / 2)), 64, u16(pMUL + k + i)});
    return q;
}
#include "aes_rows.h"
static void cell() {
    int vk = nb(), kp = nb(), kd = nb();
    Cell v = bx(vk), y = bx(vk, 3), x = bx(kp);
    PE = bx(kd, 3);
    set(y, 512, 384, OW(vk), "vk");
    Q("alg").w(v, 0, 1).is().k(1).def();
    cpw("seat key", v, 1, y, 8, 3);
    Q("zero fill").w(v, 7, 1).is().def();
    zw(v, 8, 4);
    tag(v, 1, 56);
    run(vk);
    aes(y);
    cpw("key link", x, 0, v, 17, 4);
    set(x, 512, 512, OW(uw), "upgrade word");
    tag(x, 2, 0);
    run(kp);
    set(PE, 512, 16, OW(pe), "place");
    {
        Q q("place bits");
        q.a(PE, CP(528, 0, 5)).is();
        for (int j = 0; j < 80; j++)
            if ((j % 16 | 16) >> j / 16 & 1) q.a(PE, CP(512 + j % 16, j / 16, 1));
        q.def();
    }
    set(bx(kd), 0, 1024, OW(po), "rt', hv");
    set(bx(kd), 1025, 15, OW(pt), "tm");
    Q("policy tag").a(bx(kd), CP(1024, 0, 1)).a(bx(kd), CP(1040, 16, 48)).is().k(PAD(31, 1ULL << 40 | 1)).def();
    run(kd);
    for (int j = 0; j < 5; j++) {
        Al g = al(8);
        int n = j < 4 ? nb() : kd;
        Cell c = bx(n), d = bx(n, 3 * (j < 4));
        int o = 8 * (j < 4);
        if (o) set(d, 512, 512, OW(ps) + 64 * j, "seat path");
        for (int t = 0; t < 8; t += 2)
            Q("seat side").w(g.c, t).is().a(PE, BC(528 + j, 0, 128)).def(),
                Q("seat pair").w(g.c, 8 + t).is().w(x, 17 + t).w(d, o + t).def();
        mul(g, 8);
        for (int t = 0; t < 8; t += 2)
            if (o)
                Q("seat in").w(c, t).is().w(x, 17 + t).w(g.c, 16 + t).def(),
                    Q("seat in").w(c, 8 + t).is().w(d, 8 + t).w(g.c, 16 + t).def();
            else
                Q("seat root").w(g.c, 16 + t).end();
        if (o) tag(c, 31, 2ULL << 40 | j + 1, "seat tag"), run(n);
        x = c;
    }
    Al rc[NI_];
    Op vin[NI_], vo[NI_];
    for (int i = 0; i < NI_; i++) {
        size_t o = OW(in) + i * sizeof(Inp);
        int k[9];
        Cell c[9];
        enum { ak, nk, pk, ow, cm, k1, k2, y0, y1 };
        for (int j = 0; j < 9; j++) c[j] = bx(k[j] = nb());
        Cell re = bx(k[y0], 3);
        set(re, 512, 1, OI(re), "real");
        YB[i] = c[y0];
        set(c[ak], 0, 256, OI(bl), "bl");
        zw(c[ak], 4, 2);
        cpw("account", c[ak], 8, bx(kd), 17, 4);
        tag(c[ak], 3, 0);
        run(k[ak]);
        vin[i] = num(c[cm], 1024, 51);
        set(c[nk], 0, 256, OI(nk), "nk");
        zw(c[nk], 4, 2);
        pw("pid", c[nk], 8, uPID, 2);
        zw(c[nk], 12, 2);
        tag(c[nk], 4, 0);
        run(k[nk]);
        cpw("key link", c[pk], 0, c[ak], 17, 4);
        cpw("key link", c[pk], 8, c[nk], 17, 4);
        tag(c[pk], 5, 0);
        run(k[pk]);
        set(c[ow], 0, 256, OI(rcm), "rcm");
        zw(c[ow], 4, 2);
        cpw("key link", c[ow], 8, c[pk], 17, 4);
        tag(c[ow], 6, 0);
        run(k[ow]);
        cpw("key link", c[cm], 0, c[ow], 17, 4);
        set(c[cm], 512, 256, OI(a0), "maker a");
        set(c[cm], 768, 8, OI(j), "maker j");
        Q("pid").a(c[cm], CP(776, 8, 120)).is().pub(uPB).def();
        pw("pid", c[cm], 14, uPB + 1, 1);
        set(c[cm], 1024, 51, OI(v), "v");
        vtag(c[cm]);
        run(k[cm]);
        for (int j = 0; j < 2; j++) {
            cpw("kx key", c[k1 + j], 0, c[j ? ow : nk], 0, 2);
            zw(c[k1 + j], 4, 2);
            cw("kx note", c[k1 + j], 8, c[cm]);
            tag(c[k1 + j], 8 + j, 0);
            run(k[k1 + j]);
        }
        rc[i] = al(8);
        cw("c word", rc[i].c, 8, c[cm]);
        gate(rc[i], 8, re, 0, 0);
        wfree(c[y0], 0, 256, "kx or s");
        {
            Cell a = c[k1], b = c[k2], y = c[y0];
            PG.push_back([=] {
                for (int l = 0; l < 4; l++)
                    LN(y, l) = (W_->in[i].re & 3) == 1 ? LN(a, 17 + l) ^ LN(b, 17 + l) : W_->in[i].s[l];
            });
        }
        pw("pid", c[y0], 4, uPID, 2);
        cpw("y note", c[y0], 8, rc[i].c, 16, 4);
        cpw("y1 words", c[y1], 0, c[y0], 0, 8);
        for (int d = 0; d < 2; d++) {
            Q("y era, tag").w(c[y0 + d], 16, 1).is().pub(uE + d).k(PAD(11, 0)).a(re, CP(512, 51, 1)).def();
            run(k[y0 + d]);
            for (int t = 0; t < 4; t++) {
                Q q(d ? "port y1" : "port y0");
                q.a(c[y0 + d], LL(17 + 2 * t, 0, 2), d);
                q.dport(tY1 * d + 4 * i + t);
            }
        }
        Al g = al(4);
        for (int t = 0; t < 4; t += 2)
            Q("kx gate in").w(g.c, 8 + g.u + t).is().w(c[y0], t).w(c[k1], 17 + t).w(c[k2], 17 + t).def();
        gate(g, 4, re, 0, "kx gate");
        Cell pv = c[cm];
        for (int j = 0; j < ND_; j++) {
            int b = nb();
            Cell x = bx(b), d = bx(b, 3);
            if (j)
                cpw("path link", d, 0, pv, 17, 4);
            else {
                PB0[i] = d;
                cw("leaf", d, 0, pv, 12);
                set(d, BO, 12, OI(b), "birth");
            }
            wfree(x, 0, 1024, "path pair");
            PG.push_back([=] {
                int s = SEL[b] = W_->in[i].dir >> j & 1;
                for (int l = 0; l < 8; l++) LN(x, 8 * s + l) = LN(d, l), LN(x, 8 - 8 * s + l) = W_->in[i].sib[j][l];
            });
            tag(x, 23, j + 1, "path tag");
            run(b);
            pv = x;
        }
        g = al(8);
        for (int t = 0; t < 4; t++) Q("root gate in").w(g.c, 8 + 2 * t).is().w(pv, 17 + 2 * t).pub(uRT + t).def();
        gate(g, 8, re, 0, "root gate");
        g = al(1);
        {
            Q q("dummy v in");
            q.w(g.c, 8 + g.u, 1).is();
            vin[i](q);
            q.def();
        }
        gate(g, 1, re, 1, "dummy v");
    }
    for (int j = 0; j < NI_; j++) {
        int k = nb();
        Cell c = VO[j] = bx(k);
        vo[j] = num(c, 1024, 51);
        set(c, 0, 512, OW(ka) + 64 * j, "ow out");
        pw("out a", c, 8, uA, 2);
        Q("out j, pid").w(c, 12).is().pub(uPB).k(j).def();
        pw("out j, pid", c, 14, uPB + 1, 1);
        set(c, 1024, 51, OW(vo) + 8 * j, "v out");
        vtag(c);
        run(k);
        for (int t = 0; 128 * t < BO; t++)
            Q("out cm").a(c, CP(1088 + 128 * t, 0, std::min(128, BO - 128 * t))).pub(uCM + 4 * j + t).end();
    }
    int k = nb();
    Cell f = bx(k), d = bx(k, 3), pv = f;
    {
        Al g = al(8);
        for (int t = 0; t < 8; t += 2) Q("first bit").w(g.c, t).is().pub(uG0).def();
        cpw("plan change in", g.c, 8, VO[0], 0, 4);
        mul(g, 8);
        cpw("plan change", f, 0, g.c, 16, 4);
    }
    set(f, 512, 51, OW(w), "w");
    set(f, 576, 56, OW(cap), "cap");
    set(f, 640, 56, OW(lmax), "lmax");
    Q("plan range").a(f, CP(563, 51, 13)).a(f, CP(632, 120, 8)).is().def();
    Q("plan range").a(f, CP(696, 56, 72)).is().def();
    zw(f, 12, 2);
    tag(f, 15, 0);
    run(k);
    for (int j = 0; j <= NI_; j++) {
        Cell c = bx(k = nb());
        cpw("plan link", c, 0, pv, 17, 4);
        if (j)
            cpw("plan input", c, 8, rc[j - 1].c, 16, 4);
        else
            pw("plan id", c, 8, uID, 4);
        tag(c, j ? 14 : 15, j ? j : 1);
        run(k);
        pv = c;
    }
    {
        Cell c = bx(k = nb());
        set(c, 0, 256, OW(th), "th");
        {
            int j = nb();
            Cell b = SM_[1] = bx(j);
            set(*SM_ = c, 256, 64, OW(sm), "sm");
            set(b, 0, 352, OW(tp), "th', sm', acc'");
            for (int t = 0; t < 2; t++) {
                int n = nb();
                Cell x = bx(n);
                if (t)
                    set(DP = x, 0, 512, OW(dp), "D'");
                else
                    cpw("plan link", x, 0, pv, 17, 4), pv = x;
                cpw("plan file", x, 8, bx(kd), 17, 4);
                tag(x, 14, 3);
                run(n);
            }
            cpw("ring link", b, 8, DP, 17, 4);
            for (Cell x : SM_) Q("zero fill").a(x, CP(352, 0, 32)).is().def(), zw(x, 6, 1);
            Al g = al(3);
            int p = 1024 + 64 * g.u;
            for (int u = 0; u < 3; u++, g.u++) {
                Q q(u > 1 ? "end in" : u ? "seat step in" : "start in");
                q.w(g.c, g.u, 1).w(g.c, 8 + g.u, 1, 1).is();
                auto st = [&](Q &q, int o, int d, int n) {
                    q.a(b, CP(320 + o, d, n)).a(g.c, CP(p + o, d, n));
                }; // st: bits of (acc0, rem0)
                if (!u)
                    q.pub(uG2).a(b, CP(320, 64, 32)).a(bx(kd), CP(1024, 80, 16));
                else if (u < 2)
                    q.a(PE, CP(512, 0, 16)).a(PE, CP(512, 16, 16)).a(PE, BC(532, 32, 16)).a(PE, PRE(512, 64, 16)),
                        st(q, 0, 80, 32), st(q, 17, 96, 15);
                else {
                    Q s("seat state");
                    s.a(c, CP(320, 0, 32)).is().a(PE, CP(512, 0, 16)).a(g.c, CP(p + 96, 16, 16));
                    st(s, 0, 0, 32);
                    s.def();
                    q.pub(uG1).a(b, CP(336, 64, 16)).a(PE, CP(532, 80, 1));
                }
                q.def();
                mul(g, 1);
            }
            Q("one place").a(g.c, CP(p + 64, 0, 16)).end();
            Q("new place").a(g.c, CP(p + 80, 0, 16)).end();
            Q("quorum").a(g.c, CP(p + 128, 0, 16)).end();
            Q("seat live").a(g.c, CP(p + 144, 0, 1)).end();
            Q("ring tag").w(b, 16, 1).is().k(PAD(13, 0)).pub(uN1).def();
            run(j);
            for (int t = 0; t < 4; t++) Q("port B'").w(b, 17 + 2 * t).dport(tB + 4 + t);
        }
        cpw("plan link", c, 8, pv, 17, 4);
        Q("plan tag").w(c, 16, 1).is().k(PAD(13, 0)).pub(uN0).def();
        run(k);
        for (int t = 0; t < 4; t++) {
            Q q("port B");
            q.w(c, 17 + 2 * t);
            q.dport(tB + t);
        }
    }
    Op w = num(f, 512, 51), cap = num(f, 576, 56), lm = num(f, 640, 56);
    for (int j = 0; j < 3; j++) wfree(d, 512 + 64 * j, 56, "slack");
    PG.push_back([=] {
        u64 x[3] = {LN(f, 9) - S_->fee, LN(f, 8) - LN(f, 9), LN(f, 10) - S_->l};
        for (int j = 0; j < 3; j++) LN(d, 8 + j) = x[j] & msk(56);
    });
    Op s = add(add(vin[0], vin[1]), pb(uVN)), t = add(add(vo[1], w), pb(uVP));
    for (int j = 2; j < NI_; j++) s = add(s, vin[j]), t = add(t, vo[j]);
    s = add(s, num(SM_[1], 256, 64)), t = add(t, num(*SM_, 256, 64));
    same("balance", s, t);
    same("change value", add(vo[0], pb(uFEE)), w);
    same("fee <= cap", add(pb(uFEE), num(d, 512, 56)), cap);
    same("cap <= w", add(cap, num(d, 576, 56)), w);
    same("l <= lmax", add(pb(uL), num(d, 640, 56)), lm);
    {
        set(d, 832, 1, OW(in[0].pad), "sw");
        set(d, 833, 1, OW(in[1].pad), "far");
        auto sel = [&](Q &q, int c, int o, int n) -> Q & {
            q.a(d, BC(832, o, n));
            if (c) q.a(d, BC(833, o, n));
            return q;
        };
        for (int c = 0; c < 2; c++)
            for (int u = 0; u < 2; u++) {
                Al g = HK_[c][u] = al(8);
                for (int t = 0; t < 8; t += 2) {
                    {
                        Q q("key bit");
                        sel(q.w(g.c, t).is(), c, 0, 128).def();
                    }
                    Q("key sum").w(g.c, 8 + t).is().w(YB[0], 8 * u + t).w(YB[1], 8 * u + t).def();
                }
                mul(g, 8);
            }
        Al g = HBt = al(4);
        for (int t = 0; t < 4; t++) {
            Q q("birth bit");
            q.w(g.c, g.u + t, 1).is();
            if (t < 2)
                sel(q, t, 0, 64);
            else
                q.a(d, BC(833, 0, 64));
            q.def();
            Q r("birth sum");
            r.w(g.c, 8 + g.u + t, 1).is();
            if (t < 2)
                r.a(PB0[0], CP(BO, 0, 12)).a(PB0[1], CP(BO, 0, 12));
            else
                r.pub(uL0 + t - 2);
            r.def();
        }
        mul(g, 4);
        HP = al(RB);
        for (int t = 0; t < RB; t++) {
            Q("lap word").w(HP.c, HP.u + t, 1).is().pub(uPI + t).def();
            Q("lap near").w(HP.c, 8 + HP.u + t, 1).is().a(d, BC(833, 0, 64)).k(~0ULL).def();
        }
        mul(HP, RB);
        for (int j = 0; j < 2; j++) {
            wfree(d, 704 + 64 * j, 12, "slack");
            Cell b = PB0[j];
            Op th = [=](Q &q) { q.pub(uL0).w(g.c, 16 + g.u + 2 + j, 1); },
               be = [=](Q &q) { q.a(b, CP(BO, 0, 12)).w(g.c, 16 + g.u, 1); };
            PG.push_back([=] {
                u64 x = (getb(&LN(b, 0), BO, 12) ^ LN(g.c, 16 + g.u)) - (PUB[uL0][0] ^ LN(g.c, 18 + g.u + j));
                LN(d, 11 + j) = x & 4095;
            });
            same(j ? "other fits" : "served fits", add(th, num(d, 704 + 64 * j, 12)), be);
        }
    }
    for (int b = nbox; b < NBOX; b++) wfree(bx(b), 0, 1088, "idle"), run(b);
    for (int r = 0; r < 24; r++)
        for (int u = 0; u < 8; u++)
            if (!AUSE[r][u])
                for (int j = 0; j < 2; j++) wfree(arow(r), 512 * j + 64 * u, 64, "idle");
    rcross();
}
static void classes() {
    int c = cX;
    for (int i = 1; i < 2 * BP; i += 2) {
        inner(c, i);
        entry(c, i, "box in", "box in", "box cap");
        Lo(c, i - 1, 0, i, 10, {LL(0, 0, 8)}, "box in");
        Lo(c, i - 1, 0, i, 11, {LL(8, 0, 8)}, "box in");
        Lo(c, i - 1, 0, i, 12, {LL(16, 0, 1)}, "box cap");
        out8(c, i, i, 13, "box out");
        Lo(c, i - 1, 0, i, 13, {LL(17, 0, 8)}, "box out");
        Tm(c, i, 0, yIa, i, 14, 0, "box mux");
        Tm(c, i, 0, yMX, i, 14, 0, "box mux");
        Lo(c, i - 1, 3, i, 14, {LL(0, 0, 8)}, "box mux");
    }
    for (int r = 0; r < AR; r++) androw(cC, arow(r).i, arow(r).s, "cell and");
    for (int r = 0; r < 20; r++) {
        Cell a = ar(r / 2);
        Tm(cF, a.i, a.s, 26 + r % 2, a.i, 2 * a.s + r % 2, 0, r & 1 ? "gate xyy" : "gate xxy");
    }
    rclass();
}
AI void cmp(const V *x, const V *y, int n, u64 (*r)[64], int a) {
    V c = bc(0);
    for (int i = 0; i < n; i++) {
        V d = x[i] - y[i] - c, b = x[i] ^ y[i] ^ d, p = ~x[i] ^ b, q = y[i] ^ b;
        c = _mm512_srli_epi64(_mm512_ternarylogic_epi64(x[i], y[i], d, 0x8e), 63);
        *(V *)&r[i][a] = p;
        *(V *)&r[8 + i][a] = q;
        *(V *)&r[16 + i][a] = p & q;
    }
}
static const u8 UM[53] = {255, 255, 255, 1,   255, 255, 255, 1,   255,           255, 255,           1,   255, 255, 1,
                          3,   12,  240, 255, 1,   254, 1,   255, (1 << EL) - 1, 7,   (1 << EL) - 1, 255, 255, 31,  15,
                          15,  255, 255, 15,  15,  31,  255, 15,  255,           255, 255,           3,   15,  31,  31,
                          31,  31,  31,  31,  31,  31,  255, 255};
static short FT[8][32][16][8];
static std::vector<int> TL[8][32][4], LLc[8], LDK[8], LPh[BETA];
static void syms(int h, int i, int s, int a, u64 m, V (*y)[8]) {
    auto &g = RW[GR(h, i, s)];
    V x[26], A[25], B[25];
    for (int l = 0; l < 26; l++) x[l] = *(V *)&g[l][a];
    if (m & 0x1807ff0) {
        chv(x, B);
        for (int l = 0; l < 25; l++) y[yX + l / 8][l & 7] = B[l];
        if (m & 0x1807f00) {
            linv(B, A);
            for (int l = 0; l < 25; l++) y[yIa + l / 8][l & 7] = A[l];
            V s1 = _mm512_srai_epi64(x[25], 63), s2 = _mm512_srai_epi64(x[25] + x[25], 63);
            for (int u = 0; u < 8; u++) y[yMX][u] = s1 & (A[u] ^ A[8 + u]), y[yM2][u] = s2 & (A[u] ^ A[4 + u]);
            y[yQ][0] = s1 & s2;
        }
    }
    if (m & 0x23f800f) {
        const u64 *rc = RC + rcix(h, i, s, 0);
        for (int l = 0; l < 25; l++) A[l] = x[l];
        A[0] ^= bc(rc[0]);
        rd8(A);
        A[0] ^= bc(rc[1]);
        rd8(A);
        A[0] ^= bc(rc[2]);
        for (int l = 0; l < 25; l++)
            y[l < 2 ? yOa : l < 4 ? yOb : l < 8 ? yOc : l < 16 ? yOd : l < 17 ? yOe : l < 24 ? yOf : yOg][l & 7] = A[l];
        if (m & 15) {
            lin(A, B);
            for (int l = 0; l < 25; l++) y[yLF + l / 8][l & 7] = B[l];
        }
    }
    if (m >> 26)
        for (int g = 0; g < 2; g++) {
            V *a = x + 8 * g, *b = x + 8 - 8 * g, q[8], r[15];
            for (V &t : q) t = bc(0);
            for (V &t : r) t = bc(0);
            for (int i = 0; i < 64; i++)
                if (SQ_[i / 8] >> i % 8 & 1) q[i % 8] ^= a[i / 8];
            for (int i = 0; i < 64; i++) r[i / 8 + i % 8] ^= q[i / 8] & b[i % 8];
            for (int i = 14; i > 7; i--)
                for (int d : {0, 1, 3, 4}) r[i - 8 + d] ^= r[i];
            for (int u = 0; u < 8; u++) y[26 + g][u] = r[u] ^ a[u];
        }
    if (m >> yAN & 1)
        for (int u = 0; u < 8; u++) y[yAN][u] = x[u] & x[8 + u];
}
static int chk8(int h, int a, int *cnt) {
    static thread_local V E[32][16][8], y[NSY][8];
    memset(E, 0, sizeof E);
    __mmask8 cm[8] = {};
    for (int u = 0; u < 8; u++) cm[CI.cls[h][a + u]] |= 1 << u;
    for (int i = 0; i < 32; i++)
        for (int s = 0; s < 4; s++) {
            u64 m = 0;
            for (int c = 0; c < 8; c++)
                if (cm[c])
                    for (int k : TL[c][i][s]) m |= 1ULL << CI.T[k].y;
            if (!m) continue;
            syms(h, i, s, a, m, y);
            for (int c = 0; c < 8; c++)
                if (cm[c])
                    for (int k : TL[c][i][s]) {
                        Term &t = CI.T[k];
                        V *e = E[t.to][t.pl] + t.sh;
                        for (int u = 0; u < 8; u++)
                            if (UM[t.y] >> u & 1) e[u] = _mm512_mask_xor_epi64(e[u], cm[c], e[u], y[t.y][u]);
                    }
        }
    for (int u = 0; u < 8; u++) {
        int c = CI.cls[h][a + u];
        for (int k : LLc[c]) {
            Loc &l = CI.L[k];
            app(CI.lp[l.pat], &RW[GR(h, l.i, l.s)][0][a + u], (u64 *)E[l.to][l.pl] + u, 8);
        }
        for (int k : LDK[c])
            for (int j = 0; j < 8; j++) E[CI.C[k].to][CI.C[k].pl][j][u] ^= CI.C[k].w[j];
    }
    for (int k : LPh[h]) {
        LocP &p = CI.P[k];
        if (p.a >> 3 == a >> 3 && getb(&RW[GR(h, p.i, p.s)][0][p.a], p.bit, 1)) {
            u64 o[8];
            pword(S_, p.f, o);
            for (int j = 0; j < 8; j++) E[p.to][p.pl][j][p.a & 7] ^= o[j];
        }
    }
    int n = 0;
    V *e = (V *)E;
    for (int k = 0; k < 4096; k++) {
        __mmask8 m = _mm512_test_epi64_mask(e[k], e[k]);
        if (m)
            for (int u = 0; u < 8; u++)
                if (m >> u & 1) {
                    int f = ((short *)FT[CI.cls[h][a + u]])[k];
                    if (f != DELF) n++, cnt[f] = 1;
                }
    }
    return n;
}
static void own(int c, int to, int pl, int u, int f) {
    if (to > 31 || pl > 15 || u > 7) DIE("address range") short &x = FT[c][to][pl][u];
    if (x >= 0 && x != f) DIE("two families: %s, %s", CI.fam[x], CI.fam[f]) x = f;
}
static void tpat(const Pat &P, int w, int c, int i) {
    if (CALL[c][i]) DIE("linear read of a call row")
    for (auto &p : P)
        if (!p.len || p.dst + p.len > w || p.src + (p.mode == pBC ? 1 : p.len) > 1600 || p.mode == 3 ||
            p.mode >= pMUL && (w > 128 || p.mode > pMUL + 63 || p.len != 64 || (p.src | p.dst) & 63))
            DIE("piece range")
}
}
using namespace rows;
void pubs(const Stm *s, u64 (*w)[2]) {
    memset(w, 0, 16 * NPUB);
    memcpy(w[uPID], s->pid, 31);
    memcpy((u8 *)w[uPB] + 1, s->pid, 31);
    memcpy(w[uA], s->al, 32);
    w[uN0][0] = rnum(s, 0);
    w[uN1][0] = rnum(s, 1);
    w[uG1][0] = 65535 * (s->pad < 4096) | (s->pad >> 12 >= *s->sl) << 16;
    w[uG2][0] = s->pad < 4096 ? ~0u : 0;
    w[uG0][0] = w[uG0][1] = -(u64)(s->pad < 4096);
    memcpy(w[uID], s->idw, 64);
    for (int j = 0; j < NI_; j++) memcpy(w[uCM + 4 * j], s->cm[j], OM);
    memcpy(w[uRT], s->rt, 64);
    w[uL0][0] = s->e > KS ? s->e - KS : 0;
    w[uL1][0] = w[uL0][0] ^ s->e;
    for (u32 i = 0; i < w[uL0][0] && i < KS; i++) w[uPI + i / 64][0] |= 1ULL << i % 64;
    w[uE][0] = s->e;
    w[uE1][0] = s->e + 1;
    w[uFEE][0] = s->fee;
    w[uL][0] = s->l;
    w[uVP][0] = s->vpos;
    w[uVN][0] = s->vneg;
}
void circ_init(const u64 *mu) {
    {
        memcpy(CI.mu, mu, 144);
        for (int i = 0; i < 36 * 64; i++) {
            int k = i / 64;
            u64 x = 1ULL << i % 64, p = rows::tm(mu[k / 4 * 2], x), q = rows::tm(mu[k / 4 * 2 + 1], x);
            CI.MT[k][i % 64] = k % 4 > 2 ? p ^ rows::tm(q, 1ULL << 32) : k % 4 ? q : p;
        }
    }
    static_assert(BETA <= 31 && KS % 64 == 0 && sizeof(Ports) == 16 * NPW, "");
    size_t n = (size_t)NGR * 26 * 512 + (4 << 20);
    u8 *p = (u8 *)mmap(0, n, 3, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    p = (u8 *)(((u64)p + (2 << 20) - 1) & ~(u64)((2 << 20) - 1));
    madvise(p, n - (2 << 20), MADV_HUGEPAGE);
    RW = (u64(*)[26][64])p;
    {
        u64 a[16], d[16];
        memset(d, 255, 128);
        memcpy(a, d, 128);
        memset(a, 0, 32);
        hh(a, PAD(24, 0), a);
        hh(d, PAD(24, 0), d);
        for (int j = 1; j <= FL_; j++) {
            memcpy(a + 8, d, 64);
            memcpy(d + 8, d, 64);
            hh(a, PAD(25, j), a);
            hh(d, PAD(25, j), d);
        }
        memcpy(CI.Rs, d, 64), CI.Rs[9] = 1, memcpy(CI.Rs + 10, a, 64);
    }
    pool = 64 * (SIGROWS + 9 * NI_ * RB);
    sig_classes();
    classes();
    cell();
    CI.ne = pool;
    CI.npub = NPUB;
    if ((pool + 63) / 64 > 544 || e0.size() != pool)
        DIE("NP") for (u32 e = 0; e < pool; e++) if (CI.efam[e] == 0xffff) DIE("hole") memset(FT, 255, sizeof FT);
    static u8 seen[8][32][4][NSY][32][16];
    for (size_t k = 0; k < CI.T.size(); k++) {
        Term &t = CI.T[k];
        if (UM[t.y] << t.sh > 255 || seen[t.cl][t.i][t.s][t.y][t.to][t.pl]++ ||
            (t.y == yAN || t.y >= yG0) == !!CALL[t.cl][t.i])
            DIE("term %zu", k)
        for (int u = 0; u < 8; u++)
            if (UM[t.y] >> u & 1) own(t.cl, t.to, t.pl, u + t.sh, t.fam);
        TL[t.cl][t.i][t.s].push_back(k);
    }
    for (size_t k = 0; k < CI.L.size(); k++) {
        Loc &l = CI.L[k];
        tpat(CI.lp[l.pat], 512, l.cl, l.i);
        for (auto &p : CI.lp[l.pat])
            for (int u = p.dst >> 6; u <= (p.dst + p.len - 1) >> 6; u++) own(l.cl, l.to, l.pl, u, l.fam);
        LLc[l.cl].push_back(k);
    }
    for (size_t k = 0; k < CI.C.size(); k++) {
        LocC &l = CI.C[k];
        for (int u = 0; u < 8; u++)
            if (l.w[u] && FT[l.cl][l.to][l.pl][u] != l.fam) DIE("constant alone") LDK[l.cl].push_back(k);
    }
    for (size_t k = 0; k < CI.P.size(); k++) LPh[CI.P[k].h].push_back(k);
    for (auto &x : CI.E) tpat(CI.xp[x.pat], 128, CI.cls[x.h][x.a], x.i);
    static u8 os[NGR];
    for (auto &x : CI.O)
        if (x.s & 1 || os[GR(x.h, x.i, x.s)]++) DIE("omega cell")
}
void fill(const Stm *s, const Wit *w, Ports *p) {
    S_ = s;
    W_ = w;
    P_ = p;
    pubs(s, PUB);
    memset(p, 0, sizeof *p);
    for (int h = 0; h < BETA; h++)
        for (int k = 0; k < 4; k++) {
            int i = h == HB ? 0 : 31;
            memset(RW[GR(h, i, k)], 0, (32 - i) * sizeof *RW);
            if (h > HB)
                memset(RW[GR(h, RG_, k)], 0, sizeof *RW),
                    memset(RW[GR(h, RP_ * PR_ - 1, k)], 0, (33 - RP_ * PR_) * sizeof *RW);
        }
    for (auto &f : PG) f();
    for (int h = 0; h < BETA; h++) {
        if (h > HB) reads(h);
        _mm_sfence();
    }
    for (auto &f : PG2) f();
}
int chk(const Stm *s, const Ports *p, std::vector<int> *bad) {
    S_ = s;
    P_ = (Ports *)p;
    pubs(s, PUB);
    static int cnt[256];
    memset(cnt, 0, sizeof cnt);
    int n = 0;
    for (int h = 0; h < BETA; h++)
        for (int a = 0; a < 64; a += 8) n += chk8(h, a, cnt);
    for (u32 e = 0; e < CI.ne; e++)
        if (CI.efam[e] != DELF && ev(e, 0, 0)) n++, cnt[CI.efam[e]]++;
    if (bad) {
        bad->clear();
        for (int f = 0; f < 256; f++)
            if (cnt[f]) bad->push_back(f);
    }
    return n;
}
// chkq: right after fill, only the equations that fill does not define (the tests); same verdict as chk there
int chkq(const Stm *s, const Ports *p) {
    static std::vector<u32> t;
    if (t.empty())
        for (auto x :
             {"root gate", "kx gate", "dummy v", "out cm", "seat live", "one place", "new place", "quorum", "seat root",
              "other fits", "served fits", "balance", "change value", "fee <= cap", "cap <= w", "l <= lmax"})
            for (u32 e = 0, f = fam(x); e < CI.ne; e++)
                if (CI.efam[e] == f) t.push_back(e);
    int n = 0;
    for (u32 e : t) n += !!ev(e, 0, 0);
    static V y[NSY][8];
    for (int h = HB + 1; h < BETA; h++)
        for (int o = 0; o < RP_ * PR_; o += PR_)
            for (int a = 0; a < 64; a++) {
                if (a % 8 == 0) syms(h, o + RG_ - 1, 3, a, 1 << yOa, y);
                auto &g = RW[GR(h, o + RG_, 1)];
                u64 I = RW[GR(h, o + RG_, 0)][22][a], x = I >> DB_;
                const u64 *r = RW[GR(h, o + RG_, 2)][0][a] >> 63 ? s->R[(64 * (h - HB - 1) + a) % KS] : CI.Rs;
                if (r == CI.Rs) x = 0;
                u64 d = (~g[11][a] ^ g[19][a] ^ (&g)[-GR(0, 0, 1)][19][a] |
                         g[7][a] ^ g[23][a] ^ (&g)[-GR(0, 0, 1)][19][a]) >>
                            63 |
                        RW[GR(h, o + 2, 0)][25][a] >> 62 == 3 | x >= TN_ |
                        (r != CI.Rs && (x & 1) != (RW[GR(h, o + RG_, 0)][20][a] / KS & 1));
                for (int l = 0; l < EN_ && !d; l++)
                    d |= (x < r[9] ? r[10 + EN_ * x + l] : CI.Rs[l]) ^ y[l < 2 ? yOa : l < 4 ? yOb : yOc][l][a & 7];
                n += !!d;
            }
    return n;
}
