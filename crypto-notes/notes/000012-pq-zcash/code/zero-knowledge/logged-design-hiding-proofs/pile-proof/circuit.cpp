// circuit.cpp: tables, fill and bit checker of the pile proof
#include "builder.h"
#include "piles.h"
PW_ *PWT;
PX_ *PXS;
u64 TAB[2][256][8];
namespace rows {
enum { uD = 0, uN = 4 * GN, uF = 5 * GN, uS = 9 * GN, uO = 11 * GN, NPX = 15 * GN };
static void in_(int c, int i, const char *a, const char *b, u64 t, const char *f) {
    inner(c, i);
    entry(c, i, a, b, f);
    if (t) Ko(c, i, 12, 0, t, f);
}
static void lw(int c, int g, int s, int l, int i, int pl, const char *f, int n = 8, int d = 0) {
    Lo(c, g, s, i, pl, {LL(l, d, n)}, f);
}
static void carry(int c, int i, const char *a, const char *b, const char *f) {
    if (a) out8(c, i - 1, i, 10, a);
    if (b) Tm(c, i - 1, 3, yOd, i, 11, 0, b);
    Tm(c, i - 1, 3, yOe, i, 12, 0, f);
    Tm(c, i - 1, 3, yOf, i, 12, 0, f);
    Tm(c, i - 1, 3, yOg, i, 9, 3, f);
}
static void swrow(int c, int i, int s) {
    androw(c, i, s, "switch and");
    if (!SW1) Lo(c, i, s, i, 4 + s, {LL(0, 0, 8), BC(0, 0, 512)}, "switch bit");
}
static void classes() {
    int c = 0;
    for (int b = 0; b < 18; b += 9) { // glue b: row 0 y0 y1 k num, row 1 in out d1 nonce, row 2 the link switch
        in_(c, b + 1, 0, "pt y0", 0, "pt state");
        lw(c, b, 0, 0, b + 1, 11, "pt y0");
        in_(c, b + 2, "pt y1", "pt k", 0, "pt state");
        carry(c, b + 2, "pt y1", "pt k", "pt state");
        lw(c, b, 0, 8, b + 2, 10, "pt y1");
        lw(c, b, 0, 16, b + 2, 11, "pt k");
        in_(c, b + 3, "pt in", "pt out", 0, "pt state");
        carry(c, b + 3, "pt in", "pt out", "pt state");
        lw(c, b, 1, 0, b + 3, 10, "pt in");
        lw(c, b, 1, 8, b + 3, 11, "pt out");
        in_(c, b + 4, 0, 0, PT_(9, 0), "pt number");
        carry(c, b + 4, 0, 0, "pt number");
        Lo(c, b, 0, b + 4, 12, {CP(1536, 0, 33)}, "pt number");
        in_(c, b + 5, 0, "first digest", PT_(10, 0), "tag");
        out8(c, b + 4, b + 5, 11, "first digest");
        for (int j = 0; j < 3; j++) {
            int i = b + 6 + j;
            in_(c, i, "climb", 0, PT_(11, (u64)(j + 1) << 32), "climb tag");
            Tm(c, i, 0, yMX, i, 10, 0, "climb");
            out8(c, i - 1, i, 10, "climb");
            Tm(c, i, 0, ySL, i, 9, 5, "place");
            Lo(c, b, 0, i, 9, {BC(1548 + j, 448, 64)}, "place");
        }
        Lo(c, b, 1, b + 8, 12, {CP(1536, 0, 32)}, "climb tag");
        out8(c, b + 8, b + 8, 13, "top out");
        lw(c, b, 1, 16, b + 8, 13, "top out");
        androw(c, b, 2, "link and");
        if (SW1)
            Lo(c, b, 2, b, 6, {CP(1536, 0, 1)}, "link bit"), Lo(c, b, 0, b, 6, {CP(1569, 0, 1)}, "link bit"),
                lw(c, b, 2, 0, b, 7, "link in"), lw(c, b, 1, 0, b, 7, "link in");
        else
            Lo(c, b, 2, b, 6, {LL(0, 0, 8)}, "link bit"), Lo(c, b, 0, b, 6, {BC(1569, 0, 512)}, "link bit");
    }
    for (int u = 0; u < 2; u++) {
        int g = 18 + u,
            i = 20 + 4 * u; // glue g: row 0 ya yb k, row 1 Psi oc nf nf; (18, 2): psi psi, chain in, chain out
        for (int j = 0; j < 2; j++) {
            in_(c, i + j, "name in", "name in", PAD(12, 0), "tag");
            lw(c, g, 0, 8 * j, i + j, 10, "name in");
            out8(c, i + j, i + j, 13, "name out", 2);
            lw(c, g, 1, 16 + 4 * j, i + j, 13, "name out", 4);
        }
        in_(c, i + 2, "pair in", "pair in", PT_(12, 0), "tag");
        lw(c, g, 1, 0, i + 2, 10, "pair in");
        lw(c, g, 1, 8, i + 2, 11, "pair in");
        out8(c, i + 2, i + 2, 13, "pair out");
        lw(c, g, 0, 16, i + 2, 13, "pair out");
        in_(c, i + 3, "psi in", "psi in", PAD(12, 1), "tag");
        lw(c, g, 1, 0, i + 3, 10, "psi in");
        out8(c, i + 3, i + 3, 13, "psi out", 2);
        lw(c, 18, 2, 4 * u, i + 3, 13, "psi out", 4);
    }
    for (int j = 0; j < 3; j++) {
        int i = 28 + j;
        in_(c, i, "port in", "port in", j > 1 ? PT_(13, 0) : 0, "port state");
        if (j) carry(c, i, "port in", "port in", "port state");
        for (int p = 0; p < 2; p++) {
            int w = 2 * j + p;
            lw(c, 18 + w / 3, w % 3 > 1, w % 3 > 1 ? 0 : 8 * (w % 3), i, 10 + p, "port in");
        }
    }
    in_(c, 31, "chain in", "chain in", PT_(14, 0), "tag");
    lw(c, 18, 2, 8, 31, 10, "chain in");
    out8(c, 30, 31, 11, "chain in");
    out8(c, 31, 31, 13, "chain out");
    lw(c, 18, 2, 16, 31, 13, "chain out");
    for (int q = 0; q < QSB; q++) {
        if (ST_ >= QSB) swrow(1, q / QSP, q % QSP);
        if (q < ST_ % QSB) swrow(2, q / QSP, q % QSP);
    }
    for (int h = 0; h < BETA; h++) memset(CI.cls[h], h < B0_ ? 0 : h - B0_ < ST_ / QSB ? 1 : 2, 64);
}
struct Wd {
    Cell c;
    int l;
};
typedef std::vector<Wd> Wr;
struct Sw {
    Cell a, s;
    Wr x, y;
};
static std::vector<Sw> SW_[2];
static std::vector<Wr> OUT_[2];
static Cell S(int i, int s) { return {i / 128, i % 64, 9 * (i / 64 & 1), s}; }
static Cell Kc(int t, int s) { return {t / 128, t / 2 % 64, 18 + (t & 1), s}; }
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
static Wr cat(Wr a, const Wr &b) {
    a.insert(a.end(), b.begin(), b.end());
    return a;
}
static void mk(int n, int W, int t, int j, const Wr &x, const Wr &y, Wr &o0, Wr &o1) {
    int q = n * SN + t * W / 128 + j / 64;
    Sw &s = SW_[n][t * W / 2 + j];
    s = {{B0_ + q / QSB, j % 64, q % QSB / QSP, q % QSP}, {B0_ + q / QSB, j % 64, q % QSB / QSP, 3}, x, y};
    if (SW1) {
        eqw("switch a", j % 64, 8 * q, cat({{s.a, 0}}, x));
        eqw("switch a+b", j % 64, 8 * q + 4, cat({{s.a, 8}}, y));
        o0 = {{s.a, 0}, {s.a, 16}};
        o1 = {{s.a, 8}, {s.a, 16}};
        return;
    }
    Wd a = {s.s, 8 * s.a.s};
    eqw("switch a", j % 64, 8 * q, cat({a}, x));
    eqw("switch a+b", j % 64, 8 * q + 4, cat({{s.a, 8}, a}, y));
    o0 = {a, {s.a, 16}};
    o1 = {a, {s.a, 8}, {s.a, 16}};
}
static std::vector<Wr> net(int n, int W, int d, int o, const std::vector<Wr> &x) {
    int m = x.size();
    std::vector<Wr> r(m), u(m / 2), v(m / 2);
    if (m == 2) {
        mk(n, W, d, o, x[0], x[1], r[0], r[1]);
        return r;
    }
    for (int i = 0; i < m / 2; i++) mk(n, W, d, o + i, x[2 * i], x[2 * i + 1], u[i], v[i]);
    u = net(n, W, d + 1, o, u);
    v = net(n, W, d + 1, o + m / 4, v);
    int e = 2 * __builtin_ctz(W) - 2 - d;
    for (int i = 0; i < m / 2; i++) mk(n, W, e, o + i, u[i], v[i], r[2 * i], r[2 * i + 1]);
    return r;
}
static void cross() {
    for (int n = 0; n < 2; n++) {
        int W = GN << !n;
        SW_[n].resize((2 * __builtin_ctz(W) - 1) * W / 2);
        std::vector<Wr> x(W);
        for (int i = 0; i < W; i++) x[i] = {n ? Wd{S(i, 0), 16} : Wd{S(i / 2, 0), 8 * (i & 1)}};
        OUT_[n] = net(n, W, 0, 0, x);
    }
    rowe = 8 * ST_;
    for (int i0 = 0; i0 < GN; i0 += 64, rowe += 13)
        for (int i = i0; i < i0 + 64; i++) {
            int a = i % 64, p = (i + GN - 1) % GN;
            for (int t = 0; t < 4; t++)
                Q("d1", 64 * (rowe + t) + a)
                    .a(S(i, 1), CP(1024 + 128 * t, 0, t < 3 ? 128 : 112))
                    .pub(uD + 4 * i + t)
                    .end();
            Q("number", 64 * (rowe + 4) + a).a(S(i, 0), CP(1536, 0, 34)).pub(uN + i).end();
            eqw("link carry", a, rowe + 5,
                SW1 ? Wr{{S(i, 2), 8}, {S(p, 2), 8}, {S(p, 2), 16}}
                    : Wr{{S(i, 2), 8}, {S(i, 1), 0}, {S(p, 2), 8}, {S(p, 2), 16}, {S(p, 1), 0}});
            eqw("link", a, rowe + 9, {{S(p, 1), 8}, {S(i, 1), 0}, {S(i, 2), 16}});
        }
    for (int t0 = 0; t0 < GN; t0 += 128)
        for (int u = 0; u < 2; u++, rowe += 22)
            for (int a = 0; a < 64; a++) {
                int t = t0 + 2 * a + u;
                for (int j = 0; j < 2; j++)
                    eqw("name wire", a, rowe + 4 * j, cat({{Kc(t, 0), 8 * j}}, OUT_[0][2 * t + j]));
                eqw("pair wire", a, rowe + 8, cat({{Kc(t, 0), 16}}, OUT_[1][t]));
                eqw("oc", a, rowe + 12, {{Kc(t, 1), 8}}, uO + 4 * t);
                for (int j = 0; j < 6; j++) {
                    int p = j < 4 ? 1024 + 128 * j : 256 * u + 128 * (j & 1), z = ~j & 1;
                    Cell c = j < 4 ? Kc(t, 1) : Kc(t & ~1, 2);
                    Q q(j < 4 ? "nf" : "psi", 64 * (rowe + 16 + j) + a);
                    q.a(c, CP(p + z, z, 128 - z));
                    if (z) q.a(c, CP(p + 1, 0, 1)).k(1); // bit 0 of a name is the complement of bit 1
                    q.pub(j < 4 ? uF + 4 * t + j : uS + 2 * t + j - 4).end();
                }
            }
    for (int j0 = 0; j0 < GN / 2; j0 += 64, rowe += 4)
        for (int j = j0; j < j0 + 64; j++)
            eqw("chain", j % 64, rowe, j ? Wr{{Kc(2 * j, 2), 8}, {Kc(2 * j - 2, 2), 16}} : Wr{{Kc(0, 2), 8}});
    for (int t = 0; t < 4; t++) Q("port", 64 * rowe + t).w(Kc(GN - 2, 2), 16 + 2 * t).port(tB + t).end();
    pool = 64 * rowe + 4;
}
static void route(std::vector<u8> &c, int W, int d, int o, const std::vector<u32> &p) {
    int m = p.size();
    if (m == 2) {
        c[d * W / 2 + o] = p[0] & 1;
        return;
    }
    std::vector<int> inv(m, 0), s(m, -1);
    for (int i = 0; i < m; i++) inv[p[i] % m] = i;
    for (int i = 0; i < m; i += 2)
        for (int j = i; s[j] < 0;) {
            s[j] = 0;
            int k = inv[(p[j] ^ 1) % m];
            if (s[k] < 0) s[k] = 1;
            j = k ^ 1;
        }
    std::vector<u32> h[2] = {std::vector<u32>(m / 2), std::vector<u32>(m / 2)};
    int e = 2 * __builtin_ctz(W) - 2 - d;
    for (int i = 0; i < m; i++) {
        int b = s[i] > 0;
        h[b][i / 2] = p[i] / 2;
        if (!b) c[e * W / 2 + o + p[i] % m / 2] = p[i] & 1;
    }
    for (int i = 0; i < m / 2; i++) c[d * W / 2 + o + i] = s[2 * i] > 0;
    route(c, W, d + 1, o, h[0]);
    route(c, W, d + 1, o + m / 4, h[1]);
}
static void put(Cell c, int l, const u64 *x, int n = 8) {
    for (int j = 0; j < n; j++) LN(c, l + j) = x[j];
}
static u64 val(const Wr &w, int j) {
    u64 x = 0;
    for (auto &y : w) x ^= LN(y.c, y.l + j);
    return x;
}
static void call(u64 *A, Cell c, int i, const u64 *a, const u64 *b, u64 t, int fresh = 1, u64 sp = 0) {
    u64 x[16];
    for (int j = 0; j < 8; j++) x[j] = a ? a[j] : 0, x[8 + j] = b ? b[j] : 0;
    if (fresh) memset(A, 0, 200);
    for (int j = 0; j < 16; j++) A[j] ^= x[j];
    A[16] ^= t;
    half(A, c.h, c.a, i, sp);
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
            y[yQ][0] = y[ySL][0] = s1 & s2;
            y[ySL][1] = s2;
            y[ySL][2] = s1;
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
        for (int u = 0; u < 8; u++) y[yAN][u] = SW1 ? -(x[24] & bc(1)) & (x[u] ^ x[8 + u]) : x[u] & x[8 + u];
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
void pubs(const Stm *, u64 (*w)[2]) {
    static_assert(sizeof(PX_) == 16 * NPX, "");
    if (!PXS) return (void)memset(w, 0, 16 * NPX);
    memcpy(w, PXS, 16 * NPX);
}
void circ_init(const u64 *) {
    static_assert(BETA == B0_ + (ST_ + QSB - 1) / QSB && sizeof(Ports) == 16 * NPW, "");
    size_t n = (size_t)NGR * 26 * 512 + (4 << 20);
    u8 *p = (u8 *)mmap(0, n, 3, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    p = (u8 *)(((u64)p + (2 << 20) - 1) & ~(u64)((2 << 20) - 1));
    madvise(p, n - (2 << 20), MADV_HUGEPAGE);
    RW = (u64(*)[26][64])p;
    classes();
    cross();
    CI.ne = pool;
    CI.npub = NPX;
    if (e0.size() != pool)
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
int LIE,
    LIX; // a false witness for the row checker: one value is changed at point LIE of item LIX, all later values follow
         // it (prove refuses such rows unless FORCE is set)
#define Z(k, i) (u64)(LIE == (k) && LIX == (i))
void fill(const Stm *s, const Wit *w, Ports *p) {
    S_ = s;
    W_ = w;
    P_ = p;
    pubs(s, PUB);
    memset(p, 0, sizeof *p);
    memset(RW, 0, NGR * sizeof *RW);
    u64 A[25], c[8] = {};
    for (int i = 0; i < GN; i++) {
        Tk t = PWT->t[i];
        Cell g = S(i, 0), r = S(i, 1);
        u64 nu = PXS->num[i][0] ^ Z(1, i) << 24;
        int b = g.i;
        put(g, 0, t.y[0], 16);
        put(g, 16, t.k);
        LN(g, 24) = nu & msk(34);
        put(r, 0, t.in, 16);
        LN(r, 24) = t.nonce & msk(32);
        if (nu >> 33 & 1) memcpy(c, t.in, 64);
        t.y[0][1] ^= Z(2, i);
        t.y[1][2] ^= Z(3, i);
        t.k[3] ^= Z(4, i);
        t.in[4] ^= Z(5, i);
        t.out[5] ^= Z(6, i);
        call(A, g, b + 1, t.sa, t.y[0], Z(7, i));
        A[20] ^= Z(8, i);
        call(A, g, b + 2, t.y[1], t.k, 0, 0);
        A[24] ^= Z(9, i);
        call(A, g, b + 3, t.in, t.out, 0, 0);
        A[18] ^= Z(10, i);
        call(A, g, b + 4, t.Y1, t.rt, PT_(9, nu & msk(33)) ^ Z(11, i), 0);
        A[0] ^= Z(12, i);
        call(A, g, b + 5, t.cr, A, PT_(10, Z(13, i)));
        for (int j = 0; j < 3; j++) {
            u64 z = nu >> 12 + j & 1 ^ Z(14 + j, i);
            A[7] ^= Z(17 + j, i);
            call(A, g, b + 6 + j, z ? t.sib[j] : A, z ? A : t.sib[j],
                 PT_(11, (u64)(j + 1) << 32 | (j > 1 ? LN(r, 24) : 0)) ^ Z(20 + j, i) << 33, 1, z << 63);
        }
        A[2] ^= Z(23, i);
        put(r, 16, A);
    }
    for (int i = 0; i < GN; i++) {
        Cell a = S(i, 2);
        u64 f = -(PXS->num[i][0] >> 33 & 1 ^ Z(24, i));
        c[0] ^= Z(25, i);
        if (SW1) LN(a, 24) = f & 1;
        for (int j = 0; j < 8; j++) {
            u64 x = PWT->t[i].in[j], y = x ^ c[j], z = f & y ^ (j ? 0 : Z(26, i));
            LN(a, j) = SW1 ? x : f;
            LN(a, 8 + j) = SW1 ? c[j] : y;
            LN(a, 16 + j) = z;
            c[j] ^= z;
        }
    }
    for (int n = 0; n < 2; n++) {
        int W = GN << !n;
        u32 *q = n ? PWT->pk : PWT->pn;
        std::vector<u8> z(SW_[n].size());
        route(z, W, 0, 0, std::vector<u32>(q, q + W));
        for (int k = 0; k < z.size(); k++) {
            Sw &x = SW_[n][k];
            int u = n ? -1 : k;
            if (SW1) LN(x.a, 24) = z[k];
            for (int j = 0; j < 8; j++) {
                u64 f = -(z[k] ^ (j ? 0 : Z(30, u))), a = val(x.x, j) ^ Z(27, u), b = val(x.y, j) ^ Z(28, u);
                if (SW1)
                    LN(x.a, j) = a, LN(x.a, 8 + j) = b;
                else
                    LN(x.s, 8 * x.a.s + j) = a, LN(x.a, j) = f, LN(x.a, 8 + j) = a ^ b;
                LN(x.a, 16 + j) = f & (a ^ b) ^ Z(29, u);
            }
        }
    }
    memset(c, 0, 64);
    for (int t0 = 0; t0 < GN; t0 += 2) {
        u64 y[6][8], k[8], o[8], x[8];
        Cell e = Kc(t0, 2);
        for (int u = 0; u < 2; u++) {
            int t = t0 + u, i = 20 + 4 * u;
            Cell g = Kc(t, 0), r = Kc(t, 1);
            for (int j = 0; j < 8; j++)
                y[3 * u][j] = val(OUT_[0][2 * t], j) ^ Z(31, t), y[3 * u + 1][j] = val(OUT_[0][2 * t + 1], j),
                      k[j] = val(OUT_[1][t], j), y[3 * u + 2][j] = PWT->Psi[t][j] ^ Z(32, t) ^ Z(33, t) ^ Z(34, t),
                      o[j] = PXS->oc[t][j];
            put(g, 0, y[3 * u], 16);
            put(r, 0, y[3 * u + 2]);
            put(r, 8, o);
            for (int j = 0; j < 2; j++) {
                memcpy(x, y[3 * u + j], 64);
                x[1] ^= Z(35, t);
                call(A, g, i + j, x, Z(36, t) ? x : 0, PAD(12, Z(37, t)));
                A[1] ^= Z(38, t);
                put(r, 16 + 4 * j, A, 4);
            }
            call(A, g, i + 2, Z(33, t) ? PWT->Psi[t] : y[3 * u + 2], o, PT_(12, 0));
            put(g, 16, Z(32, t) ? A : k);
            memcpy(x, y[3 * u + 2], 64);
            x[1] ^= Z(39, t);
            call(A, g, i + 3, x, 0, PAD(12, 1));
            A[1] ^= Z(40, t);
            put(e, 4 * u, A, 4);
        }
        y[2][0] ^= Z(41, t0);
        for (int j = 0; j < 3; j++)
            call(A, e, 28 + j, y[2 * j], y[2 * j + 1], j > 1 ? PT_(13, 0) : 0, !j), A[19] ^= Z(42, t0);
        c[0] ^= Z(43, t0);
        put(e, 8, c);
        c[1] ^= Z(44, t0);
        A[1] ^= Z(45, t0);
        call(A, e, 31, c, A, PT_(14, 0));
        A[0] ^= Z(46, t0);
        put(e, 16, A);
        memcpy(c, A, 64);
    }
    memcpy(p->B, c, 64);
}
void p_sync() {
    for (int i = 0; i < GN; i++)
        for (int j = 0; j < 8; j++) {
            PXS->d1[i][j] = LN(S(i, 1), 16 + j) & msk(j < 7 ? 64 : 48);
            PXS->nf[2 * i][j] = LN(Kc(i, 1), 16 + j);
            if (j < 4) PXS->psi[i][j] = LN(Kc(i & ~1, 2), 4 * (i & 1) + j);
        }
    for (int i = 0; i < 3 * GN; i++) {
        u64 &x = i < 2 * GN ? PXS->nf[i][0] : PXS->psi[i - 2 * GN][0];
        x = x & ~1ULL | ~x >> 1 & 1;
    }
} // the statement that the false rows claim
const char *p_fams() {
    static std::string o;
    for (auto f : CI.fam) o = o + "[" + f + "] ";
    return o.c_str();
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
int FORCE; // 1: the prover goes on with rows that break an equation, so that the verifier can be tested on them
int chkq(const Stm *s, const Ports *p) { return FORCE ? 0 : chk(s, p, 0); }
// for the row tests: word w of switch k in network n (0 stored a, 1 a + b, 2 product, 3 bit; with SW1: a, b, product,
// a)
u64 *p_cell(int n, int k, int w) {
    Sw &x = SW_[n][k];
    return w || SW1 ? &LN(x.a, w % 3 * 8) : &LN(x.s, 8 * x.a.s);
}
int p_nsw(int n) { return SW_[n].size(); }
#include "relation.h"
