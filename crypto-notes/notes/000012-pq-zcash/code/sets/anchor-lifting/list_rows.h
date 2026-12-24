// list_rows.h: what the lift proof and the head proof share: constraints for hash calls, and a checker that
// tests all equations on the witness bits
#pragma once
#include "builder.h"
u64 TAB[2][256][8];
namespace rows {
// in_: a hash call at place i of class c, with families a, b for its two input words and the tag t; lw: n
// lanes of a glue row enter plane pl of place i; carry: the call at i continues the sponge of the call at
// i-1; climb: one step of a Merkle path, its side given by a bit of glue row g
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
static void climb(int c, int i, int g, int bit, u64 t, const char *f, const char *tg, const char *p) {
    in_(c, i, f, 0, t, tg);
    Tm(c, i, 0, yMX, i, 10, 0, f);
    Tm(c, i, 0, ySL, i, 9, 5, p);
    Lo(c, g, 0, i, 9, {BC(bit, 448, 64)}, p);
}
// put: words into a glue row; call: runs one hash call and writes its rows
static void put(Cell c, int l, const u64 *x, int n = 8) {
    for (int j = 0; j < n; j++) LN(c, l + j) = x[j];
}
static void call(u64 *A, Cell c, int i, const u64 *a, const u64 *b, u64 t, int fresh = 1, u64 sp = 0) {
    u64 x[16];
    for (int j = 0; j < 8; j++) x[j] = a ? a[j] : 0, x[8 + j] = b ? b[j] : 0;
    if (fresh) memset(A, 0, 200);
    for (int j = 0; j < 16; j++) A[j] ^= x[j];
    A[16] ^= t;
    half(A, c.h, c.a, i, sp);
}
// the checker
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
        if (!p.len || p.dst + p.len > w || p.src + (p.mode == pBC ? 1 : p.len) > 1600 ||
            p.mode >= pMUL && (w > 128 || p.mode > pMUL + 63 || p.len != 64 || (p.src | p.dst) & 63))
            DIE("piece range")
}
// allocates the rows, builds the tables from classes() and cross(), and tests their form
static void build_tables(void (*classes)(), void (*cross)(), int NPX) {
    static_assert(sizeof(Ports) == 16 * NPW, "");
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
} // namespace rows
using namespace rows;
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
int UNCHECKED; // for the tests: the prover goes on with a false witness
int chkq(const Stm *s, const Ports *p) { return UNCHECKED ? 0 : chk(s, p, 0); }
