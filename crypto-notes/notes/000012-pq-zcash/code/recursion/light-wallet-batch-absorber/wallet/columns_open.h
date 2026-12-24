// Hashed columns: open, verify.
static u128 kinv(u128 b) {
    u128 v = 1;
    for (int i = 0; i < 127; i++) {
        b = kf(b, b);
        v = kf(v, b);
    }
    return v;
}
static uint16_t GA_[256][512];
static void inv16(int n) {
    for (int c = 0; c < n; c++) {
        int p = c;
        while (!GA_[p][c]) p++;
        for (int j = 0; j < 2 * n; j++) {
            uint16_t s = GA_[p][j];
            GA_[p][j] = GA_[c][j];
            GA_[c][j] = s;
        }
        uint16_t v = EX[65535 - LG[GA_[c][c]]];
        for (int j = 0; j < 2 * n; j++) GA_[c][j] = f16(GA_[c][j], v);
        for (int r = 0; r < n; r++)
            if (r != c && GA_[r][c]) {
                v = GA_[r][c];
                for (int j = 0; j < 2 * n; j++) GA_[r][j] ^= f16(GA_[c][j], v);
            }
    }
}
int nort, kil;
static u128 AL Bf[256], Pr, vf;
static uint32_t lst[8];
static u128 ev[256], AL ee[64];
static Z yf[64], rv[80];
static void opn(uint32_t *st) {
    t1 = now_ns();
    if (RP - 1 > R0) memcpy(Wk[RP - 1], Wk[R0], 64 * Dg), memcpy(B0[RP - 1], B0[R0], 64 * kg);
#define ZR (!nr && b + h >= R0 && b + h < RP - 1)
    int R = RP, nr = 0;
    u128 rs[8];
    Z(*Bs)[64] = B0;
    Z pr[12][3];
    while (R > 1) {
        int h = (R + 1) / 2;
        memcpy(pr[2 * nr], Bs[h] + 1, 192);
        memcpy(pr[2 * nr + 1], Bs[h - 1] + 1, 192);
        Z l0 = _mm512_setzero_si512(), m0 = l0, h0 = l0, l2 = l0, m2 = l0, h2 = l0;
        for (int b = 0; b + h < R; b++)
            if (!ZR)
                for (int g = 0; g < kg; g += 2) {
                    Z a = Wk[b][g], c = Bs[b + h][g], a2 = Wk[b][g + 1], c2 = Bs[b + h][g + 1];
                    l0 = X3(l0, CL(a, c, 0), CL(a2, c2, 0));
                    h0 = X3(h0, CL(a, c, 0x11), CL(a2, c2, 0x11));
                    Z p = X(_mm512_unpacklo_epi64(a, a2), _mm512_unpackhi_epi64(a, a2)),
                      q = X(_mm512_unpacklo_epi64(c, c2), _mm512_unpackhi_epi64(c, c2));
                    m0 = X3(m0, CL(p, q, 0), CL(p, q, 0x11));
                    a = Wk[b + h][g], c = Bs[b][g], a2 = Wk[b + h][g + 1], c2 = Bs[b][g + 1];
                    l2 = X3(l2, CL(a, c, 0), CL(a2, c2, 0));
                    h2 = X3(h2, CL(a, c, 0x11), CL(a2, c2, 0x11));
                    p = X(_mm512_unpacklo_epi64(a, a2), _mm512_unpackhi_epi64(a, a2)),
                    q = X(_mm512_unpacklo_epi64(c, c2), _mm512_unpackhi_epi64(c, c2));
                    m2 = X3(m2, CL(p, q, 0), CL(p, q, 0x11));
                }
        pf.c[nr][0] = hx(red(l0, X3(m0, l0, h0), h0));
        pf.c[nr][1] = hx(red(l2, X3(m2, l2, h2), h2));
        h1(st, pf.c[nr], 32, 7);
        u128 r;
        memcpy(&r, st, 16);
        rs[nr] = r;
        Z r0 = bk(r), r1 = bk(kf(r, (u128)1 << 64));
        for (int b = 0; b < h; b++) {
            if (!ZR) {
                for (int g = 0; g < Dg; g++) Wk[b][g] = mfix(Wk[b + h][g], r0, r1, Wk[b][g]);
                if (h > 1)
                    for (int g = 0; g < kg; g++) Bk[b][g] = mfix(Bs[b][g], r0, r1, Bs[b + h][g]);
            } else
                for (int g = 0; g < kg; g++) Bk[b][g] = mfix(Bs[b][g], r0, r1, _mm512_setzero_si512());
        }
        nr++;
        Bs = Bk;
        R = h;
    }
    rkbad = !rs[nr - 1] | !((u128 *)B0[0])[0];
    for (int i = 0; i < 2 * nr - 2; i++) {
        u128 p = ((u128 *)pr[i])[i];
        rkbad |= !p | !rs[i / 2];
        Z P = bk(p);
        for (int j = i + 1; j < 2 * nr - 2; j++) {
            Z a = bk(((u128 *)pr[j])[i]);
            for (int g = i / 4; g < 2; g++) {
                Z x = pr[j][g], y = pr[i][g];
                pr[j][g] = red(X(CL(x, P, 0), CL(y, a, 0)), X3(X(CL(x, P, 1), CL(x, P, 16)), CL(y, a, 1), CL(y, a, 16)),
                               X(CL(x, P, 17), CL(y, a, 17)));
            }
        }
    }
    LAP(8)
    if (cheat == 1) {
        u128 er = pf.claim, s = 0, *y = (u128 *)Wk[0];
        for (int i = 0; i < nr; i++) er = kf(er, rs[i]);
        for (int i = 0; i < k; i++) s ^= kf(kf(((u128 *)Bk[0])[i], rs[nr - 1]) ^ ((u128 *)Bk[1])[i], ev[t + i]);
        er = kf(er, kinv(s));
        for (int j = 0; j < D; j++) y[j < t ? k + j : j - t] ^= kf(er, ev[j]);
    }
    memcpy(pf.y, Wk[0], 64 * kg);
    bigh(pf.hy, Wk[0], Dg, pf.salt, 40);
    absd(st, pf.hy, 9);
    LAP(9) query(st, &pf.nonce, 1);
    LAP(7)
    for (int i = 0; i < zz; i++) pf.sd[i] = ((u128 *)sdz)[qi[i]];
    for (int i = zz; i < t; i++) memcpy(pf.col + (i - zz) * NZ, C + qi[i] * NS, 64 * NZ);
    int n = sibs(1);
    memset(pf.nd[n], 0, DB * (TO - n));
    LAP(10)
}
static void padr(void *a, int sz) {
    if (RP - 1 > R0) {
        memcpy((char *)a + (RP - 1) * sz, (char *)a + R0 * sz, sz);
        memset((char *)a + R0 * sz, 0, sz * (RP - 1 - R0));
    }
}
static void rebuild(const u128 *msg, const u128 *e, u128 *o, int tw) {
    u128 r[256];
    for (int i = 0; i < t; i++) {
        r[i] = tw ? app(FW, e[i]) : e[i];
        for (int j = 0; j < k; j++) r[i] ^= kf(emb(Xj(t + j, qi[i])), tw ? app(FW, msg[j]) : msg[j]);
    }
    for (int j = 0; j < t; j++) {
        u128 s = 0;
        for (int i = 0; i < t; i++) s ^= kf(emb(GA_[j][t + i]), r[i]);
        o[k + j] = tw ? app(BW, s) : s;
    }
    memcpy(o, msg, 16 * k);
}
static int verify(uint32_t *st, int ph) {
    uint32_t h[16];
    const uint32_t *iv = pf.salt;
    static Z r1[80], o[8 * 64], e8[8 * 64], W[MB][64];
    static u128 AL B[MB + 1][256];
    int rw = nb - hs;
    if (!ph) {
        if (pf.pd) return 8;
        if (!fast)
            for (int i = 0; i < t - zz; i++) {
                Z *c = pf.col + i * NZ;
                if (_mm512_mask_test_epi64_mask(~cm_[0], c[NZ - 1], c[NZ - 1]) ||
                    _mm512_mask_test_epi8_mask(~mh, c[(nb - 1) / 4], c[(nb - 1) / 4]))
                    return 7;
            }
        if (hb < 16)
            for (int g = 0; g < kg; g++) {
                Z c = pf.ut[(hs - 1) * kg + g];
                if (_mm512_mask_test_epi8_mask(~(((1ULL << hb / 2) - 1) * 0x0101010101010101ULL), c, c)) return 7;
            }
        first(st);
        xof(st, r1, (hs * rw + 3) / 4, 3);
        absd(st, pf.hu, 5);
        return 0;
    }
    for (int b = 0; b <= R0; b++) memcpy(B[b], B0[b], 16 * k);
    padr(B, 4096);
    int R = RP, nr = 0, Rs[8];
    u128 rs[8], v = pf.claim, e[64];
    while (R > 1) {
        int hh = (R + 1) / 2;
        h1(st, pf.c[nr], 32, 7);
        u128 r;
        memcpy(&r, st, 16);
        v = pf.c[nr][0] ^ kf(r, v ^ kf(r, pf.c[nr][1]));
        Z r0 = bk(r), r1 = bk(kf(r, (u128)1 << 64));
        for (int b = 0; b < hh; b++)
            for (int g = 0; g < kg; g++) ((Z *)B[b])[g] = mfix(((Z *)B[b])[g], r0, r1, ((Z *)B[b + hh])[g]);
        rs[nr] = r;
        Rs[nr++] = R;
        R = hh;
    }
    vf = v;
    Pr = 1;
    for (int i = 0; i < nr; i++) Pr = kf(Pr, rs[i]);
    memcpy(Bf, B[0], 16 * k);
    e[0] = 1;
    for (int i = nr - 1; i >= 0; i--) {
        int hh = Rs[i] / 2;
        for (int b = hh; b < Rs[i]; b++) e[b] = kf(e[b - hh], rs[i]);
    }
    e[R0] = e[RP - 1];
    memcpy(ee, e, 1024);
    memcpy(rv, r1, sizeof r1);
    if (!fast) {
        for (int i = 0; i < k; i++) v ^= kf(B[0][i], ((u128 *)pf.y)[i]);
        if (v && !nort) return 1;
    }
    absd(st, pf.hy, 9);
    memcpy(lst, st, 32);
    uint32_t no = pf.nonce;
    if (query(st, &no, 0)) return 5;
    if (fast) return 0;
    for (int i = DB * nsib; i < DB * TO; i++)
        if (pf.nd[0][i]) return 6;
    memset(C, 0, sizeof C);
    for (int i = 0; i < zz; i++) {
        Z s = bk(pf.sd[i]), x[36];
        expand(&s, qi[i] / 4, x, iv);
        memcpy(C + qi[i] * NS, x + qi[i] % 4 * NS, 64 * NZ);
    }
    for (int i = zz; i < t; i++) memcpy(C + qi[i] * NS, pf.col + (i - zz) * NZ, 64 * NZ);
    for (int q = 0; q < M / 16; q++) leaves(q, iv, 0);
    sibs(0);
    top(h, dg[nl], iv, 20);
    if (memcmp(h, pf.root, DB)) return 2;
    vc[0] = t * CALLS(2 * nb + 2);
    vc[1] = nrec + TOPC;
    for (int i = 0; i < t; i++) {
        for (int b = 0; b < nb; b++) ((u128 *)W[b])[i] = app(FW, ((u128 *)(C + qi[i] * NS))[b]);
        for (int j = 0; j < t; j++) GA_[i][j] = Xj(j, qi[i]), GA_[i][t + j] = i == j;
    }
    inv16(t);
    memcpy(rnd, r1, sizeof r1);
    test(e8, W, tg, 64);
    for (int s = 0; s < hs; s++)
        rebuild((u128 *)(pf.ut + s * kg), (u128 *)(e8 + s * 64), (u128 *)(o + s * Dg), s == hs - 1 && hb < 16);
    vc[2] = bigh(h, o, hs * Dg, iv, 30);
    if (memcmp(h, pf.hu, DB) && !nort) return 3;
    u128 f[256];
    for (int i = 0; i < t; i++) {
        f[i] = 0;
        for (int b = 0; b <= R0; b++) f[i] ^= kf(e[b], ((u128 *)W[b])[i]);
    }
    rebuild((u128 *)pf.y, f, (u128 *)o, 0);
    if (!nort) memcpy(yf, o, 64 * Dg);
    vc[3] = bigh(h, o, Dg, iv, 40);
    if (memcmp(h, pf.hy, DB)) return 4;
    return 0;
}
// the block prover's expansion (wr: write the cells, else compare): from full U~, y and the opened columns without
// their last hs+1 cells, rebuild those cells (forward FFT only); z=0, hb=16
int col_fast(int wr) {
    static Z AL E[256 * 2], Cw[MX * 2], W[MB][64], G[8][64], o8[8 * 64], cl[256 * 8];
    int rw = nb - hs, bad = 0;
    Z zr = _mm512_setzero_si512();
    for (int j = 0; j < D; j += 16)
        for (int z = 0; z < 2; z++) {
            Z a[16], o[16];
            for (int g = 0; g < 4; g++) {
                int c = j / 4 + g;
                c = c < tg ? kg + c : c < Dg ? c - tg : 0;
                for (int i = 0; i < 4; i++) {
                    int s = 4 * z + i;
                    a[4 * g + i] = s < hs ? ut[s * Dg + c] : s == hs ? yf[c] : zr;
                }
                tr4(a + 4 * g);
            }
            tr16(a);
            conv(a, 1, BM, o);
            for (int i = 0; i < 16 && j + i < D; i++) E[2 * (j + i) + z] = o[i];
        }
    for (int j = 0; j < 32; j++)
        for (int s = 0; 256 * s < M; s++) {
            Z x[16];
            for (int i = 0; i < 16; i++) x[i] = E[32 * i + j];
            if (D > 128)
                f16x(x, 16 * s, 0);
            else
                f16y(x, 16 * s);
            for (int i = 0; i < 16; i++) Cw[512 * s + 32 * i + j] = x[i];
        }
    for (int q = 0; q < M / 16; q++)
        for (int z = 0; z < 2; z++) {
            Z x[16];
            for (int i = 0; i < 16; i++) x[i] = Cw[32 * q + 2 * i + z];
            if (q < 16)
                f16x(x, 16 * q, 0);
            else if (q < 32)
                f16x(x, 16 * q, 1);
            else if (q < 64)
                f16x(x, 16 * q, 2);
            else
                f16x(x, 16 * q, 3);
            for (int i = 0; i < 16; i++) Cw[32 * q + 2 * i + z] = x[i];
        }
    for (int j = 0; j < t; j += 16)
        for (int z = -2; 4 * z < R0; z++) {
            Z a[16], o[16];
            for (int i = 0; i < 16; i++) a[i] = z < 0 ? Cw[2 * qi[j + i] + z + 2] : pf.col[(j + i) * NZ + z];
            tr16(a);
            conv(a, 1, FM, o);
            for (int g = 0; g < 4; g++) {
                tr4(o + 4 * g);
                for (int i = 0; i < 4; i++) (z < 0 ? G[4 * z + 8 + i] : W[4 * z + i])[j / 4 + g] = o[4 * g + i];
            }
        }
    u128 iv = kinv(ee[R0]);
    for (int g = 0; g < tg; g++) {
        Z l = G[hs][g], m = zr, h = zr;
        for (int b = 0; b < R0; b++) {
            Z e = B128(ee + b), a = W[b][g];
            Z p = CL(a, e, 0), q = CL(a, e, 17);
            l = X(l, p);
            h = X(h, q);
            m = X3(m, CL(a, e, 1), CL(a, e, 16));
        }
        l = red(l, m, h);
        Z e = bk(iv);
        W[R0][g] = red(CL(l, e, 0), X(CL(l, e, 1), CL(l, e, 16)), CL(l, e, 17));
        for (int s = 0; s < hs; s++) W[rw + s][g] = G[s][g];
    }
    memcpy(rnd, rv, 64 * ((hs * rw + 3) / 4));
    test(o8, W, tg, 64);
    for (int j = 0; j < t; j += 16)
        for (int z = 0; z < 2; z++) {
            Z a[16], o[16];
            for (int g = 0; g < 4; g++) {
                for (int i = 0; i < 4; i++) {
                    int s = 4 * z + i;
                    a[4 * g + i] = !s ? W[R0][j / 4 + g] : s <= hs ? o8[(s - 1) * 64 + j / 4 + g] : zr;
                }
                tr4(a + 4 * g);
            }
            tr16(a);
            conv(a, 1, BM, o);
            for (int i = 0; i < 16; i++) cl[2 * (j + i) + z] = o[i];
        }
    for (int i = 0; i < t; i++)
        if (wr)
            memcpy((u128 *)(pf.col + i * NZ) + R0, cl + 2 * i, 16 * (hs + 1));
        else
            bad |= memcmp(cl + 2 * i, (u128 *)(pf.col + i * NZ) + R0, 16 * (hs + 1));
    return bad;
}
#ifdef ABSORB
static void col_yf0() { memcpy(yf, Wk[0], 64 * Dg); }
#include "absorb.h"
#endif
static double lc(int n, int r) {
    return r < 0 || r > n ? -1e9 : (lgamma(n + 1) - lgamma(r + 1) - lgamma(n - r + 1)) / log(2);
}
#define EV(s, d) (getenv(s) ? atoi(getenv(s)) : d)
double col_pw() {
    double s = 0;
    for (int a = zz; a <= t; a++) s += exp2(lc(t0, a) + lc(D - 1 - t0, t - a) - lc(M, t) - gb);
    return s;
}
int col_init(int a, int b, int c, int R) {
    fields2();
    {
        static u8 sn[65536];
        for (int i = 0; i < MX; i++)
            if (sn[oc[i]]++) abort();
#if KR == 24
        Z s[25] = {0};
        s[0] = B64(0x1f);
        s[20] = B64(1ULL << 63);
        kp(s);
        if (((u64 *)s)[3] != 0x7d828fe8a42b9c7fULL) abort();
#endif
    }
    t = a;
    k = b;
    M = c;
    R0 = R - 1;
    D = k + t;
    kg = k / 4;
    tg = t / 4;
    Dg = D / 4;
    t0 = EV("T0", 0);
    zz = EV("ZZ", 0);
    gb = EV("GB", 0);
    int he = EV("HB", 64);
    hs = (he + 15) / 16;
    hb = he - 16 * (hs - 1);
    nb = R + hs;
    NZ = (nb + 4) / 4;
    NS = NZ | 1;
    MP = 1;
    while (MP < M) MP *= 2;
    cm_[0] = (1 << 2 * (nb % 4) + 2) - 1;
    sm = 3 << 2 * (nb % 4);
    mh = ~(0xffffULL << 16 * ((nb - 1) % 4)) | ((1ULL << hb / 2) - 1) * 0x0101ULL << 16 * ((nb - 1) % 4);
    const char *s = getenv("AR");
    int pr = LN;
    for (nl = 0; s[nl]; nl++) pr *= ar[nl] = s[nl] > '9' ? s[nl] - 'a' + 10 : s[nl] - '0';
    if (pr != M || NZ > 8 || D > 256 || t0 > t || t % 4 || k % 8 || t0 % 16) abort();
    cdf[t0 + 1] = 0;
    for (int i = t0; i >= 0; i--)
        cdf[i] = cdf[i + 1] + (uint32_t)(exp2(lc(t0, i) + lc(M - t0, t - i) - lc(M, t)) * 4294967000.);
    TO = 700;
    int hist[701] = {0}, g0 = gb;
    gb = 0;
    for (uint32_t i = 0; i < 2000; i++) {
        uint32_t st[8] = {i}, n;
        query(st, &n, 1);
        hist[nsib]++;
    }
    gb = g0;
    int q = 0, cu = 0;
    while (cu < 2000 / EV("TQ", 2)) cu += hist[q++];
    TO = q - 1;
    double best = 0;
    int bs = 0;
    for (int u = 0; u < 80; u++) {
        double x = fmin(8 * he - lc(M, D + 1) + (u ? lc(D - 1 + u, D) : 0), lc(M, t) - lc(D - 1 + u, t) + gb);
        if (x > best) best = x, bs = u;
    }
    printf(
        "M%d k%d t%d rows%d h%d t0 %d z%d (2^%.1f) g%d Topen%d KR%d rate%d dig%d AR%s: slack %d bits R %.1f query %.1f | wallet leaf calls %d\n",
        M, k, t, R, he, t0, zz, log2(cdf[zz] / 4294967296.), gb, TO, KR, 8 * RT, DB, s, bs,
        8 * he - lc(M, D + 1) + (bs ? lc(D - 1 + bs, D) : 0), lc(M, t) - lc(D - 1 + bs, t) + gb, M * CALLS(2 * nb + 2));
    int ph = 0;
    while (1 << ph < R) ph++;
    RP = 1 << ph;
    return 4 + 32 + 3 * DB + (t - zz) * (16 * R + he + 16) + 16 * zz + DB * TO + (he + 16) * k + 32 * ph;
}
void col_yf() { memcpy(yf, Wk[0], 64 * Dg); }
void *col_row(int b) { return Wk[b]; }
void *col_b(int b) { return B0[b]; }
int col_open(uint32_t *st) {
    opn(st);
    return rkbad;
}
int *col_vc() { return vc; }
void col_cheat(const void *e) {
    if (!cheat) {
        for (int i = 0; i < D; i++)
            for (int j = 0; j < D; j++) GA_[i][j] = Xj(j, i), GA_[i][D + j] = i == j;
        inv16(D);
        for (int j = 0; j < D; j++) ev[j] = emb(GA_[j][2 * D - 1]);
    }
    cheat = 1;
    memcpy(&pf.claim, e, 16);
}
void col_bad(int n) {
    cheat = n ? 2 : 0;
    pf.pd = n;
}
unsigned long *col_tm() { return tm; }
void col_hash(uint32_t *st, const void *d, int nz, int dom) { hash(st, d, nz, dom); }
void col_xof(uint32_t *st, void *o, int nz, int dom) { xof(st, o, nz, dom); }
void col_big(uint32_t *st, const void *d, int nz, int dom) {
    if (!fast) vc[4] = bigh(pf.hs, d, nz, pf.salt, dom);
    absd(st, pf.hs, dom);
}
void col_par(int *p) {
    int q[8] = {t0, zz, gb, TO, hs << 8 | hb, RT << 8 | DW, KR, nl};
    memcpy(p, q, 32);
    memcpy(p + 8, ar, 32);
}
int col_ver(uint32_t *st, int ph, const void *cl) {
    if (ph) memcpy(&pf.claim, cl, 16);
    u64 a = now_ns();
    int r = verify(st, ph);
    tm[11] += now_ns() - a;
    return r;
}
unsigned char *col_fld(int i, int *l) {
    switch (i) {
    case 0: *l = 64 * NZ * (t - zz); return pf.col;
    case 1: *l = 64 * hs * kg; return pf.ut;
    case 2: *l = 64 * kg; return pf.y;
    case 3: *l = 32 * __builtin_ctz(RP); return pf.c;
    case 4:
        if (zz) {
            *l = 16 * zz;
            return pf.sd;
        }
    case 5: *l = DB * TO; return pf.nd;
    case 6:
        if (rand() & 1) {
            *l = 8;
            return &pf.nonce;
        }
    default: *l = 32 + 3 * DB; return pf.salt;
    }
}
