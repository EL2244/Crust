#include "relation.h"
#include <functional>
static const int NT = 20;
static double TM[NT];
static const char *NM[] = {"digits+quot", "commit",  "packG+D",  "weights",   "contract", "range123", "rounds",
                           "tail",        "V(B)",    "gf2",      "fold",      "r4",       "list-wit", "list-arr",
                           "list-lin",    "list-nl", "list-end", "list-coin", "list-grp", "list-lrnd"};
static int att = 0, tries;
#define TK(i)              \
    {                      \
        double n_ = now(); \
        TM[i] += n_ - t0;  \
        t0 = n_;           \
    }
static function<void(vector<u8> &)> hkS;
static function<void(i8 *, i8 *, Pub &)> hkH;
static function<void(Pub &)> hkV, hkT; // cheats: sigma, helper/gap cells, values, end values
static const int P8 = N8 + 3;
static const Pub *const *gcp;
static __m512i PI[8];
static const int RV[8] = {0, 4, 2, 6, 1, 5, 3, 7};
#define CV(x, l) _mm512_cvtepi64_pd(_mm512_maskz_permutexvar_epi8(0x8080808080808080, PI[l], x))
// contraction written in round order; rows j0..j1 multiples of 64
static void ctp(const i8 *s, const K *cf, W *T, int j0, int j1, bool add, int u0 = 0, int u1 = D, const u8 *use = 0) {
    alignas(64) static double c[D * 4];
    const i8 *q[D];
    int n = 0;
    for (int u = u0; u < u1; u++) {
        if (cf[u] == K() || (use && !use[u])) continue;
        for (int a = 0; a < 4; a++) c[n * 4 + a] = cen(cf[u].a[a]) * 0x1p-56;
        q[n++] = s + u * NS;
    }
    if (!add && j1 - j0 < NJ) memset(T, 0, N8 * 256);
    for (int j = j0; j < j1; j += 64)
        for (int h = 0; h < 8; h += 4) {
            V a[16];
            for (int i = 0; i < 16; i++) a[i] = add ? T[RV[h + i / 4] * 32 + j / 64].a[i % 4] : S(0);
            for (int i = 0; i < n; i++) {
                __m512i y = _mm512_load_si512(q[i] + j);
                if (h)
                    _mm_prefetch((char *)(q[i] + j + 64), _MM_HINT_T0);
                else
                    _mm_prefetch((char *)(q[i] + j + 192), _MM_HINT_T1);
                V x[4];
                for (int u = 0; u < 4; u++) x[u] = CV(y, h + u);
                for (int l = 0; l < 4; l++) {
                    V w = S(c[i * 4 + l]);
                    for (int u = 0; u < 4; u++) a[u * 4 + l] = FMA(w, x[u], a[u * 4 + l]);
                }
            }
            for (int i = 0; i < 16; i++) T[RV[h + i / 4] * 32 + j / 64].a[i % 4] = red(a[i]);
        }
}
static int psx(int j) { return RV[j & 7] * 256 + (j >> 3); }
static void tens(W *o, const K *r, bool eq) {
    K x[8];
    x[0] = K(1);
    for (int b = 0; b < 3; b++)
        for (int i = 0; i < 1 << b; i++) {
            x[i + (1 << b)] = x[i] * r[b + 3];
            if (eq) x[i] = x[i] - x[i + (1 << b)];
        }
    for (int i = 0; i < 8; i++) put(o, i, x[i]);
    for (int p = 3, m = 1; p < LN; p++, m *= 2) {
        W y = bc(r[p < 8 ? p + 3 : 10 - p]);
        for (int i = 0; i < m; i++) {
            o[i + m] = o[i] * y;
            if (eq) o[i] = rd(o[i] - o[i + m]);
        }
    }
}
static void tpow(W *o, K g) {
    K r[LN];
    for (int b = 0; b < LN; b++, g = g * g) r[b] = g;
    tens(o, r, 0);
}
static K dotw(const W *a, const W *b) {
    W s;
    memset(&s, 0, 256);
    for (int i = 0; i < N8; i++) s = s + a[i] * b[i];
    return hsum(s);
}
static void split(W *a, int h) {
    for (int l = 0; l < 4; l++) {
        V x = a[0].a[l];
        a[0].a[l] = _mm512_maskz_mov_pd((1 << h) - 1, x);
        a[1].a[l] = _mm512_maskz_compress_pd(((1 << h) - 1) << h, x);
    }
}
static K IV[7][7];
static void mkIV() {
    for (int i = 0; i < 7; i++) {
        K c[8];
        c[0] = K(1);
        i64 de = 1;
        int n = 0;
        for (int j = 0; j < 7; j++)
            if (j != i) {
                for (int u = ++n; u >= 0; u--) c[u] = (u ? c[u - 1] : K()) - c[u] * K(j);
                de *= i - j;
            }
        for (int u = 0; u < 7; u++) IV[i][u] = c[u] * finv(de);
    }
    for (int l = 0; l < 8; l++)
        for (int m = 0; m < 8; m++) PI[l][m] = (u64)(m * 8 + l) << 56;
}
static inline void ext(const W &c0, const W &c1, const W &c2, const W &c3, W *o) {
    W d1 = c3 - c2, e = c2 - c1, d2 = d1 - e, d3 = rd(d2 - e + c1 - c0), c = c3;
    for (int i = 0; i < 3; i++) {
        d2 = d2 + d3;
        d1 = d1 + d2;
        c = c + d1;
        o[i] = rd(c);
    }
}
static inline void quad(const W &a, const W &b, const W &c, W *o) {
    o[0] = a;
    o[1] = b;
    W d = b - a + c + c;
    o[2] = rd(b + d);
    o[3] = rd(o[2] + d + c + c);
} // values at 0,1 and lead -> 0..3
static inline bool z2(const W &a, const W &b) {
    __m512i x = (__m512i)a.a[0] | (__m512i)a.a[1] | (__m512i)a.a[2] | (__m512i)a.a[3] | (__m512i)b.a[0] |
                (__m512i)b.a[1] | (__m512i)b.a[2] | (__m512i)b.a[3];
    x += x;
    return !_mm512_test_epi64_mask(x, x);
}
static void bnz(W *A, int h, K r) {
    W x = bc(r);
    for (int i = 0; i < h; i++)
        if (!z2(A[i], A[i + h])) A[i] = rd(A[i] + (A[i + h] - A[i]) * x);
}
static int win(const El &x, int l) { return x[l / 4] >> (48 - 16 * (l % 4)) & 65535; }
static void prove(Obj &o, const Obj *const *ch, i8 *const *fresh, const Set *const *st) {
    static vector<i8 *> zc;
    if (zc.empty())
        for (int i = 0; i < 5 * AR; i++) zc.push_back(al<i8>(CS));
    static i8 *Hc = al<i8>(CS);
    double t0 = now();
    Pub &p = o.p;
    const Pub *cp[AR];
    vector<i8 *> s(zc), nw(zc);
    for (int I = 0; I < AR; I++) {
        cp[I] = &ch[I]->p;
        digits(ch[I]->z, &zc[5 * I]);
        vector<u64> rem((KA + 4) * D), q(rem);
        cmul(*ch[I], rem.data(), q.data());
        for (int r = 0; r < KA + 4; r++) pack(fresh, (I * (KA + 4) + r) * 18, &q[r * D], 1);
    }
    if (att == 1) {
        for (size_t i = 0;; i++)
            if (zc[0][i] == -1 && zc[1][i] > -1) {
                zc[0][i] = 3;
                zc[1][i]--;
                break;
            }
    }
    if (att == 2) fresh[2][77] = -2;
    if (att == 3) fresh[0][3] = 1 - fresh[0][3];
    TK(0)
    const int op = p.op;
    const Set &bg = op == 0 ? *o.hs : *st[op == 2];
    u8 use[D];
    memset(Hc, 0, 144 * NS);
    p.tot = 0;
    i8 *gc = fresh[1];
    if (op < 4) {
        static vector<u8> sg(NN);
        size_t n = bg.x.size();
        memset(sg.data(), 0, NN);
        if (op < 3) {
            const Set &m = *st[op == 1];
            size_t i = 0, mn = m.x.size();
            for (size_t t = 0; t < n; t++) {
                bool e = i < mn && bg.f[t] && bg.x[t] == m.x[i];
                i += e;
                sg[t] = op ? !e : e;
            }
        } else
            for (int k = 0; k < 4; k++)
                for (int j = 0; j < NJ; j += 32) {
                    __m512i a = {};
                    if (j < bg.nr)
                        for (int i = 0; i < 80; i++)
                            if (p.key[i / 64] >> i % 64 & 1)
                                a = _mm512_add_epi16(a, _mm512_cvtepi8_epi16(_mm256_load_si256(
                                                            (__m256i *)(bg.col[k / 2] + cel(k & 1, i) * NS + j))));
                    alignas(64) int16_t b[32];
                    _mm512_store_si512(b, a);
                    for (int l = 0; l < 32; l++) sg[4 * (j + l) + k] = b[l] & 1;
                    a = _mm512_add_epi16(_mm512_srai_epi16(a, 1), _mm512_set1_epi16(341));
                    for (int i = 0; i < 5; i++)
                        _mm256_store_si256(
                            (__m256i *)(gc + (8 * k + i) * NS + j),
                            _mm512_cvtepi16_epi8(_mm512_sub_epi16(_mm512_srli_epi16(a, 2 * i) & _mm512_set1_epi16(3),
                                                                  _mm512_set1_epi16(1))));
                }
        if (hkS) hkS(sg);
        int rk = 0;
        for (int j = 0; j < NJ; j++) {
            int x = sg[4 * j] | sg[4 * j + 1] << 1 | sg[4 * j + 2] << 2 | sg[4 * j + 3] << 3;
            Hc[(rk & 15) * NS + j] = Hc[(16 + (rk >> 4 & 15)) * NS + j] = Hc[(32 + (rk >> 8)) * NS + j] =
                Hc[(128 + x) * NS + j] = 1;
            rk += __builtin_popcount(x);
        }
        p.tot = rk;
        if (!op) {
            alignas(64) static int gp[4][NJ];
            for (size_t t = 0; t < NN; t++) {
                bool a = t < n && bg.f[t], b = t + 1 < n && bg.f[t + 1];
                int g = (b ? win(bg.x[t + 1], 0) - 65536 : 0) + (a ? 65535 - win(bg.x[t], 0) : 0);
                if (g == -1 && a) {
                    int l = 1;
                    while (l < 16 && win(bg.x[t], l) == win(bg.x[t + 1], l)) l++;
                    Hc[(63 + 16 * (t & 3) + l) * NS + t / 4] = 1;
                    g = l < 16 ? win(bg.x[t + 1], l) - win(bg.x[t], l) - 1 : 0;
                }
                gp[t & 3][t / 4] = g;
            }
            for (int k = 0; k < 4; k++)
                for (int i = 0; i < 8; i++) {
                    i8 *q = gc + (8 * k + i) * NS;
                    if (i < 7)
                        for (int j = 0; j < NJ; j++) q[j] = (gp[k][j] >> 2 * i & 3) - 1;
                    else
                        for (int j = 0; j < NJ; j++) q[j] = (gp[k][j] >> 14) - 1;
                }
        }
        if (op == 3) p.sz = p.tot;
        if (hkH) hkH(Hc, gc, p);
        for (int u = 0; u < D; u++) {
            use[u] = 1;
            if (u >= 64 && u < 128) {
                __m512i a = {};
                for (int j = 0; j < NJ; j += 64) a |= _mm512_load_si512(Hc + u * NS + j);
                use[u] = _mm512_test_epi8_mask(a, a) != 0;
            }
        }
    }
    TK(12)
    int nr[200];
    for (int i = 0; i < FQ + KB; i++) nw.push_back(fresh[i]);
    if (op < 4) nw.push_back(Hc);
    for (int i = 0; i < FQ; i++) s.push_back(fresh[i]);
    for (int I = 0; I < AR; I++)
        for (auto x : ch[I]->Gc) s.push_back(x);
    for (int i = 0; i < 2 * J; i++) s.push_back(st[i / 2]->col[i & 1]);
    s.push_back(Hc);
    for (int i = 0; i < KB; i++) s.push_back(fresh[FQ + i]);
    for (int i = 0; i < kk; i++) nr[i] = i >= oS && i < oH ? st[(i - oS) / 2]->nr : i == oH && op == 4 ? 0 : NJ;
    int r2 = (rows2() + 63) / 64 * 64;
    vector<u64> C((kQ + KB + 1) * E_);
    commit(nw.data(), nw.size(), C.data());
    const int E = E_;
    memcpy(&o.C[0], &C[0], 8 * kQ * E);
    for (int I = 0; I < AR; I++) memcpy(&o.C[(oP + I * gn) * E], cp[I]->Dc.data(), 8 * gn * E);
    for (int i = 0; i < J; i++) memcpy(&o.C[(oS + 2 * i) * E], st[i]->C.data(), 16 * E);
    memcpy(&o.C[kL * E], &C[kQ * E], 8 * KB * E);
    memcpy(&o.C[oH * E], &C[(kQ + KB) * E], 8 * E);
    memcpy(&o.C[kk * E], o.hs->C.data(), 16 * E);
    if (att == 7) o.C[oS * E + 5] ^= 1;
    TK(1)
    mkD(o, 0, p.Dc.data());
    TK(2)
    Tr t;
    start(t, p, cp);
    auto xp = pows(p.xi);
    p.rhs = p.dv = K();
    for (int i = 0; i < kL; i++)
        if (cls(i))
            for (int r = 0; r < KA; r++) {
                K x = cw(p, i, r) * evp(&o.C[i * E + r * D], xp.data());
                if (cls(i) == 1)
                    p.rhs = p.rhs + x;
                else
                    p.dv = p.dv + x;
            }
    TK(3)
    static W *AA = al<W>(P8 * 170);
    static V *Dd = al<V>(N8 * 80);
    W *GT[10], *GR[10], *Ef[4], *PP[8], *Ph[4], *mY = AA + P8 * 40, *tm = AA + P8 * 32, *T2 = AA + P8 * 33;
    for (int i = 0; i < 8; i++) {
        GT[i] = AA + P8 * i;
        GR[i] = AA + P8 * (8 + i);
        PP[i] = AA + P8 * (16 + i);
    }
    for (int i = 0; i < 2; i++) {
        GT[8 + i] = AA + P8 * (35 + i);
        GR[8 + i] = AA + P8 * (37 + i);
    }
    for (int i = 0; i < 4; i++) {
        Ef[i] = AA + P8 * (24 + i);
        Ph[i] = AA + P8 * (28 + i);
    }
    K ia = kinv(p.a), a4 = kpow(p.a, 4);
    bool on[10] = {0}, two = op < 3;
    int np = 0;
    tpow(GR[1], a4);
    if (two) tpow(GR[2], kinv(a4));
    p.vn[0] = p.vn[1] = K();
    int gI[2];
    for (int I = 0; I < 2; I++) {
        int g = gI[I] = op == 0 ? 1 + I : op == 4 ? 1 : (op == 1 && I == 1) || (op == 2 && I == 0) ? 2 : 0;
        if (!g) continue;
        CW w[2];
        K x(1);
        for (int k = 0; k < 4; k++, x = x * (g == 1 ? p.a : ia)) wphi(w[k / 2], k & 1, x, p.fe);
        W *y = T2 + P8 * I;
        ctp(st[I]->col[0], w[0].data(), y, 0, st[I]->nr, 0);
        ctp(st[I]->col[1], w[1].data(), y, 0, st[I]->nr, 1);
        p.vn[op == 0 || op == 4 ? I : 1] = dotw(y, GR[g]);
    }
    TK(14)
    K Pt[4][16], Qt[4][16];
    CW wa;
    if (op < 4) {
        ptabs(p.a, Pt, Qt);
        K b = p.a, x;
        int u = 0;
        for (int f = 0; f < 3; f++) {
            x = K(1);
            for (int i = 0; i < (f < 2 ? 16 : 32); i++, x = x * b) wa[u++] = x;
            b = kpow(b, 16);
        }
        for (int i = 0; i < 80; i++) wa[64 + i] = wa[i & 15];
        ctp(Hc, wa.data(), Ef[0], 0, NJ, 0, 0, 16);
        ctp(Hc, wa.data(), Ef[1], 0, NJ, 0, 16, 32);
        ctp(Hc, wa.data(), Ef[2], 0, NJ, 0, 32, 64);
        ctp(Hc, wa.data(), Ef[3], 0, NJ, 0, 128, 144);
        for (int k = 0; k < 4; k++) {
            ctp(Hc, Pt[k] - 128, PP[k], 0, NJ, 0, 128, 144);
            CW w;
            wphi(w, k & 1, K(1), p.fe);
            ctp(bg.col[k / 2], w.data(), Ph[k], 0, bg.nr, 0);
        }
        if (op) {
            W a;
            memset(&a, 0, 256);
            for (int i = 0; i < N8; i++)
                a = a + Ef[0][i] * Ef[1][i] * Ef[2][i] *
                            (PP[0][i] * Ph[0][i] + PP[1][i] * Ph[1][i] + PP[2][i] * Ph[2][i] + PP[3][i] * Ph[3][i]);
            p.vn[0] = hsum(a);
        }
    }
    if (hkV) hkV(p);
    TK(13)
    abv(t, p, cp);
    vector<Term> T;
    K cl = terms(t, p, cp, T), tj[LN], tt[14], pref = t.k();
    if (OFFM & oRNG) pref = K();
    for (auto &x : tj) x = t.k();
    for (auto &x : tt) x = t.k();
    TK(3) Co co;
    co.T.reserve(20);
    cl = cl + llw(t, p, cp, co);
    TK(17)
    for (int I = 0; I < 2; I++) {
        int g = gI[I];
        if (g) {
            W x = bc(co.nv[I]), *y = T2 + P8 * I;
            for (int i = 0; i < N8; i++) GT[g][i] = on[g] ? GT[g][i] + y[i] * x : y[i] * x;
            on[g] = 1;
        }
        if (cp[I]->op)
            tpow(GR[3 + I], kpow(cp[I]->a, 4));
        else {
            W *e = GR[3 + I], *f = GR[5 + I];
            tens(e, cp[I]->rj, 1);
            for (int l = 1; l < 8; l++) memcpy(f + RV[l] * 32, e + RV[l - 1] * 32, 32 * 256);
            for (int i = 0; i < 32; i++)
                for (int l = 0; l < 4; l++)
                    f[i].a[l] =
                        (V)_mm512_alignr_epi64((__m512i)e[224 + i].a[l], i ? (__m512i)e[223 + i].a[l] : __m512i{}, 7);
        }
    }
    auto grp = [&](int pc) {
        for (auto &x : co.T) {
            if (pc ? x.col != pc : x.g >= 7) continue;
            if (x.g >= 7 && !on[x.g]) {
                memset(GR[x.g], 0, N8 * 256);
                const Pub &c = *cp[x.g == 9];
                for (int u = 0; u < (x.g > 7 ? 2 : 1); u++) {
                    vector<K> g(4 * N2);
                    K w = x.g == 7 ? K(1) : u ? c.rt[13] : K(1) - c.rt[13];
                    for (int a = 0; a < 4; a++, w = mult(w)) setd(g, a * N2, w, B2, N2);
                    int j0 = (x.g == 7 ? oH : oS + 2 * (c.op == 2) + u) * 4 * N2;
                    for (int j = 0; j < 4 * N2; j++) put(GR[x.g], psx(j0 + j), g[j]);
                }
            }
            if ((x.g == 1 || x.g == 2) && x.col < oH) continue;
            ctp(s[x.col], x.w.data(), GT[x.g], 0, x.g > 6 ? r2 : nr[x.col], on[x.g], 0, D, x.col == oH ? use : 0);
            on[x.g] = 1;
        }
        TK(18)
    };
    grp(0);
    if (op < 4) {
        tens(GR[0], tj, 1);
        if (two)
            for (int k = 0; k < 4; k++) {
                for (auto &x : Qt[k]) x = x * co.mu;
                ctp(Hc, Qt[k] - 128, PP[4 + k], 0, NJ, 0, 128, 144);
            }
    }
    if (!op) {
        int lm = 1;
        for (int u = 0; u < 64; u++)
            if (use[64 + u]) lm = max(lm, min(15, u % 16 + 1));
        for (int k = 0; k < 5; k++)
            for (int l = 0; l <= lm; l++) {
                const i8 *b = bg.col[k / 2 & 1] + k / 4;
                int h = k & 1;
                V *d = Dd + (k * 16 + l) * N8;
                for (int j = 0; j < NJ; j += 64) {
                    __m512i y[6];
                    for (int i = 0; i < 4; i++) y[i] = _mm512_loadu_si512(b + (64 * h + 4 * l + i) * NS + j);
                    y[4] = _mm512_loadu_si512(b + (128 + 16 * h + l) * NS + j);
                    y[5] = _mm512_loadu_si512(b + (160 + h) * NS + j);
                    __m512i a = _mm512_add_epi8(y[0], _mm512_slli_epi16(y[1] & _mm512_set1_epi8(31), 3)),
                            c = _mm512_add_epi8(y[2], _mm512_slli_epi16(y[3] & _mm512_set1_epi8(31), 3));
                    for (int u = 0; u < 8; u++)
                        d[RV[u] * 32 + j / 64] = FMA(
                            CV(a, u), S(0x1p-56),
                            FMA(CV(c, u), S(0x1p-50),
                                FMA(CV(y[4], u), S(0x1p-44), CV(y[5], u) * S((l ? 35108 : 35108 - 65536) * 0x1p-56))));
                }
            }
        for (int k = 0; k < 4; k++) {
            V *d = Dd + k * 16 * N8;
            for (int i = 0; i < (lm + 1) * N8; i++) d[i] = d[i + 16 * N8] - d[i];
            for (int j = 0; j < NJ; j += 64) {
                __m512i y = _mm512_load_si512(bg.col[k / 2] + (160 + (k & 1)) * NS + j);
                for (int u = 0; u < 8; u++) {
                    V f = CV(y, u);
                    d[RV[u] * 32 + j / 64] -= f * S(0x1p-56);
                    if (!(OFFM & oPAD)) d[N8 + RV[u] * 32 + j / 64] += f * S(0x1p-39);
                }
            }
            K lk = co.l5 * co.ek[k], th = p.fe;
            W x = bc(lk);
#define SM(w, d)                                                                                                 \
    W {                                                                                                          \
        {                                                                                                        \
            red(w.a[0] * d) + FMA(w.a[0], d, -(w.a[0] * d)), red(w.a[1] * d) + FMA(w.a[1], d, -(w.a[1] * d)),    \
                red(w.a[2] * d) + FMA(w.a[2], d, -(w.a[2] * d)), red(w.a[3] * d) + FMA(w.a[3], d, -(w.a[3] * d)) \
        }                                                                                                        \
    }
            for (int i = 0; i < N8; i++) GT[0][i] = rd(GT[0][i] + SM(x, d[i]));
            int top = 16;
            while (top && !use[63 + 16 * k + top]) top--;
            if (!top) continue;
            ctp(Hc, wa.data(), tm, 0, NJ, 0, 64 + 16 * k, 80 + 16 * k, use);
            for (int c = 0; c < top; c++, th = th * p.fe) {
                W y = bc(lk * (c ? th : th - K(1)));
                for (int i = 0; i < N8; i++) T2[i] = c ? rd(T2[i] + SM(y, d[c * N8 + i])) : SM(y, d[i]);
                if (!use[64 + 16 * k + c]) continue;
                W *m = mY + P8 * 2 * np++, *Y = m + P8, z = bc(co.l4 * co.ek[k] * wa[c]);
                memset(m, 0, N8 * 256);
                for (int j = 0; j < NJ; j += 64) {
                    __m512i q = _mm512_load_si512(Hc + (64 + 16 * k + c) * NS + j);
                    for (int u = 0; u < 8; u++) m[RV[u] * 32 + j / 64].a[0] = CV(q, u) * S(0x1p-56);
                }
                for (int i = 0; i < N8; i++)
                    Y[i] = rd(c < 15 ? T2[i] + tm[i] * z + SM(x, d[(c + 1) * N8 + i]) : T2[i] + tm[i] * z);
            }
        }
    }
    int tg[10] = {0};
    K tq[5][LN], sc[5], f0[5], f1[5];
    for (int g : {1, 3, 4}) {
        const Pub &c = g > 1 ? *cp[g - 3] : p;
        tg[g] = g > 1 && !c.op ? 2 : 1;
        sc[g] = K(1);
        K y = kpow(c.a, 4);
        for (int b = 0; b < LN; b++, y = y * y) tq[g][b] = tg[g] == 2 ? c.rj[b] : y;
    }
    vector<W *> BN;
    if (op < 4) {
        for (int i = 0; i < 4; i++) {
            BN.push_back(Ef[i]);
            BN.push_back(PP[i]);
            BN.push_back(Ph[i]);
            if (two) BN.push_back(PP[4 + i]);
        }
        BN.push_back(GT[0]);
        for (int i = 0; i < 2 * np; i++) BN.push_back(mY + P8 * i);
    }
    K rq = co.c0, rT = p.vn[0] + co.mu * p.vn[1], pr(1), qq[3], tc[7], kP[4], kQ_[4], kF[4], kM[4], kK[4], kc[64],
      kD[64], kW, kc0, RW[12];
    TK(13)
    K nl[7];
    auto evl = [&](int r, K xx) {
        int hh = r < LN - 3 ? N8 >> (r + 1) : 1, hp = r - 1 < LN - 3 ? N8 >> r : 1;
        double t1 = now();
        K ln[3], tau = tj[jo(r < LN ? r : 0)];
        for (auto &y : nl) y = K();
        {
            {
                W a, c;
                memset(&a, 0, 256);
                c = a;
                for (int g = 1; g < 10; g++)
                    if (on[g]) {
                        W *x = GT[g], *y = GR[g];
                        if (r == LN) break;
                        if (r) {
                            bnz(x, hp, xx);
                            if (tg[g])
                                sc[g] = f0[g] + f1[g] * xx;
                            else
                                bnz(y, hp, xx);
                        }
                        if (r >= LN - 3) {
                            split(x, NJ >> (r + 1));
                            split(y, NJ >> (r + 1));
                        }
                        if (tg[g]) {
                            W u, v;
                            memset(&u, 0, 256);
                            v = u;
                            for (int i = 0; i < hh; i++) {
                                if (tg[g] == 2) y[i] = rd(y[i] + y[i + hh]);
                                if (z2(x[i], x[i + hh])) continue;
                                u = u + x[i] * y[i];
                                v = v + x[i + hh] * y[i];
                            }
                            K q = tq[g][jo(r)];
                            f0[g] = tg[g] == 2 ? sc[g] * (K(1) - q) : sc[g];
                            f1[g] = sc[g] * q - f0[g];
                            a = a + rd(u) * bc(f0[g]);
                            c = c + rd(v - u) * bc(f1[g]);
                            continue;
                        }
                        for (int i = 0; i < hh; i++) {
                            if (g > 6 ? z2(y[i], y[i + hh]) : z2(x[i], x[i + hh])) continue;
                            a = a + x[i] * y[i];
                            c = c + (x[i + hh] - x[i]) * (y[i + hh] - y[i]);
                        }
                    }
                ln[0] = ln[0] + hsum(a);
                ln[2] = ln[2] + hsum(c);
            }
            double t2 = now();
            TM[19] += t2 - t1;
            if (r) {
                for (auto a : BN) bnd(a, hp, xx);
                rq = pev(qq, 3, xx);
                rT = pev(tc, 7, xx);
                pr = pr * eq1(tj[jo(r - 1)], xx);
            }
            if (r >= LN - 3 && r < LN) {
                for (auto a : BN) split(a, NJ >> (r + 1));
                split(GR[0], NJ >> (r + 1));
            }
            if (op < 4 && r < LN) {
                W q0, q2, ac[7], la = bc(co.la), l3 = bc(co.lf[3]);
                memset(&q0, 0, 256);
                q2 = q0;
                memset(ac, 0, sizeof ac);
                for (int i = 0; i < hh; i++) {
                    int j = i + hh;
                    W w = GR[0][i] = rd(GR[0][i] + GR[0][j]), d0 = Ef[0][j] - Ef[0][i], d1 = Ef[1][j] - Ef[1][i],
                      d2 = Ef[2][j] - Ef[2][i];
                    W u0 = (((sq(Ef[0][i]) * la + sq(Ef[1][i])) * la + sq(Ef[2][i])) * la + sq(Ef[3][i])) * l3 +
                           GT[0][i],
                      u2 = (((sq(d0) * la + sq(d1)) * la + sq(d2)) * la + sq(Ef[3][j] - Ef[3][i])) * l3;
                    for (int c = 0; c < np; c++) {
                        W *m = mY + P8 * 2 * c, *Y = m + P8;
                        u0 = u0 + m[i] * Y[i];
                        u2 = u2 + (m[j] - m[i]) * (Y[j] - Y[i]);
                    }
                    q0 = q0 + w * rd(u0);
                    q2 = q2 + w * rd(u2);
                    W U[7], Z[7], a, b, c, df[4];
                    memset(&a, 0, 256);
                    b = c = a;
                    for (int k = 0; k < 4; k++) {
                        df[k] = Ph[k][j] - Ph[k][i];
                        a = a + PP[k][i] * Ph[k][i];
                        b = b + PP[k][j] * Ph[k][j];
                        c = c + (PP[k][j] - PP[k][i]) * df[k];
                    }
                    quad(a, b, c, U);
                    if (two) {
                        memset(&a, 0, 256);
                        b = c = a;
                        for (int k = 0; k < 4; k++) {
                            W *y = PP[4 + k];
                            a = a + y[i] * Ph[k][i];
                            b = b + y[j] * Ph[k][j];
                            c = c + (y[j] - y[i]) * df[k];
                        }
                        quad(a, b, c, Z);
                        W x = GR[2][i], d = GR[2][j] - x;
                        for (int u = 0; u < 4; u++, x = x + d) U[u] = U[u] + Z[u] * x;
                    }
                    ext(U[0], U[1], U[2], U[3], U + 4);
                    quad(Ef[0][i] * Ef[1][i], Ef[0][j] * Ef[1][j], d0 * d1, Z);
                    W x = Ef[2][i];
                    for (int u = 0; u < 4; u++, x = x + d2) Z[u] = Z[u] * x;
                    ext(Z[0], Z[1], Z[2], Z[3], Z + 4);
                    for (int u = 0; u < 7; u++)
                        if (u != 1) ac[u] = ac[u] + U[u] * Z[u];
                }
                qq[0] = hsum(q0);
                qq[2] = hsum(q2);
                qq[1] = (rq - (K(1) - tau) * qq[0]) * kinv(tau) - qq[0] - qq[2];
                K y[7];
                for (int u = 0; u < 7; u++) y[u] = u == 1 ? rT - y[0] : hsum(ac[u]);
                for (int u = 0; u < 7; u++) {
                    tc[u] = K();
                    for (int v = 0; v < 7; v++) tc[u] = tc[u] + y[v] * IV[v][u];
                    nl[u] = tc[u] * co.l7;
                }
                K e0 = pr * (K(1) - tau), e1 = pr * (tau + tau - K(1));
                for (int i = 0; i < 3; i++) {
                    nl[i] = nl[i] + qq[i] * e0;
                    nl[i + 1] = nl[i + 1] + qq[i] * e1;
                }
            }
            nl[0] = nl[0] + ln[0];
            nl[2] = nl[2] + ln[2];
            double t3 = now();
            TM[15] += t3 - t2;
            t0 += t3 - t1;
        }
    };
    int nt = 0;
    for (auto &x : T) nt += x.n;
    int m2 = (nt + 7) / 8, M = kQ * D, m = (M + 7) / 8;
    static W *TA = al<W>(NJ * m2), *TL = al<W>(NJ * m2), *tmp = al<W>(NJ / 8), *A = al<W>((size_t)NJ / 16 * m),
             *lw = al<W>(m);
    {
        int u = 0;
        for (auto &x : T)
            for (int i = 0; i < x.n; i++, u++) {
                contract(s[x.c0 + i], x.cf.data(), tmp);
                if (x.c0 && (x.c0 - oP) % gn == g1n) {
                    TK(4) grp(x.c0);
                }
                for (int j = 0; j < NJ; j++) {
                    int ps = (j & 1) << (LN - 1) | (j >> 1 & 1) << (LN - 2) | (j >> 2 & 1) << (LN - 3) | j >> 3;
                    W &a = TA[ps * m2 + u / 8], &b = TL[ps * m2 + u / 8];
                    for (int l = 0; l < 4; l++) {
                        a.a[l][u % 8] = tmp[j / 8].a[l][j % 8];
                        b.a[l][u % 8] = cen(x.lam[(size_t)i * NJ + j].a[l]);
                    }
                }
            }
    }
    TK(4) evl(0, K());
    G sg[LN], mu[AR + 1], wb[KB];
    for (auto &x : sg) x = t.g();
    for (auto &x : wb) x = t.g();
    static vector<G> par((size_t)kk * NJ);
    for (int i = 0; i < kk; i++) parity(s[i], &par[(size_t)i * NJ], nr[i]);
    vector<G> ga[AR + 1], gb[AR + 1];
    ga[AR].resize(NJ);
    for (int j = 0; j < NJ; j++) {
        u64 w[7] = {0};
        for (int i = 0; i < KB; i++) gmac(w, wb[i], par[(size_t)(kL + i) * NJ + j]);
        ga[AR][j] = gred(w);
    }
    gb[AR] = eqg(sg, LN);
    p.app = dotg(ga[AR].data(), gb[AR].data());
    if (att == 4) p.app.a[0] ^= 1;
    t.ab(&p.app, 24);
    for (auto &x : mu) x = t.g();
    for (int I = 0; I < AR; I++) {
        ga[I].assign(&par[5 * I * NJ], &par[5 * I * NJ] + NJ);
        gb[I] = eqg(cp[I]->rho, LN);
    }
    TK(9)
    // histogram of 8-digit patterns
    static uint16_t *ix = al<uint16_t>((size_t)NJ / 8 * m * 8 + 64);
    static __m256i *H = al<__m256i>(65536);
    static W *HW = al<W>(8192);
    static double *val = al<double>(65536 * 4);
    memset(H, 0, 65536 * 32);
    auto eo = eqt(tt, 14);
    for (int i = 0; i < M; i++) put(lw, i, eo[i / D * 256 + i % D]);
    auto e3 = eqt(tj + 3, LN - 3);
    static i8 *zr = al<i8>(NJ);
    for (int i = 0; i < m; i += 4)
        for (int jb = 0; jb < NJ / 8; jb += 8)
            for (int l = 0; l < 32 && i * 8 + l < m * 8; l++) {
                int e = i * 8 + l;
                const u64 *x = (u64 *)(e < M ? s[e / D] + e % D * NS : zr);
                for (int j = jb; j < jb + 8; j++)
                    ix[(size_t)j * m * 8 + e] =
                        _pext_u64((x[j] & 0x0303030303030303) + 0x0101010101010101, 0x0303030303030303);
            }
    for (int j = 0; j < NJ / 8; j++) {
        W e = bc(e3[j]);
        for (int i = 0; i < m; i++) {
            W w = lw[i] * e;
            w = t44(w.a[0], w.a[1], w.a[2], w.a[3]);
            uint16_t *x = ix + ((size_t)j * m + i) * 8;
            for (int l = 0; l < 8; l++) _mm_prefetch((char *)(H + x[l + 32]), _MM_HINT_T0);
            for (int l = 0; l < 4; l++) {
                __m512i a = _mm512_cvtpd_epi64(w.a[l]);
                H[x[l]] += _mm512_castsi512_si256(a);
                H[x[l + 4]] += _mm512_extracti64x4_epi64(a, 1);
            }
        }
    }
    static K h0[256], h1[256];
    for (int i = 0; i < 65536; i++)
        for (int l = 0; l < 4; l++) HW[i / 8].a[l][i % 8] = H[i][l] % (i64)Q;
    {
        W a[32];
        memset(a, 0, sizeof a);
        for (int b = 0; b < 256; b++) {
            W c;
            memset(&c, 0, sizeof c);
            for (int i = 0; i < 32; i++) {
                a[i] = a[i] + HW[b * 32 + i];
                c = c + HW[b * 32 + i];
            }
            h1[b] = hsum(c);
        }
        for (int i = 0; i < 256; i++) h0[i] = get(a, i) * (K(1) - tj[2]) + h1[i] * tj[2];
    }
    K rc, v1[16];
    W v2[32], g6[6];
    p.msg.clear();
    p.gm.clear();
    static W *X = al<W>(2048), *X2 = al<W>(2048), *L = al<W>(2048);
    int rows = 0;
    TK(5)
    for (int r = 0; r < LN + 14; r++) {
        K g[5], ln[3], tau = r < LN ? tj[jo(r)] : tt[13 - (r - LN)];
        memset(g6, 0, sizeof g6);
        if (r == 0) {
            K w[16];
            for (int i = 0; i < 256; i++) {
                w[i & 15] = w[i & 15] + h0[i] * (K(1) - tj[1]);
                w[i >> 4] = w[i >> 4] + h0[i] * tj[1];
            }
            W a[2], b[2], c[2];
            for (int i = 0; i < 16; i++) {
                put(a, i, K((i & 3) - 1));
                put(b, i, K((i >> 2) - 1));
                put(c, i, w[i]);
            }
            rng5(a[0], b[0], c[0], g6);
            rng5(a[1], b[1], c[1], g6);
            fin(g6, g);
        } else if (r == 1) {
            W a[32], b[32], c[32];
            for (int i = 0; i < 256; i++) {
                put(a, i, v1[i & 15]);
                put(b, i, v1[i >> 4]);
                put(c, i, h0[i]);
            }
            for (int i = 0; i < 32; i++) rng5(a[i], b[i], c[i], g6);
            fin(g6, g);
        } else if (r == 2) {
            for (int b = 0; b < 256; b++) {
                W y = bc(get(v2, b));
                for (int i = 0; i < 32; i++) rng5(v2[i], y, HW[b * 32 + i], g6);
            }
            fin(g6, g);
        }
#define GA(o) ga8((u8 *)(ix + (o) * 8), (__m256d *)val)
        else if (r == 3) {
            auto rw = eqt(tj + 3, LN - 4);
            size_t h = (size_t)NJ / 16 * m;
            for (int j = 0; j < NJ / 16; j++) {
                W q[6];
                memset(q, 0, sizeof q);
                for (int i = 0; i < m; i++) rng5(GA((size_t)j * m + i), GA(h + (size_t)j * m + i), lw[i], q);
                W x = bc(rw[j]);
                for (int i = 0; i < 6; i++) g6[i] = g6[i] + rd(q[i]) * x;
            }
            fin(g6, g);
        } else if (r < LN) {
            rows = NJ >> r;
            rround(A, rows, m, lw, eqt(tj + 3, LN - 1 - r).data(), g);
        } else if (r < LN + 11) {
            rows = 2048 >> (r - LN);
            W w;
            auto e = eqt(tt, 3);
            for (int i = 0; i < 8; i++) put(&w, i, e[i]);
            rround(X, rows, 1, &w, eqt(tt + 3, 10 - (r - LN)).data(), g);
            lround(X2, L, rows / 2, ln);
        } else {
            int h = 4 >> (r - LN - 11);
            auto e = eqt(tt, LN + 13 - r);
            W w, a = X[0], b = L[0], a2 = X2[0];
            memset(&w, 0, sizeof w);
            memset(X, 0, 512);
            memset(X2, 0, 512);
            memset(L, 0, 512);
            for (int i = 0; i < h; i++) {
                put(&w, i, e[i]);
                put(X, i, get(&a, i));
                put(X + 1, i, get(&a, i + h));
                put(X2, i, get(&a2, i));
                put(X2 + 1, i, get(&a2, i + h));
                put(L, i, get(&b, i));
                put(L + 1, i, get(&b, i + h));
            }
            rng5(X[0], X[1], w, g6);
            fin(g6, g);
            lround(X2, L, 1, ln);
            rows = 2;
        }
        if (r < LN) lround(TA, TL, (size_t)(NJ >> (r + 1)) * m2, ln);
        if (r >= LN)
            for (auto &y : nl) y = K();
        if (r < LN)
            ;
        else if (op < 4) {
            double t1 = now();
            int s_ = r - LN;
            static K hf = finv(2);
            kc0 = kc0 * hf;
            nl[0] = kc0;
            auto m3 = [&](K a, K a1, K b, K b1, K c, K c1) {
                a1 = a1 - a;
                b1 = b1 - b;
                c1 = c1 - c;
                K x = a * b, y = a * b1 + a1 * b, z = a1 * b1;
                nl[0] = nl[0] + x * c;
                nl[1] = nl[1] + x * c1 + y * c;
                nl[2] = nl[2] + y * c1 + z * c;
                nl[3] = nl[3] + z * c1;
            };
            if (s_ < 2) {
                int h = 2 >> s_;
                K w = pr * co.l4;
                for (int k = 0; k < h; k++) {
                    m3(kP[k] + kQ_[k] * RW[2], kP[k + h] + kQ_[k + h] * RW[2], kF[k], kF[k + h], kW, kW);
                    m3(kM[k], kM[k + h], kM[k], kM[k + h], kK[k] * w, kK[k + h] * w);
                }
            }
            if (s_ < 6 && !op) {
                int h = 32 >> s_, n = s_ < 2 ? 16 : h;
                K w = pr * co.l5;
                for (int i0 = 0; i0 < h; i0 += n) {
                    K x, y, z;
                    for (int i = i0; i < i0 + n; i++) {
                        x = x + kc[i] * kD[i];
                        y = y + kc[i + h] * kD[i + h];
                        z = z + (kc[i + h] - kc[i]) * (kD[i + h] - kD[i]);
                    }
                    y = y - x - z;
                    K c = kK[i0 / 16] * w, c1 = s_ < 2 ? kK[(i0 + h) / 16] * w - c : K();
                    nl[0] = nl[0] + x * c;
                    nl[1] = nl[1] + x * c1 + y * c;
                    nl[2] = nl[2] + y * c1 + z * c;
                    nl[3] = nl[3] + z * c1;
                }
            }
            t1 = now() - t1;
            TM[16] += t1;
            t0 += t1;
        }
        g[1] = (rc - (K(1) - tau) * g[0]) * kinv(tau) - g[0] - g[2] - g[3] - g[4];
        K e0 = pref * (K(1) - tau), e1 = pref * (tau + tau - K(1)), mm[7];
        for (int i = 0; i < 5; i++) {
            mm[i] = mm[i] + g[i] * e0;
            mm[i + 1] = g[i] * e1;
        }
        for (int i = 0; i < 3; i++) mm[i] = mm[i] + ln[i];
        for (int i = 0; i < 7; i++) mm[i] = mm[i] + nl[i];
        mm[1] = mm[1] + cl - mm[0] - pev(mm, 7, K(1));
        p.msg.insert(p.msg.end(), mm, mm + 7);
        t.ab(mm, r < LN ? 224 : 192);
        if (r < LN) {
            int h = NJ >> (r + 1);
            G q[3];
            for (int I = 0; I <= AR; I++) {
                u64 a[7] = {0}, b[7] = {0}, c[7] = {0};
                G *x = ga[I].data(), *y = gb[I].data();
                for (int j = 0; j < h; j++) {
                    gmac(a, x[j], y[j]);
                    gmac(b, x[j + h], y[j + h]);
                    gmac(c, x[j] + x[j + h], y[j] + y[j + h]);
                }
                G u = gred(a), w = gred(c);
                q[0] = q[0] + mu[I] * u;
                q[1] = q[1] + mu[I] * (u + w + gred(b));
                q[2] = q[2] + mu[I] * w;
            }
            p.gm.insert(p.gm.end(), q, q + 3);
            t.ab(q, 72);
            G z = t.g();
            p.rho[LN - 1 - r] = z;
            for (int I = 0; I <= AR; I++)
                for (int j = 0; j < h; j++) {
                    ga[I][j] = ga[I][j] + z * (ga[I][j] + ga[I][j + h]);
                    gb[I][j] = gb[I][j] + z * (gb[I][j] + gb[I][j + h]);
                }
        }
        K x = t.k();
        cl = pev(mm, 7, x);
        rc = pev(g, 5, x);
        pref = pref * eq1(tau, x);
        if (r < LN) {
            p.rj[jo(r)] = x;
            size_t h = (size_t)(NJ >> (r + 1)) * m2;
            evl(r + 1, x);
            bnd(TA, h, x);
            bnd(TL, h, x);
        } else {
            p.rt[13 - (r - LN)] = x;
            int s_ = r - LN;
            if (op < 4) {
                double t1 = now();
                if (s_ < 2)
                    for (K *a : {kP, kQ_, kF, kM, kK})
                        for (int i = 0, h = 2 >> s_; i < h; i++) a[i] = a[i] + x * (a[i + h] - a[i]);
                if (s_ < 6)
                    for (K *a : {kc, kD})
                        for (int i = 0, h = 32 >> s_; i < h; i++) a[i] = a[i] + x * (a[i + h] - a[i]);
                if (s_ == 1) kc0 = kc0 + kW * (kP[0] + kQ_[0] * RW[2]) * kF[0] + pr * co.l4 * kK[0] * kM[0] * kM[0];
                if (s_ == 5 && !op) kc0 = kc0 + pr * co.l5 * kK[0] * kc[0] * kD[0];
                t1 = now() - t1;
                TM[16] += t1;
                t0 += t1;
            }
        }
        if (r == 0)
            for (int i = 0; i < 16; i++) v1[i] = K((i & 3) - 1) + x * K((i >> 2) - (i & 3));
        else if (r == 1)
            for (int i = 0; i < 256; i++) put(v2, i, v1[i & 15] + x * (v1[i >> 4] - v1[i & 15]));
        else if (r == 2) {
            for (int b = 0; b < 256; b++) {
                K y = get(v2, b), w = y * x;
                y = y - w;
                for (int c = 0; c < 4; c++) {
                    val[b * 4 + c] = cen(y.a[c]);
                    val[1024 + b * 4 + c] = cen(w.a[c]);
                }
            }
            TK(5)
        } else if (r == 3) {
            W y = bc(x);
            size_t h = (size_t)NJ / 16 * m;
            for (size_t i = 0; i < h; i++) {
                W a = GA(i);
                A[i] = rd(a + (GA(h + i) - a) * y);
            }
            TK(11)
        } else if (r < LN)
            bnd(A, (size_t)rows / 2 * m, x);
        else {
            bnd(X, rows / 2, x);
            bnd(X2, rows / 2, x);
            bnd(L, rows / 2, x);
        }
        if (r == LN - 1) {
            TK(6) auto e = eqt(p.rj, LN);
            for (int j = 0; j < NJ; j++) put(tmp, j, e[j]);
            for (int i = att ? 0 : kQ; i < kk; i++) evalV(s[i], tmp, &o.Vv[i * D], nr[i]);
            TK(8) memset(X, 0, 2048 * 256);
            memset(L, 0, 2048 * 256);
            for (int i = 0; i < M; i++) {
                if (!att) o.Vv[i] = get(A, i);
                put(X, i / D * 256 + i % D, o.Vv[i]);
            }
            memcpy(X2, X, 2048 * 256);
            for (int i = M; i < kL * D; i++) put(X2, i / D * 256 + i % D, o.Vv[i]);
            int u = 0;
            for (auto &y : T) {
                W cf[32];
                for (int c = 0; c < 256; c++) put(cf, c, y.cf[c]);
                for (int i = 0; i < y.n; i++, u++) {
                    W w = bc(get(TL, u));
                    for (int c = 0; c < 32; c++) L[(y.c0 + i) * 32 + c] = L[(y.c0 + i) * 32 + c] + w * cf[c];
                }
            }
            TK(7)
            roww(p, cp, tj, e.data(), RW);
            for (auto &y : co.T) {
                W cf[21], w = bc(RW[y.g]);
                memset(cf + 20, 0, 256);
                for (int c = 0; c < D; c++) put(cf, c, y.w[c]);
                for (int c = 0; c < 21; c++) L[y.col * 32 + c] = rd(L[y.col * 32 + c] + w * cf[c]);
            }
            for (auto &y : p.t) y = K();
            if (op < 4) {
                const K *vh = &o.Vv[oH * D];
                for (int k = 0; k < 4; k++) {
                    p.t[k] = get(Ef[k], 0);
                    kc0 = kc0 + co.lf[k] * p.t[k] * p.t[k];
                    kP[k] = get(PP[k], 0);
                    kF[k] = get(Ph[k], 0);
                    kK[k] = co.ek[k];
                    if (two)
                        kQ_[k] = get(PP[4 + k], 0);
                    else
                        for (int i = 0; i < 16; i++) kQ_[k] = kQ_[k] + Qt[k][i] * vh[128 + i];
                    K sf, th[16];
                    th[0] = p.fe;
                    for (int i = 1; i < 16; i++) th[i] = th[i - 1] * p.fe;
                    for (int l = 15; l >= 0; l--) {
                        kM[k] = kM[k] + wa[l] * vh[64 + 16 * k + l];
                        sf = sf + vh[64 + 16 * k + l];
                        kc[k * 16 + l] = sf * th[l] + (l ? vh[63 + 16 * k + l] : K(1) - sf);
                    }
                }
                kc0 = kc0 * pr;
                kW = co.l7 * p.t[0] * p.t[1] * p.t[2];
                if (!two) RW[2] = K();
                if (!op) {
                    for (int i = 0; i < N8; i++)
                        for (int l = 0; l < 4; l++) {
                            V h = _mm512_roundscale_pd(tmp[i].a[l] * S(0x1p-18), 0);
                            T2[i].a[l] = h;
                            tm[i].a[l] = tmp[i].a[l] - h * S(0x1p18);
                        }
                    K y[5][17];
                    static W ya[85][2];
                    memset(ya, 0, sizeof ya);
#define L8(u) _mm512_cvtepi8_epi32(_mm_loadu_si128((__m128i *)(b + (u) * NS + j)))
                    for (int jb = 0; jb < bg.nr; jb += 256)
                        for (int k = 0; k < 5; k++)
                            for (int l = 0; l < 17; l++) {
                                const i8 *b = bg.col[k / 2 & 1] + k / 4;
                                int h = k & 1, u = 64 * h + 4 * l;
                                for (int q = 0; q < 4; q++)
                                    for (int v = 0; v < 256; v += 64)
                                        _mm_prefetch((char *)(b + (u + 4 + q) * NS + jb + v), _MM_HINT_T0);
                                W a = ya[k * 17 + l][0], c = ya[k * 17 + l][1];
                                for (int j = jb; j < jb + 256; j += 16) {
                                    __m512i w = l == 16
                                                    ? L8(160 + h)
                                                    : _mm512_add_epi32(
                                                          _mm512_add_epi32(
                                                              _mm512_add_epi32(L8(u), _mm512_slli_epi32(L8(u + 1), 3)),
                                                              _mm512_add_epi32(_mm512_slli_epi32(L8(u + 2), 6),
                                                                               _mm512_slli_epi32(L8(u + 3), 9))),
                                                          _mm512_slli_epi32(L8(128 + 16 * h + l), 12));
                                    V d = _mm512_cvtepi32_pd(_mm512_castsi512_si256(w)),
                                      d2 = _mm512_cvtepi32_pd(_mm512_extracti64x4_epi64(w, 1));
                                    for (int q = 0; q < 4; q++) {
                                        a.a[q] = FMA(d2, tm[j / 8 + 1].a[q], FMA(d, tm[j / 8].a[q], a.a[q]));
                                        c.a[q] = FMA(d2, T2[j / 8 + 1].a[q], FMA(d, T2[j / 8].a[q], c.a[q]));
                                    }
                                }
                                ya[k * 17 + l][0] = a;
                                ya[k * 17 + l][1] = c;
                            }
                    for (int k = 0; k < 5; k++)
                        for (int l = 16; l >= 0; l--) {
                            W &a = ya[k * 17 + l][0], &c = ya[k * 17 + l][1];
                            for (int q = 0; q < 4; q++) a.a[q] += red(red(red(c.a[q]) * S(512)) * S(512));
                            y[k][l] = hsum(a);
                        }
                    for (int k = 0; k < 4; k++) {
                        K f = y[k + 1][16] - y[k][16], g_ = f * K(35108);
                        for (int l = 0; l < 16; l++) kD[k * 16 + l] = y[k + 1][l] - y[k][l] + g_;
                        kD[k * 16] = kD[k * 16] - f * K(65536) - y[k][16];
                        if (!(OFFM & oPAD)) kD[k * 16 + 1] = kD[k * 16 + 1] + y[k][16] * K(131072);
                    }
                }
            }
            TK(16)
        }
    }
    p.v = get(X, 0);
    p.v2 = get(X2, 0);
    if (op < 4) {
        K e0(1);
        for (int b = 8; b < 12; b++) e0 = e0 * (K(1) - p.rt[b]);
        p.t[4] = kP[0];
        p.t[5] = two ? kQ_[0] * kinv(co.mu) : kQ_[0];
        p.t[6] = kM[0];
        p.t[7] = kc[0] - e0;
        p.t[8] = kF[0];
        p.t[9] = kD[0];
    }
    TK(7) if (hkT) {
        gcp = cp;
        hkT(p);
    }
    auto eg = eqg(p.rho, LN);
    for (int i = 0; i < kk; i++) p.y[i] = dotg(&par[(size_t)i * NJ], eg.data(), nr[i]);
    if (att == 5) p.y[2].a[0] ^= 1;
    if (att == 6) o.Vv[kL * D].a[0] ^= 1;
    if (att == 8) o.Vv[oS * D + 3].a[0] ^= 1;
    if (att == 9) o.Vv[oH * D + 3].a[0] ^= 1;
    TK(9)
    u64 &u10 = o.Vv[kL * D].a[0];
    if (att == 10) u10 -= (1ULL << 36) - Q;
    mkD(o, 1, p.Dc.data());
    if (att == 10)
        u10 += (1ULL << 36) + (u10 > Q / 2 || u10 + B2 / 2 * ((ipw(B2, N2) - 1) / (B2 - 1)) >> 36 ? 1 : 2) * Q;
    TK(2) t.ab(&p.v, 64);
    t.ab(p.t, 320);
    t.ab(p.y.data(), 24 * kk);
    t.ab(&p.Dc[g1n * E], 8 * g2n * E);
    for (p.nonce = 0;; p.nonce++) {
        chal(t, p);
        fold(s.data(), kk, p.c.data(), o.z, ck, nr);
        tries++;
        if (p.nonce > 40) break;
        int bad = 0;
        for (size_t i = 0; i < CS; i++) bad |= (o.z[i] + 512) >> 10;
        if (!bad) break;
    }
    TK(10)
}
