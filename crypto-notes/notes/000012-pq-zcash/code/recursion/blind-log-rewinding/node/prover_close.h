// prover_close.h: node prover (round 2, closing)
#include "prover_commit.h"
#define NA (5 + NR) // weights of a row: 4 symbol vectors, Id scalars (13 packs, tie, phase, 1), raw lanes
#define XSS (30 * 17 + 1)
static V *XS, *X0;
static KV (*AL)[128][NA];
static SinkP SP[2];
#define XSp(x) ((KQ *)(XS + (long)(x) * XSS))
#define X0p(c, x) ((KQ *)(X0 + ((long)(c) * 128 + (x)) * XSS))
static SE LE[128];
NI void fold1(const NT &T, const NRec *r, const C2 *c, SinkP &S, int cls, KV (*A)[NA]) {
    KV t, u, UR[3], US[3], sm_;
    K g[64], l0 = kget(&r->LA, 0), w = dotk(&c->wa, &r->LA, 1), wj[64], ws[4][64];
    for (int b = 0; b < T.m2; b++)
        if (b < 4 * T.G && !READS[cls])
            k0(A[b]), k0(A[b] + 2), k0(A[b] + 4);
        else
            memset((void *)A[b], 0, NA * 1024);
    for (int e = 0; e < 3; e++) {
        for (int z = 0; z < 64; z++) g[z] = SC(c, sUJ + 13 * e + (z >> 3));
        aos2kv(g, &t);
        km(&t, &T8, UR + e);
        for (int z = 0; z < 64; z++)
            g[z] = z < 4 ? sm(SC(c, sUJ + 13 * e + 8), tau(2 * z)) : z < 8 ? SC(c, sUJ + 13 * e + 5 + z) : K0;
        aos2kv(g, US + e);
    }
    kms(&c->wb, w, &u);
    kv2aos(&u, wj);
    for (int s = 0; s < 4; s++) put(&u, SC(c, sUS + s), 64, ws[s]);
    for (int i = 0; i < 2 * T.G; i++)
        if (S.TU[i]) dots(S.TR[64 * i].p, 17, LE, 1, 64, A[2 * i + (i & 1)][i & 1 ? 0 : 2].p);
    for (int j = 0; j < T.G; j++) {
        if (!(j & 3)) dots((V *)S.TS[16 * j], 16, LE, 1, 64, sm_.p);
        for (int e = 0; e < 2; e++) {
            KV *o = e ? A[4 * j + 3] : A[4 * j] + 2;
            kpz(&sm_, 255, ROT[(64 - 8 * (2 * (j & 3) + e)) & 63], o + 1);
        }
        if (S.mx[j]) {
            kmz(S.rp + j, S.mx[j], &t);
            K s = dotk(&t, &r->LA, 1);
            for (int k = 0; k < 4; k++) kset(A[4 * j] + 3, 8 + NPR + k, sm(s, SC(c, sLX + k)));
        }
        if (S.SU >> j & 1) {
            aos2kv(S.SW[j], &t);
            kset(A[4 * j] + 3, 12 + NPR, dotk(&t, &r->LA, 1));
        }
        kb(wj[j], &u);
        for (int e = 0; e < 3; e++) {
            km(UR + e, &u, A[4 * j + e]);
            km(US + e, &u, A[4 * j + e] + 1);
            A[4 * j + e + 1][2] = A[4 * j + e][0];
            A[4 * j + e + 1][3] = A[4 * j + e][1];
        }
        kpz(c->a2 + j / 4, 0x1fff, ROT[(64 - 16 * j) & 63], A[4 * j] + 4);
        for (int s = 0; s < 4; s++) kset(A[4 * j + s] + 4, 14, ws[s][j]);
    }
    kset(A[0] + 4, 15, sm(S.Y, l0));
    KV RF[2], l[WM][NR], a[4];
    rfold(&r->LA, RF);
    reads(c, cls, l);
    for (int k = 0; k < T.W; k++) {
        a2s(S.wd[k], a);
        for (int i = 0; i < 4; i++) kms(a + i, l0, A[T.gps + k] + i);
        kset(A[T.gps + k] + 4, 13, sm(l0, SC(c, sLT + k)));
        for (int h = 0; h < 2; h++)
            for (int i = 0; i < NR; i++) km(l[k] + i, RF + h, A[4 * T.G + 2 * k + h] + 5 + i);
    }
}
NI void foldr(const u64 (*M)[8], const V *s, int n, int pp, V *R t) {
    V m[16];
    UN for (int o = 0; o < 8; o++) m[o] = _mm512_set1_epi64(M[2 * pp][o]),
                                   m[8 + o] = _mm512_set1_epi64(M[2 * pp + 1][o]);
    for (int b = 0; b < n; b++, s += 208) {
        V x = ZV, y = ZV;
        UN for (int o = 0; o < 8; o += 2) {
            V e = s[o], f = s[o + 1];
            x = vx3(x, GA(e, m[o]), GA(f, m[o + 1]));
            y = vx3(y, GA(e, m[8 + o]), GA(f, m[9 + o]));
        }
        t[2 * b] = x;
        t[2 * b + 1] = y;
    }
}
NI void pnt(V *a, int m, int base, int inv) {
    for (int j = 0; j < m; j++) {
        int k = inv ? j : m - 1 - j;
        for (int s = 0; s < 1 << m; s += 2 << k) {
            int q = (base + s) >> (k + 1);
            BM t = TW[q];
            for (V *x = a + 2 * s, *y = x + (2 << k), *e = y; x < e; x += 2, y += 2) {
                V l = x[0], h = x[1], c = y[0], d = y[1];
                if (inv) c = vx(c, l), d = vx(d, h);
                if (q < 128)
                    l = vx(l, af(c, t.a)), h = vx(h, af(d, t.a));
                else
                    bma(c, d, t, l, h);
                if (!inv) c = vx(c, l), d = vx(d, h);
                x[0] = l;
                x[1] = h;
                y[0] = c;
                y[1] = d;
            }
        }
    }
}
static void vit(V *a, int n, int base) {
    int k = 31 - __builtin_clz(n), h = 1 << k, r = n - h, j = k;
    pnt(a, k, base, 1);
    if (!r) return;
    V t[128];
    memcpy(t, a, 128 * h);
    for (; j && r <= 1 << (j - 1);) {
        j--;
        BM m = TW[(base + h) >> (j + 1)];
        for (int i = 0; i < 2 << j; i += 2) bma(t[(2 << j) + i], t[(2 << j) + i + 1], m, t[i], t[i + 1]);
    }
    pnt(t, j, base + h, 0); // values at the first n points -> coefficients, n<128
    V *b = a + 2 * h;
    for (int i = 0; i < 2 * r; i++) b[i] = vx(b[i], t[i]);
    vit(b, r, base + h);
    BM m = TW[base >> (k + 1)];
    for (int i = 0; i < 2 * r; i += 2) bma(b[i], b[i + 1], m, a[i], a[i + 1]);
}
template <int NT_> AI void st2(const V *t, V *o, long so, int b0, int b1) {
    for (int b = b0; b < b1; b++) {
        V *d = o + b * so;
        if (NT_)
            _mm512_stream_si512(d, t[2 * b]), _mm512_stream_si512(d + 1, t[2 * b + 1]);
        else
            d[0] = t[2 * b], d[1] = t[2 * b + 1];
    }
}
template <int NT_> NI void ext(const NT &T, V *t, V *o0, V *o, long so, int n) {
    int m = T.m2, r = m - 64;
    V u[256];
    st2<NT_>(t, o0, so, 0, m);
    if (m == 128)
        pi128(t, 2, t, 0);
    else if (r < 0) {
        vit(t, m, 0);
        memset(t + 2 * m, 0, 128 * (128 - m));
        pn128(t, u, 2, 0);
        st2<NT_>(u, o0, so, m, 128);
    } else {
        V g[2][64];
        for (int h = 0; h < 2; h++) {
            intt64(t + h, 2, g[h], 0);
            ntt64(g[h], u + h, 2, 64);
        }
        for (int i = 0; i < 128; i++) t[i] = g[i & 1][i >> 1], t[128 + i] = i < 2 * r ? vx(t[128 + i], u[i]) : ZV;
        if (r) vit(t + 128, r, 64);
        for (int i = 0; i < 2 * r; i++) g[i & 1][i >> 1] = vx(t[i], t[128 + i]);
        for (int h = 0; h < 2; h++) ntt64(g[h], u + 128 + h, 2, 64);
        st2<NT_>(u, o0, so, m, 128);
    }
    for (int e = 128; e < n; e += 128) {
        up16<0>(t, u, e);
        lo8x<NT_>(u, o + e * so, so, e, n - e >= 128 ? 16 : (n - e + 7) / 8);
    }
}
// pairs s[x so], x<d, of degree <d -> all x<N
NI void sext(V *s, long so, int d, int N) {
    static V G[5][256];
    V t[256];
    int n = d >> 7, r = d & 127;
    for (int c = 0; c < n; c++) pi128(s + 128 * c * so, so, G[c], 128 * c);
    for (int c = n; 128 * c < N; c++) {
        V *g = G[c], *v = s + 128 * c * so;
        memset(g, 0, 16384);
        for (int k = 0; k < n; k++) {
            u16 a = 1, b = 1;
            for (int e = 0; e < n; e++)
                if (e != k) a = b16(a, WB[c ^ e]), b = b16(b, WB[k ^ e]);
            u64 m = MM[b16(a, EX[65535 - LG[b]])];
            for (int i = 0; i < 256; i++) g[i] = vx(g[i], af(G[k][i], m));
        }
        if (r) {
            pn128(g, t, 2, 128 * c);
            for (int i = 0; i < 2 * r; i++) t[i] = vx(t[i], v[(i >> 1) * so + (i & 1)]);
            vit(t, r, 128 * c);
            for (int i = 0; i < 2 * r; i++) g[i] = vx(g[i], t[i]);
            r = 0;
            n++;
        }
        pn128(g, v, so, 128 * c);
    }
}
NI void idp(const KQ *R v, K *a) {
    KV r[3], t;
    for (int p = 0; p < 16; p++) UN for (int f = 0; f < 3; f++) {
            V A[8];
            UN for (int i = 0; i < 8; i++) A[i] = v[8 * f + i].p[p];
            r[f].p[p] = pk8(A);
        }
    for (int f = 0; f < 3; f++) {
        km(r + f, &EB, &t);
        VS(a + 4 * f, h16(t.p));
    }
    a[12] = dotk(EP, (KV *)(v + 24), 1);
}
static V *SY;
#define SYp(h, x) ((KV *)(SY + ((h) * 640 + (x)) * 33))
NI void p2(const NT &T, const NRec *r, const C2 *c, int sl, K *P) {
    alignas(64) u64 M[16][8];
    for (int p = 0; p < 16; p++) VS(M[p], mats(r->LA.p[p]));
    auto A = AL[sl];
    int N2 = T.N2, N1_ = 2 * T.m2 - 1, D4 = 4 * T.m2 - 3, D3 = 3 * T.m2 - 2, nz = 1;
    for (int k = 0; k < NR; k++)
        for (int b = 4 * T.G; b < T.gps; b++) nz |= !!knz(A[b] + 5 + k) << k + 1;
    for (int lp = 0; lp < 240; lp++) {
        int l = lp >> 3, pp = lp & 7;
        V t[272];
        if (l < 26) {
            foldr(M, PLp(sl * T.gps, l), T.gps, pp, t);
            for (int w = 0; w < 2 * T.W; w++) t[2 * T.gps + w] = WV[sl][w >> 1][l].p[2 * pp + (w & 1)];
        } else
            for (int b = 0; b < 2 * T.m2; b++) t[b] = A[b >> 1][l - 26].p[2 * pp + (b & 1)];
        ext<1>(T, t, X0p(sl, 0)[l].p + 2 * pp, XSp(0)[l].p + 2 * pp, XSS, l < 25 ? D4 : N2);
    }
    _mm_sfence();
    static K E[3][640];
    static KQ I[2][256 * (1 + NR)];
    for (int x = 0; x < D4; x++) {
        KV *o = SYp(0, x), t;
        KQ *v = x < 128 ? X0p(sl, x) : XSp(x);
        pf_ = (char *)v + 64 * XSS;
        fwK(v, o);
        E[0][x] = dotk(o, (KV *)(v + 26), 2, 17);
        if (x < D3) {
            bkK(v, o = SYp(1, x));
            t = o[1];
            muxK(v, o);
            E[1][x] = dotk(o, (KV *)(v + 28), 2, 17);
            o[1] = t;
        }
        if (x < T.m2) {
            alignas(64) K a[64] = {};
            idp(v, a);
            a[12] = kx(a[12], sm(kget((KV *)(v + 25), 20), tau(8)));
            a[13] = tiev(c, ULs, v->p, 17);
            k0(&t);
            kv8((KV *)(v + 25), _mm512_maskz_mov_epi8(15, C8), &t);
            a[14] = hs(&t);
            a[15] = K1;
            aos2kv(a, (KV *)(I[0] + x));
            for (int k = 0; k < NR; k++)
                if (nz >> k & 2) I[0][256 * (1 + k) + x] = v[RL[k]];
        }
    }
    pf_ = 0;
    memset(E[2], 0, 4096);
    for (int h = 0; h < 2; h++) {
        int d = h ? D3 : D4, n = N2;
        pf_ = (char *)SYp(h, 0);
        PF(33 * n) for (int p = 0; p < 32; p += 2) sext(SYp(h, 0)->p + p, 33, d, n);
        for (int x = d; x < n; x++) {
            KQ *v = x < 128 ? X0p(sl, x) : XSp(x);
            pf_ = (char *)(v + 25) + 128 * XSS;
            PF(85) if (h) muxK(v, SYp(1, x));
            E[h][x] = dotk(SYp(h, x), (KV *)(v + 26 + 2 * h), 2, 17);
        }
    }
    pf_ = 0;
    for (int k = 0; k <= NR; k++)
        if (nz >> k & 1) {
            for (int pp = 0; pp < 16; pp++) {
                V t[272], *o = I[pp & 1][256 * k].p + (pp & 14);
                for (int b = 0; b < 2 * T.m2; b++)
                    t[b] = pp & 1 ? A[b >> 1][4 + k].p[pp - 1 + (b & 1)] : o[17 * (b >> 1) + (b & 1)];
                ext<0>(T, t, o, o, 17, N1_);
            }
            for (int x = 0; x < N1_; x++)
                E[2][x] = kx(E[2][x], dotk((KV *)(I[0] + 256 * k + x), (KV *)(I[1] + 256 * k + x), 1));
        }
    itft(E[0], N2, 0);
    itft(E[1], N2, 0);
    itft(E[2], N1_, 0);
    for (int i = 0; i < N2; i++) P[i] = kx(E[0][i], kx(E[1][i], i < N1_ ? E[2][i] : K0));
}
static KV VC[2][26];
static K AC_[2][256];
static void symall(const KV *v, K *S) {
    KV s[4];
    sym(v, s);
    s2a(s, S);
    memset(S + P1_, 0, 16 * (256 - P1_));
    S[P1_] = K1;
    K u[2] = {dotk(v, UCp[0], 26), dotk(v, UCp[1], 26)};
    for (int y = 0; y < NTY; y++) {
        S[PU_ + y] = u[y >> 1];
        for (int k = 0; k < NR; k++) S[PU_ + y] = kx(S[PU_ + y], dotk(v + RL[k], RD_[y] + k, 1));
    }
}
NI void hword(const NT &T, const NRec *r, int sl, K *H) {
    KV t, a[5], s[4];
    K *A = AC_[sl], S[256];
    for (int b = 0; b < T.m2; b += 14)
        for (int l = 0; l < 26; l++) {
            dots(X0p(sl, b)[l].p, XSS, LE + b, 1, T.m2 - b < 14 ? T.m2 - b : 14, b ? t.p : VC[sl][l].p);
            if (b) ka(VC[sl] + l, &t);
        }
    for (int i = 0; i < 5; i++) dots(AL[sl][0][i].p, 16 * NA, LE, 1, T.m2, a[i].p);
    s2a(a, A);
    memset(A + P1_, 0, 16 * (256 - P1_));
    A[P1_] = kget(a + 4, 15);
    A[PU_ + r->cls[sl]] = K1;
    symall(VC[sl], S);
    load(S, 256, s);
    static u8 h[16][576];
    memset(h, 0, sizeof h);
    for (int p = 0; p < MS; p++) {
        kb(A[p], a);
        for (int e = 0; 64 * e < MS; e++) {
            km(s + e, a, &t);
            UN for (int i = 0; i < 16; i++) {
                u8 *o = h[i] + MS - 1 - p + 64 * e;
                VS(o, vx(VL(o), t.p[i]));
            }
        }
    }
    K o[448];
    for (int e = 0; e < 7; e++) {
        for (int i = 0; i < 16; i++) t.p[i] = VL(h[i] + 64 * e);
        kv2aos(&t, o + 64 * e);
    }
    memcpy(H, o, 16 * (2 * MS - 1));
}
static void vat(const NT &T, K z, KV *v) {
    K l[64];
    SE e[2];
    KV t;
    lag(&z, 1, 0, &t);
    kv2aos(&t, l);
    for (int c = 0; c < T.f; c++) sex(l[c], e + c);
    for (int i = 0; i < 26; i++) dots(VC[0][i].p, 26 * 16, e, 1, T.f, v[i].p);
}
static void vput(const KV *v, K *o) {
    for (int i = 0; i < 26; i++) kv2aos(v + i, WA + 64 * i);
    memcpy(o, WA, 16 * KK);
}
static void p_init(int f, long n, int nb) {
    d_init();
    ZP = (V *)big(5 * 72 * 600 * 128);
    AL = (KV(*)[128][NA])big(f * sizeof AL[0]);
    PL = (V *)big(f * 128 * 208 * 64);
    F = (V *)big((nb + 8) * 128 * 26 * 64);
    IO = (u64(*)[2][32])big(f * 2048 * 512);
    CW0 = (V *)big(nb + 8 << 18);
    CW = (V *)big(n * nb * 128);
    MT = (V *)big(n * 128 + 4096);
    XS = (V *)big(649 * XSS * 64);
    X0 = (V *)big((f * 128 + 1) * XSS * 64);
    WV = (KV(*)[WM][26])big(f * sizeof WV[0]);
    SP->TR = (KQ *)big(f * 4096 * 1088);
    SP->TS = (K(*)[64])big(f << 19);
    for (int c = 1; c < f; c++) SP[c].TR = SP->TR + 4096 * c, SP[c].TS = SP->TS + 512 * c;
    md_init();
    SY = (V *)big(1280 * 33 * 64);
}
