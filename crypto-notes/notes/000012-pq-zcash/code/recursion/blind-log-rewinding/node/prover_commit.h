// prover_commit.h: node prover (witness, commitment, g and z, round 1)
#include "check.h"
static V *PL, *F, *CW0, *CW, *MT, *ZP;
static V *ST, *TT, *MI;
static u64 (*IO)[2][32];
static KV (*WV)[WM][26];
#define PLp(g, l) (PL + ((long)(g) * 26 + (l)) * 8)
#define Fp(b, z, h) (F + (((long)(b) * 64 + (z)) * 2 + (h)) * 26)
#define MTp(d) (MT + 2 * T.n - (2 * T.n >> (d)))
NI void wcall(u64 (*io)[2][32], V *p) {
    V S[32], t[8];
    UN for (int h = 0; h < 4; h++) {
        UN for (int u = 0; u < 8; u++) t[u] = VL(io[u][0] + 8 * h);
        tq8(t, S + 8 * h);
    }
    for (int r = 0; r < HR; r++) {
        rd8(S);
        if (r % 3 == 0) {
            UN for (int l = 0; l < 25; l++) p[8 * l] = l2p(S[l]);
            p[200] = _mm512_movm_epi8(1ULL << r / 3);
            if (r == 6) p[-8] = _mm512_mask_mov_epi8(p[-8], 1 << 20, p[56]);
            p += 208;
        }
        S[0] = vx(S[0], _mm512_set1_epi64(RCi(r)));
    }
    UN for (int h = 0; h < 4; h++) {
        tq8(S + 8 * h, t);
        UN for (int u = 0; u < 8; u++) VS(io[u][1] + 8 * h, t[u]);
    }
}
static void (*MASK)(u64 *);
NI void witness(const NT &T, const Rec *const *ch, const Body *const *cb) {
    for (int c = 0; c < T.f; c++) {
        Ty *y = ch[c]->ty;
        Lay *L = y->get(T.G, ch[c]);
        auto io = IO + 2048 * c;
        for (int i = 0; i < 64 * T.G; i++) memset(io[i][0], 0, 256);
        for (int i = 0; i < y->nc; i++) {
            memcpy(io[L->m[i]][0], cb[c]->In[i], 200);
        }
        MASK(io[64 * T.G - 1][0]);
        for (int j = 0; j < T.G; j++)
            for (int i = 8 * j; i < 8 * j + 8; i++) wcall(io + 8 * i, PLp(c * T.gps + 4 * j, 0) + (i & 7));
        {
            int i0;
            if (const u8 *q = y->sels(cb[c], &i0))
                for (int i = i0; i < ((NT *)y)->xp; i++) {
                    int x = L->m[i];
                    ((u8 *)(PLp(c * T.gps + 4 * (x >> 6), 25) + (x >> 3 & 7)))[20] |= q[i - i0] << (x & 7);
                }
        }
        memset((void *)WV[c], 0, sizeof WV[0]);
        y->wide(ch[c], cb[c], WV[c]);
        for (int w = 0; w < 2 * T.W; w++)
            for (int l = 0; l < 26; l++)
                for (int o = 0; o < 8; o++) PLp(c * T.gps + 4 * T.G + w, l)[o] = WV[c][w >> 1][l].p[8 * (w & 1) + o];
    }
    for (int b = 0; b < T.nb; b++)
        for (int h = 0; h < 2; h++)
            for (int l = 0; l < 26; l++) {
                V in[64];
                for (int k = 0, g = 16 * b; k < 16; k++, g++)
                    UN for (int i = 0; i < 4; i++) in[4 * k + i] = g < T.NL ? PLp(g, l)[2 * i + h] : ZV;
                t64(in, 1, Fp(b, 0, h) + l, 52);
            }
}
#define TS_ (nz + 2)
template <int NB_> NI void passA(const V *R f, V *R T, int c, int nz) {
    {
        int q = 16 * c;
        u64 m0 = MM[WB[q >> 4]], m1 = MM[WB[q >> 3]], m2[2], m3[4], m4[8];
        for (int i = 0; i < 8; i++) {
            if (i < 2) m2[i] = MM[WB[(q >> 2) + 2 * i]];
            if (i < 4) m3[i] = MM[WB[(q >> 1) + 2 * i] & 255];
            m4[i] = MM[WB[q + 2 * i] & 255];
        }
        for (int z = 0; z < nz; z++) {
            const V *s = f + 26 * z;
            V r[16];
            UN for (int i = 0; i < 16; i++) r[i] = i < 10 ? vx(s[i], af(s[i + 16], m0)) : s[i];
            UN for (int i = 0; i < 8; i++) BF(r[i], r[i + 8], m1) UN for (int h = 0; h < 2; h++)
                UN for (int i = 0; i < 4; i++) BF(r[8 * h + i], r[8 * h + i + 4], m2[h]) if (NB_ < 2) {
                UN for (int h = 0; h < 4; h++) UN for (int i = 0; i < 2; i++) BF(r[4 * h + i], r[4 * h + i + 2], m3[h])
            }
            if (NB_ < 1) {
                UN for (int h = 0; h < 8; h++) BF(r[2 * h], r[2 * h + 1], m4[h])
            }
            UN for (int i = 0; i < 16; i++) T[i * TS_ + z] = r[i];
        }
    }
    for (int k = NB_ - 1; k >= 0; k--)
        for (int l = 0; l < 16; l++)
            if (!(l >> k & 1)) {
                BM m = TW[(16 * c + l) >> (k + 1)];
                V *x = T + l * TS_, *y = x + (TS_ << k);
                for (int z = 0; z < nz; z += 2) {
                    bma(y[z], y[z + 1], m, x[z], x[z + 1]);
                    y[z] = vx(y[z], x[z]);
                    y[z + 1] = vx(y[z + 1], x[z + 1]);
                }
            }
}
AI void nat8(const V *c, V *w, V *cw, long sc) {
    UN for (int h = 0; h < 2; h++) {
        V t[8];
        UN for (int u = 0; u < 8; u++) {
            t[u] = p2(c[2 * u], h ? IH : IL, c[2 * u + 1]);
            _mm512_stream_si512(cw + u * sc + h, t[u]);
        }
        tq8(t, w + 8 * h);
    }
}
template <int M> NI void habs(const V *R c, V *R s, V mid, V *cw, long sc, V *R out) {
    V A[25];
    nat8(c, A, cw, sc);
    A[16] = mid;
    UN for (int i = 0; i < 25; i++) A[i] = i < 17 ? (M ? vx(A[i], s[i]) : A[i]) : M ? s[i] : ZV;
    kp8(A);
    if (M == 2) {
        V t[8];
        tq8(A, t);
        UN for (int u = 0; u < 8; u++) out[u] = t[u];
    } else {
        UN for (int i = 0; i < 25; i++) s[i] = A[i];
    }
}
NI void hnode(const V *R c, V *R out) {
    V A[25], t[8];
    UN for (int h = 0; h < 2; h++) {
        UN for (int u = 0; u < 8; u++) t[u] = c[2 * u + h];
        tq8(t, A + 8 * h);
    }
    A[16] = _mm512_set1_epi64(MIDC[3]);
    UN for (int i = 17; i < 25; i++) A[i] = ZV;
    kp8(A);
    tq8(A, t);
    UN for (int u = 0; u < 8; u++) out[u] = t[u];
}
NI void commit(const NT &T, NBody *B) {
    long sc = 2 * T.nb;
    int nz = 128, N = 8 * nz;
    for (int c = 0; c < T.n / N; c++) {
        if (!ST) ST = (V *)big((12800 + 16 * 514 + 512 * 80) * 64), TT = ST + 12800, MI = TT + 16 * 514;
        for (int k = 0; k < T.nb; k++) {
            int b = (k + T.cb) % T.nb;
            if (c < 16)
                passA<0>(Fp(b, 0, 0), TT, c, nz);
            else if (c < 32)
                passA<1>(Fp(b, 0, 0), TT, c, nz);
            else
                passA<2>(Fp(b, 0, 0), TT, c, nz);
            for (int l = 0; l < 16; l++) {
                int x = N * c + 64 * l;
                V t[128], u[128], *o = c > 1 ? t : CW0 + ((long)b * 2 * N + x) * 2, *y = TT + l * TS_;
                mid8x(y, u, x);
                lo8x<0>(u, o, 2, x, 8);
                for (int i = 0; i < 8; i++) {
                    V *s = ST + (8 * l + i) * 25, *m = MI + (8 * l + i) * 80, *cw = CW + (x + 8 * i) * sc + 2 * b;
                    if (b >= T.cb)
                        nat8(o + 16 * i, m + 16 * (b - T.cb), cw, sc);
                    else if (b == 0)
                        habs<0>(o + 16 * i, s, m[0], cw, sc, 0);
                    else if (b < T.cb - 1)
                        habs<1>(o + 16 * i, s, m[b], cw, sc, 0);
                    else
                        habs<2>(o + 16 * i, s, _mm512_set1_epi64(MIDC[2]), cw, sc, MTp(0) + x + 8 * i);
                }
            }
        }
        for (int d = 1; d < 8; d++)
            for (int i = (N * c) >> d; i < (N * (c + 1)) >> d; i += 8) hnode(MTp(d - 1) + 2 * i, MTp(d) + i);
        _mm_sfence();
    }
    for (int d = 8; d <= T.dep; d++)
        for (int i = 0; i < T.n >> d; i += 8) hnode(MTp(d - 1) + 2 * i, MTp(d) + i);
    memcpy(B->w[0], MTp(T.dep), 64 * T.SB);
    _mm_sfence();
}
template <int H> NI void comb(const NT &T, int h0, int nc, u16 *out, int n) {
    enum { N = 128 };
    static V E[H][2 * N + 2], AC[N][2 * H];
    static u16 r[H][2048];
    for (int k = 0; k < 2048; k += N) {
        for (int b = 0; b < T.nb; b++) {
            for (int h = 0; h < H; h++) {
                V *z = ZM(ZP, h0 + h, b, 0);
                if (nc <= 128)
                    pn128<0>(z, E[h], 2, k);
                else if (nc <= 160)
                    pn128<4>(z, E[h], 2, k);
                else
                    pn128<16>(z, E[h], 2, k);
            }
            const V *c = CW0 + ((long)b * 2048 + k) * 2;
            for (int x = 0; x < N; x++) {
                V l = c[2 * x], g = c[2 * x + 1], m = vx(l, gm(g, VB0));
                UN for (int h = 0; h < H; h++) {
                    V a = E[h][2 * x], e = E[h][2 * x + 1], p = b ? AC[x][2 * h] : ZV, q = b ? AC[x][2 * h + 1] : ZV;
                    AC[x][2 * h] = vx3(p, gm(a, l), gm(e, g));
                    AC[x][2 * h + 1] = vx3(q, gm(a, g), gm(e, m));
                }
            }
        }
        for (int i = 0; i < N * H; i += 8) {
            alignas(16) u16 s[8];
            _mm_store_si128((K *)s, l4(h16(&AC[0][0] + 2 * i)));
            for (int e = 0; e < 8; e++) r[(i + e) % H][k + (i + e) / H] = s[e];
        }
    }
    for (int h = 0; h < H; h++) {
        bi(r[h], 11);
        for (int e = 0; e < n; e++) out[H * e + h] = r[h][e];
    }
}
// ---- round 1
static V *FO, *BO, *CF, *EV, *SA;
static KQ *XW, *SK, *ES;
static KV *DA, *TA;
#define Op(P, s, x) (P + ((long)(s) * 256 + (x)) * 4)
static u64 MD[32][32]; // values at x0+w_(8k), k<8, from the derivatives along the three upper lane bits
NI void rowev(const V *R p, const u64 *R m, V *R x, int n) {
    for (int l = 0; l < n; l++, p += 8) {
        V s[8], d[8], a[4], b[4], c[4];
        UN for (int o = 0; o < 8; o++) s[o] = p[o];
        d[0] = vx(af(s[0], m[0]), af(s[1], m[1]));
        UN for (int o = 2; o < 8; o += 2) d[0] = vx3(d[0], af(s[o], m[o]), af(s[o + 1], m[o + 1]));
        UN for (int i = 0; i < 4; i++) a[i] = vx(s[2 * i], s[2 * i + 1]), b[i] = vx(s[i + (i & 2)], s[i + (i & 2) + 2]),
                                       c[i] = vx(s[i], s[i + 4]);
#define S4(v, k) vx3(vx(af(v[0], m[k]), af(v[1], m[k + 1])), af(v[2], m[k + 2]), af(v[3], m[k + 3]))
        V d1 = S4(a, 8), d2 = S4(b, 12), d4 = S4(c, 16), e = vx(a[0], a[1]), f = vx(a[2], a[3]),
          d3 = vx3(d1, af(e, m[20]), af(f, m[21])), t5 = vx(af(vx(a[0], a[2]), m[22]), af(vx(a[1], a[3]), m[23])),
          d6 = vx3(d2, af(vx(b[0], b[2]), m[24]), af(vx(b[1], b[3]), m[25])), d7 = vx3(d3, t5, af(vx(e, f), m[26]));
        V v2 = vx(d[0], d2), v4 = vx(d[0], d4), v6 = vx(v4, d6);
        x[l] = d[0];
        x[26 + l] = vx(d[0], d1);
        x[52 + l] = v2;
        x[78 + l] = vx(v2, d3);
        x[104 + l] = v4;
        x[130 + l] = vx3(v4, d1, t5);
        x[156 + l] = v6;
        x[182 + l] = vx(v6, d7);
    }
}
static void md_init() {
    static const u8 S[8] = {0, 1, 2, 4, 3, 5, 6, 7};
    for (int i = 0; i < 32; i++) {
        int x = 64 * (i >> 3) + (i & 7), k = 0;
        u8 L[64];
        for (int a = 0; a < 64; a++) {
            L[a] = 1;
            for (int b = 0; b < 6; b++) L[a] = GM[L[a]][WB[(x ^ a) >> b] ^ 1];
        }
        for (int s : S)
            for (int o = 0; o < 8; o++)
                if (!(o & s)) {
                    u8 c[8] = {};
                    for (int t = 0; t < 8; t++)
                        if (!(t & ~s))
                            for (int u = 0; u < 8; u++) c[u] ^= L[8 * (o ^ t) + u];
                    MD[i][k++] = mcols(c);
                }
    }
}
NI void tacc(const KV *R W, const V *R J, KV *R A, KV *R B, int first) {
    V e[20];
    UN for (int h = 0; h < 2; h++) {
        UN for (int i = 0; i < 9; i++) e[10 * h + i] = J[12 * h + i / 3 * 4 + i % 3];
        e[10 * h + 9] = _mm512_mask_blend_epi8(
            0x0404040404040404ULL,
            _mm512_mask_blend_epi8(0x0202020202020202ULL, J[12 * h + 3], _mm512_slli_epi64(J[12 * h + 7], 8)),
            _mm512_slli_epi64(J[12 * h + 11], 16));
    }
    for (int p = 0; p < 16; p++) {
        V a = first ? ZV : A->p[p], b = first ? ZV : B->p[p];
        UN for (int f = 0; f < 10; f += 2) {
            V u = W[f].p[p], v = W[f + 1].p[p];
            asm("" : "+v"(u), "+v"(v));
            a = vx3(a, gm(e[f], u), gm(e[f + 1], v));
            b = vx3(b, gm(e[10 + f], u), gm(e[11 + f], v));
        }
        A->p[p] = a;
        B->p[p] = b;
    }
}
NI void evals(const V *s, long ss, V *R E, long es) {
    for (int c = 0; c < 4; c++) {
        V k[64];
        intt64(s + 64 * c * ss, ss, k, 64 * c);
        for (int h = 0; h < 2; h++) {
            V *o = E + (128 * c + 64 * h) * es;
            if (h != c)
                ntt64(k, o, es, 64 * h);
            else
                for (int a = 0; a < 64; a++) o[a * es] = s[(64 * c + a) * ss];
        }
    }
}
static void text(const KQ *t, KQ *o) {
    for (int p = 0; p < 16; p++) {
        V k[64];
        intt64(t->p + p, 17, k, 0);
        ntt64(k, o->p + p, 17, 64);
    }
}
#define ES_ 513
template <int N> NI void dacc(const V *u, const V *v, int x) {
    for (int c = 0; c < 4; c += 2) {
        V e[2][N][3], *D = DA[128 * c + x].p, *F = D + 2048;
        UN for (int h = 0; h < 2; h++) UN for (int i = 0; i < N; i++) {
            V a = EV[2 * i * ES_ + 128 * (c + h) + x], b = EV[(2 * i + 1) * ES_ + 128 * (c + h) + x];
            e[h][i][0] = b;
            e[h][i][1] = vx(a, b);
            e[h][i][2] = vx(a, gm(b, _mm512_set1_epi8(B0 ^ 1)));
        }
        for (int p = 0; p < 16; p += 2) {
            V l[2] = {D[p], F[p]}, g[2] = {D[p + 1], F[p + 1]};
            UN for (int i = 0; i < N; i++) {
                V a = (i ? v : u)[p], b = (i ? v : u)[p + 1], t = vx(a, b);
                UN for (int h = 0; h < 2; h++) {
                    V s = gm(t, e[h][i][0]);
                    l[h] = vx3(l[h], s, gm(a, e[h][i][1]));
                    g[h] = vx3(g[h], s, gm(b, e[h][i][2]));
                }
            }
            D[p] = l[0];
            F[p] = l[1];
            D[p + 1] = g[0];
            F[p + 1] = g[1];
        }
    }
}
static K tiev(const C2 *c, const SE *ul, const V *v, long sv) {
    KV s;
    dots(v, sv, ul, 1, 26, s.p);
    return dotk(&s, &c->uz, 1);
}
static SE ULs[26];
static const KV *A2B;
static void tl_() {
    if (FO) return;
    FO = (V *)big((8 * 1024 + 1664 + 4 * ES_ + 4096 + 896 * 17 + 768 * 16) * 64);
    BO = FO + 4096;
    CF = BO + 4096;
    EV = CF + 1664;
    SA = EV + 4 * ES_;
    XW = (KQ *)(SA + 4096);
    SK = XW + 128;
    ES = SK + 256;
    DA = (KV *)(ES + 512);
    TA = DA + 512;
}
NI void p1(const NT &T, const C2 *c, SinkP &S, int sl, int cls, K *P) {
    static KV U0[10];
    static KV W[10];
    static K HD[768];
    static V x8[208], fs[208], J[96], lh[2][256], ml[2][256];
    V PC = mkv([](int i) { return i / 4 * 8 + i % 4; }), kk[12];
    for (int i = 0; i < 12; i++) kk[i] = bits(RCi(i));
    KV t, u;
    K g[128];
    int g0 = sl * T.gps;
    auto io = IO + 2048 * sl;
    tl_();
    for (int f = 0; f < 10; f++) {
        for (int z = 0; z < 64; z++)
            g[z] = f < 9         ? SC(c, sUJ + 13 * (f / 3) + (f % 3 == 2 ? 9 : 4 * (f % 3)) + (z >> 4))
                   : (z & 7) < 3 ? SC(c, sUJ + 13 * (z & 7) + 8)
                                 : K0;
        aos2kv(g, &t);
        if (f == 9) kpz(&EB, ~0ULL, I8, &u);
        km(&t, f < 9 ? &EB : &u, U0 + f);
    }
    memset((void *)DA, 0, 512 * 1024);
    for (int j = 0; j < T.G; j++) {
        {
            SE e;
            sex(S.wb[j], &e);
            for (int f = 0; f < 10; f++) kse(U0 + f, &e, W + f);
        }
        for (int b = 8; b < 32; b++) {
            int x = 64 * (b >> 3) + (b & 7);
            for (int s = 0; s < 4; s++) {
                rowev(PLp(g0 + 4 * j + s, 0), MD[b], x8, 25);
                for (int i = 0; i < 8; i++) {
                    V *y = x8 + 26 * i, k0 = kk[3 * s], k1 = kk[3 * s + 1], k2 = kk[3 * s + 2];
                    if (s)
                        bk8<1>(y, J + 12 * i + 4 * s - 4, fs + 26 * i);
                    else
                        bk8(y, Op(BO, 0, x + 8 * i));
                    if (s < 3)
                        fw8<0>(y, k0, k1, k2, fs + 26 * i);
                    else
                        fw8(y, k0, k1, k2, Op(FO, 3, x + 8 * i));
                }
            }
            for (int i = 0; i < 8; i += 2) tacc(W, J + 12 * i, TA + 8 * b + i, TA + 8 * b + i + 1, !j);
        }
        for (int a = 0; a < 128; a++) {
            u64 *q = io[64 * j + (a >> 1)][a & 1];
            V *o = a & 1 ? Op(FO, 3, a >> 1) : Op(BO, 0, a >> 1);
            o[0] = VL(q);
            o[1] = VL(q + 8);
            o[2] = VL(q + 17);
            o[3] = _mm512_cvtepu8_epi64(k64(q[16]));
        }
        int m = 0, ts[2];
        for (int e = 0; e < 2; e++) {
            const V *o = e ? Op(FO, 3, 0) : Op(BO, 0, 0);
            int z = 2 * (j & 7) + e;
            V *sa = SA + z;
            for (int x = 0; x < 256; x++, o += 4)
                sa[16 * x] = o[2], ml[0][x] = _mm512_mask_permutexvar_epi8(ml[0][x], 15ULL << 4 * z, MLo, o[3]),
                        ml[1][x] =
                            _mm512_mask_permutexvar_epi8(ml[1][x], 15ULL << 4 * z, MLo, _mm512_bsrli_epi128(o[3], 8)),
                        lh[0][x] = p2(o[0], PE, o[1]), lh[1][x] = p2(o[0], PO, o[1]);
            if (S.TU[2 * j + e]) {
                evals(lh[0], 1, EV + ES_ * 2 * m, 1);
                evals(lh[1], 1, EV + ES_ * (2 * m + 1), 1);
                text(S.TR + 64 * (2 * j + e), XW + 64 * m);
                ts[m++] = 2 * j + e;
            }
        }
        if (m)
            for (int x = 0; x < 128; x++) {
                const V *w[2];
                for (int e = 0; e < m; e++) w[e] = x < 64 ? S.TR[64 * ts[e] + x].p : XW[64 * e + x - 64].p;
                if (m > 1)
                    dacc<2>(w[0], w[1], x);
                else
                    dacc<1>(w[0], 0, x);
            }
        if (u64 mk = S.mx[j]) {
            K s[256];
            V *p = PLp(g0 + 4 * j, 25);
            for (int a = 0; a < 64; a++) {
                s[a] = k64(((u8 *)(p + (a >> 3)))[20] >> (a & 7) & 1);
                g[a] = SC(c, sLX + (a >> 4));
            }
            aos2kv(g, &t);
            km(&t, &EB, &u);
            k4n(s, 6, 0, 1);
            for (int k = 3; k >= 0; k--) {
                memcpy(s + 64 * k, s, 1024 * !!k);
                k4n(s + 64 * k, 6, 64 * k, 0);
            }
            for (int x = 0; x < 256; x++)
                lh[0][x] = gm(vx(Op(BO, 0, x)[0], Op(BO, 0, x)[1]), _mm512_broadcastb_epi8(s[x]));
            evals(lh[0], 1, EV, 1);
            for (int a = 0; a < 64; a++)
                if (mk >> a & 1)
                    kms(&u, kget(S.rp + j, a), (KV *)(XW + a));
                else
                    k0((KV *)(XW + a));
            text(XW, XW + 64);
            memset(EV + ES_, 0, 32768);
            for (int x = 0; x < 128; x++) dacc<1>(XW[x].p, 0, x);
        }
        if ((j & 3) == 3 || j == T.G - 1) {
            for (int a = 0; a < 64; a++) {
                K *q = S.TS[64 * (j >> 2) + a];
                aos2kv(q, (KV *)q);
            }
        }
        if ((j & 7) == 7 || j == T.G - 1)
            for (int h = 0; h < 2; h++) {
                for (int a = 0; a < 64; a++) {
                    V *q = (V *)S.TS[64 * (j >> 2 & ~1) + a], i = PC + _mm512_set1_epi8(4 * h);
                    for (int p = 0; p < 16; p++) XW[a].p[p] = p2(q[p], i, j & 4 ? q[1024 + p] : ZV);
                }
                text(XW, XW + 64);
                if (!h) {
                    evals(ml[0], 1, EV, 1);
                    evals(ml[1], 1, EV + ES_, 1);
                    for (int x = 0; x < 128; x++) dacc<1>(XW[x].p, 0, x);
                    continue;
                }
                for (int x = 0; x < 256; x++) aos2kv((K *)(SA + 16 * x), (KV *)(SK + x));
                for (int p = 0; p < 16; p++) evals(SK->p + p, 17, ES->p + p, 17);
                for (int x = 0; x < 512; x++) kma((KV *)(ES + x), (KV *)(XW + (x & 127)), DA + x);
            }
    }
    for (int x = 0; x < 768; x++) HD[x] = hs(DA + x);
    static K Tt[256], D[4][128], B[320], Rr[128], sc[64];
    memset(Rr, 0, 2048);
    memset(sc, 0, 1024);
    sc[0] = S.kap;
    if (READS[cls]) {
        KV l[WM][NR];
        reads(c, cls, l);
        for (int w = 0; w < 2 * T.W; w++)
            for (int k = 0; k < NR; k++)
                if (knz(l[w >> 1] + k)) {
                    V e[128], q[64], *p = PLp(g0 + 4 * T.G + w, RL[k]);
                    for (int a = 0; a < 64; a++) {
                        km(l[w >> 1] + k, &EPF[w & 1][a], (KV *)(XW + a));
                        e[a] = bits(_mm512_test_epi8_mask(p[a >> 3], _mm512_set1_epi8(1 << (a & 7))));
                    }
                    text(XW, XW + 64);
                    intt64(e, 1, q, 0);
                    ntt64(q, e + 64, 1, 64);
                    for (int x = 0; x < 128; x++) {
                        k0(&t);
                        kv8((KV *)(XW + x), e[x], &t);
                        Rr[x] = kx(Rr[x], hs(&t));
                    }
                }
    }
    for (int j = 0; j < T.G; j++)
        if (S.SU >> j & 1) {
            K s[128], w[128];
            V *p = PLp(g0 + 4 * j, 25);
            for (int a = 0; a < 64; a++)
                s[a] = s[64 + a] = k64(((u8 *)(p + (a >> 3)))[20] >> (a & 7) & 1), w[a] = w[64 + a] = S.SW[j][a];
            k4n(s + 64, 6, 0, 1);
            k4n(s + 64, 6, 64, 0);
            k4n(w + 64, 6, 0, 1);
            k4n(w + 64, 6, 64, 0);
            for (int x = 0; x < 128; x++) Rr[x] = kx(Rr[x], sm(s[x], w[x]));
        }
    for (int x = 0; x < 256; x++) Tt[x] = x < 64 ? K0 : HD[512 + (x & 192) + (x & 7) * 8 + (x >> 3 & 7)];
    memcpy(g, S.wa, 1024);
    k4n(g, 6, 0, 1);
    k4n(g, 6, 64, 0);
    KV w1;
    aos2kv(g, &w1);
    for (int k = 0; k < 4; k++) {
        k4n(Tt + 64 * k, 6, 64 * k, 1);
        for (int h = 0; h < 2; h++) {
            for (int a = 0; a < 64; a++) g[a] = kx(Tt[64 * k + a], sc[a]);
            k4n(g, 6, 64 * h, 0);
            aos2kv(g, &t);
            km(&t, h ? &w1 : &c->wa, &u);
            kv2aos(&u, g);
            for (int a = 0; a < 64; a++) D[k][64 * h + a] = kx(kx(g[a], Rr[64 * h + a]), HD[128 * k + 64 * h + a]);
        }
        k4n(D[k], 7, 0, 1);
    }
    for (int i = 0; i < 128; i++) {
        D[1][i] = kx(D[1][i], D[0][i]);
        D[3][i] = kx(D[3][i], D[2][i]);
        D[2][i] = kx(D[2][i], kg(D[3][i], WB[2]));
        D[2][i] = kx(D[2][i], D[0][i]);
        D[3][i] = kx(D[3][i], D[1][i]);
    }
    memset(g, 0, 1024);
    g[0] = S.Y;
    for (int w = 0; w < T.W; w++) {
        KV s[4], a[4];
        sym(WV[sl][w], s);
        a2s(S.wd[w], a);
        g[0] = kx(g[0], kx(dotk(s, a, 4), sm(SC(c, sLT + w), tiev(c, ULs, WV[sl][w]->p, 16))));
    }
    k4n(g, 6, 0, 1);
    for (int i = 0; i < 64; i++) {
        K *l[4], *h[4];
        for (int k = 0; k < 4; k++) l[k] = D[k] + i, h[k] = D[k] + 64 + i;
        B[i] = kx(*l[0], g[i]);
        B[64 + i] = kx(*h[0], kx(*l[1], *h[1]));
        B[128 + i] = kx(*h[1], kx(*l[2], *h[3]));
        B[192 + i] = kx(*h[2], kx(*l[3], *h[3]));
        B[256 + i] = *h[3];
    }
    memcpy(P, B, 316 * 16);
    // symbol: Q(a) = sum_j <a2_j, 128-bit packs of row (a,4j)>
    for (int h_ = 0; h_ < 2; h_++) {
        const KV *a2_ = h_ ? A2B : c->a2;
        k0(&u);
        for (int j = 0; j < T.G; j++) {
            static KV e[13];
            static SE se[13];
            if (!(j & 3)) kv2aos(a2_ + j / 4, g);
            for (int l = 0; l < 25; l++) {
                V a[8], *p = PLp(g0 + 4 * j, l);
                UN for (int o = 0; o < 8; o++) a[o] = t8(p[o]);
                tq8(a, e[l >> 1].p + 8 * (l & 1));
            }
            u64 sb = 0;
            for (int o = 0; o < 8; o++) sb |= (u64)((u8 *)(PLp(g0 + 4 * j, 25) + o))[20] << 8 * o;
            e[12].p[8] = bits(sb);
            for (int k = 0; k < 13; k++) sex(g[16 * (j & 3) + k], se + k);
            dots(e->p, 16, se, 1, 13, t.p);
            ka(&u, &t);
        }
        kv2aos(&u, P + 316 + 64 * h_);
    }
}
