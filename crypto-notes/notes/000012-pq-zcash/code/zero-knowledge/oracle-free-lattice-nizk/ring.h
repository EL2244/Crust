// ring operations, reference string, statement, lifted slot map
#include "arith.h"
#include <complex>
#include <algorithm>
using namespace std;
#ifndef NBIT
#define NBIT 16
#endif
#ifndef NK
#define NK 4
#endif
enum {
    NW = NBIT + 3,
    L = 5,
    R = 5,
    I = 4,
    NS = NBIT + 1,
    NROW = NW + 2 * L + NS + NK,
    rE = NW,
    rS = NW + 2 * L,
    rK = rS + NS,
    kX = NW + 4 * L + NS + NK,
    NK1 = kX + 2 * I * R,
    R2 = 11,
    R3 = 6,
    NSALT = 144,
    B3 = 17,
    NB = 4
};
const i64 pp = 65537, C = 262139;
int G = 256;
double c2, sy, sig[4], stp[4], bet[5], etaB[2], ssalt = 96000;
int stk[5] = {48, 28, 0, 0, 12};
struct P {
    alignas(64) double v[3][D];
    void *operator new(size_t n) { return al(n); }
    void *operator new[](size_t n) { return al(n); }
    void operator delete(void *p) { free(p); }
    void operator delete[](void *p) { free(p); }
};
struct K3 {
    double v[3];
};
#define FK for (int k = 0; k < 3; k++)
#define FV for (int i = 0; i < D; i += 8)
K3 cst(i128 x) {
    K3 r;
    FK r.v[k] = cenp(x, PR[k]);
    return r;
}
K3 operator*(K3 a, K3 b) {
    FK a.v[k] = cenp((i128)(i64)a.v[k] * (i64)b.v[k], PR[k]);
    return a;
}
K3 inv(K3 a) {
    FK a.v[k] = cenp(pw((u64)(a.v[k] < 0 ? a.v[k] + PR[k] : a.v[k]), PR[k] - 2, PR[k]), PR[k]);
    return a;
}
K3 p2(int e) {
    K3 r;
    FK r.v[k] = cenp(pw(2, e, PR[k]), PR[k]);
    return r;
}
K3 ipp, ninv, GW[3];
void ntt(P &a) { FK N[k].fwd(a.v[k]); }
void sc(P &o, const P &a, K3 c) { FK FV ST(o.v[k] + i, mulm(LD(a.v[k] + i), S1(c.v[k]), VP(k))); }
void intt(P &a) {
    sc(a, a, ninv);
    FK N[k].inv(a.v[k]);
}
void mul(P &o, const P &a, const P &b) { FK FV ST(o.v[k] + i, mulm(LD(a.v[k] + i), LD(b.v[k] + i), VP(k))); }
void mac(P &o, const P &a, const P &b, double s = 1) {
    FK FV ST(o.v[k] + i, red(LD(o.v[k] + i) + S1(s) * mulm(LD(a.v[k] + i), LD(b.v[k] + i), VP(k)), VP(k)));
}
void axp(P &o, const P &a, K3 c) {
    FK FV ST(o.v[k] + i, red(LD(o.v[k] + i) + mulm(LD(a.v[k] + i), S1(c.v[k]), VP(k)), VP(k)));
}
void add(P &o, const P &a, double s = 1) { FK FV ST(o.v[k] + i, red(LD(o.v[k] + i) + S1(s) * LD(a.v[k] + i), VP(k))); }
void zero(P &o) { memset(&o, 0, sizeof(P)); }
void sm(P &o, const double *x) { FK FV ST(o.v[k] + i, red(LD(x + i), VP(k))); }
// adjoint in this NTT order = reversal
void cjn(P &o, const P &a) { FK reverse_copy(a.v[k], a.v[k] + D, o.v[k]); }
void real(double *o, const P &a) {
    FV {
        V x, y, z;
        garner(LD(a.v[0] + i), LD(a.v[1] + i), LD(a.v[2] + i), x, y, z);
        ST(o + i, x + S1(N[0].p) * (y + S1(N[1].p) * z));
    }
}
void gdig(const P &a, P &g) {
    FV {
        V x, y, z;
        garner(LD(a.v[0] + i), LD(a.v[1] + i), LD(a.v[2] + i), x, y, z);
        ST(g.v[0] + i, x);
        ST(g.v[1] + i, y);
        ST(g.v[2] + i, z);
    }
}
// coef in, NTT out
void digs(const P &a0, int b, int n, P *o) {
    P *a = new P(a0);
    alignas(64) static double t[D];
    for (int j = 0; j < n; j++) {
        FV {
            V x, y, z;
            garner(LD(a->v[0] + i), LD(a->v[1] + i), LD(a->v[2] + i), x, y, z);
            ST(t + i, cd(cmod(Alo(x, y, z), j < n - 1 ? b : 50)));
        }
        sm(o[j], t);
        add(*a, o[j], -1);
        sc(*a, *a, inv(p2(b)));
        ntt(o[j]);
    }
    delete a;
}
// coef
void gaup(P &o, RG &r, double s) {
    alignas(64) static double t[D];
    static P *u = new P;
    zero(o);
    int e = 0;
    for (; s > 0x1p44; s /= 0x1p40, e += 40) {
        r.gau(t, D, 0x1p42);
        sm(*u, t);
        axp(o, *u, p2(e));
    }
    r.gau(t, D, s);
    sm(*u, t);
    axp(o, *u, p2(e));
}
void unip(P &o, u64 seed, u64 id) {
    RG r(seed, id);
    FK r.uni(o.v[k], D, N[k].p);
}
double opn(double **x, int n, int D_ = D) {
#undef D
#define D D_
    vector<double> s(D, 0);
    vector<complex<double>> a(D);
    for (int j = 0; j < n; j++) {
        for (int i = 0; i < D; i++) a[i] = polar(1.0, M_PI * i / D) * x[j][i];
        for (int h = D / 2; h; h /= 2)
            for (int t = 0; t < h; t++) {
                auto w = polar(1.0, M_PI * t / h);
                for (int b = t; b < D; b += 2 * h) {
                    auto u = a[b], v = a[b + h];
                    a[b] = u + v;
                    a[b + h] = (u - v) * w;
                }
            }
        for (int i = 0; i < D; i++) s[i] += norm(a[i]);
    }
    return sqrt(*max_element(s.begin(), s.end()));
}
#undef D
#define D 8192
// lifted slot map: slot (s,e) = evaluation at om^(+-5^e); dyadic Rader levels n=2048..64, dense 128x128 tail
NT NL[3][6], Np, N2, N3;
int *rix;
double *rsg, *rF[3], *rM;
i64 omt[2 * D];
int e5[D / 2], *sl2n;
void rader_init() {
    u64 om = pw(3, (pp - 1) / (2 * D), pp);
    u64 x = 1;
    for (int i = 0; i < 2 * D; i++, x = x * om % pp) omt[i] = cenp(x, pp);
    x = 1;
    for (int e = 0; e < D / 2; e++, x = x * 5 % (2 * D)) e5[e] = x;
    rix = (int *)al(4 * D);
    rsg = (double *)al(8 * D);
    rM = (double *)al(8 * 128 * 128);
    FK rF[k] = (double *)al(8 * D);
    int o = 0;
    for (int t = 0; t < 6; t++) {
        int n = 2048 >> t, M = 8 * n;
        for (int s = 0; s < 2; s++)
            for (int e = 0; e < n; e++) {
                int j = e5[(D / 2 - e) % (D / 2)] % M;
                if (s) j = M - j;
                double g = 1;
                if (j >= M / 2) j -= M / 2, g = -1;
                rix[o + s * n + e] = j << t;
                rsg[o + s * n + e] = g;
            }
        FK {
            NL[k][t].init(n, PR[k]);
            double c = inv(cst(2 * n)).v[k];
            for (int e = 0; e < n; e++) {
                int a = (e5[e] << t) % (2 * D);
                i64 f0 = omt[a], f1 = omt[2 * D - a];
                rF[k][o + e] = cenp((i128)(f0 + f1) * (i64)c, PR[k]);
                rF[k][o + n + e] = cenp((i128)(f0 - f1) * (i64)c, PR[k]);
            }
            NL[k][t].fwd(rF[k] + o);
            NL[k][t].fwd(rF[k] + o + n);
        }
        o += 2 * n;
    }
    for (int j = 0; j < 128; j++)
        for (int s = 0; s < 2; s++)
            for (int e = 0; e < 64; e++) {
                int a = (i64)e5[e] * 64 * j % (2 * D);
                rM[j * 128 + s * 64 + e] = omt[s ? (2 * D - a) % (2 * D) : a];
            }
    Np.init(D, pp);
    alignas(64) static double X[D];
    X[1] = 1;
    Np.fwd(X);
    vector<int> lg(pp);
    for (int s = 0; s < 2; s++)
        for (int e = 0; e < D / 2; e++) lg[(omt[s ? 2 * D - e5[e] : e5[e]] + pp) % pp] = s * D / 2 + e;
    sl2n = (int *)al(4 * D);
    for (int i = 0; i < D; i++) sl2n[lg[((i64)X[i] + pp) % pp]] = i;
}
void rader(double *out, const double *w, int k) {
    alignas(64) static double x[D];
    V vp = S1(N[k].p), vi = S1(N[k].pi);
    int o = 0;
    for (int t = 0; t < 6; t++) {
        int n = 2048 >> t;
        double *a = x + o, *b = a + n;
        for (int i = 0; i < n; i += 8) {
            V u = _mm512_i32gather_pd(*(__m256i *)(rix + o + i), w, 8) * LD(rsg + o + i),
              v = _mm512_i32gather_pd(*(__m256i *)(rix + o + n + i), w, 8) * LD(rsg + o + n + i);
            ST(a + i, u + v);
            ST(b + i, u - v);
        }
        for (double *y : {a, b}) {
            const double *f = rF[k] + (y - x);
            NL[k][t].fwdf(y, [&](int i, V v) { ST(y + i, red(mulm(v, LD(f + i), vp, vi), vp, vi)); });
        }
        NL[k][t].inv(a);
        NL[k][t].inv(b);
        o += 2 * n;
    }
    V r[16];
    for (int i = 0; i < 16; i++) r[i] = S1(0);
    for (int j = 0; j < 128; j++) {
        V c = S1(w[64 * j]);
        for (int i = 0; i < 16; i++) r[i] = r[i] + mulm(c, LD(rM + j * 128 + 8 * i), vp, vi);
        if ((j & 3) == 3)
            for (int i = 0; i < 16; i++) r[i] = red(r[i], vp, vi);
    }
    for (int i = 0; i < 8; i++) {
        ST(out + 8 * i, r[i]);
        ST(out + D / 2 + 8 * i, r[8 + i]);
    }
    for (int t = 5; t >= 0; t--) {
        int n = 2048 >> t;
        o -= 2 * n;
        for (int i = 0; i < n; i += 8) {
            V a = LD(x + o + i), b = LD(x + o + n + i), u = a + b, v = a - b, c = LD(out + i), e = LD(out + D / 2 + i);
            ST(out + i, red(c + u, vp, vi));
            ST(out + n + i, red(c - u, vp, vi));
            ST(out + D / 2 + i, red(e + v, vp, vi));
            ST(out + D / 2 + n + i, red(e - v, vp, vi));
        }
    }
}
void enc(double *m, const int *w) {
    for (int i = 0; i < D; i++) m[sl2n[i]] = cenp((i64)w[i] * (i64)Np.ni, pp);
    Np.inv(m);
    FV ST(m + i, red(LD(m + i), S1(Np.p), S1(Np.pi)));
}
// crs. a,h,g in NTT form. L: row block k%NK, one entry per cell (nnz = cells)
P *a, *h, *g, *tR, *tE, *K1A, *K1B;
int (*Lp)[D];
double (*Lc)[D];
int tri[NS][3];
u64 seed = 7;
double gop;
void lnk(P *acc, const P &w, int r) {
    alignas(64) static double s[D];
    FK {
        rader(s, w.v[k], k);
        double *o = acc[r % NK].v[k];
        FV ST(o + i,
              red(LD(o + i) + mulm(_mm512_i32gather_pd(*(__m256i *)(Lp[r] + i), s, 8), LD(Lc[r] + i), VP(k)), VP(k)));
    }
}
void setup(bool trap) {
    RG r(99);
    Lp = (int(*)[D])al(4 * D * NW);
    Lc = (double(*)[D])al(8 * D * NW);
    for (int j = 0; j < NW; j++) {
        for (int i = 0; i < D; i++) {
            int t = r.u() % (i + 1);
            Lp[j][i] = Lp[j][t];
            Lp[j][t] = i;
        }
        r.uni(Lc[j], D, pp);
    }
    for (int j = 0; j < NS; j++)
        for (int t = 0; t < 3; t++) tri[j][t] = j < NBIT ? j : NBIT + t;
    a = new P[NW];
    h = new P[L];
    g = new P[NS * L];
    K1A = new P[NK1];
    K1B = new P[NK1];
    for (int j = 0; j < NW; j++) unip(a[j], seed, j);
    for (int j = 0; j < L; j++) unip(h[j], seed, 900 + j);
    if (trap) {
        tR = new P[R];
        tE = new P[R];
        P *t = new P, *h0 = new P;
        cjn(*h0, h[0]);
        for (int j = 1; j < R; j++) {
            gaup(tR[j], r, .78);
            gaup(tE[j], r, 3.2);
            ntt(tR[j]);
            ntt(tE[j]);
            mul(*t, *h0, tR[j]);
            add(*t, tE[j]);
            K3 c = p2(37 * (j - 1));
            FK FV ST(t->v[k] + i, red(LD(t->v[k] + i) + S1(c.v[k]), VP(k)));
            cjn(h[j], *t);
        }
    }
    P *t = new P;
    for (int j = 0; j < NS; j++) {
        mul(*t, a[tri[j][0]], a[tri[j][1]]);
        intt(*t);
        digs(*t, 30, L, g + j * L);
        if (trap) {
            P *y = new P[L];
            double *b[L];
            for (int n = 0; n < L; n++) {
                y[n] = g[j * L + n];
                intt(y[n]);
                real(y[n].v[1], y[n]);
                b[n] = y[n].v[1];
            }
            gop = max(gop, opn(b, L));
            delete[] y;
        }
    }
    delete t;
    for (int j = 0; j < NK1; j++) {
        unip(K1A[j], seed, 1000 + j);
        unip(K1B[j], seed, 2000 + j);
    }
}
void params() {
    zq_init();
    ipp = inv(cst(pp));
    ninv = inv(cst(D));
    GW[0] = cst(1);
    GW[1] = cst(PR[0]);
    GW[2] = cst((i128)PR[0] * PR[1]);
    rader_init();
    N2.init(256, PR[0]);
    u64 q3 = (1ULL << 31) + 1 - 512;
    while (!isp(q3)) q3 -= 512;
    N3.init(256, q3);
    c2 = C * sqrt(256 / 12.);
    sy = 6.5 * c2;
    etaB[0] = 1.06 * 0x1p30 / sqrt(12) * 42.4 * D * sqrt(8.3) * sqrt(NS * D);
    etaB[1] = 1.06 * 6.51 * pp * pp / 12 * sqrt(D) * sqrt(NW * D);
    sig[0] = sy * pp;
    sig[1] = sy;
    sig[2] = 128 * c2 * etaB[0];
    sig[3] = 1024 * c2 * etaB[1];
    stk[2] = floor(log2(sig[2] * 128 / PR[0]));
    stk[3] = lround(log2(sig[3] * 128 / PR[0]));
    int nr[4] = {NW, 2 * L, NS, NK};
    for (int c = 0; c < 4; c++) {
        stp[c] = ldexp(c < 2 ? 1 : PR[0], stk[c]);
        bet[c] = 1.02 * sqrt(nr[c] * D * (sig[c] * sig[c] + stp[c] * stp[c] / 12));
    }
    bet[4] = 1.05 * sqrt(2 * D) * sy;
}
// NTT form
struct St {
    P *tf;
    int tau[NK][D];
    P *P1, *P2, *U, *be;
    St() {
        tf = new P[NW + 2 * L];
        P1 = new P[NS];
        P2 = new P[NS];
        U = new P[NS];
        be = new P[2 * I];
    }
    ~St() {
        delete[] tf;
        delete[] P1;
        delete[] P2;
        delete[] U;
        delete[] be;
    }
};
void star(St &s) {
    P *t = s.tf, *f1 = t + NW, *f2 = f1 + L;
    for (int j = 0; j < NS; j++) {
        int *q = tri[j];
        P &A = s.P1[j];
        mul(A, a[q[0]], t[q[1]]);
        mac(A, a[q[1]], t[q[0]]);
        add(A, a[q[2]], -1);
        sc(A, A, ipp);
        zero(s.P2[j]);
        for (int n = 0; n < L; n++) {
            mac(A, g[j * L + n], f1[n], -1);
            mac(s.P2[j], g[j * L + n], f2[n]);
        }
        mul(s.U[j], t[q[0]], t[q[1]]);
        add(s.U[j], t[q[2]], -1);
        sc(s.U[j], s.U[j], ipp);
    }
}
// o = (P z - c u)[row], coefficient form; z1,z2 are NTT/n; cn = -c/n
void row(P &o, const St &s, int r, const P &z1, const P &z2, i64 c) {
    K3 cn = cst(-c) * ninv, gb = p2(30 * max(0, r - rE)) * ipp;
    const P *A, *B = 0, *U;
    if (r < rE)
        A = a + r, U = s.tf + r;
    else if (r < rS)
        A = h + (r - rE) % L, U = s.tf + r;
    else
        A = s.P1 + r - rS, B = s.P2 + r - rS, U = s.U + r - rS;
    bool f1 = r >= rE && r < rE + L;
    FK {
        const double *y = (f1 ? z2 : z1).v[k];
        double *x = o.v[k];
        N[k].invf(x, [&](int i) {
            V t = mulm(LD(A->v[k] + i), LD(y + i), VP(k));
            if (B) t += mulm(LD(B->v[k] + i), LD(z2.v[k] + i), VP(k));
            if (f1) t += mulm(S1(gb.v[k]), LD(z1.v[k] + i), VP(k));
            if (c) t += mulm(S1(cn.v[k]), LD(U->v[k] + i), VP(k));
            return red(t, VP(k));
        });
    }
}
void lrow(P &o, const St &s, int b, const P &acc, i64 c) {
    FK FV {
        V t = _mm512_cvtepi32_pd(_mm256_loadu_si256((__m256i *)(s.tau[b] + i))) * S1(c);
        ST(o.v[k] + i, mulm(LD(acc.v[k] + i) + t, S1(ipp.v[k]), VP(k)));
    }
}
inline int cls(int r) { return r < rE ? 0 : r < rS ? 1 : r < rK ? 2 : 3; }
