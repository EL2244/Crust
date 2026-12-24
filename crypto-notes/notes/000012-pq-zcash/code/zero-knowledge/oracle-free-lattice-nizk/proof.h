// hash levels, pass, prove, verify, with hooks for the salt trapdoor and statistics
#include "ring.h"
typedef double D2[256];
struct Pl {
    u64 sd;
    P *ps, *w[2][I], *pay2, *pay1, *sA, *sB, *sC;
    double *sCc;
    D2 *S2, *S2c, *S3, *S3c;
    i64 u = 0;
    double ph[4][256];
} *pl = 0; // planted mode
const i64 BB = 24296003999;
const double BEOP = exp2(41.35), T3 = 129140163, RHO = 15.8;
int resalt;
double *SK = 0, *fake = 0, *cacc = 0, ccj, Sx[2][D];
vector<int> Zs, Ss;
vector<i64> Cs_;
double hc_[4], hcor[4];
double T_[16];
double beop[2], k2n, resn, K2N = .30;
// tw: the failed checks on the hash's inner values (1 beta', 2 beta, 4 x2, 8 salt, 16 res, 32 |c|).
// want: the set that the prover aims for, 0 except in negative.cc.
int tw, want;
// hash steps 1 (lv = 0) and 2 (lv = 1). s.tf holds t, f', f in that order.
void kk(St &s, int lv) {
    P *A = new P, *B = new P, *kA = new P, *kB = new P, *x = new P, *d = new P, *t = new P;
    int np = lv ? NW + L : L, nc = 3 * np + (lv ? I + 1 : 0);
    for (int c = 0; c < nc; c++) {
        int j = c / 3;
        if (c < 3 * np) {
            if (c % 3 == 0) {
                cjn(*t, s.tf[lv ? j : NW + L + j]);
                intt(*t);
                gdig(*t, *d);
            }
            sm(*x, d->v[c % 3]);
            ntt(*x);
        } else if (c < nc - 1)
            *x = s.be[c - 3 * np];
        else
            FK FV ST(x->v[k] + i, S1(1));
        unip(*kA, seed, 10000 + 2000 * lv + c);
        if (!pl)
            unip(*kB, seed, 20000 + 2000 * lv + c);
        else {
            RG r(pl->sd, 20000 + 2000 * lv + c);
            gaup(*kB, r, 3.2);
            ntt(*kB);
            mac(*kB, *kA, lv ? *pl->sB : *pl->sA);
            P *py = lv ? pl->pay1 : pl->pay2;
            if (c < 3 * np)
                axp(*kB, py[j], GW[c % 3]);
            else
                add(*kB, py[np + c - 3 * np]);
        }
        mac(*A, *kA, *x);
        mac(*B, *kB, *x);
    }
    double *b[4] = {x->v[0], x->v[1], x->v[2], t->v[0]};
    for (int j = 0; j < 2; j++) {
        P &y = j ? *A : *B;
        intt(y);
        gdig(y, *d);
        for (int i = 0; i < D; i++) {
            i128 Y = (i64)d->v[1][i] + (i128)PR[1] * (i64)d->v[2][i];
            Y = (Y + (1LL << 29)) >> 30;
            b[2 * j][i] = cenp(Y, BB);
            b[2 * j + 1][i] = (i64)((Y - (i64)b[2 * j][i]) / BB);
        }
    }
    beop[lv] = opn(b, 4);
    for (int j = 0; j < 4; j++) {
        sm(s.be[lv * I + j], b[j]);
        ntt(s.be[lv * I + j]);
    }
    delete A;
    delete B;
    delete kA;
    delete kB;
    delete x;
    delete d;
    delete t;
}
struct Pend {
    int ix;
    i128 T;
};
struct Rs {
    vector<uint32_t> h;
    vector<Pend> p;
    double ip = 0, nrm[4] = {0, 0, 0, 0}, te[4] = {0, 0, 0, 0};
};
struct Ct {
    double *hd, bd[256], *acc;
    Ct() {
        hd = (double *)al(8 * D * 256);
        memset(bd, 0, sizeof bd);
        acc = (double *)al(8 * 256 * (R2 + 1));
    }
    ~Ct() {
        free(hd);
        free(acc);
    }
}; // hd[i][j]
// Adds the mask or hint, splits off the remainder, and leaves the high part times a power of two in A (on class e,
// its two digits in A2 and A). That factor is a unit modulo q, so it only rescales a column of the uniform key K_1.
template <int c>
void dec(P &A, P &A2, const double *m0, const double *m1, K3 M1, double M1d, Rs *rs, const i64 *eta, int r) {
    const int kb = stk[c];
    V nr = S1(0), ip = S1(0), te = S1(0), th = S1(c < 4 ? stp[c] * (.5 - 1e-6) : 0);
    FV {
        V a0 = LD(A.v[0] + i), a1 = LD(A.v[1] + i), a2 = LD(A.v[2] + i), m = S1(0), n = S1(0), x0, x1, x2, t, lo;
        if (c < 4) {
            m = LD(m0 + i);
            a0 += m;
            a1 += m;
            a2 += m;
        }
        if (c == 2 || c == 3) {
            n = LD(m1 + i);
            a0 += mulm(n, S1(M1.v[0]), VP(0));
            a1 += mulm(n, S1(M1.v[1]), VP(1));
            a2 += mulm(n, S1(M1.v[2]), VP(2));
        }
        garner(a0, a1, a2, x0, x1, x2);
        if (c < 2) {
            VI al_ = Alo(x0, x1, x2), l = cmod(al_, kb);
            lo = cd(l);
            t = lo - m;
            V s = lo;
            if (c == 1) {
                V d = cd(cmod(al_ - l, 44));
                FK ST(A2.v[k] + i, d);
                s += d;
            }
            ST(A.v[0] + i, x0 - s);
            ST(A.v[1] + i, a1 - s);
            ST(A.v[2] + i, a2 - s);
        } else {
            lo = cd(cmod(Ylo(x1, x2), kb));
            V y = x1 - lo;
            ST(A.v[0] + i, y + mulm(x2, S1(p1m0), VP(0)));
            ST(A.v[1] + i, y);
            ST(A.v[2] + i, y + mulm(x2, S1(p1m2), VP(2)));
            t = (S1(N[0].p) * lo - S1(M1d) * n) + (x0 - m);
        }
        if (c < 4) {
            nr = _mm512_fmadd_pd(t, t, nr);
            if (cacc) ST(cacc + r * D + i, LD(cacc + r * D + i) + S1(ccj) * t);
            if (eta) {
                V e = cd(_mm512_load_si512(eta + i));
                if (c >= 2) ip = _mm512_fmadd_pd(m + S1(M1d) * n, e, ip);
                te = _mm512_fmadd_pd(t, e, te);
                V bd = _mm512_abs_pd(e) * S1(C / 2 + 1);
                unsigned k = _mm512_cmp_pd_mask(_mm512_abs_pd(t) + bd, th, _CMP_GE_OQ);
                for (; k; k &= k - 1) {
                    int l = __builtin_ctz(k);
                    double mg = bd[l] + stp[c] * 1e-6, f0 = floor((t[l] - mg) / stp[c] + .5),
                           f1 = floor((t[l] + mg) / stp[c] + .5);
                    int ix = r * D + i + l;
                    if (f0 == f1) {
                        if (f0) rs->h.push_back(ix << 3 | (4 - (int)f0));
                    } else
                        rs->p.push_back({ix, c < 2 ? (i128)(i64)t[l]
                                                   : (i128)PR[0] * (i64)lo[l] + (i64)x0[l] - (i64)m[l] -
                                                         (i64)n[l] * ((i128)1 << 40)});
                }
            }
        }
    }
    if (c < 4) {
        rs->nrm[c] += _mm512_reduce_add_pd(nr);
        rs->te[c] += _mm512_reduce_add_pd(te);
        rs->ip += _mm512_reduce_add_pd(ip) / sig[c] / sig[c];
    }
}
template <int keep = 0> void k1(P &acc, V *bd, P &x, int j) {
    FK {
        V b = bd[k];
        N[k].fwdf(x.v[k], [&](int i, V y) {
            y = red(y, VP(k));
            if (keep) ST(x.v[k] + i, y);
            ST(acc.v[k] + i, red(LD(acc.v[k] + i) + mulm(y, LD(K1A[j].v[k] + i), VP(k)), VP(k)));
            b = red(b + mulm(y, LD(K1B[j].v[k] + i), VP(k)), VP(k));
        });
        bd[k] = b;
    }
}
double frac(const double *r) {
    V x, y, z;
    garner(S1(r[0]), S1(r[1]), S1(r[2]), x, y, z);
    return (z[0] + (y[0] + x[0] / N[0].p) / N[1].p) / N[2].p;
}
#define TK(n)              \
    {                      \
        double t_ = now(); \
        T_[n] += t_ - t0;  \
        t0 = t_;           \
    }
// eta!=0: prover (masks from coin); else verifier (hints in rs[j].h, sorted)
void pass(St &s, const int *z, const i64 *c, vector<Rs> &rs, const i64 *eta, u64 coin, Ct &ct) {
    P *zh = new P[2 * NB], *acc = new P[NB], *la = new P[NB * NK], *A = new P, *A2 = new P, *X = new P,
      *bc = new P[2 * I];
    double *m0 = (double *)al(8 * D), *m1 = (double *)al(8 * D);
    for (int j = 0; j < 2 * I; j++) {
        cjn(bc[j], s.be[j]);
        sc(bc[j], bc[j], ninv);
    }
    double t0 = now();
    for (int j0 = 0; j0 < G; j0 += NB) {
        int nb = min((int)NB, G - j0);
        V bd[NB][3];
        size_t hp[NB];
        for (int b = 0; b < nb; b++) {
            hp[b] = 0;
            zero(acc[b]);
            FK bd[b][k] = S1(0);
            for (int t = 0; t < NK; t++) zero(la[b * NK + t]);
            for (int t = 0; t < 2; t++) {
                const int *y = z + (size_t)(2 * (j0 + b) + t) * D;
                for (int i = 0; i < D; i++) m0[i] = y[i];
                sm(zh[2 * b + t], m0);
                ntt(zh[2 * b + t]);
                sc(zh[2 * b + t], zh[2 * b + t], ninv);
            }
        }
        memset(m0, 0, 8 * D);
        for (int r = 0; r < NROW; r++)
            for (int b = 0; b < nb; b++) {
                int j = j0 + b, cl = cls(r);
                i64 cj = eta && !fake ? 0 : c[j];
                ccj = cj;
                if (r < rK)
                    row(*A, s, r, zh[2 * b], zh[2 * b + 1], cj);
                else
                    lrow(*A, s, r - rK, la[b * NK + r - rK], cj);
                TK(0) if (r < NW) lnk(la + b * NK, *A, r);
                TK(1)
                K3 M1 = p2(40);
                double Md = 0x1p40;
                size_t h0 = hp[b];
                auto &H = rs[j].h;
                if (eta) {
                    RG q(coin, j * NROW + r + 4096);
                    q.gau(m0, D, cl < 2 ? sig[cl] : 0x1p42);
                    if (cl >= 2)
                        q.gau(m1, D, sig[cl] / 0x1p40);
                    else if (fake)
                        FV ST(m0 + i, LD(m0 + i) + S1(cj) * LD(fake + r * D + i));
                } else {
                    M1 = p2(stk[cl]) * GW[1];
                    Md = stp[cl];
                    for (; hp[b] < H.size() && (int)(H[hp[b]] >> 16) == r; hp[b]++) {
                        int v = (H[hp[b]] & 7) - 4, ix = H[hp[b]] >> 3 & (D - 1);
                        if (cl < 2)
                            m0[ix] = v * stp[cl];
                        else
                            m1[ix] = v;
                    }
                }
                TK(2)
                const i64 *e = eta ? eta + (size_t)r * D : 0;
                switch (cl) {
                case 0: dec<0>(*A, *A2, m0, m1, M1, Md, &rs[j], e, r); break;
                case 1: dec<1>(*A, *A2, m0, m1, M1, Md, &rs[j], e, r); break;
                case 2: dec<2>(*A, *A2, m0, m1, M1, Md, &rs[j], e, r); break;
                default: dec<3>(*A, *A2, m0, m1, M1, Md, &rs[j], e, r);
                }
                if (!eta)
                    for (; h0 < hp[b]; h0++) m0[H[h0] >> 3 & (D - 1)] = m1[H[h0] >> 3 & (D - 1)] = 0;
                TK(3)
                if (cl != 1) {
                    k1(acc[b], bd[b], *A, cl ? r + 2 * L : r);
                    TK(4)
                } else {
                    int n = r - rE;
                    k1<1>(acc[b], bd[b], *A, NW + 2 * n);
                    k1<1>(acc[b], bd[b], *A2, NW + 2 * n + 1);
                    TK(4) if (n % L < R) {
                        add(*A, *A2);
                        for (int t = 0; t < I; t++) {
                            FK N[k].invf(X->v[k], [&](int i) {
                                return mulm(LD(A->v[k] + i), LD(bc[n / L * I + t].v[k] + i), VP(k));
                            });
                            dec<4>(*X, *X, 0, 0, M1, 0, 0, 0, 0);
                            k1(acc[b], bd[b], *X, kX + (n / L * R + n % L) * I + t);
                        }
                    }
                    TK(5)
                }
            }
        for (int b = 0; b < nb; b++) {
            int j = j0 + b;
            double y[3];
            FK y[k] = cenp((i128)(i64)_mm512_reduce_add_pd(bd[b][k]) * (i64)ninv.v[k], PR[k]);
            ct.bd[j] = rint(frac(y) * N2.p);
            if (pl) {
                mul(*A, acc[b], *pl->sC);
                intt(*A);
                FK y[k] -= A->v[k][0];
                pl->ph[0][j] = frac(y);
            }
            intt(acc[b]);
            gdig(acc[b], *A);
            for (int i = 0; i < D; i++) ct.hd[i * 256 + j] = rint((A->v[2][i] + A->v[1][i] / N[1].p) / N[2].p * 0x1p36);
        }
        TK(6)
    }
    delete[] zh;
    delete[] acc;
    delete[] la;
    delete A;
    delete A2;
    delete X;
    delete[] bc;
    free(m0);
    free(m1);
}
// module column: acc += key(id) * x ; planted: body = <hdr,S>+e+pay
void col(const NT &n, int rk, u64 id, double *x, double *acc, D2 *S, double p0, const double *pv, double ps,
         double *cache = 0) {
    alignas(64) double kb[(R2 + 1) * 256];
    double *k = cache ? cache : kb;
    V vp = S1(n.p), vi = S1(n.pi);
    if (!cache || !x) {
        RG r(seed, id);
        r.uni(k, (rk + 1) * 256, n.p);
        if (pl) {
            double *b = k + rk * 256;
            RG e(pl->sd, id);
            e.gau(b, 256, 3.2);
            b[0] += p0;
            if (pv)
                for (int i = 0; i < 256; i++) b[i] += rint(pv[i] * ps);
            n.fwd(b);
            for (int t = 0; t < rk; t++)
                for (int i = 0; i < 256; i += 8)
                    ST(b + i, red(LD(b + i) + mulm(LD(k + t * 256 + i), LD(S[t] + i), vp, vi), vp, vi));
        }
        if (!x) return;
    }
    n.fwd(x);
    for (int t = 0; t <= rk; t++)
        for (int i = 0; i < 256; i += 8)
            ST(acc + t * 256 + i, red(LD(acc + t * 256 + i) + mulm(LD(k + t * 256 + i), LD(x + i), vp, vi), vp, vi));
}
void inv2(const NT &n, double *x) {
    for (int i = 0; i < 256; i += 8) ST(x + i, mulm(LD(x + i), S1(n.ni), S1(n.p), S1(n.pi)));
    n.inv(x);
    for (int i = 0; i < 256; i += 8) ST(x + i, red(LD(x + i), S1(n.p), S1(n.pi)));
}
void k2(Ct &ct) {
    alignas(64) double x[3][256];
    memset(ct.acc, 0, 8 * 256 * (R2 + 1));
    V nr = S1(0);
    for (int i = 0; i < D; i++) {
        for (int j = 0; j < 256; j += 8) {
            VI v = ci(LD(ct.hd + i * 256 + j));
            for (int t = 0; t < 3; t++) {
                VI d = cmod(v, 12);
                v = _mm512_srai_epi64(v - d, 12);
                V f = cd(d);
                nr += f * f;
                ST(x[t] + j, f);
            }
        }
        for (int t = 0; t < 3; t++)
            col(N2, R2, 100000 + 3 * i + t, x[t], ct.acc, pl ? pl->S2 : 0,
                pl ? -rint((i ? -pl->sCc[D - i] : pl->sCc[0]) * ldexp(N2.p, 12 * t - 36)) : 0, 0, 0);
    }
    k2n = sqrt(_mm512_reduce_add_pd(nr) / (3. * D * G)) / 4096;
}
double phs(const double *h, D2 *S, int rk, int j) {
    double s = 0;
    for (int t = 0; t < rk; t++)
        for (int m = 0; m < 256; m++) s += h[t * 256 + m] * (m <= j ? S[t][j - m] : -S[t][256 + j - m]);
    return s;
}
enum { NH = R3 * 256 };
double *K3c = 0;
vector<i64> k0v;
void k3keys() {
    if (!K3c) K3c = (double *)al(8 * 256 * (R3 + 1) * R2 * B3);
    for (int c = 0; c < R2 * B3; c++)
        col(N3, R3, 200000 + c, 0, 0, pl ? pl->S3 : 0, 0, pl ? pl->S2c[c / B3] : 0, -N3.p * pow(3, c % B3) / T3,
            K3c + (size_t)c * 256 * (R3 + 1));
}
// salt, K3 (17 balanced base-3 digits), rounding to Z_C; val = header|body in [0,C)
void k3(Ct &ct, const double *acc0, int *val) {
    alignas(64) double ac[(R2 + 1) * 256], a3[(R3 + 1) * 256] = {0}, x[256];
    memcpy(ac, acc0, sizeof ac);
    for (int t = 0; t <= R2; t++) inv2(N2, ac + t * 256);
    double *b = ac + R2 * 256;
    for (int j = 0; j < 256; j++) b[j] += ct.bd[j];
    if (pl && G > 1) {
        alignas(64) double f[R2 * 256];
        for (int i = 0; i < R2 * 256; i++) f[i] = ac[i] / N2.p;
        for (int j = 0; j < G; j++) pl->ph[1][j] = b[j] / N2.p - phs(f, pl->S2c, R2, j);
    }
    for (int t = 0; t < R2; t++) {
        V v[32];
        for (int i = 0; i < 32; i++) v[i] = rnd(LD(ac + t * 256 + 8 * i) * S1(N2.pi * T3));
        for (int e = 0; e < B3; e++) {
            for (int i = 0; i < 32; i++) {
                V q = rnd(v[i] * S1(1 / 3.));
                ST(x + 8 * i, v[i] - S1(3) * q);
                v[i] = q;
            }
            col(N3, R3, 0, x, a3, 0, 0, 0, 0, K3c + (size_t)(t * B3 + e) * 256 * (R3 + 1));
        }
    }
    for (int t = 0; t <= R3; t++) inv2(N3, a3 + t * 256);
    for (int j = 0; j < 256; j++) a3[NH + j] += rint(b[j] * N2.pi * N3.p);
    if (pl && G > 1)
        for (int j = 0; j < G; j++) pl->ph[2][j] = (a3[NH + j] - phs(a3, pl->S3c, R3, j)) / N3.p;
    for (int i = 0; i < NH + G; i++) {
        double f = a3[i] * N3.pi * C, r = rint(f);
        a3[i] = f - r;
        val[i] = ((i64)r % C + C) % C;
    }
    double *y[R3];
    for (int t = 0; t < R3; t++) y[t] = a3 + 256 * t;
    resn = opn(y, R3, 256);
}
void salted(Ct &ct, const int *salt, double *acc) {
    alignas(64) double x[256];
    memcpy(acc, ct.acc, 8 * 256 * (R2 + 1));
    for (int t = 0; t < NSALT; t++) {
        for (int i = 0; i < 256; i++) x[i] = salt[t * 256 + i];
        col(N2, R2, 300000 + t, x, acc, pl ? pl->S2 : 0, 0, 0, 0, SK ? SK + t * 256 * (R2 + 1) : 0);
    }
}
int n4() { return ((NH + G) * 18 + 15) / 16 * 16; }
void k4row(double *k, int j, bool raw = 0) {
    RG r(seed, 400000 + j);
    r.uni(k, n4(), C);
    if (pl && pl->u && !raw) {
        i64 ui = pw(pl->u, C - 2, C);
        for (int i = 0; i < (NH + G) * 18; i++) {
            int c = i / 18, m = c & 255;
            i64 f = c >= NH ? c - NH == j : -(i64)(m <= j ? pl->S3c[c >> 8][j - m] : -pl->S3c[c >> 8][256 + j - m]);
            k[i] = ((i64)k[i] + f * (1 << i % 18)) % C * ui % C;
        }
    }
}
double dot(const double *k, const double *b, int n) {
    V s = S1(0);
    for (int i = 0; i < n; i += 8) s = _mm512_fmadd_pd(LD(k + i), LD(b + i), s);
    return _mm512_reduce_add_pd(s);
}
void bits(const int *val, double *b) {
    for (int i = 0; i < (NH + G) * 18; i++) b[i] = val[i / 18] >> i % 18 & 1;
}
int lastval[NH + 256];
bool tail(Ct &ct, const int *salt, i64 *c, int again = 0) {
    double t0 = now();
    if (!again) k2(ct);
    alignas(64) double ac[(R2 + 1) * 256];
    salted(ct, salt, ac);
    TK(7) k3(ct, ac, lastval);
    if (again && (resn > RHO) != (want >> 4 & 1)) return 0;
    double *b = (double *)al(8 * n4()), *k = (double *)al(8 * n4()), cn = 0, sn = 0;
    bits(lastval, b);
    for (int j = 0; j < G; j++) {
        k4row(k, j);
        c[j] = cenp((i64)dot(k, b, n4()) + k0v[j], C);
        cn += 1. * c[j] * c[j];
    }
    free(b);
    free(k);
    for (int i = 0; i < NSALT * 256; i++) sn += 1. * salt[i] * salt[i];
    TK(8)
    tw = (beop[0] > BEOP) | (beop[1] > BEOP) << 1 | (k2n > K2N) << 2 | (sqrt(sn / (NSALT * 256)) > 1.03 * ssalt) << 3 |
         (resn > RHO) << 4 | (sqrt(cn) > c2) << 5;
    return tw == want;
}
// bit string of len bytes, with a cursor n
struct BW {
    vector<u64> b;
    size_t n = 0, len = 0;
    void put(u64 v, int k) {
        size_t w = n >> 6;
        int o = n & 63;
        if (w + 2 > b.size()) b.resize(2 * w + 4);
        b[w] |= v << o;
        if (o + k > 64) b[w + 1] |= v >> (64 - o);
        n += k;
        len = (n + 7) / 8;
    }
    u64 get(int k) {
        size_t w = n >> 6;
        int o = n & 63;
        if (n + k > 8 * len) throw 1;
        u64 v = b[w] >> o;
        if (o + k > 64) v |= b[w + 1] << (64 - o);
        n += k;
        return v & ((1ULL << k) - 1);
    }
    void pu(u64 v, int k) {
        put(v & ((1ULL << k) - 1), k);
        for (v >>= k; v >= 32; v -= 32) put(0, 32);
        put(1ULL << v, v + 1);
    }
    u64 gu(int k) {
        u64 v = get(k), q = 0;
        while (!get(1)) q++;
        return v | q << k;
    }
    void ps(i64 v, int k) { pu(v < 0 ? -2 * v - 1 : 2 * v, k); }
    i64 gs(int k) {
        u64 v = gu(k);
        return v & 1 ? -(i64)(v / 2) - 1 : v / 2;
    }
};
size_t sz[4];
void ser(BW &o, St &s, const int *z, const i64 *c, const int *salt, vector<Rs> &rs) {
    for (int j = 0; j < NW + 2 * L; j++) FK for (int i = 0; i < D; i += 2) {
            auto f = [&](double v) { return (u64)(cenp((i64)v, PR[k]) + PR[k] / 2); };
            u128 v = (u128)f(s.tf[j].v[k][i]) * PR[k] + f(s.tf[j].v[k][i + 1]);
            o.put((u64)v & ((1ULL << 50) - 1), 50);
            o.put(v >> 50, 49);
        }
    sz[0] = o.n;
    for (int j = 0; j < G; j++) o.put(c[j] + C / 2, 18);
    for (int i = 0; i < NSALT * 256; i++) o.ps(salt[i], 17);
    sz[1] = o.n;
    for (size_t i = 0; i < (size_t)2 * G * D; i++) o.ps(z[i], 23);
    sz[2] = o.n;
    for (int j = 0; j < G; j++) {
        o.put(rs[j].h.size(), 20);
        int p = -1;
        for (auto v : rs[j].h) {
            int ix = v >> 3;
            o.pu(ix - p - 1, p >= rK * D ? 7 : p >= rS * D ? 6 : p >= rE * D ? 5 : 9);
            o.put((v & 7) > 4, 1);
            p = ix;
        }
    }
    sz[3] = o.n;
}
// why: 1, 2, 4, 8, 16 for the norms on classes w, e, *, L, s; 32 for the checks in tw; 64 if c is not the hash's
// output; 128 if the proof or the statement is not canonically encoded
int why;
double nr_[5], pn_[5];
bool verify(BW &o, int (*tau)[D]) {
    try {
        o.n = 0;
        double t0 = now();
        St s;
        memcpy(s.tau, tau, sizeof s.tau);
        tw = 0;
        for (int j = 0; j < NK; j++)
            for (int i = 0; i < D; i++)
                if (llabs(tau[j][i]) > pp / 2) throw 1;
        for (int j = 0; j < NW + 2 * L; j++) FK for (int i = 0; i < D; i += 2) {
                u128 v = o.get(50);
                v |= (u128)o.get(49) << 50;
                if (v / PR[k] >= PR[k]) throw 1;
                s.tf[j].v[k][i] = (i64)(v / PR[k]) - (i64)(PR[k] / 2);
                s.tf[j].v[k][i + 1] = (i64)(v % PR[k]) - (i64)(PR[k] / 2);
            }
        vector<i64> c(G), c1(G);
        vector<int> salt(NSALT * 256), z((size_t)2 * G * D);
        vector<Rs> rs(G);
        for (auto &v : c) v = o.get(18) - C / 2;
        for (auto &v : salt) {
            i64 x = o.gs(17);
            if (llabs(x) > 1 << 30) throw 1;
            v = x;
        }
        why = 0;
        memset(nr_, 0, 40);
        for (int j = 0; j < G; j++) {
            double n = 0;
            for (int i = 0; i < 2 * D; i++) {
                i64 v = o.gs(23);
                if (llabs(v) > 1 << 30) throw 1;
                z[(size_t)j * 2 * D + i] = v;
                n += 1. * v * v;
            }
            nr_[4] = max(nr_[4], sqrt(n) / bet[4]);
        }
        for (int j = 0; j < G; j++) {
            int n = o.get(20), p = -1;
            while (n--) {
                u64 gap = o.gu(p >= rK * D ? 7 : p >= rS * D ? 6 : p >= rE * D ? 5 : 9);
                if (gap >= (u64)(NROW * D - 1 - p)) throw 1;
                p += gap + 1;
                rs[j].h.push_back(p << 3 | (o.get(1) ? 5 : 3));
            }
        }
        size_t pad = 8 * o.len - o.n;
        if (pad > 7 || (pad && o.get(pad))) throw 1;
        TK(9)
        Zs = z;
        Ss = salt;
        Cs_ = c;
        {
            double m[4][256] = {0}, mc = 0, vc = 0;
            for (int j = 0; j < G; j++) {
                for (auto v : rs[j].h) m[cls(v >> 16)][j]++;
                mc += 1. * c[j] * c[j] / G;
            }
            for (int j = 0; j < G; j++) vc += pow(1. * c[j] * c[j] - mc, 2);
            int nr[4] = {NW, 2 * L, NS, NK};
            for (int t = 0; t < 4; t++) {
                double u = 0, s_ = 0;
                for (int j = 0; j < G; j++) u += m[t][j] / G;
                for (int j = 0; j < G; j++) s_ += (m[t][j] - u) * (1. * c[j] * c[j] - mc);
                hc_[t] = u / nr[t] / D;
                hcor[t] = s_ / vc * mc / u;
            }
        }
        star(s);
        kk(s, 0);
        kk(s, 1);
        TK(10) Ct ct;
        pass(s, z.data(), c.data(), rs, 0, 0, ct);
        for (auto &r : rs)
            for (int t = 0; t < 4; t++) nr_[t] = max(nr_[t], sqrt(r.nrm[t]) / bet[t]);
        for (int t = 0; t < 5; t++)
            if (nr_[t] > 1) why |= 1 << t;
        tail(ct, salt.data(), c1.data());
        if (tw) why |= 32;
        if (c != c1) why |= 64;
        return !why;
    } catch (int) {
        why = 128;
        return 0;
    }
}
typedef void (*Ch)(P *); // x = s1,s2,phi..,e1..,e2.. (coef)
void stmt(St &s, int (*w)[D], RG &r, P *S, Ch ch) {
    P *x = new P[2 + NW + 2 * L];
    alignas(64) static double m[D], y[D];
    for (int j = 0; j < 2 + NW + 2 * L; j++) {
        if (j >= 2 && j < 2 + NW) {
            enc(m, w[j - 2]);
            r.gau(y, D, 6.5, 0);
            FV ST(y + i, LD(m + i) + S1(pp) * rnd(LD(y + i) - LD(m + i) / S1(pp)));
        } else
            r.gau(y, D, 6.5);
        sm(x[j], y);
    }
    if (ch) ch(x);
    for (int j = 0; j < 2 + NW + 2 * L; j++) ntt(x[j]);
    for (int j = 0; j < NW + 2 * L; j++) {
        s.tf[j] = x[2 + j];
        if (j < NW)
            mac(s.tf[j], a[j], x[0]);
        else if (j < NW + L) {
            mac(s.tf[j], h[j - NW], x[1]);
            axp(s.tf[j], x[0], p2(30 * (j - NW)) * ipp);
        } else
            mac(s.tf[j], h[j - NW - L], x[0]);
    }
    S[0] = x[0];
    S[1] = x[1];
    delete[] x;
    star(s);
}
template <class F> void allrows(St &s, P *z, i64 c, F f) {
    P *A = new P, *la = new P[NK];
    for (int r = 0; r < NROW; r++) {
        if (r < rK)
            row(*A, s, r, z[0], z[1], c);
        else
            lrow(*A, s, r - rK, la[r - rK], c);
        if (r < NW) lnk(la, *A, r);
        f(r, *A);
    }
    delete A;
    delete[] la;
}
int tries;
double etan[4], accp;
size_t npend;
void prove(BW &o, int (*w)[D], int (*tau)[D], u64 coin, bool force = 0) {
    for (tries = 1;; tries++, coin += 1000) {
        double t0 = now();
        St s;
        memcpy(s.tau, tau, sizeof s.tau);
        RG r(coin, 1);
        P *S = new P[2];
        stmt(s, w, r, S, 0);
        i64 *eta = (i64 *)al(8 * D * NROW);
        for (int t = 0; t < 2; t++) sc(S[t], S[t], ninv);
        memset(etan, 0, 32);
        allrows(s, S, 1, [&](int r, P &A) {
            FV {
                V x, y, z;
                garner(LD(A.v[0] + i), LD(A.v[1] + i), LD(A.v[2] + i), x, y, z);
                _mm512_store_si512(eta + r * D + i, -Alo(x, y, z));
            }
            for (int i = 0; i < D; i++) etan[cls(r)] += 1. * eta[r * D + i] * eta[r * D + i];
        });
        kk(s, 0);
        kk(s, 1);
        TK(10) if (((beop[0] > BEOP) | (beop[1] > BEOP) << 1) != (want & 3)) {
            free(eta);
            delete[] S;
            tries--;
            continue;
        }
        vector<int> z((size_t)2 * G * D), salt(NSALT * 256);
        alignas(64) static double y[D];
        for (int j = 0; j < 2 * G; j++) {
            r.gau(y, D, sy);
            for (int i = 0; i < D; i++) z[(size_t)j * D + i] = y[i];
        }
        for (int t = 0; t < NSALT; t++) {
            r.gau(y, 256, ssalt);
            for (int i = 0; i < 256; i++) salt[t * 256 + i] = y[i];
        }
        TK(2)
        vector<Rs> rs(G);
        vector<i64> c(G);
        bool ok;
        {
            Ct ct;
            pass(s, z.data(), 0, rs, eta, coin, ct);
            ok = tail(ct, salt.data(), c.data());
            for (resalt = 0; !ok && resalt < 2000; resalt++) {
                for (int t = 0; t < NSALT; t++) {
                    r.gau(y, 256, ssalt);
                    for (int i = 0; i < 256; i++) salt[t * 256 + i] = y[i];
                }
                ok = tail(ct, salt.data(), c.data(), 1);
            }
        }
        t0 = now();
        double ip = 0, cn = 0;
        for (int j = 0; j < G; j++) ip += c[j] * rs[j].ip, cn += 1. * c[j] * c[j];
        double al_ = 1 / sqrt(0x1p-14 + 0x1p-20);
        accp =
            exp(-ip - cn * (etan[2] / sig[2] / sig[2] + etan[3] / sig[3] / sig[3]) / 2 - 13.3 / al_ - .5 / al_ / al_);
        ok = ok && sqrt(etan[2]) <= etaB[0] && sqrt(etan[3]) <= etaB[1] && r.u() * 0x1p-64 < accp;
        npend = 0;
        if (ok || force) {
            for (int t = 0; t < 2; t++) {
                N[0].inv(S[t].v[0]);
                for (int i = 0; i < D; i++) Sx[t][i] = cenp((i64)S[t].v[0][i], PR[0]);
            }
            memset(pn_, 0, 40);
            for (int j = 0; j < G; j++) {
                double zn = 0;
                for (int t = 0; t < 2; t++)
                    for (int i = 0; i < D; i++) {
                        int &y = z[(size_t)(2 * j + t) * D + i];
                        y += c[j] * (i64)Sx[t][i];
                        zn += 1. * y * y;
                    }
                // step 5: the verifier's remainder is t - c eta, with t from the first pass, so its norms need no
                // second pass
                for (int t = 0; t < 4; t++)
                    pn_[t] =
                        max(pn_[t], sqrt(rs[j].nrm[t] - 2. * c[j] * rs[j].te[t] + 1. * c[j] * c[j] * etan[t]) / bet[t]);
                pn_[4] = max(pn_[4], sqrt(zn) / bet[4]);
                auto &H = rs[j].h;
                size_t m = H.size();
                npend += rs[j].p.size();
                for (auto &p : rs[j].p) {
                    int cl = cls(p.ix / D);
                    i128 T = p.T - (i128)c[j] * eta[p.ix];
                    if (cl >= 2) T = (T - (i64)cenp(T, PR[0])) / (i128)PR[0];
                    int f = (T + ((i128)1 << (stk[cl] - 1))) >> stk[cl];
                    if (f) H.push_back(p.ix << 3 | (4 - f));
                }
                inplace_merge(H.begin(), H.begin() + m, H.end());
                for (auto v : H)
                    if ((v & 7) != 3 && (v & 7) != 5) ok = 0;
                if (H.size() >> 20) ok = 0;
            }
            if (*max_element(pn_, pn_ + 5) > 1) ok = 0;
            if (ok || force) {
                o = BW();
                ser(o, s, z.data(), c.data(), salt.data(), rs);
            }
        }
        TK(9) free(eta);
        delete[] S;
        if (ok || force) return;
    }
}
void wit(int (*w)[D], RG &r) {
    for (int j = 0; j < NW; j++)
        for (int i = 0; i < D; i++)
            w[j][i] = j < NBIT ? r.u() & 1 : j < NW - 1 ? r.u() % pp : (i64)w[j - 1][i] * w[j - 2][i] % pp;
}
void mktau(int (*w)[D], int (*tau)[D]) {
    memset(tau, 0, 4 * D * NK);
    for (int j = 0; j < NW; j++)
        for (int i = 0; i < D; i++) tau[j % NK][i] = cenp(tau[j % NK][i] + (i64)Lc[j][i] * w[j][Lp[j][i]], pp);
}
void rep(const char *s) {
    const char *n[] = {"rows", "link", "mask/hint", "crt", "K1", "X", "ctout", "K2", "K3K4", "ser", "stmt+KK"};
    double t = 0;
    printf("%s:", s);
    for (int i = 0; i < 11; i++) printf(" %s %.2f", n[i], T_[i]), t += T_[i], T_[i] = 0;
    printf(" | total %.2f s\n", t);
}
