// fingerprinted tree paths, public form: validator, prover, verifier, tamper tests
#include "kernels.h"
#define D 11
#define PF 2
#define PS (NB + (D - 1) * 4 * NB + 4 * M0 * 32 + D * NR)
#define JM 4096
static u8 *P, *adr, *bk;
static double *A, *A0;
static int J;
static s8 *r;
static u32 (*T)[64];
static i32 *S[D + 1], *E[D + 1];
static u32 *Qq[D + 1], *y[D + 1];
static PH ph[2];
static double tS, tU, tY, tC, tA, tA0, tF, vO, vF, vA, vT;
static double mS, mE, l2;
static inline u8 *blk(int i, int l) { return P + (size_t)i * PS + NB + (size_t)(l - 1) * 4 * NB; }
static inline u8 *par(int i, int l) { return l == 1 ? P + (size_t)i * PS : blk(i, l - 1) + adr[i * 16 + l - 1] * NB; }
static inline u8 *er(int i, int l) { return P + (size_t)(i + 1) * PS - l * NR; }
static void stmt(FS *f) {
    memcpy(f->st, IV, 32);
    fs_b(f);
    char id[64] = "pq/paths q=2^32-99 d128 d'32 a4 k13 l3 m8 D11";
    id[60] = J;
    id[61] = J >> 8;
    fs_u(f, id, 64);
    for (int i = 0; i < J; i++) fs_u(f, P + (size_t)i * PS, NB);
    fs_u(f, adr, J * 16);
    fs_u(f, bk, J * 256);
    fs_e(f);
}
static void offs(i32 o[4][32]) {
    i32 R[4][32] = {0};
    for (int i = 0; i < J; i++)
        for (int t = 0; t < 32; t++) R[adr[i * 16]][t] += r[i * 32 + t];
    for (int c = 0; c < 4; c++) {
        i32 s = 0;
        for (int t = 0; t < 32; t++) s -= R[c][t];
        for (int t = 0; t < 32; t++) {
            s += 2 * R[c][t];
            o[c][t] = 128 * s;
        }
    }
}
static void getr(FS *f, int l) {
    coins(f, l + 16, r, J * 32);
    for (int i = 0; i < J; i++) mk(T[i], r + 32 * i);
}
static void ab1(FS *f, int l, int nc) {
    fs_b(f);
    fs_u(f, S[l], nc * 512);
    fs_u(f, E[l], 4 * NR);
    fs_u(f, Qq[l] + KR * 32, 3 * NR);
    fs_e(f);
}
static void ab2(FS *f, int l) {
    fs_b(f);
    fs_u(f, y[l], J * 128);
    fs_e(f);
}
static void prove(int cheat) {
    FS f;
    double t = now(), u;
    stmt(&f);
    tA0 += (u = now()) - t;
    static i32 U[8 * 3 * KR * 32] __attribute__((aligned(64))), dS[4 * NB];
    static u32 as[NR], dl[32];
    for (int l = D; l >= 1; l--) {
        int nc = l == D ? M0 : NE, sb = nc * 32;
        t = now();
        getr(&f, l);
        tC += (u = now()) - t;
        t = u;
        memset(S[l], 0, nc * 512);
        memset(U, 0, sizeof U);
        for (int i0 = 0; i0 < J; i0 += 16)
            for (int h = 0; h < 8; h++)
                for (int i = i0; i < i0 + 16; i++) {
                    int s = h >> 1, hb = sb / 2, c = adr[i * 16 + l], n = i + PF, h2 = h;
                    if (n >= i0 + 16) {
                        n -= 16;
                        h2++;
                    }
                    if (h2 == 8) n = n + 16 < J ? n + 16 : n, h2 = 0;
                    fold(S[l] + h * hb, blk(i, l) + ((h + 2 * c) & 7) * hb, nc / 2, T[i] + (s + c >= 4),
                         blk(n, l) + ((h2 + 2 * adr[n * 16 + l]) & 7) * hb);
                }
        tS += (u = now()) - t;
        t = u;
        memset(E[l], 0, 4 * NR);
        for (int i = 0; i < J; i++) {
            int c = adr[i * 16 + l], n = i + 2 < J ? i + 2 : i;
            for (int k = 0; k < (adr[n * 16 + l] * 3 * KR + 1) / 2; k++) _mm_prefetch(par(n, l) + 64 * k, _MM_HINT_T1);
            fold(U + (4 - c) * 3 * KR * 32, par(i, l), 3 * KR * c, T[i], par(i, l));
            fold(E[l], er(i, l) + c * KR * 32, (4 - c) * KR, T[i], er(n, l));
            fold(E[l] + (4 - c) * KR * 32, er(i, l), c * KR, T[i] + 1, er(n, l) + (4 - c) * KR * 32);
        }
        i32 o[4][32];
        for (int i = 0; i < J; i++) adr[i * 16] = adr[i * 16 + l];
        offs(o);
        for (int i = 0; i < J; i++) adr[i * 16] = 0;
        tU += (u = now()) - t;
        t = u;
        for (int s = 0; s < 4; s++) {
            i32 w[32] = {0};
            for (int c = 0; c < 4; c++)
                for (int k = 0; k < 32; k++) w[k] += s + c < 4 ? o[c][k] : k < 31 ? o[c][k + 1] : -o[c][0];
            for (int e = 0; e < nc; e++)
                for (int k = 0; k < 32; k++) S[l][s * sb + e * 32 + k] -= w[k];
            for (int e = 0; e < KR; e++)
                for (int k = 0; k < 32; k++) E[l][s * KR * 32 + e * 32 + k] -= w[k];
        }
        static u32 uq[8][KR][32];
        for (int g = 1; g < 4; g++) {
            i64 w[32] = {0};
            for (int c = 0; c < 4; c++)
                if (g - 4 + c >= 0 && g - 4 + c < 4)
                    for (int k = 0; k < 32; k++) w[k] += o[c][k];
            for (int p = 0; p < KR; p++)
                for (int k = 0; k < 32; k++) {
                    i32 *v = U + (g * 3 * KR + p) * 32 + k;
                    uq[g][p][k] =
                        md((v[0] - w[k]) * 256 + (v[KR * 32] - w[k]) * 65536 + (v[2 * KR * 32] - w[k]) * 16777216);
                }
        }
        memcpy(Qq[l], uq[0], 4 * NR);
        int ch = cheat && (l == D ? cheat >= 2 : cheat >= 4);
        u32 r0[32];
        if (ch) {
            for (int k = 0; k < 32; k++) r0[k] = md(r[k]);
            memset(dS, 0, sizeof dS);
            if (l == D)
                for (int k = 0; k < 32; k++) dS[k] = r[k];
            else {
                u32 w[32], g[32];
                mulq(w, r0, dl);
                for (int k = 0; k < 32; k++) g[k] = (u64)ph[(l + 1) & 1].gq[0][k] * 256 % Q;
                divq(w, w, g);
                for (int k = 0; k < 32; k++) {
                    i64 v = w[k] > Q / 2 ? (i64)w[k] - (i64)Q : w[k];
                    i64 h = v >> 16;
                    dS[2 * KR * 32 + k] = h;
                    dS[KR * 32 + k] = (v >> 8) & 255;
                    dS[k] = v & 255;
                }
            }
            for (int k = 0; k < sb; k++) S[l][k] += dS[k];
        }
        tF += (u = now()) - t;
        t = u;
        ab1(&f, l, nc);
        tA += (u = now()) - t;
        t = u;
        PH *p = &ph[l & 1];
        phmk(p, &f);
        tF += (u = now()) - t;
        t = u;
        if (l > 1) {
            for (int i = 0; i < J; i++) phiname(y[l - 1] + 32 * i, p, par(i, l), par(i + 1 < J ? i + 1 : i, l));
            tY += (u = now()) - t;
            t = u;
            if (ch && cheat >= 3) {
                u32 w[32];
                prodS(as, l == D ? A0 : A, nc, dS);
                phiq(dl, p, as);
                mulq(dl, dl, p->xp[4]);
                mulq(w, r0, p->xp[4 - adr[l]]);
                divq(dl, dl, w);
                for (int k = 0; k < 32; k++) y[l - 1][k] = ((u64)y[l - 1][k] + dl[k]) % Q;
            }
            t = now();
            ab2(&f, l - 1);
            tA += now() - t;
        }
    }
}
static void ysum(u32 o[4][32], const u32 *Y, int l) {
    static i32 a[4][128] __attribute__((aligned(64)));
    u8 pl[128];
    memset(a, 0, sizeof a);
    for (int i = 0; i < J; i++) {
        for (int h = 0; h < 2; h++) {
            V v = _mm512_loadu_si512(Y + 32 * i + 16 * h);
            for (int b = 0; b < 4; b++)
                _mm_storeu_si128((__m128i *)(pl + 32 * b + 16 * h), _mm512_cvtepi32_epi8(_mm512_srli_epi32(v, 8 * b)));
        }
        fold(a[l ? adr[i * 16 + l] : 0], pl, 4, T[i], pl);
    }
    for (int c = 0; c < 4; c++)
        for (int k = 0; k < 32; k++)
            o[c][k] = md(a[c][k] + (i64)a[c][32 + k] * 256 + (i64)a[c][64 + k] * 65536 + (i64)a[c][96 + k] * 16777216);
}
static int verify() {
    FS f;
    double t = now(), u;
    stmt(&f);
    vT += (u = now()) - t;
    double bd = 4.9 * sqrt(24.0 * 32 * J) * 128;
    static u32 as[NR];
    u32 o[4][32], w[32], z[32];
    for (int l = D; l >= 1; l--) {
        int nc = l == D ? M0 : NE;
        t = now();
        getr(&f, l);
        vO += (u = now()) - t;
        t = u;
        i64 m = 0, e = 0;
        double n2 = 0;
        for (int k = 0; k < nc * 128; k++) {
            i64 v = llabs(S[l][k]);
            m = v > m ? v : m;
            n2 += (double)v * v;
        }
        for (int k = 0; k < NR; k++) {
            i64 v = llabs(E[l][k]);
            e = v > e ? v : e;
            n2 += (double)v * v;
            if (Qq[l][k] >= (k < KR * 32 ? 1 : Q)) return l * 10;
        }
        if (m > bd || e > bd) return l * 10 + 1;
        if (m > mS) mS = m;
        if (e > mE) mE = e;
        if (n2 > l2) l2 = n2;
        vF += (u = now()) - t;
        t = u;
        if (l == D) {
            static i32 a[256] __attribute__((aligned(64)));
            i32 of[4][32];
            memset(a, 0, 1024);
            for (int i = 0; i < J; i++) fold(a, bk + 256 * i, 8, T[i], bk);
            offs(of);
            for (int k = 0; k < 256; k++)
                if (a[k] - of[0][k & 31] != S[l][k]) return l * 10 + 2;
            vO += (u = now()) - t;
            t = u;
        } else {
            ysum(o, y[l], 0);
            vO += (u = now()) - t;
            t = u;
            for (int c = 0; c < 4; c++)
                for (int k = 0; k < KR * 32; k++) {
                    i32 *v = S[l] + c * 3 * KR * 32 + k;
                    as[c * KR * 32 + k] =
                        md((i64)v[0] * 256 + (i64)v[KR * 32] * 65536 + (i64)v[2 * KR * 32] * 16777216);
                }
            phiq(w, &ph[(l + 1) & 1], as);
            if (memcmp(w, o[0], 128)) return l * 10 + 2;
            vF += (u = now()) - t;
            t = u;
        }
        ab1(&f, l, nc);
        vA += (u = now()) - t;
        t = u;
        PH *p = &ph[l & 1];
        phmk(p, &f);
        prodS(as, l == D ? A0 : A, nc, S[l]);
        for (int k = 0; k < NR; k++) as[k] = md((i64)as[k] - E[l][k]);
        phiq(w, p, as);
        phiq(z, p, Qq[l]);
        for (int k = 0; k < 32; k++) w[k] = md((i64)w[k] - (k < 31 ? (i64)z[k + 1] : -(i64)z[0]));
        mulq(w, w, p->xp[4]);
        for (int k = 0; k < 32; k++) w[k] = ((u64)w[k] + z[k]) % Q;
        vF += (u = now()) - t;
        t = u;
        if (l == 1) {
            for (int i = 0; i < J; i++) phiname(y[0] + 32 * i, p, par(i, 1), par(i + 1 < J ? i + 1 : i, 1));
            vT += (u = now()) - t;
            t = u;
        }
        ysum(o, y[l - 1], l);
        vO += (u = now()) - t;
        t = u;
        for (int c = 0; c < 4; c++) {
            mulq(z, o[c], p->xp[4 - c]);
            for (int k = 0; k < 32; k++) w[k] = md((i64)w[k] - z[k]);
        }
        for (int k = 0; k < 32; k++)
            if (w[k]) return l * 10 + 3;
        vF += (u = now()) - t;
        t = u;
        if (l > 1) ab2(&f, l - 1);
        vA += now() - t;
    }
    return 0;
}
static int wrong; // set if an honest proof is refused or a false one is accepted
static int expect(int accept) {
    int v = verify();
    wrong |= accept != !v;
    return v;
}
int main() {
    A = mkA(NE);
    A0 = mkA(M0);
    FD = al(64 * (NE + 1) * 128);
    FA = al(4 * 64 * KR * 128);
    FO = al(KR * 128 * 64);
    P = al((size_t)JM * PS + 4096);
    adr = al(JM * 16);
    bk = al(JM * 256);
    r = al(JM * 34 + 4096);
    T = al(JM * 256);
    for (int l = 0; l <= D; l++) {
        S[l] = al(NE * 512);
        E[l] = al(4 * NR);
        Qq[l] = al(4 * NR);
        y[l] = al(JM * 128);
    }
    for (size_t i = 0; i < 64 * PS / 8; i++) ((u64 *)P)[i] = rnd();
    for (int i = 0; i < 64; i++)
        for (int l = 1; l <= D; l++) adr[i * 16 + l] = rnd() & 3;
    double bp = 9, bs = 9, bl = 9;
    for (int rep = 0; rep < 6; rep++) {
        tq1 = tq2 = 0;
        double tp = 0, ts = 0, tl = 0;
        for (int i = 0; i < 64; i += 32)
            for (int l = D; l >= 1; l--) {
                i64 o[32], w[32], e[32];
                for (int k = 0; k < 32; k++)
                    o[k] = blk(i + k, l) - P, w[k] = par(i + k, l) - P, e[k] = er(i + k, l) - P;
                double t = now();
                prodn(l == D ? A0 : A, l == D ? M0 : NE, P, o, 4);
                double u = now();
                for (int b = 0; b < 4; b++) {
                    fin(b);
                    split(P, w + 8 * b, e + 8 * b);
                }
                double v = now();
                if (l == D)
                    tl += v - t;
                else
                    tp += u - t, ts += v - u;
            }
        if (tp < bp) bp = tp;
        if (ts < bs) bs = ts;
        if (tl < bl) bl = tl;
    }
    printf("last rep: load+fft %.2f mac %.2f\n", tq1 * 1e6 / 640, tq2 * 1e6 / 640);
    printf(
        "validator: inner node (4 children) fft+mac %.2f + ifft+split %.2f us; leaf node (4 buckets x256 B) %.2f us; fft err %.4f\n",
        bp * 1e6 / 640, bs * 1e6 / 640, bl * 1e6 / 64, maxerr);
    for (int i = 64; i < JM; i++) {
        memcpy(P + (size_t)i * PS, P + (size_t)(i & 63) * PS, PS);
        memcpy(adr + i * 16, adr + (i & 63) * 16, 16);
    }
    for (int i = 0; i < JM; i++) memcpy(bk + 256 * i, blk(i, D) + adr[i * 16 + D] * 256, 256);
    printf("handed over %d B per opening (siblings only %d)\n", PS, 3 * NB * (D - 1) + 1024);
    {
        J = 16;
        FS f;
        stmt(&f);
        getr(&f, 1);
        phmk(ph, &f);
        for (int rp = 0; rp < 3; rp++) {
            double t = now();
            for (int k = 0; k < 40000; k++)
                fold(S[1], blk(0, 1 + (k & 3)), NE / 2, T[k & 15], blk(0, 1 + ((k + 1) & 3)));
            double u = now();
            for (int k = 0; k < 20000; k++) phiname(y[1], ph, blk(0, 1 + (k & 3)), blk(0, 1 + ((k + 1) & 3)));
            double v = now();
            printf("in cache: fold %.3f us/name, phi %.3f us/name\n", (u - t) * 50, (v - u) * 50);
        }
    }
    int js[5] = {16, 64, 256, 1024, 4096};
    for (int a = 0; a < 5; a++) {
        J = js[a];
        double b[12];
        for (int k = 0; k < 12; k++) b[k] = 1e9;
        int ok = 0;
        double tp = 1e9, tv = 1e9;
        mS = mE = l2 = 0;
        for (int rep = 0; rep < (J < 1024 ? 12 : 6); rep++) {
            tS = tU = tY = tC = tA = tA0 = tF = vO = vF = vA = vT = 0;
            if (J < 1024) {
                u64 s = 0;
                for (size_t i = (size_t)2048 * PS; i < (size_t)2600 * PS; i += 64) s += P[i];
                sd ^= s & 0;
            }
            double t = now();
            prove(0);
            double u = now();
            ok |= expect(1);
            double v = now();
            if (u - t < tp) tp = u - t;
            if (v - u < tv) tv = v - u;
            double c[11] = {tS, tU, tY, tC, tA, tA0, tF, vO, vF, vA, vT};
            for (int k = 0; k < 11; k++)
                if (c[k] < b[k]) b[k] = c[k];
        }
        double pj = 1e6 / J, bd = 4.9 * sqrt(24.0 * 32 * J) * 128, tr = sqrt(24.0 * 32 * J * NR * 13) * 128;
        int w = ceil(log2(2 * bd + 1));
        double fx = ((D - 1) * 13.0 * NR * w + (1024 + NR) * w + D * 3 * KR * 32 * 32.0) / 8;
        printf(
            "j=%d ver=%d | P total %.2f ms = %.1f us/op: S %.1f U %.1f y %.1f coins %.2f absorb msgs %.2f stmt %.2f fixed %.3f ms/level | V total %.2f ms = %.1f us/op: per-op %.2f, stmt+top y %.2f, absorb %.2f, fixed %.3f ms/level | proof fixed %.0f KB (w=%d) + %d B/op | max S 2^%.1f E 2^%.1f range 2^%.1f; l2 2^%.2f sqrt tr 2^%.2f beta 2^%.2f\n",
            J, ok, tp * 1e3, tp * pj, b[0] * pj, b[1] * pj, b[2] * pj, b[3] * pj, b[4] * pj, b[5] * pj, b[6] * 1e3 / D,
            tv * 1e3, tv * pj, b[7] * pj, b[10] * pj, b[9] * pj, b[8] * 1e3 / D, fx / 1e3, w, (D - 1) * 128, log2(mS),
            log2(mE), log2(bd), log2(l2) / 2, log2(tr), log2(tr * 14.1));
        fflush(stdout);
    }
    J = 256;
    printf("neg (code=10*level+check, 0=accept): ");
    prove(0);
    printf("honest %d", expect(1));
    S[5][77]++;
    printf(" S %d", expect(0));
    S[5][77]--;
    S[5][NB + 77]++;
    printf(" Ssib %d", expect(0));
    S[5][NB + 77]--;
    E[3][9]++;
    printf(" E %d", expect(0));
    E[3][9]--;
    Qq[7][999] ^= 1;
    printf(" Lo %d", expect(0));
    Qq[7][999] ^= 1;
    y[4][99] ^= 1;
    printf(" y %d", expect(0));
    y[4][99] ^= 1;
    adr[16 * 3 + 6] ^= 1;
    printf(" addr(V) %d", expect(0));
    prove(0);
    printf(" addr(P,V) %d", expect(0));
    adr[16 * 3 + 6] ^= 1;
    P[5] ^= 1;
    prove(0);
    printf(" root %d", expect(0));
    P[5] ^= 1;
    if (bk[0] == 255) return 1;
    bk[0]++;
    for (int c = 1; c <= 4; c++) {
        prove(c);
        printf(" false bucket cheat%d %d", c, expect(0));
    }
    bk[0]--;
    prove(0);
    printf(" honest %d; fft err %.4f\n", expect(1), maxerr);
    return wrong;
}
