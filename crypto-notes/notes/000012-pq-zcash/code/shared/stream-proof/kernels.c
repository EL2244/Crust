// build: gcc -O2 -shared -fPIC kernels.c -o kernels.so
// toy helper: GF(2^16), weight evaluation, LIN round, layered circuits, one-pass stream query
#include <stdlib.h>
#include <string.h>
typedef unsigned short F;
#define M 16
static F EXP[131072];
static int LOG[65536];
static F GP[M][M];
static inline F mul(F a, F b) { return (a && b) ? EXP[LOG[a] + LOG[b]] : 0; }
void init(void) {
    unsigned x = 1;
    for (int i = 0; i < 65535; i++) {
        EXP[i] = x;
        EXP[i + 65535] = x;
        LOG[x] = i;
        x <<= 1;
        if (x & 65536) x ^= 0x1100B;
    }
    for (int i = 0; i < M; i++) {
        F g = 1u << i;
        for (int c = 0; c < M; c++) {
            GP[i][c] = g;
            g = mul(g, g);
        }
    }
}
static void lf(int u, const F *w, F *l) {
    for (int c = 0; c < M; c++) {
        F a = 0;
        for (int i = 0; i < u; i++) a ^= mul(w[i], GP[i][c]);
        l[c] = a;
    }
}
// extension of h: Pf[c*kap+n] = P_n^(2^c)
void hx(const F *Pf, int kap, int u, const F *w, int v, F *out) {
    F l[M], Z[M];
    lf(u, w, l);
    for (int c = 0; c < M; c++) {
        F z = 0;
        for (int n = 0; n < kap; n++) {
            F t = Pf[c * kap + n];
            for (int b = 0; (n >> b) && t; b++)
                if ((n >> b) & 1) t = mul(t, l[(c + b) % M]);
            z ^= t;
        }
        Z[c] = z;
    }
    for (int i = 0; i < v; i++) {
        F a = 0;
        for (int c = 0; c < M; c++) a ^= mul(GP[i][c], Z[c]);
        out[i] = a;
    }
}
// W spec: I = [a,mtype(0 id,1 k,2 q,3 one-bit shear),dir(0 ph,1 kap),n,lam,kapA,kapB,nterms,
// (coef,kind,mapped,len,off)*], Dt = [PfA,PfB,data]
F wev(const int *I, const F *Dt, const F *y) {
    int a = I[0], mt = I[1], dir = I[2], n = I[3], lam = I[4], kA = I[5], kB = I[6], nt = I[7];
    F x[64], in[64], o[64];
    int ax = a;
    memcpy(x, y, a * sizeof(F));
    const F *PA = Dt, *PB = Dt + M * kA;
    if (mt == 1) {
        int off = a - n, nl = (n - lam) / 2, nr = n - lam - nl;
        F *j = x + off, *xl = j + lam, *xr = xl + nl;
        memcpy(in, j, lam * sizeof(F));
        for (int st = 0; st < 2; st++) {
            int first = (st == 0) == (dir == 1);
            if (first) {
                memcpy(in + lam, xl, nl * sizeof(F));
                hx(PA, kA, lam + nl, in, nr, o);
                for (int i = 0; i < nr; i++) xr[i] ^= o[i];
            } else {
                memcpy(in + lam, xr, nr * sizeof(F));
                hx(PB, kB, lam + nr, in, nl, o);
                for (int i = 0; i < nl; i++) xl[i] ^= o[i];
            }
        }
    } else if (mt == 3) {
        int off = a - n, k = 0;
        for (int i = 0; i < n; i++)
            if (i != kB) in[k++] = x[off + i];
        hx(PA, kA, n - 1, in, 1, o);
        x[off + kB] ^= o[0];
    } else if (mt == 2) {
        if (dir == 1) {
            int off = a - n;
            hx(PA, kA, n - lam, x + off + lam, lam, o);
            for (int i = 0; i < lam; i++) x[off + i] ^= o[i];
        } else {
            int off = a - (n - lam);
            hx(PA, kA, n - lam, y + off, lam, o);
            memcpy(x + off, o, lam * sizeof(F));
            memcpy(x + off + lam, y + off, (n - lam) * sizeof(F));
            ax = a + lam;
        }
    }
    F r = 0;
    for (int k = 0; k < nt; k++) {
        const int *t = I + 8 + 5 * k;
        const F *p = t[2] ? x : y;
        int np = t[2] ? ax : a;
        const F *d = Dt + t[4];
        F v = t[0];
        if (t[1] == 0) {
            if (t[3] != np) abort();
            for (int i = 0; i < np; i++) v = mul(v, d[2 * i] ^ mul(d[2 * i] ^ d[2 * i + 1], p[i]));
        } else {
            F l[M];
            lf(np, p, l);
            F mu = d[0];
            for (int i = 0; i < t[3]; i++) {
                v = mul(v, 1 ^ mul(mu, l[i]));
                mu = mul(mu, mu);
            }
        }
        r ^= v;
    }
    return r;
}
// round i (0-based): tab folded over i coordinates, 2^(a-i) rows of width w
void lin_round(const int *I, const F *Dt, int i, const F *r, const F *tab, int w, int np, F *out) {
    int a = I[0];
    F y[64];
    memcpy(y, r, i * sizeof(F));
    memset(out, 0, np * w * sizeof(F));
    for (long h = 0; h < (1L << (a - i - 1)); h++) {
        const F *u0 = tab + 2 * h * w, *u1 = u0 + w;
        int nz = 0;
        for (int c = 0; c < 2 * w; c++) nz |= u0[c];
        if (!nz) continue;
        for (int b = 0; b < a - i - 1; b++) y[i + 1 + b] = (h >> b) & 1;
        for (int X = 0; X < np; X++) {
            y[i] = X;
            F W = wev(I, Dt, y);
            if (!W) continue;
            for (int c = 0; c < w; c++) out[X * w + c] ^= mul(W, u0[c] ^ mul(X, u0[c] ^ u1[c]));
        }
    }
}
void fold(F *tab, long rows, int w, F r) {
    for (long h = 0; h < rows / 2; h++)
        for (int c = 0; c < w; c++) {
            F a = tab[2 * h * w + c], b = tab[(2 * h + 1) * w + c];
            tab[h * w + c] = a ^ mul(r, a ^ b);
        }
}
// layer: L = [nin,nf,np,nout, fptr(nf+1), optr(nout+1), pa(np), pb(np), fidx.., fcoef.., oidx.., ocoef..]; index nin =
// constant 1, nin+1+k = product k
static F *buf, *frm;
static int cap;
void layer(const int *L, const F *in, F *out) {
    int nin = L[0], nf = L[1], np = L[2], no = L[3];
    const int *fp = L + 4, *op = fp + nf + 1, *pa = op + no + 1, *pb = pa + np, *fi = pb + np, *fc = fi + fp[nf],
              *oi = fc + fp[nf], *oc = oi + op[no];
    int need = nin + 1 + np + nf;
    if (need > cap) {
        cap = 2 * need;
        buf = realloc(buf, cap * sizeof(F));
        frm = realloc(frm, cap * sizeof(F));
    }
    memcpy(buf, in, nin * sizeof(F));
    buf[nin] = 1;
    for (int k = 0; k < nf; k++) {
        F a = 0;
        for (int e = fp[k]; e < fp[k + 1]; e++) a ^= mul(fc[e], buf[fi[e]]);
        frm[k] = a;
    }
    for (int k = 0; k < np; k++) buf[nin + 1 + k] = mul(frm[pa[k]], frm[pb[k]]);
    for (int k = 0; k < no; k++) {
        F a = 0;
        for (int e = op[k]; e < op[k + 1]; e++) a ^= mul(oc[e], buf[oi[e]]);
        out[k] = a;
    }
}
// step: gate g = 1 + a b, operand < s: previous configuration, >= s: current
static void step(int s, const int *G, F *row) {
    for (int g = 0; g < s; g++) row[s + g] = 1 ^ mul(row[G[2 * g]], row[G[2 * g + 1]]);
}
// ONE pass of re-execution; del=-1: empty query
void stream(int **Ls, int del, int b, int line, const F *th, int m, int mp, const F *p, int s, const int *G, const F *c,
            F *cend, F *ans, int maxw) {
    int n0 = m + mp + 2 * s, nx = line ? 3 : 1;
    int nin = del <= 0 ? n0 : Ls[del - 1][0], no = del <= 0 ? n0 : Ls[del - 1][3];
    F *A = malloc(maxw * sizeof(F)), *B = malloc(maxw * sizeof(F)), *in = calloc(nx * nin, sizeof(F)), row[64];
    memcpy(row + s, c, s * sizeof(F));
    if (del >= 0) memset(ans, 0, nx * no * sizeof(F));
    for (long t = 0; t < (1L << m); t++) {
        memcpy(row, row + s, s * sizeof(F));
        step(s, G, row);
        if (del < 0) continue;
        for (int i = 0; i < m; i++) A[i] = (t >> i) & 1;
        memcpy(A + m, p, mp * sizeof(F));
        memcpy(A + m + mp, row, 2 * s * sizeof(F));
        F *u = A, *v = B;
        for (int i = 0; i < del - 1; i++) {
            layer(Ls[i], u, v);
            F *z = u;
            u = v;
            v = z;
        }
        for (int X = 0; X < nx; X++) {
            F w = 1;
            for (int i = 0; i < b; i++) {
                int bit = (t >> i) & 1;
                w = mul(w, (line && i == b - 1) ? (bit ? X : 1 ^ X) : th[2 * i + bit]);
            }
            if (w)
                for (int k = 0; k < nin; k++) in[X * nin + k] ^= mul(w, u[k]);
        }
        if (((t + 1) & ((1L << b) - 1)) == 0) {
            F w = 1;
            for (int i = b; i < m; i++) w = mul(w, th[2 * i + ((t >> i) & 1)]);
            for (int X = 0; X < nx; X++) {
                F *o = in + X * nin;
                if (del > 0) {
                    layer(Ls[del - 1], o, v);
                    o = v;
                }
                for (int k = 0; k < no; k++) ans[X * no + k] ^= mul(w, o[k]);
            }
            memset(in, 0, nx * nin * sizeof(F));
        }
    }
    memcpy(cend, row + s, s * sizeof(F));
    free(A);
    free(B);
    free(in);
}
// S(V_(del-1),C_del,b,th) over rows V0[t] read once, in time order
void stream_rows(int **Ls, int del, int b, int line, const F *th, int m, int n0, const F *V0, F *ans, int maxw) {
    int nx = line ? 3 : 1;
    int nin = del <= 0 ? n0 : Ls[del - 1][0], no = del <= 0 ? n0 : Ls[del - 1][3];
    F *A = malloc(maxw * sizeof(F)), *B = malloc(maxw * sizeof(F)), *in = calloc(nx * nin, sizeof(F));
    memset(ans, 0, nx * no * sizeof(F));
    for (long t = 0; t < (1L << m); t++) {
        memcpy(A, V0 + t * n0, n0 * sizeof(F));
        F *u = A, *v = B;
        for (int i = 0; i < del - 1; i++) {
            layer(Ls[i], u, v);
            F *z = u;
            u = v;
            v = z;
        }
        for (int X = 0; X < nx; X++) {
            F w = 1;
            for (int i = 0; i < b; i++) {
                int bit = (t >> i) & 1;
                w = mul(w, (line && i == b - 1) ? (bit ? X : 1 ^ X) : th[2 * i + bit]);
            }
            if (w)
                for (int k = 0; k < nin; k++) in[X * nin + k] ^= mul(w, u[k]);
        }
        if (((t + 1) & ((1L << b) - 1)) == 0) {
            F w = 1;
            for (int i = b; i < m; i++) w = mul(w, th[2 * i + ((t >> i) & 1)]);
            for (int X = 0; X < nx; X++) {
                F *o = in + X * nin;
                if (del > 0) {
                    layer(Ls[del - 1], o, v);
                    o = v;
                }
                for (int k = 0; k < no; k++) ans[X * no + k] ^= mul(w, o[k]);
            }
            memset(in, 0, nx * nin * sizeof(F));
        }
    }
    free(A);
    free(B);
    free(in);
}
void combc(const F *cs, long n, const F *flat, int w, F *o) {
    memset(o, 0, w * sizeof(F));
    for (long k = 0; k < n; k++)
        if (cs[k])
            for (int i = 0; i < w; i++) o[i] ^= mul(cs[k], flat[k * w + i]);
}
