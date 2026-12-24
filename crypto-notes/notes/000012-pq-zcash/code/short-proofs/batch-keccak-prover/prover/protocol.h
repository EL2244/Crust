// prover and verifier of one layer (Section C, Steps 1 to 5)
typedef struct {
    F tau[4], om[128], r[16], th, kap[15], v;
} St;
static int NE, NR, SP, FULL;
static double tm[12];
typedef struct Cx {
    V acc[256 * 6];
    F ma[8][2048];
    LM lto, lq, lqi;
    u64 lev[16][32];
    F q[16], bw[248];
    KT kt;
    V *bb, *tbl;
    u64 *in, *out;
    KW *kw;
    F *pf;
    int np;
} Cx;
static Cx *cx;
#define BB cx->bb
#define TBL cx->tbl
#define IN cx->in
#define OUT cx->out
#define ACC cx->acc
#define MA cx->ma
#define Lev cx->lev
#define Lto cx->lto
#define Lq cx->lq
#define Lqi cx->lqi
#define Q cx->q
#define BW cx->bw
#define FM cx->kt.FM
#define CT cx->kt.CT
#define RM cx->kt.RM
#define IY cx->kt.IY
static double LT_[4096][12];
static int NLT;
static int FL = -1;
static size_t FO;
static u8 FBIT;                 // negative tests: flip one bit of the trace (layer, byte offset in BB, bit)
static int CH_L = -1, CH_S = 0; // negative tests: corrupt one message (layer, stage)
#define TM(i)                      \
    {                              \
        double t_ = nanos() / 1e6; \
        tm[i] += t_ - t0;          \
        lt[i] += t_ - t0;          \
        t0 = t_;                   \
    }
static void eqt(const F *r, int n, F *o) {
    o[0] = F1;
    for (int t = 0; t < n; t++)
        for (int i = (1 << t) - 1; i >= 0; i--) {
            F x = fm(o[i], r[t]);
            o[2 * i] = fx(o[i], x);
            o[2 * i + 1] = x;
        }
} // first variable = top bit
static void top(Tr *t, St *s) {
    F p = tr_ch(t, 0), q[9];
    for (int i = 0; i < 9; i++) q[i] = tr_ch(t, 0);
    for (int i = 0; i < NE; i++) s->r[i] = tr_ch(t, 0);
    s->th = tr_ch(t, 8);
    eqt(q, 2, s->tau);
    eqt(q + 2, 7, s->om);
    F k = F1;
    for (int i = 0; i < 15; i++) {
        s->kap[i] = (FULL || i < 2) ? k : F0;
        k = fm(k, p);
    }
}
static void gatew(const St *s, F *u) {
    F p = F1;
    for (int b = 0; b < 128; b++) {
        for (int y = 0; y < 5; y++) {
            u[64 * (5 * y + (b >> 6)) + (b & 63)] = fm(s->kap[3 * y], p);
            u[64 * (5 * y + 2 + (b >> 6)) + (b & 63)] = fm(s->kap[3 * y + 1], p);
            if (b < 64) u[64 * (5 * y + 4) + b] = fm(s->kap[3 * y + 2], p);
        }
        p = fm(p, s->th);
    }
}
// ideal oracle: sum_I w(I) <u, lanes(I)>; lane i of call n at d[n/8*g + i*li + (n%8)*ni]
static F oracle(const St *s, const u64 *d, int nl, size_t g, int li, int ni) {
    static F u[1600], t[200][256];
    gatew(s, u);
    for (int b = 0; b < 8 * nl; b++) {
        t[b][0] = F0;
        for (int k = 0; k < 8; k++)
            for (int i = 0; i < (1 << k); i++) t[b][(1 << k) + i] = fx(t[b][i], u[8 * b + k]);
    }
    F *e = malloc(16 << NE), v = F0;
    eqt(s->r, NE, e);
    for (size_t n = 0; n < ((size_t)512 << NE); n++) {
        F a = F0;
        for (int i = 0; i < nl; i++) {
            u64 w = d[n / 8 * g + i * li + (n & 7) * ni];
            for (int b = 0; b < 8; b++) a = fx(a, t[8 * i + b][w >> 8 * b & 255]);
        }
        v = fx(v, fm(a, fm(e[n >> 9], fm(s->tau[n & 3], s->om[n >> 2 & 127]))));
    }
    free(e);
    return v;
}
static void kwmk(const St *s, int t0, KW *k, int rows) {
    int n = NE - t0;
    F *e = malloc(16 << n);
    eqt(s->r + t0, n, e);
    for (int i = 0; i < (1 << n); i++)
        for (int y = 0; y < rows; y++) {
            F a = lm_ap(&Lto, fm(e[i], s->kap[3 * y])), b = lm_ap(&Lto, fm(e[i], s->kap[3 * y + 1])),
              c = lm_ap(&Lto, fm(e[i], s->kap[3 * y + 2]));
            k[5 * i + y] =
                (KW){a, b, fx(_mm_unpacklo_epi64(a, b), _mm_unpackhi_epi64(a, b)), fx(c, _mm_slli_si128(c, 8))};
        }
    free(e);
}
static void lagr(F z, int m, F *L) {
    for (int d = 0; d < (1 << m); d++) L[d] = fx(z, WF[d]);
    finvn(L, 1 << m);
    F s = sk(m, z);
    for (int d = 0; d < (1 << m); d++) L[d] = fm(L[d], s);
}
static void cjs(const St *s, F *c) {
    F b[4];
    for (int i = 0; i < 4; i++) b[i] = IO[th[i]];
    conj8(s->tau, b, 4, c);
}
static F heval(F *h, F z) {
    F a[512];
    memcpy(a, h, 16 * 512);
    for (int k = 8; k >= 0; k--) {
        F s = sk(k, z);
        for (int i = 0; i < (1 << k); i++) a[i] = fx(a[i], fm(s, a[i + (1 << k)]));
    }
    return a[0];
}
static F cub(F t, F *m, F x) {
    F m1 = fx(t, fx(m[1], m[2]));
    return fx(m[0], fm(x, fx(m1, fm(x, fx(m[1], fm(x, m[2]))))));
}
static void LT(F al, const F *rz, int rows, F *u) {
    F E[64], c[5][64], ap[25];
    eqt(rz, 6, E);
    ap[0] = F1;
    for (int i = 1; i < 25; i++) ap[i] = i < 5 * rows ? fm(ap[i - 1], al) : F0;
    memset(c, 0, sizeof c);
    for (int x = 0; x < 5; x++)
        for (int y = 0; y < 5; y++)
            for (int z = 0; z < 64; z++) {
                F w = fm(ap[PIx(x, y)], E[(z + RHO[x + 5 * y]) & 63]);
                u[64 * (x + 5 * y) + z] = w;
                c[x][z] = fx(c[x][z], w);
            }
    for (int x = 0; x < 5; x++)
        for (int y = 0; y < 5; y++)
            for (int z = 0; z < 64; z++)
                u[64 * (x + 5 * y) + z] =
                    fx(u[64 * (x + 5 * y) + z], fx(c[(x + 1) % 5][z], c[(x + 4) % 5][(z + 1) & 63]));
}
static void Linv(const F *b, F *a) {
    F c[5][64], d[5][64];
    memset(c, 0, sizeof c);
    for (int x = 0; x < 5; x++)
        for (int y = 0; y < 5; y++)
            for (int z = 0; z < 64; z++) {
                F w = b[64 * PIx(x, y) + ((z + RHO[x + 5 * y]) & 63)];
                a[64 * (x + 5 * y) + z] = w;
                c[x][z] = fx(c[x][z], w);
            }
    for (int i = 0; i < 7; i++) {
        int s = i < 6 ? (1 << i) % 5 : 2, r = i < 6 ? 1 << i : 0;
        for (int x = 0; x < 5; x++)
            for (int z = 0; z < 64; z++) d[x][z] = fx(c[x][z], fx(c[(x + 5 - s) % 5][z], c[(x + s) % 5][(z - r) & 63]));
        memcpy(c, d, sizeof c);
    }
    for (int x = 0; x < 5; x++)
        for (int y = 0; y < 5; y++)
            for (int z = 0; z < 64; z++)
                a[64 * (x + 5 * y) + z] =
                    fx(a[64 * (x + 5 * y) + z], fx(c[(x + 4) % 5][z], c[(x + 1) % 5][(z - 1) & 63]));
}
static void nextst(St *s, F z, F *rho, F *u, F *h, F tn) {
    F ti = finv(tn), v = F0, w = F0;
    for (int i = 254; i >= 127; i--) v = fx(fm(v, tn), h[i]);
    for (int i = 0; i < 127; i++) w = fm(fx(w, h[i]), ti);
    s->v = fx(v, w);
    F pw[128];
    pw[0] = F1;
    for (int b = 1; b < 128; b++) pw[b] = fm(pw[b - 1], ti);
    for (int p = 0; p < 15; p++) s->kap[p] = fdot(u + 64 * (5 * (p / 3) + 2 * (p % 3)), pw, p % 3 == 2 ? 64 : 128);
    s->th = tn;
    for (int i = 0; i < 4; i++) s->tau[i] = IO[rv[i]];
    lagr(z, 7, s->om);
    memcpy(s->r, rho, 16 * NE);
}
static F rcw(const St *s, int l) {
    F a = F0, p = s->kap[0];
    for (int z = 0; z < 64; z++) {
        if (RC[24 - NR + l] >> z & 1) a = fx(a, p);
        p = fm(p, s->th);
    }
    return a;
}
static int small(F z) { return fe(fsn(z, 64), z); }
static int verify_layer(Tr *t, St *s, int l) {
    int rows = (l == NR - 1 && !FULL) ? 1 : 5;
    F y[8], c[8], g[8], h[512], L[128], rho[16], rz[6], m[3], b[25];
    static F u[1600];
    F v = fx(s->v, rcw(s, l));
    tr_send(t, y, 7);
    y[7] = fsn(v, 7);
    for (int j = 0; j < 7; j++) y[7] = fx(y[7], fsn(y[j], 7 - j));
    F ga = tr_ch(t, 3);
    memset(h, 0, sizeof h);
    tr_send(t, h, 127);
    tr_send(t, h + 128, 254);
    F x = F0;
    for (int j = 7; j >= 0; j--) x = fx(fm(x, ga), y[j]);
    h[127] = x;
    F z = tr_ch(t, 9);
    if (small(z)) return 0;
    v = heval(h, z);
    lagr(z, 7, L);
    conj8(s->om, L, 128, g);
    cjs(s, c);
    x = F1;
    for (int j = 0; j < 8; j++) {
        g[j] = fm(fm(g[j], c[j]), x);
        x = fm(x, ga);
    }
    for (int i = 0; i < NE; i++) {
        tr_send(t, m, 3);
        rho[i] = tr_ch(t, 2);
        v = cub(v, m, rho[i]);
        x = s->r[i];
        for (int j = 0; j < 8; j++) {
            g[j] = fm(g[j], fx(fx(F1, x), rho[i]));
            x = fs(x);
        }
    }
    for (int i = 0; i < 6; i++) {
        tr_send(t, m, 3);
        rz[i] = tr_ch(t, 2);
        v = cub(v, m, rz[i]);
        x = fsn(s->th, 5 - i);
        for (int j = 0; j < 8; j++) {
            g[j] = fm(g[j], fx(F1, fm(rz[i], fx(F1, x))));
            x = fs(x);
        }
    }
    tr_send(t, b, 5 * rows);
    F t64 = fsn(s->th, 6), a = F0;
    for (int i = 0; i < 5 * rows; i++) {
        int xx = i % 5, yy = i / 5;
        x = s->kap[3 * yy + xx / 2];
        if (xx & 1) x = fm(x, t64);
        F o = F0;
        for (int j = 0; j < 8; j++) {
            o = fx(o, fm(g[j], x));
            x = fs(x);
        }
        a = fx(a, fm(o, fx(b[i], fm(fx(F1, b[5 * yy + (xx + 1) % 5]), b[5 * yy + (xx + 2) % 5]))));
    }
    if (!fe(a, v)) return 0;
    F al = tr_ch(t, 5);
    x = F0;
    for (int i = 5 * rows - 1; i >= 0; i--) x = fx(fm(x, al), b[i]);
    LT(al, rz, rows, u);
    tr_send(t, h, 127);
    tr_send(t, h + 128, 127);
    h[127] = x;
    F tn = tr_ch(t, 8);
    if (small(tn)) return 0;
    nextst(s, z, rho, u, h, tn);
    return !t->bad;
}
static void g8ifft(u8 *a, int st, int base) {
    for (int k = 0; k < 4; k++)
        for (int s = 0; s < 16; s += 2 << k) {
            u8 t = W8[(base + s) >> k];
            for (int i = s; i < s + (1 << k); i++) {
                a[(i + (1 << k)) * st] ^= a[i * st];
                a[i * st] ^= GM[t][a[(i + (1 << k)) * st]];
            }
        }
}
// tables for computing the fold at z as a syndrome (Lemma 9)
static void goppa(F z) {
    F p[17], x = z;
    p[0] = F1;
    for (int i = 0; i < 16; i++) {
        p[i + 1] = p[i];
        for (int k = i; k > 0; k--) p[k] = fx(p[k - 1], fm(p[k], x));
        p[0] = fm(p[0], x);
        x = fsn(x, 8);
    }
    u8 m[17], mv[128], c[8], q[256];
    for (int i = 0; i < 17; i++) {
        int f = 0;
        while (!fe(IO[f], p[i])) f++;
        m[i] = f;
    }
    for (int d = 0; d < 128; d++) {
        u8 a = 0;
        for (int i = 16; i >= 0; i--) a = GM[a][W8[d]] ^ m[i];
        mv[d] = a;
    }
    for (int h = 0; h < 64; h++) {
        u8 a = GI[mv[2 * h]], b = GI[mv[2 * h + 1]], t = W8[2 * h];
        for (int i = 0; i < 4; i++) {
            c[i] = GM[rv[i]][a];
            c[4 + i] = GM[rv[i]][b];
        }
        FM[2 * h] = mat_cols(c);
        for (int i = 0; i < 4; i++) {
            c[i] = GM[c[i]][t];
            c[4 + i] = GM[c[4 + i]][t ^ 1];
        }
        FM[2 * h + 1] = mat_cols(c);
    }
    for (int d = 0; d < 16; d++)
        for (int y = 0; y < 16; y++) q[16 * d + y] = GM[mv[d] ^ mv[16 + y]][GI[W8[d] ^ W8[16 + y]]];
    for (int d = 0; d < 16; d++) g8ifft(q + 16 * d, 1, 16);
    for (int y = 0; y < 16; y++) g8ifft(q + y, 16, 0);
    F X[16], lam = sk(7, z), col[128], inv[128];
    X[0] = lam;
    for (int k = 0; k < 4; k++) {
        F s = sk(k, z);
        for (int i = 0; i < (1 << k); i++) X[(1 << k) + i] = fm(X[i], s);
    }
    for (int j = 0; j < 16; j++) {
        F a = F0;
        for (int l = 0; l < 16; l++) {
            CT[j][l] = MM[q[16 * j + l]];
            a = fx(a, fm(IO[q[16 * j + l]], X[l]));
        }
        Q[j] = a;
        for (int u = 0; u < 8; u++) col[8 * j + u] = fm(a, IO[1 << u]);
    }
    lm_make(&Lq, col);
    if (!lm_inv(col, inv)) abort();
    lm_make(&Lqi, inv);
    u8 o[16], n[16];
    memcpy(o, inv, 16);
    for (int l = 0; l < 16; l++) {
        n[l] = 0;
        for (int j = 0; j < 16; j++) n[l] ^= GM[o[j]][q[16 * j + l]];
    }
    for (int y = 0; y < 32; y++) {
        u8 a[16];
        memcpy(a, n, 16);
        for (int k = 3; k >= 0; k--)
            for (int i = 0; i < (1 << k); i++) a[i] ^= GM[W8[y >> k]][a[i + (1 << k)]];
        IY[y] = a[0];
    }
    F L[32];
    lagr(z, 5, L);
    F l2 = fs(lam);
    for (int y = 0; y < 31; y++) {
        F a = fm(l2, fx(L[y], L[31]));
        for (int u = 0; u < 8; u++) BW[8 * y + u] = fm(a, IO[1 << u]);
    }
} // deg<=30 => value at 31 = sum of the others
static void prove_layer(Tr *t, St *s, int l) {
    int rows = (l == NR - 1 && !FULL) ? 1 : 5, nt = 1 << NE, sp = SP < NE ? SP : NE, nh = nt >> sp;
    double lt[12] = {0}, t0 = nanos() / 1e6;
    V *B = BB;
    KW *kw = cx->kw;
    KT *kt = &cx->kt;
    if (l == FL - 1) ((u8 *)B)[FO] ^= FBIT;
    F col[256], inv[128], x = F1;
    for (int i = 0; i < 256; i++) {
        col[i] = x;
        x = fm(x, s->th);
    }
    ev_make(Lev, col);
    if (!lm_inv(col, inv)) abort();
    lm_make(&Lto, inv);
    kwmk(s, sp, kw, rows);
    TM(5)
    for (int a = 0; a < (1 << sp); a++) {
        memset(ACC, 0, sizeof ACC);
        for (int e = 0; e < nh; e++) {
            size_t ti = (size_t)a * nh + e;
            V *Bt = B + ti * 1600;
            p1 = rows == 5 ? Bt + 1600 : Bt;
            p2 = Bt;
            if (rows == 1) p1 = p2 = ACC;
            TM(1) on_d(Bt, l < NR - 1, RCV[24 - NR + l], kw + 5 * e, ACC, rows);
            TM(4) for (int y = 0; y < rows; y++) skip_row(Bt + 5 * y, kw + 5 * e + y, ACC);
        }
        TM(1) acc_red(ACC, 256, Lev, MA[a]);
        TM(5)
    }
    static F M[2048], bw[2048], u[1600], Bp[1600], Om[1600], S[1600];
    static V MJ[2][512], OJ[2][512];
    F ea[8], c[8], y[8], h[512], g[8], L[256], T[8][8], I[4][8], rho[16], rz[6], m[3], bas[8];
    eqt(s->r, sp, ea);
    for (int i = 0; i < 2048; i += 4) {
        V q = vm(VL(MA[0] + i), _mm512_broadcast_i32x4(ea[0]));
        for (int a = 1; a < (1 << sp); a++) q = vx(q, vm(VL(MA[a] + i), _mm512_broadcast_i32x4(ea[a])));
        VS(M + i, q);
    }
    for (int i = 0; i < 8; i++) bas[i] = IO[1 << i];
    cjs(s, c);
    for (int p = 0; p < 256; p++) {
        conj8(M + 8 * p, bas, 8, g);
        MJ[0][p] = VL(g);
        MJ[1][p] = VL(g + 4);
    }
    for (int d = 0; d < 128; d++) {
        x = s->om[d];
        for (int j = 0; j < 8; j++) {
            g[j] = x;
            x = fs(x);
        }
        OJ[0][d] = VL(g);
        OJ[1][d] = VL(g + 4);
    }
    for (int q = 0; q < 2; q++) {
        V a = _mm512_setzero_si512();
        for (int d = 0; d < 128; d++) a = vx(a, vm(MJ[q][d], OJ[q][d]));
        VS(y + 4 * q, vm(a, VL(c + 4 * q)));
    }
    if (l == CH_L && CH_S == 1) y[2] = fx(y[2], F1);
    tr_send(t, y, 7);
    F ga = tr_ch(t, 3);
    x = F1;
    for (int j = 0; j < 8; j++) {
        c[j] = fm(c[j], x);
        x = fm(x, ga);
    }
    for (int q = 0; q < 2; q++) {
        memcpy(MJ[q] + 256, MJ[q], 64 * 256);
        ifft4(MJ[q] + 256, 8, 0);
        fft4(MJ[q] + 256, 8, 256);
        memcpy(OJ[q] + 128, OJ[q], 64 * 128);
        ifft4(OJ[q] + 128, 7, 0);
        memcpy(OJ[q] + 256, OJ[q] + 128, 64 * 128);
        memcpy(OJ[q] + 384, OJ[q] + 128, 64 * 128);
        for (int k = 1; k < 4; k++) fft4(OJ[q] + 128 * k, 7, 128 * k);
    }
    for (int p = 0; p < 512; p++)
        h[p] = vh(vx(vm(vm(MJ[0][p], OJ[0][p]), VL(c)), vm(vm(MJ[1][p], OJ[1][p]), VL(c + 4))));
    ifft(h, 9, 0);
    if (l == CH_L && CH_S == 2) h[200] = fx(h[200], F1);
    tr_send(t, h, 127);
    tr_send(t, h + 128, 254);
    F z = tr_ch(t, 9);
    lagr(z, 7, L);
    conj8(s->om, L, 128, g);
    for (int j = 0; j < 8; j++) g[j] = fm(g[j], c[j]);
    lagr(z, 8, L);
    for (int p = 0; p < 256; p++) {
        V q = _mm512_broadcast_i32x4(L[p]);
        VS(bw + 8 * p, vm(q, VL(bas)));
        VS(bw + 8 * p + 4, vm(q, VL(bas + 4)));
    }
    for (int a = 0; a < (1 << sp); a++) conj8(MA[a], bw, 2048, T[a]);
    goppa(z);
    TM(6)
    if (NE == 0)
        for (int i = 0; i < 25; i++) fold_p(kt, B + i, TBL + 16 * i, L0, ZR);
    for (int r = 0; r < NE; r++) {
        int half = nt >> (r + 1), ns = r < sp ? 1 << (sp - r - 1) : 1, per = half / ns;
        F T0[8], T1[8], TI[8], rc[8];
        if (r >= sp) kwmk(s, r + 1, kw, rows);
        for (int a = 0; a < ns; a++) {
            memset(ACC, 0, 64 * 6 * 64);
            for (int e = 0; e < per; e++) {
                size_t e0 = (size_t)a * per + e, e1 = e0 + half;
                V *a0 = TBL + e0 * 400, *a1 = TBL + e1 * 400;
                if (r == 0) {
                    V *B0 = B + e0 * 1600, *B1 = B + e1 * 1600;
                    p1 = B0 + 1600;
                    p2 = B1 + 1600;
                    for (int y = 0; y < 5; y++) {
                        for (int x = 0; x < 5; x++) {
                            int i = 5 * y + x;
                            fold_s(kt, B0 + i, y < rows ? 0 : a0 + 16 * i, L0 + 16 * x, ZR);
                            fold_s(kt, B1 + i, y < rows ? 0 : a1 + 16 * i, L1 + 16 * x, L0 + 16 * x);
                        }
                        if (y < rows) {
                            inf1(kt, L1, kw + 5 * e + y, ACC, a0 + 80 * y, a1 + 80 * y);
                            if (r >= sp) zero_row(kt, L0, kw + 5 * e + y, ACC + 192);
                        } else
                            for (int i = 0; i < 30; i++) {
                                PF4(p1) PF4(p2)
                            }
                    }
                    if (e0 + 1 >= half) _mm_sfence();
                } else
                    for (int y = 0; y < 5; y++) {
                        for (int i = 5 * y; i < 5 * y + 5; i++) {
                            rho_lane(kt, a0 + 16 * i, a0 + 16 * i + (size_t)half * 800, ZR);
                            rho_lane(kt, a1 + 16 * i, a1 + 16 * i + (size_t)half * 800, a0 + 16 * i);
                        }
                        if (y < rows) {
                            inf2(kt, a1 + 80 * y, kw + 5 * e + y, ACC, a0 + 400 + 80 * y, a1 + 400 + 80 * y);
                            if (r >= sp) zero_row(kt, a0 + 80 * y, kw + 5 * e + y, ACC + 192);
                        }
                    }
            }
            if (r) TM(3) else TM(2) acc_red(ACC, 31, Lev, M);
            conj8(M, BW, 248, I[a]);
            if (r >= sp) {
                acc_red(ACC + 192, 31, Lev, M);
                conj8(M, BW, 248, T0);
            }
            TM(7)
        }
        x = s->r[r];
        for (int j = 0; j < 8; j++) {
            rc[j] = x;
            x = fs(x);
        }
        if (r < sp) {
            eqt(s->r + r + 1, sp - r - 1, ea);
            for (int j = 0; j < 8; j++) {
                T0[j] = T1[j] = TI[j] = F0;
                for (int a = 0; a < ns; a++) {
                    T0[j] = fx(T0[j], fm(ea[a], T[a][j]));
                    T1[j] = fx(T1[j], fm(ea[a], T[a + ns][j]));
                    TI[j] = fx(TI[j], fm(ea[a], I[a][j]));
                    ea[a] = fs(ea[a]);
                }
            }
        } else {
            x = finv(s->r[r]);
            for (int j = 0; j < 8; j++) {
                TI[j] = I[0][j];
                T1[j] = fm(x, fx(T[0][j], fm(fx(F1, rc[j]), T0[j])));
                x = fs(x);
                T[0][j] = T0[j];
                T[1][j] = T1[j];
            }
        }
        m[0] = m[1] = m[2] = F0;
        for (int j = 0; j < 8; j++) {
            F q = fm(g[j], fx(F1, rc[j]));
            m[0] = fx(m[0], fm(q, T0[j]));
            m[2] = fx(m[2], fm(g[j], TI[j]));
            m[1] = fx(m[1], fx(fm(q, TI[j]), fm(g[j], fx(fx(T0[j], T1[j]), TI[j]))));
        }
        if (l == CH_L && CH_S == 3 && r == NE - 1) m[1] = fx(m[1], F1);
        tr_send(t, m, 3);
        F p = rho[r] = tr_ch(t, 2), p2 = fx(p, fs(p));
        for (int j = 0; j < 8; j++) {
            g[j] = fm(g[j], fx(fx(F1, rc[j]), p));
            for (int a = 0; a < ns; a++) T[a][j] = fx(fx(T[a][j], fm(p, fx(T[a][j], T[a + ns][j]))), fm(p2, I[a][j]));
        }
        for (int j = 0; j < 16; j++) {
            u8 b[16];
            F q = lm_ap(&Lqi, fm(p, Q[j]));
            memcpy(b, &q, 16);
            for (int k = 0; k < 16; k++) RM[k][j] = MM[b[k]];
        }
        TM(7)
    }
    _mm_sfence();
    if (NE)
        for (int i = 0; i < 25; i++) rho_lane(kt, TBL + 16 * i, TBL + 400 + 16 * i, ZR);
    for (int i = 0; i < 25; i++)
        for (int zz = 0; zz < 64; zz++) {
            u8 b[16];
            for (int j = 0; j < 16; j++) b[j] = ((u8 *)(TBL + 16 * i + j))[zz ^ 7];
            F q;
            memcpy(&q, b, 16);
            Bp[64 * i + zz] = lm_ap(&Lq, q);
        }
    Linv(Bp, S);
    gatew(s, u);
    for (int i = 0; i < 320 * rows; i += 4) {
        V w = VL(u + i), o = vm(w, _mm512_broadcast_i32x4(g[0]));
        for (int j = 1; j < 8; j++) {
            w = vs(w);
            o = vx(o, vm(w, _mm512_broadcast_i32x4(g[j])));
        }
        VS(Om + i, o);
    }
    for (int r = 0; r < 6; r++) {
        int hf = 32 >> r;
        m[0] = m[1] = m[2] = F0;
        for (int i = 0; i < 5 * rows; i++) {
            F *a = Bp + 64 * i, *b = Bp + 64 * (i / 5 * 5 + (i + 1) % 5), *d = Bp + 64 * (i / 5 * 5 + (i + 2) % 5),
              *o = Om + 64 * i;
            for (int k = 0; k < hf; k++) {
                F p0 = fx(a[k], fm(fx(F1, b[k]), d[k])), p1 = fx(a[k + hf], fm(fx(F1, b[k + hf]), d[k + hf])),
                  p2 = fm(fx(b[k], b[k + hf]), fx(d[k], d[k + hf])), od = fx(o[k], o[k + hf]);
                m[0] = fx(m[0], fm(o[k], p0));
                m[2] = fx(m[2], fm(od, p2));
                m[1] = fx(m[1], fx(fm(o[k + hf], p2), fm(od, fx(p0, p1))));
            }
        }
        tr_send(t, m, 3);
        F p = rz[r] = tr_ch(t, 2);
        for (int i = 0; i < 5 * rows; i++)
            for (int k = 0; k < hf; k++) {
                F *a = Bp + 64 * i + k, *o = Om + 64 * i + k;
                *a = fx(*a, fm(p, fx(*a, a[hf])));
                *o = fx(*o, fm(p, fx(*o, o[hf])));
            }
    }
    F b[25];
    for (int i = 0; i < 5 * rows; i++) b[i] = Bp[64 * i];
    tr_send(t, b, 5 * rows);
    F al = tr_ch(t, 5);
    LT(al, rz, rows, u);
    static F Sp[15][384];
    for (int p = 0; p < 15; p++) memcpy(Sp[p] + 128, S + 64 * (5 * (p / 3) + 2 * (p % 3)), p % 3 == 2 ? 1024 : 2048);
    for (int d = -127; d < 128; d++) {
        F a = F0;
        for (int p = 0; p < 15; p++) {
            int n = p % 3 == 2 ? 64 : 128, lo = d < 0 ? (-d) & ~3 : 0, hi = d > 0 ? (n - d + 3) & ~3 : n;
            if (hi > lo) a = fx(a, fdot(u + 64 * (5 * (p / 3) + 2 * (p % 3)) + lo, Sp[p] + 128 + d + lo, hi - lo));
        }
        h[127 + d] = a;
    }
    if (l == CH_L && CH_S == 4) h[3] = fx(h[3], F1);
    tr_send(t, h, 127);
    tr_send(t, h + 128, 127);
    F tn = tr_ch(t, 8);
    nextst(s, z, rho, u, h, tn);
    TM(8) if (l < NR - 1 && l && NLT < 4096) memcpy(LT_[NLT++], lt, sizeof lt);
}
