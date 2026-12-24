// Front end of the block proof: lists the permutation calls and constraint weights of one check (no seeded columns,
// hb=16, D<=128, one arity). A call has 16 slots of 128 bits: slots below CB hold the NW message words, slots CB..11
// the capacity, slot 12 is (word NW, 0). A digest takes DC slots and a leaf LB blocks.
#define NJ 544
#define CB (NW / 2)
#define DC (DW / 2)
#define LB ((nb + CB - 1) / CB)
#define NB_(nz) ((((nz) + 1) / 2 + CB - 1) / CB)
static int sh; // 1: the shape and the tags only
static u128 AL Ms[NJ][16], In[NJ][16], Ou[NJ][16], Li[NJ][16], Lo[NJ][16], gp[128], bb, th_[128], g_[128], sp_;
static int nj, id[8][512], ty[NJ], tp[4];
static void tow(const Z *d, int nz, Z *o, u64 Mx[16][16]) {
    for (int g = 0; g < nz; g += 16) {
        Z a[16];
        memcpy(a, d + g, 1024);
        tr16(a);
        conv(a, 1, Mx, o + g);
    }
}
static void p8(int j, int st, int n, int ch) {
    Z m[32], s[25], x[8];
    for (int z = 0; z < 4; z++) {
        for (int i = 0; i < 8; i++) {
            int c = j + st * (i < n ? i : 0);
            x[i] = ((Z *)Ms[c])[z];
            if (ch) x[i] = X(x[i], ((Z *)Ou[c - 1])[z]);
            ((Z *)In[c])[z] = x[i];
        }
        trq(x, m + 8 * z);
    }
    memcpy(s, m, 64 * NW);
    s[NW] = m[24];
    memcpy(s + NW + 1, m + NW, 64 * (24 - NW));
    kp(s);
    memcpy(m, s, 64 * NW);
    m[24] = s[NW];
    memcpy(m + NW, s + NW + 1, 64 * (24 - NW));
    for (int z = 0; z < 4; z++) {
        trq(m + 8 * z, x);
        for (int i = 0; i < n; i++) ((Z *)Ou[j + st * i])[z] = x[i];
    }
}
static void chains(int j, int n, int nb_) {
    if (!sh)
        for (int b = 0; b < nb_; b++)
            for (int i = 0; i < n; i += 8) p8(j + i * nb_ + b, nb_, n - i < 8 ? n - i : 8, b);
}
#define TAG(dom, i) ((u64)0x9f << 56 | (u64)pf.salt[0] << 24 | (dom) << 16 | (i))
static int ch_[NJ][10], nc[NJ], fst[NJ]; // ch_: child call feeding a digest's slots (-1 free), nc: used cells
static int add(int first, int cells, u64 x) {
    int j = nj++;
    if (!sh) memset(Ms[j], 0, 256);
    fst[j] = first;
    nc[j] = cells;
    Ms[j][12] = x;
    for (int i = 0; i < 5; i++) ch_[j][i] = -1;
    return j;
}
static int topc(const int *c, int n, int dom, const Z *d) {
    int j0 = nj, P = CB / DC, nb_ = (n + P - 1) / P;
    for (int b = 0; b < nb_; b++) {
        int r = n - P * b > P ? P : n - P * b, j = add(!b, DC * r, b == nb_ - 1 ? TAG(dom, 0) : 0);
        ty[j] = 1;
        for (int i = 0; i < r; i++) {
            int l = P * b + i;
            ch_[j][i] = c[l];
            if (sh) continue;
            if (c[l] >= 0)
                memcpy(Ms[j] + DC * i, Ou[c[l]], DB);
            else
                for (int w = 0; w < DW; w++) ((u64 *)Ms[j])[DW * i + w] = ((u64 *)d)[8 * w + l];
        }
    }
    chains(j0, 1, nb_);
    return nj - 1;
}
static int bigc(const u128 *d, int nz, int dom, int i0, int *c) {
    int m = (nz + 1) / 2, nb_ = NB_(nz), j0 = nj;
    for (int l = 0; l < 8; l++) {
        for (int b = 0; b < nb_; b++) {
            int r = m - CB * b > CB ? CB : m - CB * b, j = add(!b, r, b == nb_ - 1 ? TAG(dom, i0 + l) : 0);
            ty[j] = 2;
            if (!sh)
                for (int i = 0; i < r; i++) Ms[j][i] = d[8 * (CB * b + i) + 4 * (l & 1) + l / 2];
        }
        c[l] = nj - 1;
    }
    chains(j0, 8, nb_);
    return j0;
}
static int jU, jY, jS, jT;
void col_trace(const void *s) {
    static Z a[320];
    int c[16];
    nj = 0;
    memset(id, -1, sizeof id);
    for (int i = 0; i < t; i++) {
        u128 *p = (u128 *)(pf.col + i * NZ);
        for (int b = 0; b < LB; b++) {
            int r = nb - CB * b > CB ? CB : nb - CB * b, j = add(!b, r,
                                                                 b == LB - 1 ? TAG(1, qi[i])
                                                                 : b < 2     ? ((u64 *)(p + nb))[b]
                                                                             : 0);
            ty[j] = 0;
            if (!sh) memcpy(Ms[j], p + CB * b, 16 * r);
        }
        id[0][qi[i]] = nj - 1;
    }
    chains(0, t, LB);
    int A = ar[0];
    for (int v = 0, w = M / 8 / A; v < nl; v++, w /= A) {
        int j0 = nj;
        for (int q = 0; q < w; q++)
            for (int u = qm[v + 1][q]; u; u &= u - 1) {
                int l = __builtin_ctz(u), j = add(1, A * DC, TAG(2 + v, 8 * q + l));
                ty[j] = 1;
                id[v + 1][8 * q + l] = j;
                for (int e = 0; e < A; e++) {
                    int x = ch_[j][e] = id[v][8 * (A * q + e) + l];
                    if (sh) continue;
                    if (x >= 0)
                        memcpy(Ms[j] + DC * e, Ou[x], DB);
                    else
                        for (int y = 0; y < DW; y++)
                            ((u64 *)Ms[j])[DW * e + y] = ((u64 *)(dg[v] + DW * (A * q + e) + y))[l];
                }
            }
        chains(j0, nj - j0, 1);
    }
    jT = nj;
    while (nj < LB * t + (TO + t - 8) / (A - 1)) ty[add(1, 0, 0)] = 3;
    if (nj > jT) chains(jT, nj - jT, 1);
    tp[0] = topc(id[nl], 8, 20, dg[nl]);
    if (!sh) tow(ut, hs * Dg, a, BM);
    jU = bigc(a, hs * Dg, 30, 0, c);
    tp[1] = topc(c, 8, 31, 0);
    yf[Dg] = _mm512_setzero_si512();
    if (!sh) tow(yf, Dg + 1, a, BM);
    jY = bigc(a, Dg, 40, 0, c);
    tp[2] = topc(c, 8, 41, 0);
    if (!sh) tow(s, 32, a, BM);
    jS = bigc(a, 16, 50, 0, c);
    bigc(a + 16, 16, 50, 8, c + 8);
    tp[3] = topc(c, 16, 51, 0);
}
INL Z mz(Z a, Z b) { return red(CL(a, b, 0), X(CL(a, b, 1), CL(a, b, 16)), CL(a, b, 17)); }
// weights from the challenges c0: every constraint gets one challenge or a product of two, and no two get the same
#define NCO 184
void col_tab(const Z *c0) {
    static Z co[NCO], G[512], w[320];
    static u128 AL ro[4][16], cs[NJ + 128], cw[NJ + 128], Ga[128], Gp[128], ga[64];
    int rw = nb - hs;
    memcpy(co, c0, sizeof co);
    u128 *al = (u128 *)co, *gt = al + NJ, *be = gt + 64, *de = be + 64, k0 = kil == 1 ? 0 : de[8], *rt = de + 16;
    if (kil & 2) de[hs] = 0;
    if (kil == 3) memset(de, 0, 16 * hs);
    tow((Z *)gt, 16, (Z *)ga, FM);
    memset(G, 0, 64 * M);
    for (int i = 0; i < t; i++) G[qi[i]] = B128(gt + i);
    for (int l = 0; l < 7; l++)
        for (int m = 0; m < M; m += 2 << l) {
            int x = m >> l;
            for (int i = m; i < m + (1 << l); i++) {
                Z p = X(G[i], G[i + (1 << l)]), q = G[i + (1 << l)];
                G[i] = p;
                G[i + (1 << l)] = x < 256
                                      ? X(q, AF(p, B64(TW[x][0])))
                                      : X3(q, AF(p, B128(TW[x])), AF(_mm512_shuffle_epi32(p, 0x4e), B128(TW[x] + 2)));
            }
        }
    for (int j = 0; j < D; j++) {
        Z s = G[j];
        for (int m = 128; m < M; m += 128) s = X(s, G[j + m]);
        _mm_store_si128((__m128i *)(Ga + (j < t ? k + j : j - t)), _mm512_castsi512_si128(s));
    }
    tow((Z *)Ga, 32, (Z *)Gp, FM);
    u128 AL rh[32];
    for (int g = 0; 4 * g < rw; g++) {
        Z s = mz(((Z *)ee)[g], bk(de[hs]));
        for (int i = 0; i < hs; i++) s = X(s, mz(_mm512_loadu_si512((u128 *)rv + i * rw + 4 * g), bk(de[i])));
        ((Z *)rh)[g] = s;
    }
    for (int i = 0; i < hs; i++) rh[rw + i] = de[i];
    for (int b = 0; b < LB; b++)
        for (int i = 0; i < 13; i++)
            ro[b][i] = i < CB && CB * b + i < nb ? rh[CB * b + i] : i == 12 && b < 2 ? 0 : be[16 * b + i];
    be[13] = be[14] = be[15] = 0;
    for (int s = 0; s <= hs; s++)
        for (int g = 0; g < Dg; g++) w[s * Dg + g] = mz(((Z *)Gp)[g], bk(de[s]));
    Z *wy = w + hs * Dg;
    for (int g = 0; g < kg; g++) wy[g] = X(wy[g], mz(((Z *)Bf)[g], bk(k0)));
    wy[Dg] = ((Z *)rt)[4];
    u128 kP = kf(k0, Pr);
    for (int g = 0; g < 32; g++) w[200 + g] = mz(((Z *)th_)[g], bk(kP)), w[240 + g] = mz(((Z *)g_)[g], bk(kP));
    for (int c = 0; c < 128; c++) {
        u128 s = 0;
        for (u64 m = FW[c]; m; m &= m - 1) s ^= ((u128 *)(w + 240))[__builtin_ctzll(m)];
        for (u64 m = FW[c] >> 64; m; m &= m - 1) s ^= ((u128 *)(w + 256))[__builtin_ctzll(m)];
        gp[c] = s;
    }
    memset(Lo, 0, 256 * nj);
    for (int j = 0; j < nj; j++) {
        u128 a = ty[j] == 3 ? 0 : ty[j] ? al[j] : ga[j / LB];
        Z r0 = bk(a), *v = (Z *)(ty[j] ? be : ro[j % LB]);
        for (int z = 0; z < 4; z++) ((Z *)Li[j])[z] = mz(v[z], r0);
        if (ty[j] == 1)
            for (int e = 0; DC * e < nc[j]; e++) {
                int x = ch_[j][e];
                for (int y = 0; y < DC; y++)
                    if (x < 0)
                        Li[j][DC * e + y] = 0;
                    else
                        Lo[x][y] ^= Li[j][DC * e + y];
            }
        if (ty[j] == 2) {
            int o = j >= jS   ? j - jS
                    : j >= jY ? j - jY
                              : j - jU,
                nb_ = j >= jS   ? 1
                      : j >= jY ? NB_(Dg)
                                : NB_(hs * Dg),
                l = o / nb_;
            u128 *d = (u128 *)(j >= jS   ? w + 200 + 16 * (l / 8)
                               : j >= jY ? wy
                                         : w) +
                      8 * CB * (o % nb_) + 4 * (l & 1) + l % 8 / 2;
            for (int i = 0; i < nc[j]; i++) Li[j][i] = d[8 * i];
        }
        if (!fst[j])
            for (int z = 0; z < 4; z++) ((Z *)Lo[j - 1])[z] = ((Z *)Li[j])[z];
        cw[j] = Li[j][12];
        cs[j] = cw[j] ? Ms[j][12] : 0;
    }
    const void *st[4] = {pf.root, pf.hu, pf.hy, pf.hs};
    for (int i = 0; i < 4 * DC; i++) {
        Lo[tp[i / DC]][i % DC] ^= cw[nj + i] = rt[i];
        memcpy(cs + nj + i, (char *)st[i / DC] + 16 * (i % DC), 16);
    }
    tow((Z *)cs, (nj + 4 * DC + 3) / 4, G, FM);
    Z s = _mm512_setzero_si512();
    for (int g = 0; 4 * g < nj + 4 * DC; g++) s = X(s, mz(G[g], ((Z *)cw)[g]));
    bb = hx(s) ^ kf(k0, vf ^ kf(Pr, sp_));
}
static u128 part(u128 (*L)[16], u128 (*V)[16]) {
    static Z a[4 * NJ + 16];
    tow((Z *)V, 4 * nj, a, FM);
    Z s = _mm512_setzero_si512();
    for (int i = 0; i < 4 * nj; i++) s = X(s, mz(a[i], ((Z *)L)[i]));
    return hx(s);
}
static u128 spart() {
    u128 r = 0;
    for (int c = 0; c < 128; c++) {
        u128 x = 0;
        for (int o = 0; o < 128; o++) x |= (In[jS + 8 * (o / 64) + 2 * (o % 4) + o / 4 % 2][o % 64 / 8] >> c & 1) << o;
        r ^= kf(x, gp[c]);
    }
    return r;
}
int col_chk() { return (part(Li, In) ^ part(Lo, Ou) ^ spart()) != bb; }
void col_flip() {
    int un = 0, tot = 0, z = 0;
    for (int j = 0; j < nj; j++)
        for (int w = 0; w < 13; w++) {
            u128 sv[3][16];
            memcpy(sv[0], In[j], 256);
            memcpy(sv[1], Ou[j], 256);
            memcpy(sv[2], Ms[j], 256);
            memcpy(Ms[j], In[j], 256);
            Ms[j][w] ^= (u128)1 << rand() % (w < 12 ? 128 : 64);
            p8(j, 0, 1, 0);
            tot++;
            if (!col_chk()) un++, z += ty[j] != 3;
            memcpy(In[j], sv[0], 256);
            memcpy(Ou[j], sv[1], 256);
            memcpy(Ms[j], sv[2], 256);
        }
    int f = 0;
    for (int j = 0; j < nj; j++)
        for (int w = 0; w < 13; w++) f += !Li[j][w];
    printf("calls %d; In flips (Out recomputed) accepted %d/%d, outside padding calls %d; words with L_in=0: %d\n", nj,
           un, tot, z, f);
}
void col_tabr(uint32_t cn) {
    static Z co[NCO];
    ctr = cn;
    prg(co, NCO);
    col_tab(co);
}
void col_sp(const void *s, const void *a, const void *g) {
    memcpy(&sp_, s, 16);
    memcpy(th_, a, 2048);
    memcpy(g_, g, 2048);
}
// Uploads. The stub is salt, four roots, row messages and nonce; the body is U, y, the columns without the cells that U
// and y determine, and the paths.
#define PUT(p, n) (w ? memcpy(b, p, n) : memcpy(p, b, n), b += (n))
int col_stub(char *b, int w) {
    char *a = b;
    PUT(pf.salt, 32 + 4 * DB);
    PUT(pf.c, 32 * __builtin_ctz(RP));
    PUT(&pf.nonce, 4);
    return b - a;
}
int col_body(char *b, int w) {
    char *a = b;
    if (w) col_yf0();
    PUT(ut, 64 * hs * Dg);
    PUT(yf, 64 * Dg);
    for (int i = 0; i < t; i++) PUT(pf.col + i * NZ, 16 * R0), PUT((u128 *)(pf.col + i * NZ) + nb, 16);
    PUT(pf.nd, DB * TO);
    return b - a;
}
// the block prover's check of a loaded body, after the challenges are derived; it leaves the inputs of all calls in In
int col_load(const void *s) {
    sh = 0;
    col_fast(1);
    int n = sibs(0);
    for (int i = DB * n; i < DB * TO; i++)
        if (pf.nd[0][i]) return 1;
    col_trace(s);
    const void *r[4] = {pf.root, pf.hu, pf.hy, pf.hs};
    for (int i = 0; i < 4; i++)
        if (memcmp(Ou[tp[i]], r[i], DB)) return 2;
    Z a = _mm512_setzero_si512();
    for (int g = 0; g < kg; g++) a = X(a, mz(((Z *)Bf)[g], yf[g]));
    return hx(a) != vf ? 3 : 0;
}
void col_shape() {
    sh = 1;
    col_trace(0);
    sh = 0;
}
// what the weights depend on, apart from the stub
int col_der(char *b, int w) {
    char *a = b;
    PUT(th_, 2048);
    PUT(g_, 2048);
    PUT(&sp_, 16);
    PUT(Bf, 16 * k);
    PUT(&Pr, 16);
    PUT(&vf, 16);
    PUT(ee, 512);
    PUT(rv, 16 * hs * (nb - hs));
    PUT(qi, 2 * t);
    for (int v = 1; v <= nl; v++) PUT(qm[v], 64);
    return b - a;
}
// the last chaining value and the opened positions, which fix the challenges of a record
int col_last(char *b) {
    memcpy(b, lst, 32);
    memcpy(b + 32, qi, 2 * t);
    return 32 + 2 * t;
}
void col_ptr(void **p, int *q) {
    p[0] = In;
    p[1] = Li;
    p[2] = Lo;
    p[3] = gp;
    p[4] = &bb;
    p[5] = FW;
    q[0] = nj;
    q[1] = jS;
    q[2] = NW;
    q[3] = DB;
    q[4] = KR;
}
void col_dg(void *o, const Z *a, int na, const Z *b, int n) {
    uint32_t iv[8] = {0};
    Z d[16];
    spg(a, na, iv, 0, 60, d);
    spg(b, n, iv, 1, 60, d + DW);
    top(o, d, iv, 61);
}
