// check.h: folded weights, paths, Check of a node
#include "node_slot.h"
static void rfold(const KV *LA, KV *RF) {
    K a[64];
    KV t;
    for (int h = 0; h < 2; h++) {
        for (int j = 0; j < 16; j++) {
            if (j)
                km(LA, &EPC[j][h], &t);
            else
                km(LA, EP + h, &t);
            a[j] = a[16 + j] = a[32 + j] = a[48 + j] = hs(&t);
        }
        aos2kv(a, RF + h);
    }
}
static void reads(const C2 *c, int ty, KV (*l)[NR]) {
    memset((void *)l, 0, WM * NR * 1024);
    if (READS[ty]) READS[ty](c, l);
}
// Id weights folded at (r1,r2): common part U, read part RD[ty]
static KV UCp[2][26], UHp[2];
static KV UC_[26], RD_[NTY][NR], rw[WM], UU_, UH_;
static int ucl; // ucl: leave UC_[0..24] unexpanded
static void ufold(const NT &T, const NRec *r, const C2 *c) {
    KV t, u, x, RF[2], l[WM][NR];
    K lb[128], g[64], wb[64];
    kv2aos(r->LB, lb);
    kv2aos(r->LB + 1, lb + 64);
    kv2aos(&c->wb, wb);
    k0(&x);
    for (int i = 0; 4 * i < T.G; i++) {
        for (int z = 0; z < 64; z++) g[z] = 4 * i + (z >> 4) < T.G ? lb[16 * i + 4 * (z >> 4)] : K0;
        aos2kv(g, &t);
        kma(&t, c->a2 + i, &x);
    }
    kv2aos(&x, g);
    K a2[13], ct = K0;
    for (int k = 0; k < 13; k++) a2[k] = kx(kx(g[k], g[16 + k]), kx(g[32 + k], g[48 + k]));
    k0(&x);
    for (int h = 0; h < 2; h++) {
        kpz(&c->wb,
            4 * T.G >= 64 * h + 64 ? ~0ULL
            : 4 * T.G <= 64 * h    ? 0
                                   : (1ULL << (4 * T.G & 63)) - 1,
            _mm512_add_epi8(I4, _mm512_set1_epi8(16 * h)), &t);
        kma(&t, r->LB + h, &x);
    }
    for (int z = 0; z < 64; z++) g[z] = SC(c, sUS + (z & 3));
    aos2kv(g, &t);
    K cs = sm(dotk(&t, &x, 1), dotk(&c->wa, &r->LA, 1));
    for (int w = 0; w < T.W; w++) ct = kx(ct, sm(SC(c, sLT + w), lb[T.gps + w]));
    kms(&c->uz, sm(ct, kget(&r->LA, 0)), &u);
    for (int e = 0; e < 32; e++) g[e] = e < 25 ? wb[32 + e] : K0, g[32 + e] = e < 25 ? a2[e >> 1] : K0;
    aos2kv(g, &UH_);
    UU_ = u;
    if (!ucl) ucx(&u, &UH_, UC_);
    kms(&u, wb[57], UC_ + 25);
    kb(cs, &t);
    kv8(&t, _mm512_maskz_mov_epi8(15, C8), UC_ + 25);
    kmz(UC_ + 25, ML25, UC_ + 25);
    kset(UC_ + 25, 20, kx(kget(UC_ + 25, 20), sm(a2[12], tau(8))));
    rfold(&r->LA, RF);
    for (int w = 0; w < T.W; w++) {
        kms(RF, lb[4 * T.G + 2 * w], rw + w);
        kms(RF + 1, lb[4 * T.G + 2 * w + 1], &t);
        ka(rw + w, &t);
    }
    for (int y = 0; y < NTY; y++) {
        reads(c, y, l);
        for (int k = 0; k < NR; k++) {
            k0(RD_[y] + k);
            if (READS[y])
                for (int w = 0; w < T.W; w++)
                    if (knz(l[w] + k)) kma(l[w] + k, rw + w, RD_[y] + k);
        }
    }
}
static void uvec(NRec *r, const K *pw) {
    r->uok = 0;
    r->uu = UU_;
    KV t;
    K s0 = kx(pw[PU_], pw[PU_ + 1]), s1 = kx(pw[PU_ + 2], pw[PU_ + 3]);
    kms(UHp, s0, &r->uh);
    kms(UHp + 1, s1, &t);
    ka(&r->uh, &t);
    memset((void *)r->ud, 0, NR * 1024);
    kms(UCp[0] + 25, s0, r->ud);
    kms(UCp[1] + 25, s1, &t);
    ka(r->ud, &t);
    for (int y = 0; y < NTY; y++)
        if (READS[y])
            for (int k = 0; k < NR; k++) {
                kms(RD_[y] + k, pw[PU_ + y], &t);
                ka(r->ud + k, &t);
            }
    if (!ucl) uvx(r);
}
static SinkV SV;
static void tpow(K t, K *pw) {
    KV x[4];
    pws(t, 4, x);
    for (int i = 0; i < 4; i++) kv2aos(x + i, pw + 64 * i);
}
static void absorb(const NT &T, u64 *st, NBody *b, int i, u8 *d) {
    const Wd &w = T.w[i];
    for (int k = 0; k < w.B; k++) {
        wblk(w, b->w[i], k, MIDC[4], st);
        memcpy(b->In[w.c0 + k], st, 200);
        kp(st);
    }
    memset(d, 0, 128);
    memcpy(d, st, 64);
}
NI void kpo(V *A, u64 (*in)[25], long st, int n) {
    V t[8];
    for (int h = 0; h < 3; h++) {
        tq8(A + 8 * h, t);
        for (int u = 0; u < n; u++) VS(in[u * st] + 8 * h, t[u]);
    }
    for (int u = 0; u < n; u++) in[u * st][24] = A[24][u];
    V S[25];
    UN for (int i = 0; i < 25; i++) S[i] = A[i];
    kp8(S);
    UN for (int i = 0; i < 25; i++) A[i] = S[i];
}
static void path8(const NT &T, const NRec *r, NBody *b, int q, V *o) {
    int n = T.t - q < 8 ? T.t - q : 8;
    V A[25] = {}, t[8] = {}, w[8];
    for (int k = 0; k < T.cb; k++) {
        for (int h = 0; h < 2; h++) {
            for (int u = 0; u < n; u++) t[u] = VL(COL(b, q + u) + 128 * k + 64 * h);
            tq8(t, w);
            for (int i = 0; i < 8; i++) A[8 * h + i] = vx(A[8 * h + i], w[i]);
        }
        for (int u = 0; u < n; u++)
            A[16][u] ^= k == T.cb - 1 ? MIDC[2] : k < nex(T.wc) ? ((u64 *)COL(b, q + u))[16 * T.cb + k] : 0;
        kpo(A, b->In + q * T.cb + k, T.cb, n);
    }
    for (int d = 0; d < T.dep; d++) {
        int m = 0;
        for (int u = 0; u < n; u++) t[u] = b->sib[(q + u) * T.dep + d], m |= (r->pos[q + u] >> d & 1) << u;
        tq8(t, w);
        for (int i = 0; i < 8; i++) {
            V h = A[i];
            A[i] = _mm512_mask_blend_epi64(m, h, w[i]);
            A[8 + i] = _mm512_mask_blend_epi64(m, w[i], h);
            A[17 + i] = ZV;
        }
        A[16] = _mm512_set1_epi64(MIDC[3]);
        kpo(A, b->In + T.cp + q * T.dep + d, T.dep, n);
    }
    tq8(A, o);
}
static K dotw(const void *p, const KV *x, int n) {
    static KV a[32];
    load(p, n, a);
    if (n & 63) kmz(a + n / 64, (1ULL << (n & 63)) - 1, a + n / 64);
    return dotk(a, x, (n + 63) / 64);
}
static K symt(const KV *v, const K *pw) {
    KV s[4], a[4];
    sym(v, s);
    a2s(pw, a);
    return kx(dotk(s, a, 4), pw[P1_]);
} // S(t;v) less its U terms
static void yv(const NRec *r, const K *p, K *y) {
    K a = dotw(p + 316, &r->a1, 64), b = dotw(p + 380, &r->a1b, 64), c = dotw(p + 316, &r->a1b, 64),
      d = dotw(p + 380, &r->a1, 64);
    y[0] = kx(a, b);
    y[1] = kx(kx(c, d), sm(b, TAU5));
}
// exact given the record; one seed is expanded by the oracle (evalq). mask: 1 ports, 2 symbol, 4 round sums, 8 ct H, 16
// H(t), 32 carried value, 64 z against v, 128 g, 256 z, 512 tick paths and zero tail of z, 1024 roots; slot 1 of the
// first five: <<11
int NT::check(const Rec *r_, Body *b_) {
    auto *r = (const NRec *)r_;
    auto *b = (NBody *)b_;
    NT &T = *this;
    int bad = 0;
    u64 s[25];
    alignas(64) u8 dg_[8][128];
    V rt[8];
    for (int q = 0; q < t; q++) {
        if (!(q & 7)) path8(T, r, b, q, rt);
        VS(s, rt[q & 7]);
        int i = r->pos[q] >> dep;
        if (b->fill >> i & 1) memcpy(b->w[0] + 64 * i, s, 64), b->fill ^= 1ULL << i;
        if (memcmp(b->w[0] + 64 * i, s, 64)) bad |= 1024;
    }
    memset(s, 0, 200);
    for (int i = 0; i < 8; i++) absorb(T, s, b, i, dg_[i]);
    bad |= bcheck(r, b, dg_);
    uvx(r);
    static KV X1[5], X2[10], X3[7], X[28], z[128], v[26];
    KV u, x, lp, sv[2];
    K pw[256], a[64] = {}, g;
    xall(r->r1, 5, X1);
    xall(r->r2, 10, X2);
    pws(r->t, 7, X3);
    tpow(r->t, pw);
    aos2kv(r->lp, &lp);
    for (int h = 0; h < 2; h++) k0(sv + h), sv[h].p[0] = sg[h];
    xall(r->th[0], 28, X);
#define NE(x, y, m) \
    if (!kz(kx(x, y))) bad |= m;
    load(b->w[6], KK, v);
    kmz(v + 25, ML25, v + 25);
    xall(r->r3, 1, &x);
    NE(kx(symt(v, pw), dotk(v, r->Uv, 26)), dotw(b->w[5], &x, 4 * f - 3), 32)
    for (int c = 0; c < f; c++) {
        K *p = (K *)b->w[2] + Q2 * c, *q = (K *)b->w[3] + N2 * c, *h = (K *)b->w[4] + (2 * MS - 1) * c;
        int o = c ? 2048 : 1;
        NE(p[63], dotw(b->w[0] + 64 * (SB + c), &lp, 4), o) {
            K y[2];
            yv(r, p, y);
            NE(y[0], p[444], 2 * o) NE(y[1], p[445], 2 * o)
        }
        NE(dotw(q, sv, 128),
           kx(dotw(p, X1, 316), kx(sm(r->n0, dotw(p + 316, &r->LA, 64)), sm(r->n1, dotw(p + 380, &r->LA, 64)))), 4 * o)
        u16 xh[32];
        xq(c, &x, xh);
        g = dotw(b->w[5], &x, 4 * f - 3);
        NE(h[MS - 1], dotw(q, X2, N2), 8 * o) NE(dotw(h, X3, 2 * MS - 1), sm(((K *)b->w[5])[4 * f - 3 + c], g), 16 * o)
    }
    k0(&u);
    for (int e = 0; e < 28; e++) {
        V l = VL(b->w[7] + 128 * e), h = VL(b->w[7] + 128 * e + 64);
        kv8(X + e, vx(af(p2(l, PE, h), TRM[0]), af(p2(l, PO, h), TRM[1])), &u);
    }
    NE(hs(&u), dotk(v, X, 26), 64)
    for (int i = NZ; i < 1792; i++)
        if (((u16 *)b->w[7])[i]) bad |= 512;
    int ne = (std::max(ng, NZ) + 63) / 64;
    for (int e = 0; e < ne; e++) {
        for (int i = 0; i < 64; i++) {
            int k = 64 * e + i;
            a[i] = _mm_set_epi64x(k < NZ ? ((u16 *)b->w[7])[k] : 0, k < ng ? ((u64 *)b->w[1])[k] : 0);
        }
        aos2kv(a, z + e);
    }
    evalq(T, r);
    for (int q = 0; q < t; q++) {
        u16 xh[128];
        xq(r->pos[q], &x, xh, ne);
        k0(&u);
        {
            V a[10] = {};
            for (int e = 0; e < ne; e++) {
                BM m = bm(xh[e]);
                UN for (int i = 0; i < 10; i += 2) bma(z[e].p[i], z[e].p[i + 1], m, a[i], a[i + 1]);
            }
            UN for (int i = 0; i < 10; i++) u.p[i] = a[i];
        }
        km(&u, &x, &lp);
        for (int k = 0; k < nb; k++) {
            V l = VL(COL(b, q) + 128 * k), h = VL(COL(b, q) + 128 * k + 64);
            V e = p2(l, PE, h), o = p2(l, PO, h), m = vx(e, gm(o, VB0)), *y = OB[q][k].p;
            UN for (int i = 0; i < 10; i += 2) lp.p[i] = vx3(lp.p[i], gm(y[i], e), gm(y[i + 1], o)),
                                               lp.p[i + 1] = vx3(lp.p[i + 1], gm(y[i], o), gm(y[i + 1], m));
        }
        K d = hs(&lp);
        if (d[0]) bad |= 128;
        if (d[1]) bad |= 256;
    }
    return bad;
}
static void d_init() {
    a_init();
    READS[1] = READS[3] = nreads;
    ZB = (V *)big(5 * 72 * 600 * 128);
    OB = (KV(*)[72])big(64 * 72 * 1024);
    PU = (V *)big(144 * 18 * 512);
}
static void hn(int k, const void *l, const void *r, void *o, u64 *in = 0) {
    u64 s[25] = {};
    memcpy(s, l, 64);
    memcpy(s + 8, r, 64);
    s[16] = MIDC[k];
    if (in) memcpy(in, s, 200);
    kp(s);
    memcpy(o, s, 64);
}
void NT::wide2(const NBody *b, KV *v) {
    memset((void *)v, 0, 26 * 1024);
    KV x;
    u16 xh[32];
    for (int s = 0; s < f; s++) {
        xq(s, &x, xh);
        kset(v, s, ((K *)b->w[5])[4 * f - 3 + s]);
        kset(v + 1, s, dotw(b->w[5], &x, 4 * f - 3));
    }
}
// paths, pointers, own predicate. 512 tick paths, 1<<20 w, 1<<21 nu, 1<<22 phi, 1<<23 format
int NT::bcheck(const NRec *r, NBody *b, u8 (*dg)[128]) {
    int bad = 0;
    u8 *pt = b->w[0] + 64 * SB;
    u16 *ch = (u16 *)(pt + 192);
    alignas(64) u8 h[64];
    if (b->j >> LGN) return 1 << 23;
    for (int i = f; i < 32; i++)
        if (ch[i]) bad |= 1 << 23;
    auto path = [&](int x0, int n, int k, u32 ix, const u8 *root) {
        for (int d = 0; d < n; d++) {
            int e = ix >> d & 1, x = x0 + d;
            b->sl[x - nc0] = e;
            if (e)
                hn(k, b->xs + x - nc0, h, h, b->In[x]);
            else
                hn(k, h, b->xs + x - nc0, h, b->In[x]);
        }
        return !!memcmp(h, root, 64);
    };
    for (int i = 0; i < 8; i++) {
        memcpy(h, dg[i], 64);
        if (path(nc0 + dt * i, dt, 5, b->j | r->hb[i] << LGN, r->d[i])) bad |= 512;
    }
    memset(h, 0, 64);
    for (int s = 0; s < f; s++)
        for (int k = 0; k < 2; k++) ((K *)h)[k] = kx(((K *)h)[k], ((K *)b->w[2])[Q2 * s + 444 + k]);
    if (path(xw_, LGN, 6, b->j, r->wr)) bad |= 1 << 20;
    for (int s = 0; s < f; s++) {
        memset(h, 0, 64);
        ((K *)h)[0] = ((K *)b->w[5])[4 * f - 3 + s];
        if (ch[s] >> LGW || path(xn + LGW * s, LGW, 7, ch[s], r->nr[s])) bad |= 1 << 21;
    }
    memcpy(h, pt, 64);
    hn(3, h, pt + 64, h, b->In[xp]);
    for (int i = 1; i < NPH; i++) hn(3, h, b->xs + xp - nc0 + i, h, b->In[xp + i]);
    if (memcmp(h, pt + 128, 64)) bad |= 1 << 22;
    memset(b->In[nc - 1], 0, 200);
    b->In[nc - 1][0] = b->j | (u64)ch[0] << 16 | (u64)ch[1] << 32;
    return bad;
}
