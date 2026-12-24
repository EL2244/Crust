// slots.h: slot types, coins, sinks (tables for provers, scalars for validators)
#include "gates.h"
#define NR 1
#define WM 2
static const int RL[NR] = {25}; // raw lanes that allow bit reads
#define PADL(D) ((u64)(D) | 0x80ULL << 56)
static u64 MIDC[8] = {0,          0,          PADL(0x11), PADL(0x12), PADL(0x13),
                      PADL(0x14), PADL(0x15), PADL(0x16)}; // mf: 0 free, else lane 16 of the block = MIDC[mf]
struct C2 {
    KV wa, wb, uz, a1, UF[2], lq, s[2], a2[8];
}; // wb lanes 0..31 groups, 32..57 ul; SC reads the scalars of s
enum {
    sUJ = 0,
    sUC = 39,
    sUM = 43,
    sUL = 44,
    sUS = 48,
    sLP = 52,
    sLW = 56,
    sL4 = 57,
    sLA = 58,
    sLX = 70,
    sLB = 74,
    sLR = 77,
    sLT = 80
};
#define SC(c, i) (((K *)(c)->s)[i])
#define LX 2048
struct Lay {
    int G;
    u64 mx[32];
    short prev[LX], dst[LX], m[LX];
    u8 half[LX], mf[LX];
}; // call c=64j+a; m: the type's own map
struct Sink;
struct Ty;
struct Rec {
    Ty *ty;
};
struct Body {
    u64 (*In)[25];
}; // In states in the type's own order, filled by check
struct Ty {
    virtual const u8 *sels(const Body *, int *i0) {
        *i0 = 0;
        return 0;
    }
    int cls, nc; /* cls: 1 node, 0 otherwise */
    u8 pid[32] = {};
    Lay *lay[33] = {};
    virtual void layout(Lay *) = 0;
    virtual void links(const Rec *, Lay *) = 0;
    virtual void weights(Sink &, const Rec *) = 0;
    virtual int check(const Rec *, Body *) = 0;
    virtual void wide(const Rec *, const Body *, KV (*)[26]) {}
    Lay *get(int G, const Rec *r) {
        Lay *&L = lay[G];
        if (!L) {
            L = (Lay *)calloc(1, sizeof(Lay));
            L->G = G;
            memset(L->prev, 255, 4 * LX);
            layout(L);
        }
        links(r, L);
        return L;
    }
};
typedef void (*RDF)(const C2 *, KV (*)[NR]);
static RDF READS[NTY]; // weights lam_z ep^(2^(z&15)) on the bits of entry z of raw lane r of wide row w; own coins only
struct Wd {
    int L, B, c0, s;
}; // bytes, blocks, first call (type order), symbols an element; block k = bytes[128k..] | bytes[128B+8k..]
static Wd mkw(int L, int c0, int s, int nomid) {
    return {L, nomid || !L ? (L + 127) / 128 : (L + 8 + 135) / 136, c0, s};
}
AI int nex(const Wd &w) { return w.L > 128 * w.B ? (w.L - 128 * w.B) / 8 : 0; }
static void wblk(const Wd &w, const u8 *p, int k, u64 pad, u64 *s) {
    for (int i = 0; i < 16; i++) s[i] ^= ((u64 *)p)[16 * k + i];
    s[16] ^= k == w.B - 1 ? pad : k < nex(w) ? ((u64 *)p)[16 * w.B + k] : 0;
}
struct Sink {
    const C2 *c;
    Lay *L;
    K Y, wa[64], wb[64], wd[WM][256];
    int v;
    virtual void sel(int cl, K w) = 0;
    virtual void cap(int cl) = 0;
    void msk() { cap(64 * L->G - 1); }
    KV rho[32];
    void init(const C2 *c_, Lay *l) {
        c = c_;
        L = l;
        kv2aos(&c->wa, wa);
        memset(wd, 0, sizeof wd);
        K u = K0;
        for (int i = 0; i < 4; i++) u = kx(u, kg(SC(c, sUS + i), 1 << i));
        K s = K0;
        kv2aos(&c->wb, wb);
        for (int j = 0; j < L->G; j++) {
            s = kx(s, wb[j]);
            if (!v) kms(&c->wa, wb[j], rho + j);
        }
        kap = sm(s, u);
        Y = sm(kap, hs(&c->wa));
        if (!v)
            for (int k = 2; k < 8; k++) {
                KV a, t;
                k0(&a);
                for (int j = 0; j < L->G; j++) {
                    u64 m = _mm512_cmpeq_epi8_mask(VL(L->mf + 64 * j), _mm512_set1_epi8(k));
                    if (m) kmz(rho + j, m, &t), ka(&a, &t);
                }
                Y = kx(Y, sm(sm(hs(&a), SC(c, sUM)), k64(MIDC[k])));
            }
    }
    K kap;
    virtual void vec(int c, int out, const KV *w,
                     const K *mid) = 0; // weights on the 64 + 4 rate symbols of block c, or of Out(c)
    virtual void word(const Wd &w, const K *W,
                      int k0 = 0) = 0; // W: one weight an element (zero padded to 64), blocks from k0
    void fix(int cl, int out, int p0, int p1, const u8 *b) {
        KV w, t;
        kms(c->UF + out, sm(wa[cl & 63], wb[cl >> 6]), &t);
        kmz(&t, (p1 > 63 ? ~0ULL : (1ULL << p1) - 1) >> p0 << p0, &w);
        vec(cl, out, &w, 0);
        if (b) {
            k0(&t);
            V x = VL(b), y = VL(b + 64);
            kv8(&w, p2(x, PO, y), &t);
            KV u;
            muly<2>(&t, &u);
            kv8(&w, p2(x, PE, y), &u);
            Y = kx(Y, hs(&u));
        }
    }
    virtual void hv(int cl, int out, int h, K s, int u) = 0; // weights s SC(u+k) on the 4 packs of half h
    void tail(const Wd &w) {
        if (w.L < 128 * w.B) fix(L->m[w.c0 + w.B - 1], 0, (w.L & 127) / 2, 64, 0);
    }
};
struct SinkP : Sink {
    void cap(int cl) {
        K s = sm(wa[cl & 63], wb[cl >> 6]), m[4];
        for (int k = 0; k < 4; k++) m[k] = sm(s, SC(c, sUC + k));
        sx(cl, 0, 4, m, 4);
    }
    K SW[32][64];
    u32 SU;
    void sel(int cl, K w) {
        int j = cl >> 6;
        if (!(SU >> j & 1)) memset(SW[j], 0, 1024), SU |= 1u << j;
        SW[j][cl & 63] = kx(SW[j][cl & 63], w);
    }
    KQ *TR;
    K (*TS)[64];
    u64 TU[64]; // TR[2j+io][a], TS[64(j/4)+a][8(2(j&3)+io)+k]
    const u64 *mx;
    const KV *rp;
    void hv(int cl, int out, int h, K s, int u) {
        K a[64] = {};
        KV x, y;
        for (int k = 0; k < 4; k++) {
            K t = sm(s, SC(c, u + k));
            for (int i = 0; i < 8; i++) a[32 * (h & 1) + 8 * k + i] = t;
        }
        aos2kv(a, &x);
        km(&x, &T8, &y);
        tr(cl, out, &y);
    }
    void tr(int cl, int io, const KV *w) {
        int t = 2 * (cl >> 6) + io, a = cl & 63;
        KV *o = (KV *)(TR + 64 * t + a);
        if (TU[t] >> a & 1)
            ka(o, w);
        else
            *o = *w, TU[t] |= 1ULL << a;
    }
    K *ts(int cl, int io) { return TS[(cl >> 8) * 64 + (cl & 63)] + 8 * (2 * (cl >> 6 & 3) + io); }
    void sx(int cl, int io, int k, const K *m, int n) {
        K *o = ts(cl, io) + k;
        for (int i = 0; i < n; i++) o[i] = kx(o[i], m[i]);
    }
    void vec(int cl, int out, const KV *w, const K *m) {
        int p = out ? -1 : L->prev[cl];
        if (w) {
            tr(cl, out, w);
            if (p >= 0) tr(p, 1, w);
        }
        if (m) {
            sx(cl, out, 0, m, 4);
            if (p >= 0) sx(p, 1, 0, m, 4);
        }
    }
    void word(const Wd &w, const K *W, int k0) {
        int n = 64 / w.s, E = nex(w);
        KV x, t, u;
        for (int k = k0; k < w.B; k++) {
            int e = (k - k0) * n;
            if (!(e & 63)) aos2kv(W + e, &x);
            if (w.s == 1)
                u = x;
            else {
                kpz(&x, ~0ULL, _mm512_add_epi8(w.s == 8 ? I8 : I4, _mm512_set1_epi8(e & 63)), &t);
                km(&t, w.s == 8 ? &T8 : &T4, &u);
            }
            vec(L->m[w.c0 + k], 0, &u, 0);
        }
        for (int k = 0; k < E; k += 16) {
            K a[64];
            for (int i = 0; i < 64; i++) a[i] = W[n * w.B + (w.s == 8 ? k / 2 + (i >> 3) : k + (i >> 2))];
            aos2kv(a, &x);
            km(&x, w.s == 8 ? &T8 : &T4, &u);
            kv2aos(&u, a);
            for (int i = 0; i < 16 && k + i < E; i++) vec(L->m[w.c0 + k + i], 0, 0, a + 4 * i);
        }
    }
    void run(const C2 *c_, const Rec *r, int G) {
        v = 0;
        init(c_, r->ty->get(G, r));
        mx = L->mx;
        rp = rho;
        SU = 0;
        memset(TU, 0, sizeof TU);
        memset(TS, 0, (G + 3) / 4 * 65536);
        KV ul, t, u;
        K a[8][64];
        for (int i = 0; i < 64; i++) a[0][i] = SC(c, sUL + (i >> 3 & 3));
        aos2kv(a[0], &t);
        km(&t, &T8, &ul);
        K um[4];
        for (int i = 0; i < 4; i++) um[i] = sm(SC(c, sUM), tau(2 * i));
        for (int j = 0; j < G; j++) {
            for (int k = 0; k < 8; k++) {
                kms(rho + j, k < 4 ? um[k] : SC(c, sUC + k - 4), &t);
                kv2aos(&t, a[k]);
            }
            for (int i = 0; i < 64; i++) {
                int cl = 64 * j + i, p = L->prev[cl], k0 = L->mf[cl] ? 0 : 4;
                K m[8];
                for (int k = 0; k < 8; k++) m[k] = a[k][i];
                sx(cl, 0, k0, m + k0, 8 - k0);
                if (p >= 0) sx(p, 1, k0, m + k0, 8 - k0);
                if (L->dst[cl] >= 0) {
                    kms(&ul, kget(rho + j, i), &t);
                    kmz(&t, 0xffffffffULL, &u);
                    tr(cl, 1, &u);
                    kmz(&t, 0xffffffffULL << 32 * L->half[cl], &u);
                    vec(L->dst[cl], 0, &u, 0);
                }
            }
        }
        r->ty->weights(*this, r);
        k0(&t);
        for (int i = 0; i < 64; i++) {
            u64 m = TU[i];
            if (m)
                for (int b = 0; b < 64; b++)
                    if (!(m >> b & 1)) *(KV *)(TR + 64 * i + b) = t;
        }
    }
};
struct SinkV : Sink {
    K A, TI[264], LB[128], t72, mu[LX + 1], lo[LX + 1];
    const K *TB;
    KV wbf, LA, TR, a8, a4, a1;
    SE ts[68], le[64];
    K lbt[128], p8[64], p4[64], A0, Y0, t0, t1;
    Lay *L0;
    const C2 *C0;
    K ws[WM], sj[64], yj[64];
    KV TK_[4], jv[2], ax;
    SE we[32];
    K MW[1152], PX[64 + 704];
    int wB, np;
    KV qa[12], qb[12];
    void wbeg(const Wd &w) {
        const short *cw = L->m + w.c0;
        wB = w.B;
        for (int k = 0; k < wB; k++) MW[k] = mu[cw[k]];
        memset(MW + wB, 0, 1024);
        int E = nex(w) / 2;
        KV x, t;
        K g[64];
        for (int k = 0; k < E; k += 64) {
            for (int i = 0; i < 64; i++) g[i] = k + i < E ? MW[2 * (k + i) + 1] : K0;
            aos2kv(g, &x);
            muly<16>(&x, &t);
            kv2aos(&t, PX + 64 + k);
        }
        for (int k = 0; k < E; k++) PX[64 + k] = kx(PX[64 + k], MW[2 * k]);
        np = 0;
    }
    V dz(int e0) {
        return _mm512_and_si512(_mm512_srli_epi16(_mm512_add_epi8(IO_, _mm512_set1_epi8(e0 & 7)), 3),
                                _mm512_set1_epi8(15));
    }
    void dense(int e0, int n, const KV *W) {
        u64 m = n > 63 ? ~0ULL : (1ULL << n) - 1;
        KV x, t;
        if (e0 < 8 * wB) {
            aos2kv(MW + (e0 >> 3), &x);
            kpz(&x, m, dz(e0), qa + np);
            qb[np++] = *W;
        }
        if (e0 + n > 8 * wB) {
            aos2kv(PX + 64 + e0 - 8 * wB, &x);
            kmz(&x, m, &t);
            kma(&t, W, &ax);
        }
    } // n<=64 weights from element e0
    void tens(int e0, int nr, int nh, const K (*hi)[64], const KV *const *lo_) {
        static KV y[11], z[5];
        KV x, t;
        K g[64], s[64];
        int nm = (8 * wB - e0 + 63) >> 6, nc = 0, r0 = (8 * wB - e0) >> 6;
        if (nm > nr) nm = nr;
        if (r0 < 0) r0 = 0;
        for (; 7 * nc < nm; nc++) {
            aos2kv(MW + (e0 >> 3) + 56 * nc, &x);
            kpz(&x, ~0ULL >> 1, I9H, y + nc);
        } // weight hi[h][l] lo[h][z] on element e0+64l+z; hi is 0 from nr on
        if (nc)
            for (int h = 0; h < nh; h++) {
                aos2kv(hi[h], &x);
                for (int i = 0; i < nc; i++) kpz(&x, ~0ULL, _mm512_add_epi8(I9, _mm512_set1_epi8(7 * i)), z + i);
                if (nc > 1)
                    dotv(y, z, nc, &t);
                else
                    km(y, z, &t);
                kv2aos(&t, g);
                V a = ZV, b = ZV;
                K d = K0;
                for (int i = 0; i < 63; i += 9) a = vx(a, VL(g + i)), b = vx(b, VL(g + i + 4)), d = kx(d, g[i + 8]);
                VS(s, a);
                VS(s + 4, b);
                s[8] = d;
                aos2kv(s, &x);
                kpz(&x, ~0ULL, dz(e0), qa + np);
                qb[np++] = *lo_[h];
            }
        if (r0 < nr) {
            SE e[11];
            for (int l = r0; l < nr; l++) aos2kv(PX + 64 + e0 + 64 * l - 8 * wB, y + l - r0);
            for (int h = 0; h < nh; h++) {
                for (int l = r0; l < nr; l++) sex(hi[h][l], e + l - r0);
                dots(y->p, 16, e, 1, nr - r0, t.p);
                kma(&t, lo_[h], &ax);
            }
        }
    }
    void wend(int e0) {
        if (np) {
            KV t, u;
            dotv(qa, qb, np, &t);
            kpz(&t, ~0ULL, ROT[e0 & 7], &u);
            ka(&a8, &u);
        }
        np = 0;
    }
    void one(int e, K w) { A = kx(A, sm(w, e < 8 * wB ? sm(MW[e >> 3], p8[e & 7]) : sm(PX[64 + e - 8 * wB], thm))); }
    void hv(int cl, int out, int h, K s, int u) {
        K t = K0;
        for (int k = 0; k < 4; k++) t = kx(t, sm(SC(c, u + k), h > 1 ? kx(p8[k], TP[PX_ + k]) : p8[4 * h + k]));
        A = kx(A, sm(sm(t, s), out ? lo[cl] : mu[cl]));
    }
    KV rw_[11];
    K bA, bY;
    int bc;
    void cap(int cl) {
        K s = K0;
        for (int k = 0; k < 4; k++) s = kx(s, sm(SC(c, sUC + k), TB[68 + k]));
        A = kx(A, sm(sm(s, sm(wa[cl & 63], wb[cl >> 6])), mu[cl]));
    }
    void sel(int cl, K w) { A = kx(A, sm(sm(w, TP[PX_ + 4]), mu[cl])); }
    const K *TP;
    void pre(const K *pw) {
        TP = TI;
        for (int i = 0; i < 264; i++) TI[i] = i < MS ? pw[MS - 1 - i] : K0;
        t72 = pw[72];
        TB = TP + 72;
        aos2kv(TB, &TR);
        for (int i = 0; i < 68; i++) sex(TB[i], ts + i);
        for (int i = 0; i < 4; i++) aos2kv(TP + 64 * i, TK_ + i);
        L0 = 0;
    } // TI[P]=t^(M-1-P); LA, LB set by the caller
    void vec(int cl, int out, const KV *w, const K *m) {
        K s = w ? dotk(w, &TR, 1) : K0;
        if (m)
            for (int i = 0; i < 4; i++) s = kx(s, sm(m[i], TB[64 + i]));
        A = kx(A, sm(s, out ? lo[cl] : mu[cl]));
    }
    void word(const Wd &w, const K *W, int k0) {
        K g[64];
        KV x, y, m;
        for (int i = 0; i < 64; i++) g[i] = k0 + i < w.B ? mu[L->m[w.c0 + k0 + i]] : K0;
        aos2kv(W, &x);
        aos2kv(g, &m);
        kpz(&m, ~0ULL, I8, &y);
        kma(&x, &y, &a8);
    } // at most 8 blocks, 8 symbols an element
    K thm;
    u64 dm(int j) {
        return ~(_mm512_movepi16_mask(VL(L->dst + 64 * j)) | (u64)_mm512_movepi16_mask(VL(L->dst + 64 * j + 32)) << 32);
    }
    K run(const C2 *c_, const Rec *r, int G, int W) {
        v = 1;
        L = r->ty->get(G, r);
        k0(&a8);
        k0(&a4);
        k0(&a1);
        k0(&ax);
        KV t, u, x, ac, al[2];
        K g[64];
        if (L != L0 || c_ != C0) init(c_, L);
        if (L != L0) {
            L0 = L;
            C0 = 0;
            lo[LX] = mu[LX] = K0;
            kv2aos(&LA, g);
            for (int i = 0; i < 64; i++) sex(g[i], le + i);
            km(&TR, &T4, &t);
            kv2aos(&t, g);
            for (int i = 0; i < 16; i++) p4[i] = kx(kx(g[4 * i], g[4 * i + 1]), kx(g[4 * i + 2], g[4 * i + 3]));
            for (int i = 16; i < 64; i++) p4[i] = p4[i - 16];
            km(&TR, &T8, &t);
            kv2aos(&t, g);
            for (int i = 0; i < 64; i++) {
                p8[i] = i < 8 ? K0 : p8[i - 8];
                if (i < 8)
                    for (int k = 0; k < 8; k++) p8[i] = kx(p8[i], g[8 * i + k]);
            }
            aos2kv(TB + 64, &x);
            km(&x, &T4, &t);
            kmz(&t, 15, &u);
            thm = hs(&u);
            // th[0..2] junctions, th[3] = (cap, mid, link 0, link 1) by 16-lane groups
            for (int i = 0; i < 64; i++) {
                int k = i & 15;
                g[i] = i < 48   ? (k < 8    ? p8[k]
                                   : k == 8 ? thm
                                   : k < 13 ? TB[59 + k]
                                            : K0)
                       : k < 4  ? TB[68 + k]
                       : k == 4 ? thm
                       : k < 8  ? K0
                                : p8[k - 8];
            }
            aos2kv(g, &x);
            for (int i = 0; i < 64; i++) {
                int k = i & 15;
                g[i] = i < 48 ? SC(c, sUJ + 13 * (i >> 4) + k % 13) : k < 5 ? SC(c, sUC + k) : SC(c, sUL + (k & 3));
            }
            aos2kv(g, &u);
            km(&x, &u, &t);
            K tj[4], th[64];
            VS(tj, h16(t.p));
            kv2aos(&t, th);
            K tc = kx(kx(th[48], th[49]), kx(th[50], th[51]));
            t0 = kx(kx(th[56], th[57]), kx(th[58], th[59])), t1 = kx(kx(th[60], th[61]), kx(th[62], th[63]));
            KV lb[2], lt[2];
            for (int h = 0; h < 2; h++) {
                aos2kv(LB + 64 * h, lb + h);
                kms(lb + h, t72, lt + h);
                kv2aos(lt + h, lbt + 64 * h);
            }
            for (int i = 0; i < 64; i++) g[i] = tj[i & 3];
            aos2kv(g, &t);
            kms(&t, dotk(&c->wa, &LA, 1), &u);
            for (int h = 0; h < 2; h++) {
                for (int i = 0; i < 64; i++) {
                    int b = 64 * h + i;
                    g[i] = (i & 3) < 3 && b < 4 * G ? kx(lbt[b], LB[b + 1]) : K0;
                }
                aos2kv(g, &x);
                km(&x, &u, jv + h);
            }
            KV wc, wm, wl;
            K mc[8];
            kms(&c->wa, tc, &wc);
            kms(&c->wa, th[52], &wm);
            for (int k = 2; k < 8; k++) mc[k] = sm(SC(c, sUM), k64(MIDC[k]));
            memset(sj, 0, sizeof sj);
            memset(yj, 0, sizeof yj);
            for (int j = 0; j < G; j++) {
                kms(&LA, lbt[4 * j + 3], &x);
                kv2aos(&x, lo + 64 * j);
            }
            for (int j = 0; j < G; j++) {
                if (!j) {
                    km(&LA, &c->wa, &t);
                    kms(&t, t0, &wl);
                }
                for (int i = 0; i < 64; i++) {
                    int p = L->prev[64 * j + i];
                    g[i] = lo[p < 0 ? LX : p];
                }
                aos2kv(g, &x);
                kms(&LA, LB[4 * j], &t);
                ka(&x, &t);
                kv2aos(&x, mu + 64 * j);
                V f = VL(L->mf + 64 * j);
                kmz(&wm, _mm512_test_epi8_mask(f, f), &u);
                ka(&u, &wc);
                sj[j] = dotk(&x, &u, 1);
                u64 m = dm(j);
                if (m) {
                    kmz(&wl, m, &u);
                    sj[j] = kx(sj[j], sm(hs(&u), lbt[4 * j + 3]));
                }
                for (int k = 2; k < 8; k++)
                    if (m = _mm512_cmpeq_epi8_mask(f, _mm512_set1_epi8(k))) {
                        kmz(&c->wa, m, &u);
                        yj[j] = kx(yj[j], sm(hs(&u), mc[k]));
                    }
            }
        }
        if (c != C0) {
            C0 = c;
            k0(&ac);
            for (int h = 0; h < 2; h++) {
                kpz(&wbf, ~0ULL, _mm512_add_epi8(I4, _mm512_set1_epi8(16 * h)), &u);
                kma(jv + h, &u, &ac);
            }
            aos2kv(wb, &x);
            aos2kv(sj, &u);
            kma(&x, &u, &ac);
            aos2kv(yj, &u);
            Y = kx(Y, dotk(&x, &u, 1));
            A0 = hs(&ac);
            Y0 = Y;
            for (int j = 0; j < G; j++)
                if (dm(j)) sex(wb[j], we + j);
        }
        Y = Y0;
        memset(wd, 0, sizeof wd);
        k0(al);
        k0(al + 1);
        for (int j = 0; j < G; j++)
            if (dm(j)) {
                for (int i = 0; i < 64; i++) {
                    int p = L->dst[64 * j + i];
                    g[i] = mu[p < 0 ? LX : p];
                }
                u64 h = _mm512_test_epi8_mask(VL(L->half + 64 * j), VL(L->half + 64 * j));
                aos2kv(g, &x);
                kse(&x, we + j, &t);
                ka(al, &t);
                kmz(&t, h, &u);
                ka(al + 1, &u);
            }
        A = kx(A0, kx(sm(dotk(al, &c->wa, 1), t0), sm(dotk(al + 1, &c->wa, 1), kx(t0, t1))));
        r->ty->weights(*this, r);
        A = kx(A, sm(hs(&ax), thm));
        aos2kv(p8, &x);
        A = kx(A, dotk(&a8, &x, 1));
        aos2kv(p4, &x);
        A = kx(A, kx(dotk(&a4, &x, 1), dotk(&a1, &TR, 1)));
        K s = sm(sm(Y, LB[0]), TP[P1_]);
        if (r->ty->cls)
            for (int w = 0; w < 2; w++) s = kx(s, sm(ws[w], LB[4 * G + 2 * W + w]));
        return kx(A, sm(s, kget(&LA, 0)));
    }
};
