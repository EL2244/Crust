// node_slot.h: the node as a slot type; records, layout, weights
#include "slots.h"
struct NRec : Rec {
    u8 d[8][128], cls[2];
    K r1, r2, t, r3, th[16], lp[64];
    Coin c1, c2;
    u16 pos[64];
    int uok;
    struct RC_ *rc;
    u8 hb[8], wr[128], nr[2][128];
    K n0, n1;
    KV a1b, a1, LA, LB[2], uu, uh, ud[NR], Uv[26];
}; // uh: ul (lanes 0..24), a2 (32..56); Uv is filled by uvx on demand
static void ucx(const KV *u, const KV *h, KV *o) {
    K a[64];
    KV t;
    kv2aos(h, a);
    for (int e = 0; e < 25; e++) {
        kms(u, a[e], o + e);
        kms(EP + (e & 1), a[32 + e], &t);
        ka(o + e, &t);
    }
}
static void uvx(const NRec *r_) {
    auto *r = (NRec *)r_;
    if (r->uok) return;
    r->uok = 1;
    ucx(&r->uu, &r->uh, r->Uv);
    k0(r->Uv + 25);
    for (int k = 0; k < NR; k++) ka(r->Uv + RL[k], r->ud + k);
}
struct NBody : Body {
    u8 *w[8], *col;
    V *sib;
    u64 fill;
    int j;
    V xs[480];
    u8 sl[160];
};
#define ZM(z, h, b, j) ((z) + ((((long)(h) * T.nb + (b)) * T.zs + (j)) * 2))
static V *ZB;
static KV (*OB)[72];
static K WA[2048];
static void load(const void *p, int n, KV *o) {
    for (int i = 0; i < n; i += 64) aos2kv((const K *)p + i, o + i / 64);
}
#include <algorithm>
#define NZ (KK + 131 & ~3)
static const int LGN = 6, CB_ = 3, LGW = 6, NPH = 16;
struct NT : Ty {
    enum { f = 2, W = WM, Q2 = 446 };
    int nc0, dt, xw_, xn, xp, NL, zs, ng, G, SB, dep, t, rho, n, m2, gps, cb, nb, N2, jc, cp, cw;
    Wd w[8], wc;
    V CM[128][2], sg[2]; // f slots, W wide rows
    NT(int G_, int SB_, int dep_, int t_, int rho_, const int *gb) {
        cls = 1;
        G = G_;
        SB = SB_;
        dep = dep_;
        t = t_;
        rho = rho_;
        n = SB << dep;
        m2 = 4 * G + 3 * W;
        gps = m2 - W;
        NL = f * gps;
        wc = mkw(8 * NL, 0, 1, 0);
        zs = (std::max(rho, 128) + 127 & ~127) + 2;
        ng = KK + rho - 1;
        cb = wc.B;
        nb = cb + (cb + 14) / 16;
        N2 = 5 * m2 - 4;
        jc = (rho + 63) / 64;
        cp = t * cb;
        cw = cp + t * dep;
        int L[8] = {64 * (SB + 4),         8 * ng,           16 * Q2 * f, 16 * N2 * f,
                    16 * (2 * MS - 1) * f, 16 * (5 * f - 3), 16 * KK,     2 * NZ},
            c = cw;
        for (int i = 0; i < 8; i++) {
            w[i] = mkw(L[i], c, i == 1 ? 4 : i == 7 ? 1 : 8, i == 0 || i == 7);
            c += w[i].B;
        }
        nc0 = c;
        dt = LGN + CB_;
        xw_ = c + 8 * dt;
        xn = xw_ + LGN;
        xp = xn + 2 * LGW;
        nc = xp + NPH + 1;
        if (SB & 1 || SB > 64 || n & 1023 || n < 2048 || n > 65536 || m2 > 128 || rho > 255 || t > 64 || nb > 72 ||
            cb < 2 || dep < 8) {
            puts("bad node type");
            exit(1);
        }
        int P[19] = {HR, f, G, W, SB, dep, t, rho, NPR, NTY, NR, KK};
        memcpy(P + 12, gb, 28);
        {
            u8 b[109] = {};
            b[32] = 't';
            memcpy(b + 33, P, 76);
            gh(pid, b, 109);
        }
        memset(CM, 0, sizeof CM);
        for (int b = 0; b < m2; b += 16) {
            K a[128] = {};
            for (int i = 0; i < 16 && b + i < m2; i++) a[b + i] = tau(i);
            itft(a, m2, 0);
            knb(a, 7, 0, 0);
            for (int x = m2; x < 128; x++) memcpy((u8 *)CM[x] + b, a + x, 16);
        }
        u8 s[128] = {};
        u16 X[128];
        for (int b = 0; b < m2; b++) {
            xb(b, 128, X);
            for (int i = 0; i < 128; i++) s[i] ^= X[i];
        }
        sg[0] = VL(s);
        sg[1] = VL(s + 64);
    }
    NBody *alloc() {
        NBody *b = (NBody *)aligned_alloc(64, sizeof(NBody));
        memset((void *)b, 0, sizeof *b);
        size_t s = 0;
        for (int i = 0; i < 8; i++) s += (136 * w[i].B + 1087) & ~63;
        u8 *p = (u8 *)aligned_alloc(64, s + t * (192 * cb + 64 * dep) + 256 * nc);
        memset(p, 0, s + t * 192 * cb);
        for (int i = 0; i < 8; i++) b->w[i] = p, p += (136 * w[i].B + 1087) & ~63;
        b->col = p;
        b->sib = (V *)(p + t * 192 * cb);
        b->In = (u64(*)[25])(b->sib + t * dep);
        return b;
    }
#define COL(b, q) ((b)->col + 192 * T.cb * (q))
    void layout(Lay *L) {
        static u8 u[LX];
        memset(u, 0, LX);
        int g = L->G, x = 0;
        if (nc > 64 * g || t * ((cb + g - 1) / g) > 64) {
            puts("child does not fit");
            exit(1);
        }
        for (int i = 0; i < cp; i++) {
            int b = i % cb, v = i / cb + t * (b / g);
            u[L->m[i] = 64 * (b % g) + v] = 1;
        }
        for (int i = cp; i < nc; i++) {
            while (u[x]) x++;
            L->m[i] = x++;
        }
        for (int i = 0; i < nc; i++) {
            int c = L->m[i], k = 0;
            if (i < cp) {
                k = i % cb;
                if (k) L->prev[c] = L->m[i - 1];
                L->mf[c] = k == cb - 1 ? 2 : k >= nex(wc);
            } else if (i < cw)
                L->mf[c] = 3;
            else if (i >= nc0) {
                L->mf[c] = i < xw_ ? 5 : i < xn ? 6 : i < xp ? 7 : i < nc - 1 ? 3 : 1;
                if (c == 64 * g - 1) {
                    puts("mask cell taken");
                    exit(1);
                }
                if (i < xp)
                    L->mx[c >> 6] |= 1ULL << (c & 63);
                else if (i < nc - 1)
                    L->dst[c] = L->m[i < nc - 2 ? i + 1 : cw + SB / 2 + 1], L->half[c] = 0;
            } else {
                if (i > cw) L->prev[c] = L->m[i - 1];
                while (i >= w[k].c0 + w[k].B) k++;
                int b = i - w[k].c0;
                L->mf[c] = b == w[k].B - 1 ? 4 : b >= nex(w[k]);
            }
        }
    }
    void links(const Rec *r_, Lay *L) {
        auto *r = (const NRec *)r_;
        for (int q = 0; q < t; q++)
            for (int d = 0; d <= dep; d++) {
                int c = L->m[d ? cp + q * dep + d - 1 : q * cb + cb - 1], x = r->pos[q] >> d;
                L->dst[c] = L->m[d < dep ? cp + q * dep + d : cw + x / 2];
                L->half[c] = x & 1;
            }
    }
    void lagm(K r, KV *o) {
        K s[7], l[128];
        sks(r, s, 7);
        lag(s, 7, 0, o);
        lag(s, 7, 64, o + 1);
        kv2aos(o, l);
        kv2aos(o + 1, l + 64);
        for (int h = 0; h < 2; h++)
            kmz(o + h, m2 >= 64 * h + 64 ? ~0ULL : m2 <= 64 * h ? 0 : (1ULL << (m2 & 63)) - 1, o + h);
        for (int x = m2; x < 128; x++) {
            KV u;
            kb(l[x], &u);
            kv8(&u, CM[x][0], o);
            if (m2 > 64) kv8(&u, CM[x][1], o + 1);
        }
    }
    void zkv(const NBody *b, KV *z) {
        for (int e = 0; e < 28; e++) {
            k0(z + e);
            V x = VL(b->w[7] + 128 * e), y = VL(b->w[7] + 128 * e + 64);
            z[e].p[0] = p2(x, PE, y);
            z[e].p[1] = p2(x, PO, y);
        }
    }
    void wide(const Rec *r_, const Body *b_, KV (*v)[26]) {
        auto *r = (const NRec *)r_;
        static KV z[28], X[28];
        load(((NBody *)b_)->w[6], KK, v[0]);
        kmz(v[0] + 25, MC25, v[0] + 25);
        wide2((NBody *)b_, v[1]);
        zkv((NBody *)b_, z);
        for (int i = 4; i < 20; i++) {
            xall(r->th[i & 15], 28, X);
            kset(v[0] + 25, i, dotk(X, z, 28));
        }
    }
    void qw(Sink &, const NRec *, int, KV *, K *);
    void jw(Sink &, KV *);
    void wide2(const NBody *, KV *);
    void bw(Sink &, const NRec *);
    int bcheck(const NRec *, NBody *, u8 (*)[128]);
    const u8 *sels(const Body *b, int *i0) {
        *i0 = nc0;
        return ((NBody *)b)->sl;
    }
    void weights(Sink &, const Rec *);
    int check(const Rec *, Body *);
};
struct VT : Ty {
    Rec r;
    VT() {
        cls = nc = 0;
        r = {this};
    }
    void layout(Lay *) {}
    void links(const Rec *, Lay *) {}
    void weights(Sink &S, const Rec *) { S.msk(); }
    int check(const Rec *, Body *) { return 0; }
    void wide(const Rec *, const Body *, KV (*v)[26]) { memset((void *)v, 0, WM * 26 * 1024); }
}; // void slot
static void nreads(const C2 *c, KV (*l)[NR]) {
    KV t;
    kb(SC(c, sL4), &t);
    kmz(&t, 0xffff0, &l[0][0]);
}
// tensor pin over GF(2^64): seeds u[blk], v[p] as vectors over j
static V *PU;
struct alignas(64) RC_ {
    KV I[2], J[2], la, bt[6];
    V pu[2200];
    int ok;
};
static void pinx(const NT &T, const NRec *r) { cx(&r->c1, PU, ((T.cb + 68) * T.jc * 512 + 1023) & ~1023); }
static void pinz_(const NT &T, V *Z) {
    enum { N = 8 };
    static V VT[3][64 * 8];
    V in[64];
    const V *v = PU + T.cb * T.jc * N;
    for (int c = 0; c < T.jc; c++) {
        for (int p = 0; p < N; p++) {
            t64(v + N * c + p, N * T.jc, VT[0] + p, N);
            for (int m = 0; m < 64; m++) in[m] = v[(64 + (m & 3)) * T.jc * N + N * c + p];
            t64(in, 1, VT[1] + p, N);
        }
        for (int b = 0; b < T.nb; b++) {
            int x = b >= T.cb;
            if (x)
                for (int p = 0; p < N; p++) {
                    for (int m = 0; m < 64; m++) {
                        int k = 16 * (b - T.cb) + (m >> 2);
                        in[m] = k < T.cb - 1 ? PU[(k * T.jc + c) * N + p] : ZV;
                    }
                    t64(in, 1, VT[2] + p, N);
                }
            for (int j = 0; j < 64 && 64 * c + j < T.rho; j++) {
                V u[N], o[N];
                UN for (int p = 0; p < N; p++) u[p] =
                    x ? VT[2][N * j + p] : _mm512_set1_epi8(((u8 *)(PU + (b * T.jc + c) * N + p))[j]);
                mul<N>(VT[x] + N * j, u, o);
                UN for (int p = 0; p < N; p++) ZM(Z, p >> 1, b, 64 * c + j)[p & 1] = o[p];
            }
        }
    }
}
NI void pinz(const NT &T, const NRec *r, V *Z) {
    pinx(T, r);
    pinz_(T, Z);
    for (int h = 0; h < 4; h++)
        for (int b = 0; b < T.nb; b++) memset(ZM(Z, h, b, T.rho), 0, 128 * (T.zs - T.rho));
}
static K BE[2][128];
static KV XH[2];
static void betas(const NT &T, const NRec *r, KV *I) {
    K s[8], l[128], iv[128];
    KV X[2];
    lag(&r->r3, 1, 0, X);
    kv2aos(X, l);
    for (int c = 0; c < T.f; c++)
        for (int h = 0; h < 2; h++) {
            kms(r->LB + h, l[c], X);
            kv2aos(X, BE[c] + 64 * h);
        }
    sks(r->th[0], s, 8);
    xten(s, 6, X);
    kms(X, s[6], X + 1);
    kms(X, s[7], XH);
    kms(X + 1, s[7], XH + 1);
    kv2aos(X, l);
    kv2aos(X + 1, l + 64);
    lm_inv(l, iv);
    aos2kv(iv, I);
    aos2kv(iv + 64, I + 1);
}
AI void yrow(const NT &T, const NRec *r, int g, KV *y) {
    int c = g / T.gps, b = g % T.gps;
    kms(&r->LA, BE[c][b], y);
    if (b >= 4 * T.G) {
        KV t;
        b -= 4 * T.G;
        kms(EP + (b & 1), BE[c][T.gps + b / 2], &t);
        ka(y, &t);
    }
}
NI void multm(const NT &T, const NRec *r, V *Z) {
    KV I[2], y;
    static KV t[16];
    LM M;
    betas(T, r, I);
    lmk(I, &M);
    for (int b = 0; b < T.nb; b++) {
        for (int k = 0; k < 16; k++)
            if (16 * b + k < T.NL) {
                yrow(T, r, 16 * b + k, &y);
                lmap(&M, &y, t + k);
            } else
                k0(t + k);
        for (int q = 0; q < 16; q++) {
            V a[16], o[16];
            UN for (int k = 0; k < 16; k++) a[k] = p2l(t[k].p[q]);
            tq8(a, o);
            tq8(a + 8, o + 8);
            UN for (int v = 0; v < 8; v++) {
                V l = p2(o[v], PE, o[8 + v]), h = p2(o[v], PO, o[8 + v]), *z = ZM(Z, 4, b, 8 * q + v);
                z[0] = vx(af(l, DM[0]), af(h, DM[1]));
                z[1] = vx(af(l, DM[2]), af(h, DM[3]));
            }
        }
    }
}
NI void evalq(const NT &T, const NRec *r) {
    pinz(T, r, ZB);
    multm(T, r, ZB);
    static u64 m_[16][64][12];
    static BM mh_[16][32][4];
    u16 X[64];
    for (int q = 0; q < T.t; q += 4) {
        auto m = m_[q / 4];
        auto mh = mh_[q / 4];
        for (int e = 0; e < 4; e++) {
            xb(r->pos[q + e], 64, X);
            for (int j = 0; j < 64; j++) {
                BM a = bm(X[j]);
                m[j][3 * e] = a.b;
                m[j][3 * e + 1] = a.a ^ a.b;
                m[j][3 * e + 2] = a.c ^ a.b;
            }
            xb(r->pos[q + e] >> 6, T.zs / 64, X);
            for (int j = 0; j < T.zs / 64; j++) mh[j][e] = bm(X[j]);
        }
    }
    for (int k = 0; k < 5 * T.nb; k += 2) {
        int n = k < 4 * T.nb ? T.rho : 128, k2 = k + (k + 1 < 5 * T.nb);
        for (int c = 0; c < n; c += 64)
            for (int q = 0; q < T.t; q += 4) {
                auto m = m_[q / 4];
                auto mh = mh_[q / 4];
                V l[8], g[8];
                UN for (int e = 0; e < 8; e++) l[e] = g[e] = ZV;
                const V *z = ZM(ZB, 0, k, c), *y = ZM(ZB, 0, k2, c);
                for (int j = 0, J = n - c < 64 ? n - c : 64; j < J; j++) {
                    V a = z[2 * j], b = z[2 * j + 1], c = vx(a, b), d = y[2 * j], f = y[2 * j + 1], h = vx(d, f);
                    UN for (int e = 0; e < 4; e++) {
                        V u = _mm512_set1_epi64(m[j][3 * e]), v = _mm512_set1_epi64(m[j][3 * e + 1]), s = GA(c, u),
                          t = GA(h, u);
                        l[e] = vx3(l[e], s, GA(a, v));
                        l[4 + e] = vx3(l[4 + e], t, GA(d, v));
                        v = _mm512_set1_epi64(m[j][3 * e + 2]);
                        g[e] = vx3(g[e], s, GA(b, v));
                        g[4 + e] = vx3(g[4 + e], t, GA(f, v));
                    }
                }
                UN for (int e = 0; e < 8; e++) if (e < 4 || k2 > k) {
                    int x = e < 4 ? k : k2;
                    V *o = OB[q + (e & 3)][x % T.nb].p + x / T.nb * 2;
                    if (c)
                        bma(l[e], g[e], mh[c / 64][e & 3], o[0], o[1]);
                    else
                        o[0] = l[e], o[1] = g[e];
                }
            }
    }
} // planes 10.. of OB stay zero
AI void xq(int x, KV *o, u16 *xh, int n = 32) {
    alignas(64) u16 xl[64];
    xb(x, 64, xl);
    xb(x >> 6, n, xh);
    k0(o);
    o->p[0] = p2(VL(xl), PE, VL(xl + 32));
    o->p[1] = p2(VL(xl), PO, VL(xl + 32));
}
// XQ(q)[i] = lq_q X_(64i+z)(x_q), i<4; Om[e] = sum_q lq_q X_(64e+z)(x_q)
static struct {
    KV k[4];
    V pad;
} XQ_[64];
#define XQ(q) XQ_[q].k
template <int J> NI void omk(int t, const u64 (*m)[8], KV *Om) {
    for (int p = 0; p < 64; p += 2) {
        V a[2 * J];
        UN for (int j = 0; j < 2 * J; j++) a[j] = ZV;
        for (int q = 0; q < t; q++) {
            V u = XQ(q)->p[p], v = XQ(q)->p[p + 1];
            UN for (int j = 0; j < J; j++) {
                V c = _mm512_set1_epi64(m[q][j]);
                a[2 * j] = vx(a[2 * j], GA(u, c));
                a[2 * j + 1] = vx(a[2 * j + 1], GA(v, c));
            }
        }
        UN for (int j = 0; j < 2 * J; j++) Om[4 * (j >> 1)].p[p + (j & 1)] = a[j];
    }
}
NI void omega(const NT &T, const NRec *r, const K *lq, int ne, KV *Om) {
    static V x[128], y[128], h[32];
    V s[13][2];
    for (int i = 0; i < 13; i++) {
        alignas(64) u16 w[64];
        for (int q = 0; q < 64; q++) w[q] = WB[r->pos[q] >> i];
        s[i][0] = p2(VL(w), PE, VL(w + 32));
        s[i][1] = p2(VL(w), PO, VL(w + 32));
    }
    x[0] = h[0] = _mm512_set1_epi8(1);
    x[1] = ZV;
    for (int i = 0; i < 6; i++)
        for (int j = 0; j < 1 << i; j++) mul<2>(x + 2 * j, s[i], x + 2 * (j + (1 << i)));
    for (int i = 0; i < 5; i++)
        for (int j = 0; j < 1 << i; j++) h[j + (1 << i)] = gm(h[j], s[8 + i][0]);
    t64(x, 2, y, 2);
    t64(x + 1, 2, y + 1, 2);
    for (int q = 0; q < T.t; q++) {
        KV *o = XQ(q);
        BM a = bm(WB[r->pos[q] >> 6]), b = bm(WB[r->pos[q] >> 7]);
        for (int p = 0; p < 16; p += 2) {
            V l = ZV, g = ZV, c = ZV, d = ZV;
            bma(y[2 * q], y[2 * q + 1], bm(((u16 *)(lq + q))[p / 2]), l, g);
            bma(l, g, a, c, d);
            o[0].p[p] = l;
            o[0].p[p + 1] = g;
            o[1].p[p] = c;
            o[1].p[p + 1] = d;
            V e = ZV, f = ZV;
            bma(l, g, b, e, f);
            o[2].p[p] = e;
            o[2].p[p + 1] = f;
            e = f = ZV;
            bma(c, d, b, e, f);
            o[3].p[p] = e;
            o[3].p[p + 1] = f;
        }
    }
    alignas(64) static u64 m[64][8];
    for (int c = 0; 4 * c < ne; c += 8, Om += 32) {
        for (int q = 0; q < T.t; q++)
            for (int j = 0; j < 8; j++) m[q][j] = MM[((u8 *)(h + c + j))[q]];
        int J = (ne + 3) / 4 - c;
        if (J > 7)
            omk<8>(T.t, m, Om);
        else if (J > 3)
            omk<7>(T.t, m, Om);
        else
            omk<3>(T.t, m, Om);
    }
}
static void put(const KV *x, K s, int n, K *o) {
    SE e;
    sex(s, &e);
    for (int i = 0; i < n; i += 64) {
        KV t;
        kse(x + i / 64, &e, &t);
        kv2aos(&t, o + i);
    }
} // writes whole chunks
#define LAc(k) SC(c, sLA + 5 * s + k)
void NT::weights(Sink &S, const Rec *r_) {
    auto *r = (const NRec *)r_;
    NT &T = *this;
    const C2 *c = S.c;
    static K W[16512], W2[8256];
    static KV X[32], Om[128], Cq[32];
    KV t, u;
    const short *m = S.L->m;
    int g = S.L->G, RK = (cb + g - 1) / g;
    for (int i = 0; i < 8; i++) S.tail(w[i]);
    {
        SinkV *Z = (SinkV *)&S;
        if (!S.v)
            bw(S, r);
        else {
            if (!Z->bc) {
                K a = Z->A, y = S.Y;
                bw(S, r);
                Z->bA = kx(a, Z->A);
                Z->bY = kx(y, S.Y);
                Z->bc = 1;
            } else
                Z->A = kx(Z->A, Z->bA), S.Y = kx(S.Y, Z->bY);
            k0(&t);
            k0(&u);
            for (int i = 0; i < 11; i++) {
                V x = VL(i < 8 ? r->d[i] : i < 9 ? r->wr : r->nr[i - 9]);
                kv8(Z->rw_ + i, p2(x, PO, ZV), &t);
                kv8(Z->rw_ + i, p2(x, PE, ZV), &u);
            }
            muly<2>(&t, X);
            ka(&u, X);
            S.Y = kx(S.Y, hs(&u));
        }
    }
#define RH(x) sm(S.wa[(x) & 63], S.wb[(x) >> 6])
#define LB1 SC(c, sLA + 10 + s)
    if (wc.L < 128 * cb)
        for (int q = 1; q <= T.t; q++) S.fix(m[q * cb - 1], 0, (wc.L & 127) / 2, 64, 0);
    memset(W, 0, 2048);
    for (int k = 0; k < 4; k++) {
        W[8 + k] = SC(c, sLP + k);
        for (int s = 0; s < f; s++) W[4 * s + k] = sm(LAc(0), r->lp[k]);
    }
    S.word(w[0], W, SB / 2);
    K lq[64];
    kv2aos(&c->lq, lq);
    int ne = (std::max(ng, NZ) + 63) / 64, np = 8;
    auto dt = dots8;
    omega(T, r, lq, ne, Om);
    SinkV *Z = (SinkV *)&S;
    if (!S.v) {
        evalq(T, r);
        for (int q = 0; q < T.t; q++) {
            put(OB[q] + cb, lq[q], 64 * (nb - cb), W);
            SE e;
            sex(lq[q], &e);
            for (int b = 0; b < cb; b++) {
                kse(OB[q] + b, &e, &t);
                S.vec(m[q * cb + b], 0, &t, b < cb - 1 ? W + 4 * b : 0);
            }
        }
    } else {
        RC_ *rc = r->rc;
        V *pu0 = PU;
        if (rc) PU = rc->pu;
        int hit = rc && rc->ok;
        if (!hit) pinx(T, r);
        static KV I[2], vm[18], vx_[18], om, tk, sg_[3][4], tu[3][2], bt[24];
        LM M;
        for (int e = 0; e < jc; e++) {
            dt(PU + (cb * jc + e) * np, np * jc, Z->ts, 64, vm[e].p);
            dt(PU + ((cb + 64) * jc + e) * np, np * jc, Z->ts + 64, 4, vx_[e].p);
        }
        if (hit)
            I[0] = rc->I[0], I[1] = rc->I[1];
        else {
            betas(T, r, I);
            lmk(I, &M);
            if (rc) rc->I[0] = I[0], rc->I[1] = I[1];
        }
        for (int a = 0; a < 64; a++) W[a] = kb16(Z->TI[MS - 4 + (a >> 4)], DU[a & 15]);
        aos2kv(W, &t);
        muly<16>(&t, &om);
        for (int k = 0; k < 64; k++) W[k] = Z->TB[4 * (k & 15) + 3];
        aos2kv(W, &tk);
        if (hit)
            t = rc->la;
        else {
            lmap(&M, &r->LA, &t);
            if (rc) rc->la = t;
        }
        for (int h = 0; h < 3; h++) {
            k0(X);
            k0(X + 1);
            bsum(h ? I + h - 1 : &t, &om, X);
            ev256(X, sg_[h]);
        }
        int nk = (NL + 63) / 64;
        if (hit) {
            memcpy((void *)bt, rc->bt, 1024 * (nk + 1));
            I[0] = rc->J[0];
            I[1] = rc->J[1];
        } else {
            for (int s = 0; s < f; s++) {
                memcpy(W + s * gps, BE[s], 16 * gps);
                memcpy(W + 64 * nk + s * T.W, BE[s] + gps, 16 * T.W);
            }
            for (int e = 0; e <= nk; e++) {
                aos2kv(W + 64 * e, &t);
                lmap(&M, &t, bt + e);
            }
            lmap(&M, XH, I);
            lmap(&M, XH + 1, I + 1);
            if (rc) {
                memcpy((void *)rc->bt, bt, 1024 * (nk + 1));
                rc->J[0] = I[0];
                rc->J[1] = I[1];
                rc->ok = 1;
            }
        }
        for (int k = 0; k < RK; k++) {
            K mb[128] = {};
            static SE se[72];
            for (int b = 0; b < cb; b++) {
                mb[b] = kx(b / g == k ? Z->LB[4 * (b % g)] : K0,
                           b && (b - 1) / g == k ? Z->lbt[4 * ((b - 1) % g) + 3] : K0);
                sex(mb[b], se + b);
            }
            for (int e = 0; e < jc || e < 2; e++) dots(XQ(0)[e].p, 65, Z->le + T.t * k, 1, T.t, Cq[e].p);
            KV ac, mv[2];
            k0(&ac);
            for (int e = 0; e < jc; e++) {
                dt(PU + np * e, np * jc, se, cb - 1, u.p);
                km(&u, vx_ + e, X);
                dt(PU + ((cb - 1) * jc + e) * np, 0, se + cb - 1, 1, t.p);
                ka(&u, &t);
                kma(&u, vm + e, X);
                kmz(Cq + e, rho >= 64 * e + 64 ? ~0ULL : (1ULL << (rho & 63)) - 1, &t);
                kma(X, &t, &ac);
            }
            load(mb, 128, mv);
            for (int e = 0; 4 * e < cb; e++) {
                kpz(mv + e / 16, ~0ULL, _mm512_add_epi8(SA_[0], _mm512_set1_epi8(4 * e)), &u);
                km(&u, &tk, &t);
                kv2aos(&t, W + 64 * e);
            }
            put(mv, Z->TB[67], cb, W + 16 * cb);
            memset(W + NL, 0, 1024);
            memset((void *)tu, 0, sizeof tu);
            for (int e = 0; e < nk; e++) {
                aos2kv(W + 64 * e, &t);
                bsum(bt + e, &t, tu[0]);
            }
            for (int h = 0; h < 2; h++) {
                for (int i = 0; i < 64; i++) {
                    int y = i / T.W * gps + 4 * G + 2 * (i % T.W) + h;
                    mb[i] = i < f * T.W ? W[y] : K0;
                }
                aos2kv(mb, &t);
                bsum(bt + nk, &t, tu[1 + h]);
            }
            for (int h = 0; h < 3; h++) {
                ev256(tu[h], X + 4);
                for (int e = 0; e < 4; e++)
                    if (h)
                        kma(X + 4 + e, sg_[h] + e, X + e);
                    else
                        km(X + 4 + e, sg_[0] + e, X + e);
            }
            for (int e = 0; e < 4; e++) kv2aos(X + e, W2 + 64 * e);
            k4n(W2, 8, 0, 1);
            load(W2, 256, X);
            lmk(Cq, &M);
            lmap(&M, I, Cq + 2);
            lmap(&M, I + 1, Cq + 3);
            dotv(X, Cq, 4, &t);
            ka(&ac, &t);
            Z->A = kx(Z->A, hs(&ac));
        }
        PU = pu0;
    }
#define ZT(n) memset(W + (n), 0, 1024)
    KV mz;
    if (S.v) {
        static SE se[28];
        K a[64] = {};
        for (int e = 0; e < 28; e++) a[e] = Z->mu[m[w[7].c0 + e]];
        aos2kv(a, &mz);
        for (int e = 0; e < 28; e++) sex(a[e], se + e);
        dots(Om->p, 16, se, 1, 28, t.p);
        muly<16>(&t, &u);
        ka(&Z->a1, &u);
        int B = w[1].B, E = nex(w[1]), k = (B + 3) / 4;
        kmz(Om + ng / 64, (1ULL << (ng & 63)) - 1, Om + ng / 64);
        memset(W, 0, 4096);
        for (int b = 0; b < B; b++) W[64 + b] = Z->mu[m[w[1].c0 + b]];
        for (int e = 0; e < k; e++) {
            if (!(e & 15)) aos2kv(W + 64 + 4 * e, &u);
            kpz(&u, ~0ULL, _mm512_add_epi8(SA_[0], _mm512_set1_epi8(4 * e)), X + e);
        }
        dotv(Om, X, k, &t);
        ka(&Z->a4, &t);
        for (int e = B / 4; 64 * e < 16 * B + E; e++) {
            aos2kv(W + 64 + 64 * e - 16 * B, &u);
            kma(&u, Om + e, &Z->ax);
        }
    } else {
        for (int e = 0; e < ne; e++) kv2aos(Om + e, W + 64 * e);
        ZT(ng);
        S.word(w[1], W);
    }
    K lt = SC(c, sLT), hw[64];
    put(&c->uz, sm(lt, S.wb[57]), 64, hw);
    if (!S.v) {
        for (int e = 0; e < 28; e++) muly<16>(Om + e, X + e);
        static SE se[16];
        K q[11];
        for (int i = 0; i < 16; i++) {
            sks(r->th[i + 4 & 15], q, 11);
            xgen(q, 1, Om + i);
            xhi(q + 6, 28, hw[i + 4], W2 + 32 * i);
        }
        for (int e = 0; e < 28; e++) {
            for (int i = 0; i < 16; i++) sex(W2[32 * i + e], se + i);
            dots(Om->p, 16, se, 1, 16, t.p);
            ka(X + e, &t);
        }
        for (int e = 0; e < 28; e++) kv2aos(X + e, W + 64 * e);
        S.word(w[7], W);
    }
    if (S.v) {
        for (int i = 0; i < 64; i++) W[i] = r->th[i & 15], W2[i] = hw[4 + (i - 4 & 15)];
        aos2kv(W, &t);
        aos2kv(W2, &u);
        kms(&u, Z->TB[63], Om + 1);
        for (int i = 0; i < 11; i++) {
            if (i < 6) {
                kb(Z->TI[MS - 1 - (1 << i)], &u);
                ka(&u, &t);
            } else if (i < 8) {
                u64 s = i & 1 ? ~0ULL << 32 : 0xffff0000ffff0000ULL;
                kmz(&t, s, &u);
                u.p[0] = vx(u.p[0], bits(~s));
            }
            if (i < 8) {
                km(Om + 1, &u, Om);
                Om[1] = Om[0];
            } else
                for (int e = 0; e < 1 << (i - 8) && e + (1 << (i - 8)) < 7; e++)
                    km(Om + e, &t, Om + e + (1 << (i - 8)));
            if (i < 10) kma(&t, &t, &t);
        }
        for (int e = 0; e < 7; e++) kpz(&mz, ~0ULL, SA_[0] + _mm512_set1_epi8(4 * e), X + e);
        Z->A = kx(Z->A, dotk(X, Om, 7));
    }
    if (S.v) {
        static K h[5][64];
        K q[11], lw = SC(c, sLW);
        const KV *lo[5] = {X, &c->uz, &r->uu, EP, EP + 1};
        auto sub_ = [&](int e, int n, K a) {
            xhi(q + 6, n / 64 + 1, a, h[0]);
            kms(X, h[0][n / 64], &t);
            memset(h[0] + n / 64, 0, 256);
            Z->tens(e, n / 64, 1, h, lo);
            Z->dense(e + (n & ~63), n & 63, &t);
        };
        sks(r->r1, q, 9);
        xgen(q, 1, X);
        Z->wbeg(w[2]);
        for (int s = 0; s < f; s++) {
            sub_(Q2 * s, 316, LAc(2));
            Z->wend(Q2 * s);
            Z->one(Q2 * s + 63, LAc(0));
            KV q2[2];
            K y2[2];
            qw(S, r, s, q2, y2);
            Z->dense(Q2 * s + 316, 64, q2);
            Z->dense(Q2 * s + 380, 64, q2 + 1);
            Z->wend(Q2 * s + 316);
            Z->one(Q2 * s + 444, y2[0]);
            Z->one(Q2 * s + 445, y2[1]);
        }
        sks(r->r2, q, 10);
        xgen(q, 1, X);
        Z->wbeg(w[3]);
        for (int s = 0; s < f; s++) {
            sub_(N2 * s, N2, LAc(3));
            kb(LAc(2), &u);
            for (int e = 0; e < m2; e += 64) {
                k0(&t);
                kv8(&u, sg[e / 64], &t);
                Z->dense(N2 * s + e, 64, &t);
            }
            Z->wend(N2 * s);
        }
        xall(r->r3, 1, X);
        kms(X, lw, &t);
        jw(S, &t);
        Z->wbeg(w[5]);
        Z->dense(0, 5 * f - 3, &t);
        Z->wend(0);
        Z->ws[1] = K0;
        for (int s = 0; s < f; s++) Z->ws[1] = kx(Z->ws[1], sm(LAc(4), Z->TP[144 + s]));
        q[0] = r->t;
        for (int i = 1; i < 9; i++) q[i] = sm(q[i - 1], q[i - 1]);
        xgen(q, 4, X);
        Z->wbeg(w[4]);
        for (int s = 0; s < f; s++) {
            int e = (2 * MS - 1) * s;
            sub_(e, 2 * MS - 1, LAc(4));
            Z->wend(e);
            Z->one(e + MS - 1, LAc(3));
        }
        K y = kget(X + P1_ / 64, P1_ & 63);
        kmz(X + P1_ / 64, (1ULL << (P1_ & 63)) - 1, X + P1_ / 64);
        K d = dotk(X, Z->TK_, P1_ / 64 + 1);
        Z->ws[0] = sm(lw, d);
        S.Y = kx(S.Y, sm(lw, y));
        sks(r->th[0], q, 11);
        xgen(q, 1, X);
        xhi(q + 6, 26, SC(c, sL4), h[0]);
        kpz(&c->wb, ~0ULL, ROT[32], X + 2);
        Z->wbeg(w[6]);
        put(X + 2, lt, 64, h[1]);
        put(&r->uh, lw, 64, h[2]);
        for (int l = 0; l < 32; l++) h[3 + (l & 1)][l] = h[2][32 + l];
        kms(X, h[0][25], &t);
        kms(&c->uz, h[1][25], &u);
        kmz(&u, MC25, &u);
        ka(&t, &u);
        for (int k = 0; k < NR; k++)
            if (!k || knz(r->ud + k)) {
                kms(r->ud + k, lw, &u);
                if (!k) ka(&u, &t);
                Z->dense(64 * RL[k], k ? 64 : KK - 1600, &u);
            }
        memset(h[0] + 25, 0, 160);
        memset(h[1] + 25, 0, 160);
        Z->tens(0, 25, 5, h, lo);
        Z->wend(0);
        return;
    }
    uvx(r);
    xall(r->r1, 5, X);
    for (int s = 0; s < f; s++) {
        K *o = W + Q2 * s;
        put(X, LAc(2), 316, o);
        o[63] = kx(o[63], LAc(0));
        KV q2[2];
        qw(S, r, s, q2, o + 444);
        kv2aos(q2, o + 316);
        kv2aos(q2 + 1, o + 380);
    }
    ZT(Q2 * f);
    S.word(w[2], W);
    xall(r->r2, (N2 + 63) / 64, X);
    for (int s = 0; s < f; s++)
        for (int e = 0; e < N2; e += 64) {
            kms(X + e / 64, LAc(3), &t);
            if (e < 128) {
                kb(LAc(2), &u);
                kv8(&u, sg[e / 64], &t);
            }
            kv2aos(&t, W + N2 * s + e);
        }
    ZT(N2 * f);
    S.word(w[3], W);
    pws(r->t, 7, X);
    for (int s = 0; s < f; s++) {
        K *o = W + (2 * MS - 1) * s;
        put(X, LAc(4), 2 * MS - 1, o);
        o[MS - 1] = kx(o[MS - 1], LAc(3));
    }
    K lw = SC(c, sLW), *o = W + (2 * MS - 1) * f;
    put(X, lw, P1_ + 1, o);
    memcpy(S.wd[0], o, 16 * P1_);
    S.Y = kx(S.Y, o[P1_]);
    ZT((2 * MS - 1) * f);
    S.word(w[4], W);
    xall(r->r3, 1, X);
    kms(X, lw, &t);
    jw(S, &t);
    for (int s = 0; s < f; s++) S.wd[1][144 + s] = LAc(4);
    kv2aos(&t, W);
    ZT(5 * f - 3);
    S.word(w[5], W);
    xall(r->th[0], 26, X);
    static SE se[3];
    sex(SC(c, sL4), se);
    sex(lw, se + 1);
    kms(&c->uz, lt, Om + 2);
    for (int e = 0; e < 26; e++) {
        Om[0] = X[e];
        Om[1] = r->Uv[e];
        if (e == 25) kmz(Om + 2, MC25, Om + 2);
        sex(S.wb[32 + e], se + 2);
        dots(Om->p, 16, se, 1, 3, t.p);
        kv2aos(&t, W + 64 * e);
    }
    ZT(KK);
    S.word(w[6], W);
}
// ---- weights of the path, pointer and tie equations
#define TAU5 tau(8) // quadratic extension K[Y]/(Y^2 + tau_8 Y + 1)
void NT::qw(Sink &S, const NRec *r, int s, KV *q, K *y) {
    const C2 *c = S.c;
    KV t;
    K w = RH(S.L->m[xw_]); // y0 = a0 Q0 + a1 Q1; y1 = a1 Q0 + (a0 + tau a1) Q1
    kms(&r->LA, sm(r->n0, LAc(2)), q);
    kms(&r->LA, sm(r->n1, LAc(2)), q + 1);
    kms(&r->a1, LAc(1), &t);
    ka(q, &t);
    kms(&r->a1b, LB1, &t);
    ka(q, &t);
    kms(&r->a1b, kx(LAc(1), sm(LB1, TAU5)), &t);
    ka(q + 1, &t);
    kms(&r->a1, LB1, &t);
    ka(q + 1, &t);
    y[0] = kx(LAc(1), sm(w, SC(c, sLX)));
    y[1] = kx(LB1, sm(w, SC(c, sLX + 1)));
}
void NT::jw(Sink &S, KV *t) {
    const C2 *c = S.c;
    KV X, u;
    u16 xh[32];
    K l1 = SC(c, sLT + 1);
    for (int s = 0; s < f; s++) {
        xq(s, &X, xh);
        kb(sm(sm(l1, S.wb[33]), kget(&c->uz, s)), &u);
        kv8(&u, X.p[0], t);
    }
    kmz(t, (1ULL << (4 * f - 3)) - 1, t);
    for (int s = 0; s < f; s++)
        kset(t, 4 * f - 3 + s, kx(sm(sm(l1, S.wb[32]), kget(&c->uz, s)), sm(RH(S.L->m[xn + LGW * s]), SC(c, sLX))));
}
void NT::bw(Sink &S, const NRec *r) {
    const C2 *c = S.c;
    const short *m = S.L->m;
    K lb = SC(c, sLB);
    int pb = m[cw + SB / 2 + 1], np_ = 0;
    auto path = [&](int x0, int n, int src, const u8 *root) {
        for (int d = 0; d < n; d++) {
            int x = m[x0 + d];
            K s = RH(x);
            S.hv(x, 0, 2, s, sLX);
            if (d || src >= 0) S.hv(d ? m[x0 + d - 1] : src, 1, 0, s, sLX);
        }
        S.fix(m[x0 + n - 1], 1, 0, 32, S.v ? 0 : root);
        if (S.v) {
            KV t;
            kms(c->UF + 1, RH(m[x0 + n - 1]), &t);
            kmz(&t, 0xffffffff, ((SinkV *)&S)->rw_ + np_++);
        }
    };
    for (int i = 0; i < 8; i++) {
        path(nc0 + dt * i, dt, m[w[i].c0 + w[i].B - 1], r->d[i]);
        for (int d = 0; d < dt; d++) {
            int x = m[nc0 + dt * i + d];
            K s = sm(RH(x), lb);
            S.sel(x, s);
            if (d < LGN)
                S.sel(m[xw_ + d], s);
            else if (r->hb[i] >> (d - LGN) & 1)
                S.Y = kx(S.Y, s);
        }
    }
    path(xw_, LGN, -1, r->wr);
    KV t;
    k0(&t);
    for (int s = 0; s < f; s++) {
        path(xn + LGW * s, LGW, -1, r->nr[s]);
        K l = SC(c, sLB + 1 + s);
        for (int d = 0; d < LGW; d++) S.sel(m[xn + LGW * s + d], sm(l, k64(1ULL << d)));
        kset(&t, 32 + s, l);
    }
    S.vec(pb, 0, &t, 0);
    S.fix(pb, 0, 32 + f, 64, 0);
    kms(c->UF, RH(m[xp]), &t);
    S.vec(m[xp], 0, &t, 0);
    S.vec(m[cw + SB / 2], 0, &t, 0);
    S.msk();
    int x = m[nc - 1];
    KV u;
    k0(&t);
    k0(&u);
    for (int d = 0; d < LGN; d++) S.sel(m[xw_ + d], sm(SC(c, sLR), k64(1ULL << d)));
    kset(&t, 0, SC(c, sLR));
    for (int s = 0; s < f; s++) kset(&t, 1 + s, SC(c, sLR + 1 + s)), kset(&u, 32 + s, SC(c, sLR + 1 + s));
    S.vec(x, 0, &t, 0);
    S.vec(pb, 0, &u, 0);
    S.fix(x, 0, 1 + f, 64, 0);
} // pointer call
// pseudo-row: z_c ends a chain of nc calls over local data
struct LF : Ty {
    Rec r;
    LF(int n) {
        cls = 0;
        nc = n;
        r = {this};
    }
    void layout(Lay *L) {
        for (int i = 0; i < nc; i++) {
            L->m[i] = i;
            L->mf[i] = 3;
            if (i < nc - 1) L->dst[i] = i + 1, L->half[i] = 0;
        }
    }
    void links(const Rec *, Lay *) {}
    void weights(Sink &S, const Rec *) {
        S.hv(nc - 1, 1, 0, K1, sLP);
        S.msk();
    }
    int check(const Rec *, Body *) { return 0; }
};
