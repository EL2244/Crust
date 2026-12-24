// The front ends. Sumchecks over entries bind the low bit first, and those over slots the high bit first.
#include "params.h"
#include "field8.h"
#ifndef LONG
#include "outer.h"
#endif
#include "block.h"
#include "front.h"
#define BF _mm512_broadcast_i32x4
enum { NCP = 64 * CH, AS = 136 * NCP + 64, OS = 200 * NCP, X_FIX = 0, X_IN, X_COPY, X_OUT, X_ONE, X_MASK, NX_ };
const Package *pk;
int fr_n, fr_real, fr_small, fr_drop, fr_false = -1, fr_helper, fr_lie = -1, fr_mend = -1, fr_shift, fr_swap,
                                      (*fr_skip)(const Fix *);
static F err;
u32 *fr_aim;
u8 *fr_lucky;
V *fr_in, *fr_out;
double fr_tm[12];
size_t fr_sz[4];
static int LN, n, cuts, eo[NTY + 1], go[NTY + 1], NE, NEP, LE, LG_, nrf;
static void **H;
static Place *PL;
static u8 *REC, *AB, *OB, salt[32], (*eta)[32];
static F XP[128], *W, *D_, *Sin, *Sout, *Uin, *Uout, *UA, *EQ, *AV, *RM, rcl[24];
static u64 (*AT)[8];
static F (*GR)[12];
static double t0_;
static void lap(int i) {
    double t = now();
    fr_tm[i] += t - t0_;
    t0_ = t;
}
F k_mul(F a, F b) { return fm(a, b); }
void k_scale(const F *x, F c, int n, F *o) {
    V a = BF(c), b = BF(fm(c, _mm_set_epi64x(1, 0))), r = _mm512_set1_epi64(0x87);
    for (int i = 0; i < n; i += 4) {
        V d = VL(x + i), l = vx(CL(d, a, 0), CL(d, b, 1)), h = vx(CL(d, a, 0x10), CL(d, b, 0x11));
        VS(o + i, vx3(l, _mm512_bslli_epi128(h, 8), CL(h, r, 1)));
    }
}
void k_powers(F x, int n, F *o) {
    o[0] = F1;
    o[1] = x;
    o[2] = fs(x);
    o[3] = fm(x, o[2]);
    x = fs(o[2]);
    for (int k = 4; k < n; k *= 2, x = fs(x)) k_scale(o, x, 2 * k < n ? k : n - k, o + k);
}
void *fr_handle(int i) { return H[i]; }
static void eqh(const F *r, int k, F *o) {
    o[0] = F1;
    for (int t = 0; t < k; t++)
        for (long i = (1L << t) - 1; i >= 0; i--) {
            F x = fm(o[i], r[t]);
            o[2 * i] = fx(o[i], x);
            o[2 * i + 1] = x;
        }
} // r[0] is the high bit
static void eql(const F *r, int k, F *o) {
    o[0] = F1;
    for (int t = 0; t < k; t++)
        for (long i = 0; i < 1L << t; i++) {
            F x = fm(o[i], r[t]);
            o[i + (1L << t)] = x;
            o[i] = fx(o[i], x);
        }
}
static int lg(long x) {
    int k = 0;
    while (1L << k < x) k++;
    return k;
}
AI F ld(const u8 *p, int k) {
    F x = F0;
    memcpy(&x, p, k);
    return x;
}
AI F dot4(const F *m, const u8 *p) { return vh(vm(VL(m), VL(p))); }
void fr_init(int set, const u8 *table, int ln, int c, int prover) {
    LN = ln;
    n = fr_n = 1 << ln;
    cuts = c;
    if (ln < 4) abort();
    f_init();
    kb_init(ln);
    F col[128], iv[128], im[128], y[4], a = IO[0x21];
    static LM q;
    for (int i = 0; i < 128; i++) XP[i] = uf((u128)1 << i), col[i] = fx(fs(XP[i]), XP[i]);
    for (int k = 0, ok = 0; !ok; k++) col[0] = XP[k], ok = lm_inv(col, iv);
    lm_make(&q, iv);
    for (int i = 0; i < 4; i++) {
        F s = finv(fs(a)), z = lm_ap(&q, s);
        if (!fe(fx(fs(z), z), s)) abort();
        a = y[i] = fm(a, z);
    } // y^2 = a y + 1
    for (int i = 0; i < 128; i++) {
        im[i] = IO[1 << i % 8];
        for (int k = 0; k < 4; k++)
            if (i >> (3 + k) & 1) im[i] = fm(im[i], y[k]);
    }
    if (!lm_inv(im, iv)) abort();
    pk = pk_init(set, table, im, iv);
    if ((pk->calls + 63) / 64 != CH) {
        printf("calls %d\n", pk->calls);
        exit(1);
    }
    for (int k = 0; k < NTY; k++) eo[k + 1] = eo[k] + pk->ne[k], go[k + 1] = go[k] + pk->ng[k];
    NE = cuts ? eo[NTY] + NX_ : pk->ne[0];
    NEP = (NE + 15) & ~15;
    LE = lg(NE);
    LG_ = lg(go[NTY]);
    for (int i = 0; i < pk->nfix; i++) nrf += pk->fix[i].rec >= 0;
    H = calloc(n, 8);
    PL = calloc(n, sizeof *PL);
    REC = big((size_t)n * pk->nrec);
    eta = big(64L * n);
    AT = big(64L * n);
    AV = big(16L * n);
    RM = big(16L * n);
    EQ = big(16L << (LE > LN ? LE : LN));
    size_t s = 25600L * NCP;
    Uin = big(s + 4096);
    Uout = big(s + 4096);
    UA = big(s);
    if (prover) {
        fr_in = big(200L * n * NCP + 65536);
        fr_out = big(200L * n * NCP + 65536);
        Sin = big(s);
        Sout = big(s);
        GR = big(192L * n);
        W = big(16L * n * NEP);
        D_ = big(16L * n * NEP);
        AB = big(8L * AS);
        OB = big(8L * OS);
        V z[25] = {0};
        kp8(z, HR);
        for (long g = 0; g < n / 8; g++)
            for (int c = pk->calls; c < NCP; c++) memcpy(fr_out + (g * NCP + c) * 25, z, 1600);
    } else
        W = big(16L * NEP + 4096);
}
static int derive(int i, const u8 *rec, int prover) {
    if (!H[i]) H[i] = pk_new();
    memcpy(REC + (size_t)i * pk->nrec, rec, pk->nrec);
    return pk_derive(H[i], rec, PL + i, prover);
}
#define LN_(T, i, c) ((u64 *)(T + (((long)(i) >> 3) * NCP + (c)) * 25) + ((i) & 7))
// slots come in order; each eight are written together, with their outputs
static u64 IB[8][NCP * 25 + 8];
static int held = -1;
static void flush() {
    if (held < 0) return;
    V *p = fr_in + (long)(held >> 3) * NCP * 25, *o = fr_out + (p - fr_in);
    for (int c = 0; c < pk->calls; c++, p += 25, o += 25) {
        V a[32];
        for (int h = 0; h < 32; h += 8) {
            for (int j = 0; j < 8; j++) a[h + j] = VL(IB[j] + 25 * c + h);
            t8(a + h);
        }
        for (int l = 0; l < 25; l++) _mm512_stream_si512(p + l, a[l]);
        kp8(a, HR);
        for (int l = 0; l < 25; l++) _mm512_stream_si512(o + l, a[l]);
    }
    _mm_sfence();
    held = -1;
}
int fr_admit(int i, const u8 *rec, const u8 *body) {
    t0_ = now();
    if (!derive(i, rec, 1)) return -1;
    lap(0);
    int bad = pk_check(H[i], body, IB[i & 7]);
    held = i;
    if ((i & 7) == 7) flush();
    lap(1);
    return bad;
}
static u64 word(int i, int at) {
    int c = at / 136, l = at % 136 / 8;
    return LN_(fr_in,i,c)[8 * l] ^ (pk->chained[c] ? LN_(fr_out,i,c-1)[8 * l] : 0);
}
static F link(int i, int at, const F *m) {
    u64 x[8];
    for (int l = 0; l < 8; l++) x[l] = word(i, at + 8 * l);
    return dot4(m, (u8 *)x);
}
void fr_seal(int real) {
    t0_ = now();
    fr_real = real;
    flush();
    for (int i = real; i < n; i++) {
        derive(i, REC, 1);
        for (int k = 0; k < 25 * pk->calls; k++)
            LN_(fr_in,i,0)[8 * k] = LN_(fr_in,0,0)[8 * k], LN_(fr_out,i,0)[8 * k] = LN_(fr_out,0,0)[8 * k];
    }
    int c = pk->cp / 136;
    for (int i = 0; i < n; i++) {
        u64 s[25], *p = LN_(fr_in,i,c), *o = LN_(fr_out,i,c);
        for (int l = 0; l < 8; l++) p[8 * l] = i && i < real ? word(i - 1, pk->lk_out + 8 * l) : 0;
        for (int l = 0; l < 25; l++) s[l] = p[8 * l];
        kp(s, HR);
        for (int l = 0; l < 25; l++) o[8 * l] = s[l];
    }
    lap(1);
}
void fr_words(int g, u8 *ab, u8 *ob) {
    for (int c = 0; c < pk->calls; c++) {
        const V *p = fr_in + ((long)g * NCP + c) * 25, *o = fr_out + ((long)g * NCP + c) * 25;
        V a[24], b[8];
        for (int l = 0; l < 17; l++) a[l] = pk->chained[c] ? vx(p[l], o[l - 25]) : p[l];
        memcpy(b, o, 512);
        t8(a);
        t8(a + 8);
        t8(b);
        for (int i = 0; i < 8; i++) {
            u8 *x = ab + (long)i * AS + 136 * c;
            VS(x, a[i]);
            VS(x + 64, a[8 + i]);
            memcpy(x + 128, (u64 *)(a + 16) + i, 8);
            VS(ob + (long)i * OS + 200 * c, b[i]);
        }
    }
}
// ---- views
static Run RU[NTY][256];
static int nru[NTY];
static F (*TB[NTY][256])[256];
static void views(int k, const F *eg) {
    static F(*pool[NTY])[256];
    int u = 0;
    if (!pool[k]) pool[k] = big(4096 * 160);
    Run *r = RU[k];
    nru[k] = pk_views(k, eg, r);
    for (int i = 0; i < nru[k]; i++)
        if (r[i].len > 0) {
            int j = 0;
            while (j < i && (r[j].tab != r[i].tab || r[j].len < r[i].len)) j++;
            if (j < i) {
                TB[k][i] = TB[k][j];
                continue;
            }
            F(*t)[256] = TB[k][i] = pool[k] + u;
            u += r[i].len;
            if (u > 160) abort();
            for (int b = 0; b < r[i].len; b++) {
                t[b][0] = F0;
                for (int x = 1; x < 256; x++) t[b][x] = fx(t[b][x & (x - 1)], r[i].tab[8 * b + __builtin_ctz(x)]);
            }
        }
}
static void eval(int k, const u8 *ab, const u8 *ob, F *v) {
    v[pk->ne[k] - 1] = F1;
    for (int i = 0; i < nru[k]; i++) {
        const Run *r = RU[k] + i;
        const u8 *p = (r->src == ABS ? ab : ob) + r->at;
        F *o = v + r->e, (*t)[256] = TB[k][i];
        if (r->len < 0)
            for (int j = 0; j < r->n; j++, p += r->stride, o += r->es) *o = dot4(r->tab, p);
        else if (r->len == 2 && !r->add)
            for (int j = 0; j < r->n; j++, p += r->stride, o += r->es) *o = fx(t[0][p[0]], t[1][p[1]]);
        else
            for (int j = 0; j < r->n; j++, p += r->stride, o += r->es) {
                F x = r->add ? *o : F0;
                for (int b = 0; b < r->len; b++) x = fx(x, t[b][p[b]]);
                *o = x;
            }
    }
}
// weight w tab[k] on bit k of len bytes
static void addu(int src, int at, int len, F w, const F *tab) {
    V x = BF(w);
    for (int b = 0; b < len; b++, at++) {
        F *u = src == ABS ? UA + at / 136 * 1600 + at % 136 * 8 : (src == OUT_ ? Uout : Uin) + 8 * at;
        VS(u, vx(VL(u), vm(x, VL(tab + 8 * b))));
        VS(u + 4, vx(VL(u + 4), vm(x, VL(tab + 8 * b + 4))));
    }
}
static void add4(int src, int at, F w, const F *m) {
    for (int h = 0; h < 4; h++) addu(src, at + 16 * h, 16, fm(w, m[h]), XP);
}
static F addv(int k, const F *e, F w) {
    for (int i = 0; i < nru[k]; i++) {
        const Run *r = RU[k] + i;
        for (int j = 0; j < r->n; j++) {
            F x = fm(w, e[r->e + r->es * j]);
            if (r->len < 0)
                add4(r->src, r->at + r->stride * j, x, r->tab);
            else
                addu(r->src, r->at + r->stride * j, r->len, x, r->tab);
        }
    }
    return fm(w, e[pk->ne[k] - 1]);
}
static void addf(const Fix *f, F w) {
    addu(f->sa, f->a, f->len, w, XP);
    if (f->b >= 0) addu(f->sb, f->b, f->len, w, XP);
}
static void uzero() {
    size_t s = 25600L * NCP;
    memset(Uin, 0, s);
    memset(Uout, 0, s);
    memset(UA, 0, s);
}
// the fixed constraints under powers of kappa, then the calls, the layers, the opening and the outer proof
static int finish(Tr *t, F v, F ka) {
    F w = F1;
    eqh(rcl, LN, EQ);
    for (int s = 0; s < pk->nfix; s++) {
        const Fix *f = pk->fix + s;
        if (cuts && f->rec >= 0) continue;
        w = fm(w, ka);
        if (fr_skip && fr_skip(f)) continue;
        addf(f, w);
        F c = ld(f->c, f->len);
        if (f->rec >= 0)
            for (int i = 0; i < n; i++) c = fx(c, fm(EQ[i], ld(REC + (size_t)i * pk->nrec + f->rec, f->len)));
        v = fx(v, fm(w, c));
    }
    for (int c = 0; c < pk->calls; c++)
        for (int j = 1600 * c; j < 1600 * c + 1088; j += 4) {
            VS(Uin + j, vx(VL(Uin + j), VL(UA + j)));
            if (pk->chained[c]) VS(Uout + j - 1600, vx(VL(Uout + j - 1600), VL(UA + j)));
        }
    lap(7);
    fr_sz[0] = t->n - kb_sz[0];
    if (!t->ver) sb_fold(fr_in, fr_out, rcl, Sin, Sout);
    lap(8);
    int ok = kb_finish(t, fr_in, rcl, Sin, Sout, Uin, Uout, v);
    lap(9);
    return ok;
}
// ---- quadratic rounds on tables of length m (a multiple of 8, zero beyond the entries)
#define EV(p) _mm512_shuffle_i64x2(VL(p), VL((p) + 4), 0x88)
#define OD(p) _mm512_shuffle_i64x2(VL(p), VL((p) + 4), 0xdd)
static void qmsg(const F *a, const F *d, int m, F *c) {
    A3 p = {ZE, ZE, ZE}, q = p;
#define MAC(c, s, t)                                     \
    {                                                    \
        V s_ = s, t_ = t;                                \
        c.l = vx(c.l, CL(s_, t_, 0));                    \
        c.h = vx(c.h, CL(s_, t_, 0x11));                 \
        c.m = vx3(c.m, CL(s_, t_, 1), CL(s_, t_, 0x10)); \
    }
    for (int i = 0; i < m; i += 8) {
        V a0 = EV(a + i), d0 = EV(d + i);
        MAC(p,a0,d0) MAC(q,vx(a0,OD(a+i)),vx(d0,OD(d+i)))
    }
    c[0] = vh(vred(vx(p.l, _mm512_bslli_epi128(p.m, 8)), vx(p.h, _mm512_bsrli_epi128(p.m, 8))));
    c[1] = vh(vred(vx(q.l, _mm512_bslli_epi128(q.m, 8)), vx(q.h, _mm512_bsrli_epi128(q.m, 8))));
}
static int qfold(F *a, int m, F r) {
    V x = BF(r);
    for (int i = 0; i < m; i += 8) {
        V e = EV(a + i);
        VS(a + i / 2, vx(e, vm(vx(e, OD(a + i)), x)));
    }
    m /= 2;
    if (m & 7) memset(a + m, 0, 64), m += 4;
    return m;
}
// Two rounds from one pass: g[3y+x] sums the products at x, y in 0, 1, infinity; m is a multiple of 16
#define E2(a, b) _mm512_shuffle_i64x2(a, b, 0x88)
#define O2(a, b) _mm512_shuffle_i64x2(a, b, 0xdd)
#define QUAD(p, x)                                                \
    V x##0, x##1, x##2, x##3;                                     \
    {                                                             \
        V e = EV(p), f = EV((p) + 8), o = OD(p), q = OD((p) + 8); \
        x##0 = E2(e, f);                                          \
        x##2 = O2(e, f);                                          \
        x##1 = E2(o, q);                                          \
        x##3 = O2(o, q);                                          \
    }
static void qgrid(const F *a, const F *d, int m, F *g) {
    for (int h = 0; h < 2; h++) {
        A3 c[4];
        for (int j = 0; j < 4; j++) c[j] = (A3){ZE, ZE, ZE};
        for (int i = 0; i < m; i += 16) {
            QUAD(a + i, x) QUAD(d + i, y) if (!h) {
                MAC(c[0],x0,y0) MAC(c[1],x1,y1) MAC(c[2],vx(x0,x1),vx(y0,y1)) MAC(c[3],x2,y2)
            }
            else {
                MAC(c[0],vx(x2,x3),vx(y2,y3)) x0 = vx(x0, x2);
                x1 = vx(x1, x3);
                y0 = vx(y0, y2);
                y1 = vx(y1, y3);
                MAC(c[1],x0,y0) MAC(c[2],x1,y1) MAC(c[3],vx(x0,x1),vx(y0,y1))
            }
        }
        for (int j = 0; j < 4; j++)
            g[h ? 5 + j : j] =
                vh(vred(vx(c[j].l, _mm512_bslli_epi128(c[j].m, 8)), vx(c[j].h, _mm512_bsrli_epi128(c[j].m, 8))));
    }
}
static int qfold2(F *a, int m, F r, F s) {
    V p = BF(r), q = BF(s), u = BF(fm(r, s));
    for (int i = 0; i < m; i += 16) {
        QUAD(a + i, x) A3 c = {x0, ZE, ZE};
        x1 = vx(x1, x0);
        MAC(c,x1,p) MAC(c,vx(x0,x2),q) MAC(c,vx3(x1,x2,x3),u) VS(a + i / 4, vred(vx(c.l, _mm512_bslli_epi128(c.m, 8)),
                                                                                 vx(c.h, _mm512_bsrli_epi128(c.m, 8))));
    }
    m /= 4;
    int z = (m + 15) & ~15;
    memset(a + m, 0, 16 * (z - m));
    return z;
}
AI F at3(const F *g, F r) { return fx(g[0], fm(r, fx(fx(fx(g[0], g[1]), g[2]), fm(r, g[2])))); }
// the tables of type k for slot i go to memory at entry at, and their products to the slot's grid
static void first(int k, int i, int at, F s0, F s1, F s2, int om) {
    static F *w[NTY], *d[NTY];
    int m = pk->ne[k];
    F g[12];
    if (!w[k]) w[k] = big(16 * m), d[k] = big(16 * m);
    pk_weights(k, H[i], s0, s1, s2, om, w[k]);
    eval(k, AB + (long)(i & 7) * AS, OB + (long)(i & 7) * OS, d[k]);
    qgrid(w[k], d[k], m, g);
    for (int j = 0; j < 9; j++) GR[i][j] = at ? fx(GR[i][j], g[j]) : g[j];
    V *x = (V *)(W + (long)i * NEP + at), *y = (V *)(D_ + (long)i * NEP + at);
    for (int j = 0; j < m / 4; j++)
        _mm512_stream_si512(x + j, VL(w[k] + 4 * j)), _mm512_stream_si512(y + j, VL(d[k] + 4 * j));
}
// the message of round k (from 0) for slot i, whose tables have length m; r[-1] and r[-2] are the last challenges.
// Returns the length for the next round
static int qround(int i, int k, int m, const F *r, F *c) {
    F *w = W + (long)i * NEP, *d = D_ + (long)i * NEP, *g = GR[i];
    if (k & 1) {
        c[0] = at3(g, r[-1]);
        c[1] = at3(g + 6, r[-1]);
        return m;
    }
    if (k) qfold2(w, m, r[-2], r[-1]), m = qfold2(d, m, r[-2], r[-1]), qgrid(w, d, m, g);
    c[0] = fx(g[0], g[3]);
    c[1] = fx(g[2], g[5]);
    return m;
}
static F qend(F *a, int k, const F *r) {
    if (k & 1) return fx(a[0], fm(r[-1], fx(a[0], a[1])));
    qfold2(a, 16, r[-2], r[-1]);
    return a[0];
} // after k rounds
AI F qnext(F v, const F *c, F r) { return fx(c[0], fm(r, fx(fx(v, c[1]), fm(r, c[1])))); }
static F cub(F t, const F *m, F x) {
    F m1 = fx(t, fx(m[1], m[2]));
    return fx(m[0], fm(x, fx(m1, fm(x, fx(m[1], fm(x, m[2]))))));
}
// adds (a+a't)(b+b't)(c+c't): its value at 0 and its two top coefficients
AI void cub3(F *m, F a, F a1, F b, F b1, F c, F c1) {
    F p = fm(a, b), q = fm(a1, b1), r = fx(fm(fx(a, a1), fx(b, b1)), fx(p, q));
    m[0] = fx(m[0], fm(p, c));
    m[1] = fx(m[1], fx(fm(q, c), fm(r, c1)));
    m[2] = fx(m[2], fm(q, c1));
}
static void sfold(F *a, int h, F r) {
    for (int i = 0; i < h; i++) a[i] = fx(a[i], fm(r, fx(a[i], a[h + i])));
}
static void snd(Tr *t, F *m, int k, int at) {
    if (!t->ver && fr_lie == at) m[0] = fx(m[0], F1);
    tr_send(t, m, k);
}
static void header(Tr *t) {
    u32 h[4] = {cuts, fr_real, NE, pk->nfix};
    kb_header(t);
    tr_pub(t, h, 16);
    tr_pub(t, pk->id, 32);
}
#ifdef LONG // a back end with no outer table has no cuts
static const u8 *cut_p, *cut_e;
static int cut_run(Tr *t, const u8 *fresh, const u8 *live) { return -1; }
#else
#include "cut.c"
#endif
#define DL(x) x[i], fx(x[i], x[h + i])
#include "whole.c"
size_t fr_prove(const u8 *fresh, u8 *pf, size_t cap) {
    Tr t;
    t0_ = now();
    tr_init(&t, pf, cap, 0);
    if ((cuts ? cut_run(&t, fresh, 0) : whole_run(&t)) < 0 || t.bad) abort();
    free(t.buf - 64);
    return t.n;
}
int fr_verify(int real, const u8 *live, const u8 *const *rec, const u8 *cut, size_t ncut, u8 *pf, size_t len) {
    t0_ = now();
    fr_real = real;
    if (real < 1 || real > n) return -1;
    int open = 0; // the live slots are whole versions, each a range
    for (int i = 0; i < real; i++) {
        if (!live[i]) {
            if (!cuts || (open && !(fr_drop & 2))) return -2;
            continue;
        }
        if (!derive(i, rec[i], 0)) return -3;
        if (PL[i].index != open || (open && !(fr_drop & 130) && memcmp(PL[i].version, PL[i - 1].version, 64)))
            return -2;
        open = open + 1 < PL[i].cells ? open + 1 : 0;
    }
    if (open) return -2;
    if (!cuts)
        for (int i = real; i < n; i++) derive(i, rec[0], 0);
    lap(0);
    Tr t;
    tr_init(&t, pf, len, 1);
    cut_p = cut;
    cut_e = cut + ncut;
    int r = cuts ? cut_run(&t, 0, live) : whole_run(&t);
    free(t.buf - 64);
    return r < 0 ? r : !t.bad && t.n == len && (!cuts || cut_p == cut_e) ? 1 : -9;
}
