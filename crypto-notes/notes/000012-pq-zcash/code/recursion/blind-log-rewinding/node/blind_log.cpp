// blind_log.cpp: clock, rows, tables, blind two-slot node; honest provers; byte flips at the validator. Counts go to
// stdout, times to stderr.
#include "prover_close.h"
#include <sys/mman.h>
#include <sys/wait.h>
#include <pthread.h>
#include <unistd.h>
#include <vector>
#include <array>
static NT *TP_;
static VT *VO;
static LF *LE0;
#define T (*TP_)
enum { MT_ = 400, MJ = 160, BW = 1 << 18 };
struct Tick {
    u8 tr[64];
    u32 nonce;
    u64 wm;
    u8 w[64][32];
};
struct alignas(64) Row {
    NRec r;
    K tab[2][64];
    short adm[64];
    u8 nt[2][128][64], wt[128][64];
};
struct Job {
    int k, j, wk, c[2];
    int len, ok;
    double cpu, adm, st[8];
};
struct alignas(64) Sh {
    pthread_barrier_t b;
    int t, nj;
    Job job[MJ];
    u8 tree[8][1024][64], sd[MT_][8][32], om[64][32];
    u64 wm;
    Tick tk[MT_];
    Row row[MT_];
    u8 body[MJ][BW];
};
static Sh *S_;
static int GB = 16, SKIP = 0, LAZY = 0;
static RC_ *RING;
static u64 rs = 88172645463325252ULL;
static u64 rnd() {
    rs ^= rs << 13;
    rs ^= rs >> 7;
    rs ^= rs << 17;
    return rs;
}
static double cpu() {
    timespec t;
    clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &t);
    return t.tv_sec * 1e3 + 1e-6 * t.tv_nsec;
}
static int setcoin(NRec *r, int i, const u8 *sd) {
    Coin c;
    memset(&c, 0, sizeof c);
    memcpy(c.m, sd, 32);
    c.m[10] = 0xA300;
    alignas(64) K o[16], s[6];
    if (i > 1) cs(&c, o);
    if (i == 0) r->c1 = c;
    if (i == 1) r->c2 = c;
    if (i == 2) {
        r->r1 = o[0];
        r->n0 = o[1];
        r->n1 = o[2];
        sks(o[0], s, 6);
        lag(s, 6, 0, &r->LA);
    }
    if (i == 3) {
        r->r2 = o[0];
        T.lagm(o[0], r->LB);
    }
    if (i == 4) r->t = o[0];
    if (i == 5) r->r3 = o[0];
    if (i == 6) {
        r->th[15] = o[0];
        for (int k = 15; k; k--) r->th[k - 1] = sm(r->th[k], r->th[k]);
        return o[0][1] != 0;
    }
    if (i == 7) {
        for (int k = 1; 16 * k < T.t; k++) cs(&c, o + 4 * k, k + 1);
        for (int q = 0; q < 64; q++) {
            int a = q * T.n / T.t, e = (q + 1) * T.n / T.t;
            r->pos[q] = q < T.t ? a + ((u64)((u32 *)o)[q] * (e - a) >> 32) : 0;
        }
    }
    return 1;
}
static C2 CC[2];
static KV A2[2][2][8];
static void bexpand(NRec *r) {
    cx(&r->c2, CC, sizeof *CC);
    memcpy((void *)A2[0][0], CC->a2, 8192);
    cx(&r->c2, A2[1][0], 8192, 17);
    {
        V sw = mkv([](int i) { return i ^ 1; });
        KV t, u;
        for (int p = 0; p < 2; p++)
            for (int i = 0; i < 8; i++) {
                kpz(A2[p][0] + i, ~0ULL, sw, A2[p][1] + i);
                muly<16>(A2[p][0] + i, &t);
                kmz(&t, 0xaaaaaaaaaaaaaaaaULL, &u);
                ka(A2[p][1] + i, &u);
            }
    } /* pairs of packs are entries of GF(2^256) */
    cx(&r->c2, &r->a1b, 1024, 25);
    CC[1] = CC[0];
    memcpy((void *)CC[1].a2, A2[1][0], 8192);
    r->a1 = CC->a1;
    memset(r->lp, 0, 1024);
    for (int i = 0; i < 4; i++) r->lp[i] = SC(CC, sLP + i);
}
static void bfold(const NRec *r) {
    KV t;
    for (int p = 0; p < 2; p++)
        for (int i = 0; i < 8; i++) {
            kms(A2[p][0] + i, r->n0, CC[p].a2 + i);
            kms(A2[p][1] + i, r->n1, &t);
            ka(CC[p].a2 + i, &t);
        }
}
static void bufold(const NRec *r) {
    for (int p = 0; p < 2; p++) {
        ufold(T, r, CC + p);
        memcpy((void *)UCp[p], UC_, sizeof UC_);
        UHp[p] = UH_;
    }
}
static void tree(int k, u8 (*n)[64], int lg) {
    for (int i = (1 << lg) - 1; i; i--) hn(k, n[2 * i], n[2 * i + 1], n[i]);
}
// the tick's query: link | index, root, digest of w; answer: zero bits, link, a seed a class
static int tickq(u8 *lk, int t, Tick *k, int P, u8 (*sd)[32]) {
    u8 b[1024], d[104];
    memset(b, 0, 32);
    b[32] = 'w';
    memcpy(b + 33, &k->wm, 8);
    gh(b, b, 41);
    int n = 33;
    for (int j = 0; j < 64; j++)
        if (k->wm >> j & 1) {
            memcpy(b + n, k->w[j], 32);
            n += 32;
            if (n > 960) {
                gh(b, b, n);
                n = 33;
            }
        }
    gh(d + 68, b, n);
    memcpy(d, &t, 4);
    memcpy(d + 4, k->tr, 64);
    Coin c;
    int ok = coin(lk, d, 100, GB, &k->nonce, P, &c);
    for (int i = 0; i < 4; i++) cs(&c, sd[2 * i], 1 + i);
    return ok;
}
static double tA, tB, tC;
static long nE;
// what tick t adds to the rows: roots and coins of eight cohorts, lists of the new one, tables at round 5, the w-root
// at round 8
static int rows(Row *W_, const Tick *tk, int t, u8 (*sd)[32]) {
    int ok = 1;
    double a = cpu();
    for (int i = 0; i < 8 && i <= t; i++) {
        Row &o = W_[t - i];
        NRec *r = &o.r;
        if (!i) {
            memset((void *)r, 0, sizeof *r);
            r->ty = &T;
            int n = 2;
            o.adm[0] = -1;
            o.adm[1] = -2;
            if (RING) r->rc = RING + t % MT_, r->rc->ok = 0;
            for (int k = t - 8; k >= 0 && n < 1 << LGW; k--)
                if (!SKIP || tk[k + 7].wm) o.adm[n++] = k;
            while (n < 64) o.adm[n++] = -1;
        }
        memcpy(r->d[i], tk[t].tr, 64);
        r->hb[i] = i;
        ok &= setcoin(r, i, sd[i]);
    }
    if (t >= 7) {
        Row &o = W_[t - 7];
        for (int j = 0; j < 1 << LGN; j++) {
            u8 *l = o.wt[(1 << LGN) + j];
            memset(l, 0, 64);
            if (tk[t].wm >> j & 1)
                memcpy(l, tk[t].w[j], 32);
            else
                l[63] = 1;
        }
        tree(6, o.wt, LGN);
        memcpy(o.r.wr, o.wt[1], 64);
    }
    double b = cpu();
    tA += b - a;
    int u_ = LAZY ? 7 : 4;
    if (t >= u_ && (!LAZY || !SKIP || tk[t].wm)) {
        Row &o = W_[t - u_];
        NRec *r = &o.r;
        K pw[256];
        bexpand(r);
        bfold(r);
        ucl = 1;
        bufold(r);
        tpow(r->t, pw);
        uvec(r, pw);
        ucl = 0;
        SV.wbf = CC->wb;
        SV.pre(pw);
        SV.bc = 0;
        SV.LA = r->LA;
        kv2aos(r->LB, SV.LB);
        kv2aos(r->LB + 1, SV.LB + 64);
        K v = SV.run(CC, &VO->r, T.G, T.W), v2 = SV.run(CC, &LE0->r, T.G, T.W);
        a = cpu();
        tB += a - b;
        for (int e = 0; e < 1 << LGW; e++) {
            int k = o.adm[e];
            K x = k == -1 ? v : k < 0 ? v2 : SV.run(CC, &W_[k].r, T.G, T.W);
            nE += k >= 0;
            for (int p = 0; p < 2; p++) o.tab[p][e] = kx(x, SV.TI[PU_ + 2 * p + (k >= 0)]);
        }
        b = cpu();
        tC += b - a;
        for (int p = 0; p < 2; p++) {
            for (int e = 0; e < 1 << LGW; e++) {
                u8 *l = o.nt[p][(1 << LGW) + e];
                memset(l, 0, 64);
                memcpy(l, &o.tab[p][e], 16);
            }
            tree(7, o.nt[p], LGW);
            memcpy(r->nr[p], o.nt[p][1], 64);
        }
        tA += cpu() - b;
    }
    return ok;
}
template <int U> static int bio(const NRec *r, NBody *b, u8 *o, int *of = 0) {
    u8 *p = o;
    u64 m = 0;
    for (int q = 0; q < T.t; q++) m |= 1ULL << (r->pos[q] >> T.dep);
    int z = 0;
    auto mv = [&](void *x, int n) {
        if (U)
            memcpy(x, p, n);
        else
            memcpy(p, x, n);
        p += n;
    };
    auto mk = [&] {
        if (of) of[z++] = p - o;
    };
    if (U) b->j = 0;
    mv(&b->j, 1);
    mk();
    for (int i = 0; i < T.SB; i++)
        if (!(m >> i & 1)) mv(b->w[0] + 64 * i, 64);
    mk();
    mv(b->w[0] + 64 * T.SB, 192);
    mk();
    if (U) memset(b->w[0] + 64 * T.SB + 192, 0, 64);
    for (int s = 0; s < 2; s++) mv(b->w[0] + 64 * T.SB + 192 + 2 * s, 1);
    mk();
    for (int i = 1; i < 8; i++) {
        mv(b->w[i], T.w[i].L);
        mk();
    }
    for (int q = 0; q < T.t; q++) mv(COL(b, q), 8 * T.NL);
    mk();
    mv(b->sib, 64 * T.t * T.dep);
    mk();
    mv(b->xs, 64 * (T.xw_ - T.nc0));
    mk();
    mv(b->xs + T.xw_ - T.nc0, 64 * LGN);
    mk();
    mv(b->xs + T.xn - T.nc0, 128 * LGW);
    mk();
    mv(b->xs + T.xp - T.nc0 + 1, 64 * (NPH - 1));
    mk();
    if (U) b->fill = m;
    return p - o;
}
static void tw() {
    pthread_barrier_wait(&S_->b);
    pthread_barrier_wait(&S_->b);
}
static void sibs(V *o, u8 (*n)[64], int lg, int x) {
    for (int d = 0; d < lg; d++) o[d] = VL(n[(((1 << lg) + x) >> d) ^ 1]);
}
static int OMC;
static void m2(const K *a, const K *b, K *o) {
    K h = sm(a[1], b[1]);
    o[0] = kx(o[0], kx(sm(a[0], b[0]), h));
    o[1] = kx(o[1], kx(kx(sm(a[0], b[1]), sm(a[1], b[0])), sm(h, TAU5)));
}
// omega = a Omega a' over GF(2^256), from the inputs of the calls, apart from the prover's tables
static int omc(const NRec *r, const NBody *B) {
    K o[2] = {};
    for (int a = 0; a < 64; a++) {
        K q[2] = {};
        for (int s = 0; s < 2; s++)
            for (int j = 0; j < T.G; j++) {
                V S[25];
                for (int l = 0; l < 25; l++) S[l] = _mm512_set1_epi64(IO[2048 * s + 64 * j + a][0][l]);
                rd8(S);
                alignas(16) u64 x[28] = {};
                for (int l = 0; l < 25; l++) x[l] = S[l][0];
                x[25] = ((u8 *)(PLp(s * T.gps + 4 * j, 25) + (a >> 3)))[20] >> (a & 7) & 1;
                for (int e = 0; e < 7; e++) {
                    K w[2] = {kget(A2[s][0] + j / 4, 16 * (j & 3) + 2 * e),
                              kget(A2[s][0] + j / 4, 16 * (j & 3) + 2 * e + 1)};
                    m2((K *)x + 2 * e, w, q);
                }
            }
        K u[2] = {kget(&r->a1, a), kget(&r->a1b, a)};
        m2(u, q, o);
    }
    K *p = (K *)B->w[2] + 444;
    return kz(kx(o[0], kx(p[0], p[T.Q2]))) && kz(kx(o[1], kx(p[1], p[T.Q2 + 1])));
}
static int bprove(Job &J, NBody *B, const Rec *const *ch, const Body *const *cb, const int *chi) {
    static NRec r_;
    NRec *r = &r_;
    memset((void *)r, 0, sizeof *r);
    r->ty = &T;
    u64 st[25] = {0};
    alignas(64) u8 d[128];
    K g[256];
    int f = 2, ok = 1;
    double c0 = cpu();
    u8 *pt = B->w[0] + 64 * T.SB;
    memset(pt, 0, 256);
    B->j = J.j;
    B->fill = 0;
    for (int k = 0; k < f; k++) {
        int nd = ch[k]->ty->cls;
        r->cls[k] = 2 * k + nd;
        if (ch[k]->ty->nc) memcpy(pt + 64 * k, ((NBody *)cb[k])->w[0] + 64 * T.SB + 128, 64);
        ((u16 *)(pt + 192))[k] = chi[k];
    }
    {
        V *x = B->xs + T.xp - T.nc0;
        hn(3, pt, pt + 64, pt + 128);
        for (int i = 1; i < NPH; i++) {
            for (int e = 0; e < 8; e++) ((u64 *)(x + i))[e] = rnd();
            hn(3, pt + 128, x + i, pt + 128);
        }
    }
    auto step_ = [&](int i) {
        absorb(T, st, B, i, d);
        int pl = (i << LGN) + J.j;
        memcpy(S_->tree[(J.k + i) & 7][(1 << T.dt) + pl], d, 64);
        if (i == 7) {
            K o[2];
            for (int k = 0; k < 2; k++) o[k] = kx(((K *)B->w[2])[444 + k], ((K *)B->w[2])[T.Q2 + 444 + k]);
            memcpy(S_->om[J.j], o, 32);
            __sync_fetch_and_or(&S_->wm, 1ULL << J.j);
        }
        J.st[i] = cpu() - c0;
        J.cpu += J.st[i];
        tw();
        c0 = cpu();
        sibs(B->xs + T.dt * i, S_->tree[(J.k + i) & 7], T.dt, pl);
        setcoin(r, i, S_->sd[J.k + i][i]);
    };
    witness(T, ch, cb);
    commit(T, B);
    step_(0);
    pinz(T, r, ZP);
    comb<4>(T, 0, T.rho, (u16 *)B->w[1], T.ng);
    step_(1);
    bexpand(r);
    kv2aos(&CC->wb, g);
    for (int l = 0; l < 26; l++) sex(g[32 + l], ULs + l);
    for (int k = 0; k < f; k++) {
        SP[k].run(CC + k, ch[k], T.G);
        K *p = (K *)B->w[2] + T.Q2 * k;
        A2B = A2[k][1];
        p1(T, CC + k, SP[k], k, r->cls[k], p);
        yv(r, p, p + 444);
    }
    if (OMC) ok &= omc(r, B);
    step_(2);
    bfold(r);
    kv2aos(&r->LA, g);
    for (int a = 0; a < 64; a++) sex(g[a], LE + a);
    for (int k = 0; k < f; k++) {
        fold1(T, r, CC + k, SP[k], r->cls[k], AL[k]);
        p2(T, r, CC + k, k, (K *)B->w[3] + T.N2 * k);
    }
    step_(3);
    kv2aos(r->LB, g);
    kv2aos(r->LB + 1, g + 64);
    for (int a = 0; a < T.m2; a++) sex(g[a], LE + a);
    bufold(r);
    for (int k = 0; k < f; k++) hword(T, r, k, (K *)B->w[4] + (2 * MS - 1) * k);
    step_(4);
    tpow(r->t, g);
    SV.pre(g);
    K *p = (K *)B->w[5];
    static KV v[26];
    uvec(r, g);
    {
        K a[8];
        for (int i = 0; i < 5; i++) {
            vat(T, kfromb(WB[i]), v);
            a[i] = kx(symt(v, g), dotk(v, r->Uv, 26));
        }
        itft(a, 5, 0);
        memcpy(p, a, 80);
    }
    {
        KV x[4];
        load(SV.TP, 256, x);
        Row &o = S_->row[J.k];
        for (int k = 0; k < f; k++) {
            p[5 + k] = dotw(AC_[k], x, 256);
            ok &= kz(kx(p[5 + k], o.tab[k][chi[k]]));
            int e = chi[k];
            sibs(B->xs + T.xn - T.nc0 + LGW * k, o.nt[k], LGW, e);
        }
    }
    step_(5);
    vat(T, r->r3, v);
    vput(v, (K *)B->w[6]);
    step_(6);
    multm(T, r, ZP);
    comb<1>(T, 4, 128, (u16 *)B->w[7], NZ);
    step_(7);
    for (int q = 0; q < T.t; q++) {
        int x = r->pos[q];
        memcpy(COL(B, q), CW + (long)x * 2 * T.nb, 8 * T.NL);
        for (int e = 0; e < T.dep; e++) B->sib[q * T.dep + e] = MTp(e)[(x >> e) ^ 1];
    }
    sibs(B->xs + T.xw_ - T.nc0, S_->row[J.k].wt, LGN, J.j);
    J.len = bio<0>(r, B, S_->body[&J - S_->job]);
    J.cpu += cpu() - c0;
    return ok;
}
static void worker(int w, int nt) {
    p_init(2, T.n, T.nb);
    rs += w * 0x9e3779b97f4a7c15ULL;
    NBody *B = T.alloc(), *C[2] = {T.alloc(), T.alloc()};
    static NRec cr[2];
    static u8 tmp[BW];
    while (S_->t < nt) {
        int did = 0;
        for (int x = 0; x < S_->nj && !did; x++) {
            Job &J = S_->job[x];
            if (J.wk != w || J.k != S_->t) continue;
            did = 1;
            const Rec *ch[2];
            const Body *cb[2];
            int chi[2], adm = 0;
            double a = cpu();
            for (int s = 0; s < 2; s++) {
                ch[s] = &VO->r;
                cb[s] = C[s];
                chi[s] = 0;
                if (J.c[s] == -2) {
                    ch[s] = &LE0->r;
                    chi[s] = 1;
                    alignas(64) u64 h[8], x[8];
                    for (int i = 0; i < LE0->nc; i++) {
                        for (int e = 0; e < 8; e++) {
                            x[e] = rnd();
                            if (!i) h[e] = rnd();
                        }
                        hn(3, h, x, h, C[s]->In[i]);
                    }
                    memcpy(C[s]->w[0] + 64 * T.SB + 128, h, 64);
                }
                if (J.c[s] < 0) continue;
                Job &c = S_->job[J.c[s]];
                while (!*(volatile int *)&c.len) usleep(50);
                int n = 2;
                for (int k = J.k - 8; k > c.k; k--) n += !SKIP || S_->tk[k + 7].wm;
                chi[s] = n;
                memcpy((void *)(cr + s), &S_->row[c.k].r, sizeof(NRec));
                ch[s] = cr + s;
                memcpy(tmp, S_->body[J.c[s]], c.len);
                adm |= bio<1>(cr + s, C[s], tmp) != c.len || T.check(cr + s, C[s]);
            }
            J.adm = cpu() - a;
            int ok = bprove(J, B, ch, cb, chi);
            J.ok = ok | !adm << 1;
        }
        if (!did) tw();
    }
    _exit(0);
}
static int ser(const Tick *k, int nt, u8 *o) {
    u8 *p = o;
    for (int t = 0; t < nt; t++) {
        memcpy(p, k[t].tr, 64);
        memcpy(p + 64, &k[t].nonce, 4);
        memcpy(p + 68, &k[t].wm, 8);
        p += 76;
        for (int j = 0; j < 64; j++)
            if (k[t].wm >> j & 1) memcpy(p, k[t].w[j], 32), p += 32;
    }
    return p - o;
}
static int vlog(const u8 *p, int n, Tick *k, Row *W_) {
    const u8 *e = p + n;
    u8 lk[32], sd[8][32];
    memcpy(lk, T.pid, 32);
    int t = 0;
    for (; p < e; t++) {
        if (p + 76 > e || t >= MT_) return -1;
        memcpy(k[t].tr, p, 64);
        memcpy(&k[t].nonce, p + 64, 4);
        memcpy(&k[t].wm, p + 68, 8);
        p += 76;
        if (LGN < 6 && k[t].wm >> (1 << LGN) || t < 7 && k[t].wm) return -1;
        for (int j = 0; j < 64; j++)
            if (k[t].wm >> j & 1) {
                if (p + 32 > e) return -1;
                memcpy(k[t].w[j], p, 32);
                p += 32;
            }
        double a = cpu();
        int ok = tickq(lk, t, k + t, 0, sd);
        tA += cpu() - a;
        if (!ok || !rows(W_, k, t, sd)) return -1;
    }
    return t;
}
int main(int c, char **v) {
    if (c != 7 || atoi(v[2]) < 1) return fputs("usage: blind_log width provers levels flips bits skip\n", stderr), 2;
    int G = atoi(v[1]), NW = atoi(v[2]), LV = atoi(v[3]), neg = atoi(v[4]);
    GB = atoi(v[5]);
    SKIP = atoi(v[6]);
    OMC = neg;
    d_init();
    int gb[7] = {GB, LGN, CB_, LGW, NPH, SKIP, 300};
    TP_ = new NT(G, 40, 9, 32, 136, gb);
    VO = new VT;
    LE0 = new LF(300);
    MASK = [](u64 *s) {
        for (int i = 0; i < 25; i++) s[i] = rnd();
    };
    {
        static NRec r;
        T.get(G, &r);
    } /* stops here if the type does not fit its grid */
    printf(
        "G %d room %d calls %d (columns %d paths %d words %d ticks %d w %d nu %d phi %d pointer 1) + mask 1; M %d m2 %d word 64 x %d over GF(2^256)\n",
        G, 64 * G, T.nc, T.cp, T.cw - T.cp, T.nc0 - T.cw, 8 * T.dt, LGN, 2 * LGW, NPH, MS, T.m2, 14 * G);
    if (neg) {
        int inj = 0;
        for (int e = 0; e < 6; e++) {
            std::vector<std::array<u64, 4>> a;
            for (u32 x = 0; x < 1 << 18; x += 8) {
                V S[25] = {};
                for (int u = 0; u < 8; u++)
                    S[0][u] = (x + u & 63) | (u64)(x + u >> 6 & 63) << 16 | (u64)(x + u >> 12) << 32;
                rd8(S);
                for (int u = 0; u < 8; u++)
                    a.push_back({(u64)S[4 * e][u], (u64)S[4 * e + 1][u], (u64)S[4 * e + 2][u], (u64)S[4 * e + 3][u]});
            }
            std::sort(a.begin(), a.end());
            inj |= (std::unique(a.begin(), a.end()) == a.end()) << e;
        }
        K z = tau(8), s = K1, q = z;
        for (int i = 1; i < 128; i++) {
            q = sm(q, q);
            s = sm(s, q);
        }
        K tr = K0;
        for (int i = 0; i < 128; i++) {
            tr = kx(tr, s);
            s = sm(s, s);
        }
        printf("pointer entries injective (mask of 6): %x; trace(1/tau) = %d\n", inj, (int)tr[0]);
    }
    S_ = (Sh *)mmap(0, sizeof(Sh), PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
    if (S_ == MAP_FAILED) return perror("mmap"), 1;
    std::vector<int> fr(NW, 0);
    u64 used[MT_] = {};
    int nt = 0;
    auto add = [&](int a, int b, int late = 0) {
        int k = late;
        for (int x : {a, b})
            if (x >= 0) k = std::max(k, S_->job[x].k + 8);
        int w = std::min_element(fr.begin(), fr.end()) - fr.begin();
        k = std::max(k, fr[w]);
        if (k + 8 > MT_ || S_->nj >= MJ) {
            puts("too many ticks or steps");
            exit(1);
        }
        fr[w] = k + 8;
        int j;
        do j = rnd() & 63;
        while ((used[k] | used[k + 1] | used[k - !!k]) >> (j & 62) & 3);
        used[k] |= 1ULL << j;
        for (int x : {a, b})
            if (x >= 0 && !SKIP && k - S_->job[x].k > 69) {
                puts("too old");
                exit(1);
            }
        S_->job[S_->nj] = {k, j, w, {a, b}};
        nt = std::max(nt, k + 8);
        return S_->nj++;
    };
    std::vector<int> l;
    for (int i = 0; i < 16; i++) l.push_back(add(-2, i & 1 ? -1 : -2, i % 5));
    while (l.size() > 1) {
        std::vector<int> m;
        for (size_t i = 0; i < l.size(); i += 2) m.push_back(add(l[i], l[i + 1]));
        l = m;
    }
    int top = l[0], old = top;
    for (int i = 0; i < LV; i++) {
        int k = S_->job[top].k, s = i % 4 == 0   ? -1 - (i >> 2 & 1)
                                    : i % 4 == 1 ? add(-1, -2, k - rnd() % 3)
                                    : i % 4 == 2 ? top
                                                 : old;
        int n = i & 4 ? add(s, top) : add(top, s);
        if (i % 4 == 3) old = top;
        top = n;
    }
    int nj = S_->nj;
    pthread_barrierattr_t at;
    pthread_barrierattr_init(&at);
    pthread_barrierattr_setpshared(&at, 1);
    pthread_barrier_init(&S_->b, &at, NW + 1);
    fflush(0);
    for (int w = 0; w < NW; w++)
        if (!fork()) worker(w, nt);
    u8 lk[32];
    memcpy(lk, T.pid, 32);
    double tt = 0, tg = 0;
    for (int t = 0; t < nt; t++) {
        pthread_barrier_wait(&S_->b);
        Tick *k = S_->tk + t;
        double a = cpu();
        auto n = S_->tree[t & 7];
        tree(5, n, T.dt);
        memcpy(k->tr, n[1], 64);
        k->wm = S_->wm;
        S_->wm = 0;
        memcpy(k->w, S_->om, 2048);
        double b = cpu();
        tt += b - a;
        tickq(lk, t, k, 1, S_->sd[t]);
        tg += cpu() - b;
        if (!rows(S_->row, S_->tk, t, S_->sd[t])) puts("coin refused");
        memset(S_->tree[(t + 1) & 7], 0, 65536);
        S_->t = t + 1;
        pthread_barrier_wait(&S_->b);
    }
    while (wait(0) > 0);
    static u8 lg[MT_ * 2200], tmp[BW];
    int ll = ser(S_->tk, nt, lg);
    printf("clock: %d ticks at %d grinding bits; log %d B for %d steps\n", nt, GB, ll, S_->nj);
    fprintf(stderr, "a tick: tree %.3f ms, grind %.2f ms\n", tt / nt, tg / nt);
    std::vector<double> md;
    double pc[3] = {}, pa[3] = {}, st[8] = {}, mn = 1e9, mx = 0;
    int pn[3] = {}, ok = 0, l0 = 1e9, l1 = 0;
    for (int x = 0; x < nj; x++) {
        Job &J = S_->job[x];
        int y = (J.c[0] >= 0) + (J.c[1] >= 0);
        pc[y] += J.cpu;
        pa[y] += J.adm;
        pn[y]++;
        ok += J.ok == 3;
        l0 = std::min(l0, J.len);
        l1 = std::max(l1, J.len);
        if (y == 2) {
            md.push_back(J.cpu);
            mn = std::min(mn, J.cpu);
            mx = std::max(mx, J.cpu);
            for (int i = 0; i < 8; i++) st[i] += J.st[i];
        }
    }
    std::sort(md.begin(), md.end());
    printf("steps %d, table = own nv and children pass: %d; body %d-%d B\n", nj, ok, l0, l1);
    fprintf(stderr, "median 2 kids %.1f ms; ", md[md.size() / 2]);
    fprintf(stderr,
            "prover cpu ms: 0 kids %.1f, 1 kid %.1f (+%.1f check), 2 kids %.1f (%.1f-%.1f; +%.1f check); rounds",
            pc[0] / pn[0], pc[1] / pn[1], pa[1] / pn[1], pc[2] / pn[2], mn, mx, pa[2] / pn[2]);
    for (int i = 0; i < 8; i++) fprintf(stderr, " %.1f", st[i] / pn[2]);
    fputs("\n", stderr);
    Row *W_ = (Row *)aligned_alloc(64, sizeof(Row) * nt);
    static Tick k2[MT_];
    double a;
    int n;
    LAZY = 1;
    for (int z = 0; z < 2; z++) {
        if (z) RING = (RC_ *)aligned_alloc(64, sizeof(RC_) * MT_);
        tA = tB = tC = nE = 0;
        a = cpu();
        n = vlog(lg, ll, k2, W_);
        printf("V from bytes, cache %d: %d ticks, %.1f table entries a tick\n", z, n, 1. * nE / n);
        fprintf(
            stderr,
            "V from bytes: %d ticks in %.0f ms; a tick: oracle, coins, trees %.3f, fold and void %.3f, table %.3f ms (%.1f entries, %.1f us each)\n",
            n, cpu() - a, tA / n, tB / n, tC / n, 1. * nE / n, 1e3 * tC / nE);
    }
    NBody *B = T.alloc();
    auto chk = [&](Row *Z, int n, int k, const u8 *p, int len) {
        if (k < 0 || k > n - 8 || len < 0 || len > BW) return 1 << 23;
        memcpy(tmp, p, len);
        return bio<1>(&Z[k].r, B, tmp) != len ? 1 << 23 : T.check(&Z[k].r, B);
    }; /* n ticks are logged, so cohorts 0 to n-8 are complete */
    ok = 0;
    a = cpu();
    for (int x = 0; x < nj; x++) ok += !chk(W_, n, S_->job[x].k, S_->body[x], S_->job[x].len);
    fprintf(stderr, "Check: %.2f ms each\n", (cpu() - a) / nj);
    printf("Check: %d of %d pass; tree top depth 5, chain top depth %d at cohort %d place %d\n", ok, nj, 5 + LV,
           S_->job[top].k, S_->job[top].j);
    {
        int of[32];
        bio<1>(&W_[S_->job[top].k].r, B, S_->body[top], of);
        printf("parts:");
        for (int i = 0; i < 17; i++) printf(" %d", of[i] - (i ? of[i - 1] : 0));
        puts("");
    }
    if (neg > 0) {
        Job &J = S_->job[top];
        static u8 b2[BW];
        int acc = 0, of[32];
        bio<1>(&W_[J.k].r, B, S_->body[top], of);
        for (int i = 0; i < neg; i++) {
            memcpy(b2, S_->body[top], BW);
            int q = i % 17, lo = q ? of[q - 1] : 0;
            b2[lo + rnd() % (of[q] - lo)] ^= 1 << (rnd() & 7);
            acc += !chk(W_, n, J.k, b2, J.len);
        }
        printf("body flips accepted: %d of %d\n", acc, neg);
        acc = 0;
        for (int k = 0; k + 7 < nt; k++)
            if (k != J.k && (!SKIP || k2[k + 7].wm)) acc += !chk(W_, n, k, S_->body[top], J.len);
        printf("other cohorts accepted: %d\n", acc);
        acc = 0;
        for (int d : {-J.len, -64, -1, 1, 64, +BW}) acc += !chk(W_, n, J.k, S_->body[top], J.len + d);
        printf("other lengths accepted: %d of 6\n", acc);
        acc = 0;
        for (int k : {-1, n - 7, n, 1 << 30}) acc += !chk(W_, n, k, S_->body[top], J.len);
        acc += !chk(W_, J.k + 7, J.k, S_->body[top], J.len);
        printf("cohorts outside the log accepted: %d of 5\n", acc);
        static u8 l2[MT_ * 2200];
        acc = 0;
        int m = 12, up = ser(S_->tk, J.k + 8, l2);
        Row *Z = (Row *)aligned_alloc(64, sizeof(Row) * MT_);
        for (int i = 0; i < m; i++) {
            ser(S_->tk, J.k + 8, l2);
            l2[rnd() % up] ^= 1 << (rnd() & 7);
            int q = vlog(l2, up, k2, Z);
            acc += !chk(Z, q, J.k, S_->body[top], J.len);
        }
        printf("log flips accepted: %d of %d\n", acc, m);
    }
}
