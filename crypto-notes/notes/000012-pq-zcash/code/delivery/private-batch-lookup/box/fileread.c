// a closed file read end to end on wire bytes, two turns, one key set (times on stderr): fileread words m,h slots,needs
// k,maskbits,big,cap s,lc cohort workers [ground words]
// In the printed margin, 4.15e5 is 128 n sqrt(5n) / 2^6 rounded up: the worst-case norm of a row of U (Theorem 1(c)),
// scaled because margin() counts in units of q/2^32 and the key is sent at 38 bits.
#include "files.h"
static File F;
static Own O;
static int cf(void *a, int i, const u8 *x) { return fchk(&F, ((u32 *)a)[i], x); }
static int co(void *a, int i, const u8 *x) { return ochk(&O, ((u32 *)a)[i], x); }
static int dd(u32 *s, int n) {
    int m = 0;
    for (int i = 0; i < n; i++) {
        int f = 0;
        for (int j = 0; j < m; j++) f |= s[j] == s[i];
        if (!f) s[m++] = s[i];
    }
    return m;
}
typedef struct {
    int C, ok, gap, mem, two, ov;
    Sec *s;
    Need *d;
    u8 **ku, **up, **re, *w;
    u32 *row, *Y;
    Keys K;
    double tc, q, sc, pk, rg;
} Run;
#define TI(r, x)                   \
    {                              \
        T_q = T_s = T_p = T_f = 0; \
        x;                         \
        r->q += T_q;               \
        r->sc += T_s;              \
        r->pk += T_p;              \
        r->rg += T_f;              \
    }
int main(int c, char **v) {
    long n = atol(v[1]), gr = c > 8 ? atol(v[8]) : 0;
    int m, h, G, U, k, cap, s, lc, CM = atoi(v[6]), th = atoi(v[7]);
    sscanf(v[2], "%d,%d", &m, &h);
    sscanf(v[3], "%d,%d", &G, &U);
    sscanf(v[4], "%d,%d,%d,%d", &k, &MB, &BIG, &cap);
    sscanf(v[5], "%d,%d", &s, &lc);
    u32 seed[8] = {1}, salt[8] = {2};
    Par *p = par(seed);
    F = shape(n, m, h, 256, G);
    long RZ = (F.R + s - 1) / s;
    O = own(RZ, 6 * s, lc, ring(RZ, G), 1);
    Tab *t = F.t = tab(p, salt, 0, F.R, F.L, F.l, G, k, 0, 1), *z = tab(p, salt, 0, RZ, O.L, ring(RZ, G), G, k, 1, 1);
    {
        double st = 0x1p64 / (n - gr + 1 + 6 * sqrt(n));
        u64 x[4], y = 0;
        for (long i = 1; i <= n; i++) {
            for (int l = 0; l < 3; l++) x[l] = rnd();
            if (i > n / 3 && i <= n / 3 + gr) {
                x[3] = y;
                x[2] = (u64)(i - n / 3) << 24 | x[2] >> 40 | 1ULL << 63;
            } else {
                y += 1 + (u64)(-log(((rnd() >> 11) + .5) * 0x1p-53) * st);
                x[3] = y;
                if (i == n / 3) x[2] >>= 1;
            }
            fput(&F, i, (u8 *)x);
        }
    } // gr words share 64 top bits
    fseal(&F, th);
    Top T = {F.R, s, RZ, 0, 0, malloc(4 * RZ), malloc(8 * RZ), malloc(32 * F.R)};
    memset(z->T, 255, RZ * O.L);
    for (long i = 0; i < F.R; i++) {
        u8 *x = t->T + i * F.L;
        u64 a = p6(x + 26), b = i ? p6(x - F.L + 26) : -1;
        memcpy(z->T + i / s * O.L + i % s * 6, x + 26, 6);
        if (a == b || i + 1 < F.R && a == p6(x + F.L + 26)) memcpy(T.ww + 32 * T.nw++, x, 32);
        if (i % s == 0) {
            T.p[i / s] = a >> 24;
            if (a >> 24 == b >> 24) T.xp[T.nx++] = a;
        }
    }
    oseal(&O, z->T);
    u8 rec[32];
    u64 pv[4] = {0};
    record(&F, pv, 5, rec);
    Run R[4] = {0}, *r, *e = R;
    u8 *X = al((size_t)G * (F.L + O.L)), *mz = al(b_mask(z, G)), *mf = al(b_mask(t, G));
    u32 *sel = malloc(8 * G);
    for (int C = CM; C >= 1; C = C > 16 ? 16 : C > 4 ? 4 : C > 1 ? 1 : 0, e++) {
        e->C = C;
        u8 *w = e->w = malloc(32 * C * U);
        rb(w, 32 * C * U);
        for (int i = 0; i < C * U; i += U > 30 ? 31 : 5) {
            long y = rnd() % F.R;
            if (gr && i % 2) y = (n / 3 + rnd() % gr) / F.w;
            memcpy(w + 32 * i, t->T + y * F.L + (i % 3 || y == F.R - 1 ? 32 * !y : 32 * (1 + rnd() % 9)), 32);
            if (i % 4) w[32 * i] ^= 1 + rnd() % 255;
        }
    } // members, near misses, row edges
    flip(t, th);
    flip(z, th);
    double sf = sfl(beta((t->c ? 8. : G) * F.R * F.L, cap, k));
    build(p, z, 0, z->K, th);
    masks(z, G, mz);
    for (r = R; r < e; r++) {
        int C = r->C;
        r->s = al(sizeof(Sec) * C);
        r->d = malloc(sizeof(Need) * C);
        r->ku = malloc(24 * C);
        r->up = r->ku + C;
        r->re = r->up + C;
        r->row = malloc(8 * C * U);
        double a = now();
        for (int i = 0; i < C; i++) {
            u32 sd[8];
            rb(sd, 32);
            r->ku[i] = al(b_key(k));
            r->up[i] = al(b_up(t) + 16);
            r->re[i] = al(b_down(t, G) + b_down(z, G));
            keys(p, r->s + i, sd, k, r->ku[i]);
            for (int l = 0; l < U; l++) sel[l] = r->row[2 * (i * U + l)] = route(&T, r->w + 32 * (i * U + l));
            r->d[i] = need(z,sel,dd(sel,U));
            ask(z, r->s + i, r->d + i, r->up[i]);
        }
        r->tc += now() - a;
        a = now();
        r->K = kparse(r->ku, C, k);
        r->q += now() - a;
        TI(r, answer(z, &r->K, r->up, G, r->re, 0)) a = now();
        for (int i = 0; i < C; i++) {
            Need *d = r->d + i;
            r->ov += d->over;
            r->ok += decode(z, r->s + i, d, G, sf, mz, r->re[i], X, co, d->s);
            int u = 0;
            for (int l = 0; l < U; l++) {
                u32 *o = r->row + 2 * (i * U + l);
                int j = 0;
                while (d->s[j] != *o) j++;
                int y = rows(&T, *o, X + j * O.L, r->w + 32 * (i * U + l), o);
                sel[u++] = *o;
                if (y > 1)
                    sel[u++] = o[1], r->two++;
                else
                    o[1] = *o;
            }
            nfree(d);
            u = dd(sel, u);
            if (u > G) u = 0, r->ov++;
            *d = need(t,sel,u);
            r->ov += d->over;
            ask(t, r->s + i, d, r->up[i]);
        }
        r->tc += now() - a;
        TI(r, r->Y = scanall(t, r->up, C, G))
    }
    int st = (8 * th + k - 1) / k * k;
    for (int b = 0; b < t->K; b += st) {
        int b1 = b + st < t->K ? b + st : t->K;
        build(p, t, b, b1, th);
        for (r = R; r < e; r++) TI(r, finish(t, &r->K, r->Y, G, b, b1, r->re, 0)) drop(t, b, b1);
    }
    masks(t, G, mf);
    long cl = 164 + 32 * (F.nc + O.nc) + 3 * RZ + 6 * T.nx + 32 * T.nw, ro = b_up(z) + b_mask(z, G) + b_down(z, G),
         sum = cl + ro + b_up(t) + b_mask(t, G) + b_down(t, G);
    printf(
        "n %ld R %ld L %d l %d u %.1f cap %ld | router R %ld L %d listed %ld %ld | K %d sf/Th %.4f margin %.2f sd | NU %.3g wrap %d\nKB keys %.1f clear %.1f router %.1f up %.1f mask %.1f bodies %.1f | file %.1f with keys %.1f\n",
        n, F.R, F.L, F.l, t->u2 / 2., F.nc, RZ, O.L, T.nx, T.nw, t->K + z->K, sf / (DL / 2.), margin(t, sf, 4.15e5),
        sqrt(NU), UMX, b_key(k) / 1e3, cl / 1e3, ro / 1e3, b_up(t) / 1e3, b_mask(t, G) / 1e3, b_down(t, G) / 1e3,
        sum / 1e3, (sum + b_key(k)) / 1e3);
    for (r = R; r < e; r++) {
        int C = r->C;
        double a = now();
        E2 = EN = EM = 0;
        for (int i = 0; i < C; i++) {
            Need *d = r->d + i;
            r->ok += decode(t, r->s + i, d, G, sf, mf, r->re[i], X, cf, d->s);
            if (d->u)
                for (int l = 0; l < U; l++) {
                    int ga = 0, me = 0;
                    for (int y = 0; y < 2; y++) {
                        int j = 0;
                        while (d->s[j] != r->row[2 * (i * U + l) + y]) j++;
                        const u8 *g = r->w + 32 * (i * U + l), *x = X + (size_t)j * F.L;
                        long o = inrow(&F, x, g);
                        if (o >= 0) {
                            if (!cmp(x + 32 * o, g))
                                me = 1;
                            else
                                ga |= o < F.w;
                        }
                    }
                    r->gap += ga;
                    r->mem += me;
                }
        }
        r->tc += now() - a;
        printf("C %d passes %d/%d over %d gaps %d + members %d of %d (two rows %d) | res sd %.4f max %.3f\n", C, r->ok,
               2 * C, r->ov, r->gap, r->mem, C * U, r->two, sqrt(E2 / EN), EM);
        fprintf(stderr, "server ms %.0f (q %.1f scan %.0f pack %.0f ring %.1f) %.1f GB/s | client ms %.1f\n",
                (r->q + r->sc + r->pk + r->rg) / C * 1e3, r->q / C * 1e3, r->sc / C * 1e3, r->pk / C * 1e3,
                r->rg / C * 1e3, (t->c ? 8. : G) * F.R * F.L * C / r->sc / 1e9, r->tc / C * 1e3);
    }
}
