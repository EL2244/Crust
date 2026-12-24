// random table (times on stderr): table r0 R L l G needs k C workers [mode: 1 bytes 0/255, 2 zeros]
#include "box.h"
static u8 *RAW;
static int LL;
static int chk(void *a, int i, const u8 *x) { return !memcmp(x, RAW + ((u32 *)a)[i] * (size_t)LL, LL); } // ideal Chk
int main(int c, char **v) {
    setvbuf(stdout, 0, _IOLBF, 0);
    size_t r0 = atol(v[1]), R = atol(v[2]);
    int L = LL = atoi(v[3]), l = atoi(v[4]), G = atoi(v[5]), U = atoi(v[6]), k = atoi(v[7]), C = atoi(v[8]),
        th = atoi(v[9]), mode = c > 10 ? atoi(v[10]) : 0;
    WIDE = !!getenv("WIDE");
    if (getenv("LP")) LP = atoi(getenv("LP"));
    u32 seed[8] = {1};
    Par *p = par(seed);
    Tab *t = tab(p, seed, r0, R, L, l, G, k, 0, 1);
    RAW = al(R * L);
    for (size_t r = 0; r < R; r++) {
        u8 *x = RAW + r * L, *y = t->T + r * L;
        rb(y, L);
        if (mode == 1)
            for (int i = 0; i < L; i++) y[i] = y[i] & 1 ? 255 : 0;
        if (mode == 2) memset(y, 0, L);
        trout(x, y, L, l);
        tput(t, r, x);
    }
    double tb = now();
    build(p, t, 0, t->K, th);
    fprintf(stderr, "build s %.1f\n", now() - tb);
    double sf = sfl(beta(5e10, 512, k));
    printf("K %d NU %.3g wrap %d sf/Th %.4f u %.1f margin %.2f\n", t->K, sqrt(NU), UMX, sf / (DL / 2.), t->u2 / 2.,
           margin(t, sf, 4.15e5));
    for (int g = G; g >= 1; g /= 2, U = U < g ? U : g) {
        Sec *s = al(sizeof(Sec) * C);
        Need *d = malloc(sizeof *d * C);
        u8 **ku = malloc(8 * C), **up = malloc(8 * C), **re = malloc(8 * C), *mk = al(b_mask(t, g)),
           *X = al((size_t)g * L);
        u32 *sel = malloc(4 * U);
        masks(t, g, mk);
        double t0, tk = 0, ta = 0, td = 0;
        int ov = 0;
        for (int i = 0; i < C; i++) {
            u32 sd[8];
            rb(sd, 32);
            ku[i] = al(b_key(k));
            up[i] = al(b_up(t) + 16);
            re[i] = al(b_down(t, g) + 16);
            for (int j = 0; j < U; j++) {
                u32 x = i & 1 && j ? (sel[0] + (rnd() % 2 ? 16 : l / (1 + rnd() % 2)) * (rnd() % 9)) % R : rnd() % R;
                for (int h = 0; h < j; h++)
                    if (sel[h] == x) {
                        x = rnd() % R;
                        h = -1;
                    }
                sel[j] = x;
            }
            t0 = now();
            keys(p, s + i, sd, k, ku[i]);
            tk += now() - t0;
            t0 = now();
            d[i] = need(t,sel,i%5==4?0:U-(i%3==2&&U>1));
            ov += d[i].over;
            ask(t, s + i, d + i, up[i]);
            ta += now() - t0;
        }
        T_q = T_s = T_p = T_f = 0;
        t0 = now();
        Keys K = kparse(ku, C, k);
        double tp = now() - t0;
        answer(t, &K, up, g, re, 0);
        double ts = now() - t0;
        int ok = 0;
        E2 = EN = EM = 0;
        for (int i = 0; i < C; i++) {
            t0 = now();
            ok += decode(t, s + i, d + i, g, sf, mk, re[i], X, chk, d[i].s);
            td += now() - t0;
            nfree(d + i);
        }
        printf("g %d u %d ok %d/%d over %d KB key %.1f up %.1f mask %.1f down %.1f | res sd %.4f max %.3f\n", g, U, ok,
               C, ov, b_key(k) / 1e3, b_up(t) / 1e3, b_mask(t, g) / 1e3, b_down(t, g) / 1e3, sqrt(E2 / EN), EM);
        fprintf(stderr,
                "server ms a client %.1f (keys %.2f q %.2f scan %.2f pack %.2f ring %.2f) client ms %.1f %.1f %.1f\n",
                ts / C * 1e3, tp / C * 1e3, T_q / C * 1e3, T_s / C * 1e3, T_p / C * 1e3, T_f / C * 1e3, tk / C * 1e3,
                ta / C * 1e3, td / C * 1e3);
        kfree(&K);
        for (int i = 0; i < C; i++) free(ku[i]), free(up[i]), free(re[i]);
        free(s);
        free(mk);
        free(X);
        if (t->c) break;
    }
}
