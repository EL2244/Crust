// gcc -O3 -march=native encoder.c -lm
// The wallet's whole message modulo q: sampling, tree and mask columns, windows of the roots, rounding, the refusal
// rule and packing. Matrices are held in transform form, cached or expanded again from a seed. Checks go to stdout,
// times to stderr.
#include "encode.h"
// Schoolbook coefficient t of s times a column.
static __int128 dot(u64 *m, int t) {
    __int128 r = 0;
    for (int i = 0; i < s->n; i++)
        for (int j = 0; j < d; j++) {
            __int128 p = (__int128)(i64)x[i * d + j] * m[i * d + ((t - j) & (d - 1))];
            r += j > t ? -p : p;
        }
    return r;
}
static u64 *coef(int a) {
    memcpy(o, M + (size_t)a * NU, NU * 8);
    for (int i = 0; i < s->n; i++) intt(o + i * d);
    for (int j = 0; j < NU; j++) o[j] = mm(o[j], ni);
    return o;
}
int main() {
    for (int y = 0; y < 4; y++) {
        setup(y);
        int n = s->n, L = s->L, k = s->k, kw = s->kw, per = d / kw, bad = 0, cnt = 0, ref = 0;
        for (int i = 0; i < NU; i++) h0[i] = rn() % (Q >> s->l0);
        long by = 0;
        double m2 = 0, f2 = 0;
        i64 *e = (i64 *)x;
        for (int r = 0; r < 200; r++) {
            for (int i = 0; i < L; i++) z[i] = rn() % (2 * d);
            for (int i = 0; i < U; i++) tag[i] = rn() % Q;
            long g = enc(2 * r + 2, r & 1);
            if (g < 0) {
                ref++;
                continue;
            }
            by = g;
            for (int i = 0; i < NU; i++) m2 += e[i] * e[i];
            for (int i = 0; i < k; i++) f2 += (double)f[i] * f[i];
            u64 *kap = cn + 2 * kw;
            long at = (long)L * NU * (51 - s->lc);
            int a = rn() % (L * n), t = rn() % d, u = (t - z[a / n]) & (2 * d - 1);
            bad += get((long)(a * d + t) * (51 - s->lc), 51 - s->lc) !=
                   lift(dot(coef(a), t) + e[NU + a * d + t] -
                        (i64)bq * (u < d ? e[a % n * d + u] : -e[a % n * d + u - d])) >>
                       s->lc;
            int p = rn() % s->nw;
            t = rn() % k;
            for (int i = 0; i < NU; i++) o[i] = (u64)h0[i] << s->l0;
            __int128 dr = dot(o, t) + f[t];
            {
                bad += get(at + (long)s->nk * (51 - s->lk) + 51 * t, 51) != lift(dr);
                t = rn() % kw;
                u64 ph = mm(p / 2 < s->C ? pw(tag[0], p / 2) : tag[p / 2 - s->C + 1], p & 1 ? ceil(sqrt(Q)) : 1);
                bad += get(at + (long)(p * kw + t) * (51 - s->lk), 51 - s->lk) !=
                       lift(dot(coef(L * n + p / per), p % per * kw + t) + mm(ph, kap[t]) +
                            e[(1 + L) * NU + p * kw + t]) >>
                           s->lk;
                cnt += 3;
            }
        }
        printf(
            "d %d L %d C %d k %d: %d mask columns, %ld bytes, %d of 200 refused, wrong entries %d of %d, width %.2f, width of f / s_f %.2f\n",
            d, L, s->C, k, s->np, by, ref, bad, cnt, sqrt(m2 / NU / (200 - ref)), sqrt(f2 / k / (200 - ref)) / s->sf);
        for (int m = 0; m < 2; m++) {
            double b = 1e9;
            for (int r = 0; r < 200; r++) {
                double t = now();
                enc(2 * r + 2, m);
                t = now() - t;
                if (t < b) b = t;
            }
            fprintf(stderr, "set %d, matrices %s: %.3f ms\n", y + 1, m ? "expanded" : "cached", b * 1e3);
        }
    }
}
