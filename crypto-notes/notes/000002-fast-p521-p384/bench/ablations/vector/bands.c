/* Centres for values and whole levels for biases, so that the products of limbs of each product lie in one binade (doubles.py). */
#include <math.h>
#include <stdint.h>
#include <string.h>
enum { T = 10, NV = 96, NP = 96, NL = 12 };
typedef struct { int n, bias, u[T], c[T]; } Factor;
typedef struct { Factor f[2]; int square, alone, first, fix; } Product;      /* alone: a square that is not cut; first: whose binade it shares; fix: a given binade */
typedef struct { int nv, np, nl; double spread, room, hw[NV], frac[NV][NL]; int has[NV]; Product p[NP]; } In;
static const In *in;
static double at[NV][NL];
static void set(int u, double k) { for (int j = 0; j < in->nl; j++) at[u][j] = in->has[u] ? in->frac[u][j] + round(k - in->frac[u][j]) : k; }
static void ends(const Factor *f, double *lo, double *hi) {
    double w = 0, q = 0, a = 1e9, b = -1e9;
    for (int i = 0; i < f->n; i++) w += fabs(f->c[i]) * in->hw[f->u[i]], q += f->c[i] * f->c[i];
    for (int j = 0; j < in->nl; j++) { double c = 0; for (int i = 0; i < f->n; i++) c += f->c[i] * at[f->u[i]][j]; if (c < a) a = c; if (c > b) b = c; }
    w += in->spread * sqrt(q);
    *lo = a - w, *hi = b + w;
}
static double miss(int *beta, int *chosen) {
    double total = 0, room = in->room;
    for (int n = 0; n < in->np; n++) {
        const Product *p = &in->p[n];
        double a0, a1, b0, b1, best = 9, top = p->alone ? 28 : 16;
        int e0 = p->fix ? p->fix : p->first != n && chosen[p->first] ? chosen[p->first] : 16, e1 = p->fix || p->first != n ? e0 : p->alone ? 256 : 64, bx = 0, by = 0, be = 0;
        ends(&p->f[0], &a0, &a1);
        if (p->square) b0 = a0, b1 = a1; else ends(&p->f[1], &b0, &b1);
        int x0 = p->f[0].bias ? (int)ceil(1 - a0) : 0, x1 = p->f[0].bias ? (int)floor(top - a1) : 0;
        for (int x = x0; x <= (x1 < x0 ? x0 : x1); x++) {
            int y0 = p->square ? x : p->f[1].bias ? (int)ceil(1 - b0) : 0, y1 = p->square ? x : p->f[1].bias ? (int)floor(top - b1) : 0;
            for (int y = y0; y <= (y1 < y0 ? y0 : y1); y++) {
                double la = a0 + x, lb = b0 + y, ha = a1 + x, hb = b1 + y, over = fmax(0, ha - top) + fmax(0, hb - top) + fmax(0, fabs(x) - 30) + fmax(0, fabs(y) - 30);
                if (la < 1 || lb < 1) { double v = 5 + 0.1 * (fmax(0, 1 - la) + fmax(0, 1 - lb)); if (v < best) best = v, bx = x, by = y, be = 0; continue; }
                for (int e = e0; e <= e1; e *= 2) {
                    double v = fmax(e * room / (la * lb), ha * hb * room / (2 * e)) - 1 + over;
                    if (v <= 0) v = 0.001 * fmax(v, -0.03) - 0.001 + 0.00005 * log2(e);
                    if (v < best) best = v, bx = x, by = y, be = e;
                }
            }
        }
        total += best > 0 ? 1 + best : best, beta[2 * n] = bx, beta[2 * n + 1] = by, chosen[n] = be;
    }
    return total;
}
double place(const In *given, double *k, int tries, int polish, int *beta, int *chosen) {
    static const double start[] = {-7, 0, 4, 5, 7, 9, 12};
    double best = 1e9, keep[NV];
    uint64_t s = 88172645463325252ULL;
    in = given;
    for (int t = 0; t < tries; t++) {
        for (int u = 0; u < in->nv; u++) set(u, k[u]);
        double now = miss(beta, chosen);
        for (double step = 2; step > 0.06; step /= 2)
            for (int again = now > 0 || polish; again;) {
                again = 0;
                for (int u = 0; u < in->nv; u++) for (int d = -1; d < 2; d += 2) if (fabs(k[u] + d * step) <= 24) {
                    set(u, k[u] + d * step);
                    double v = miss(beta, chosen);
                    if (v < now - 1e-9) now = v, k[u] += d * step, again = 1; else set(u, k[u]);
                }
            }
        if (now < best) best = now, memcpy(keep, k, sizeof(double) * in->nv);
        if (now <= 0) break;
        for (int u = 0; u < in->nv; u++) {
            s ^= s << 13, s ^= s >> 7, s ^= s << 17;
            k[u] = t % 2 ? start[s % 7] : keep[u] + ((int)(s % 5) - 2) * 0.75;
        }
    }
    memcpy(k, keep, sizeof(double) * in->nv);
    for (int u = 0; u < in->nv; u++) set(u, k[u]);
    return miss(beta, chosen);
}
