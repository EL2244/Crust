/* Annealing of a program of additions, subtractions and shifts: a node is written anew from two or three others with the same sum.
 * Sums are compared by a random linear hash. A shift keeps the hash and moves a node from its class to class 0. */
#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
enum { ATOM, DERIVE, ADD, SUB, SHIFT, MAXN = 1500, T = 1 << 13 };
typedef struct { int op, a, b, cls; float t; uint64_t h; } Node;   /* t: when an atom is ready */
static Node n[MAXN], best[MAXN];
static int N, nt, *tg, live[MAXN], below[MAXN], stamp, order[MAXN], no, tab[T];
static float deep[MAXN], lam, lat;
static uint64_t s = 88172645463325252ULL;
static uint64_t rnd(void) { s ^= s << 13; s ^= s >> 7; s ^= s << 17; return s; }
static void visit(int i) {
    if (live[i] == stamp) return;
    live[i] = stamp;
    if (n[i].op == ATOM) deep[i] = n[i].t;
    else {
        visit(n[i].a); deep[i] = deep[n[i].a];
        if (n[i].op == ADD || n[i].op == SUB) { visit(n[i].b); if (deep[n[i].b] > deep[i]) deep[i] = deep[n[i].b]; }
        deep[i] += lat;
    }
    order[no++] = i;
}
static float cost(void) {
    float c = 0, d = 0;
    stamp++; no = 0;
    for (int i = 0; i < nt; i++) { visit(tg[i]); if (deep[tg[i]] > d) d = deep[tg[i]]; c += 0.002f * deep[tg[i]]; }
    for (int i = 0; i < no; i++) { Node *x = &n[order[i]]; c += x->op >= ADD && !(x->op == ADD && !n[x->a].h); }   /* the atom 0 has the hash 0 */
    return c + lam * d;
}
static unsigned slot(uint64_t h, int c) { return (unsigned)((h + 0x9e3779b97f4a7c15ULL * c) * 0xff51afd7ed558ccdULL >> 51); }
static void put(int i) { unsigned k = slot(n[i].h, n[i].cls); while (tab[k] >= 0) k = (k + 1) & (T - 1); tab[k] = i; }
static int get(uint64_t h, int c) { for (unsigned k = slot(h, c); tab[k] >= 0; k = (k + 1) & (T - 1)) if (n[tab[k]].h == h && n[tab[k]].cls == c) return tab[k]; return -1; }
static int fresh(int op, int a, int b) {
    static int at;
    for (;; at = (at + 1) % MAXN) if (at >= N && live[at] != stamp) break;
    int i = at; at = (at + 1) % MAXN; live[i] = stamp;
    n[i] = (Node){op, a, b, op == SHIFT ? 0 : n[a].cls, 0, op == ADD ? n[a].h + n[b].h : op == SUB ? n[a].h - n[b].h : n[a].h};
    return i;
}
static int unit(int x, int c) { if (n[x].cls == c) return x; int y = get(n[x].h, 0); return y >= 0 ? y : fresh(SHIFT, x, x); }
/* nodes: op, a, b, cls for each; the first fixed nodes are atoms, derived atoms and targets, and keep their places */
float anneal(int count, int fixed, int *v, float *ready, int targets, int *t, long steps, float hot, float weight, float latency, uint64_t seed, int *out) {
    static int cand[MAXN], pick[4096][5];
    s ^= seed * 0x9e3779b97f4a7c15ULL; N = fixed; nt = targets; tg = t; lam = weight; lat = latency;
    memset(live, 0, sizeof live); stamp = 0;
    for (int i = 0; i < count; i++) n[i] = (Node){v[4 * i], v[4 * i + 1], v[4 * i + 2], v[4 * i + 3], ready[i], v[4 * i] == ATOM && v[4 * i + 1] ? 0 : rnd()};
    float now = cost(), top = now;
    for (int k = 0; k < no; k++) { Node *x = &n[order[k]]; if (x->op >= ADD) x->h = x->op == ADD ? n[x->a].h + n[x->b].h : x->op == SUB ? n[x->a].h - n[x->b].h : n[x->a].h; }
    memcpy(best, n, sizeof n);
    for (long it = 0; it < steps; it++) {
        int i = order[rnd() % no], nc = 0, np = 0;
        if (n[i].op < ADD) continue;
        memset(tab, -1, sizeof tab);
        for (int k = 0; k < no; k++) {              /* what does not depend on i */
            int j = order[k];
            below[j] = j == i || (n[j].op != ATOM && (below[n[j].a] || (n[j].op >= ADD && below[n[j].b])));
            if (!below[j] && n[j].h) { cand[nc++] = j; put(j); }
        }
        int c = n[i].cls, classes[8], ncl = 0;
        uint64_t H = n[i].h;
        classes[ncl++] = c;
        if (!c) for (int k = 0; k < nc; k++) { int q = n[cand[k]].cls, e = 0; for (int m = 0; m < ncl; m++) e |= classes[m] == q; if (!e && ncl < 8) classes[ncl++] = q; }
        int three = rnd() % 4 != 0, x = cand[rnd() % nc];
        if (c && n[x].cls != c) three = 0;
        for (int k = 0; k < nc && np < 4000; k++) {
            int y = cand[k];
            if (c && n[y].cls != c) continue;
            for (int sg = 0; sg < (three ? 4 : 2); sg++) {  /* H = sx x + sy y + sz z */
                int sx = three ? (sg & 2 ? -1 : 1) : 0, sy = sg & 1 ? -1 : 1;
                uint64_t r = H - sx * n[x].h - sy * n[y].h;
                for (int m = 0; m < ncl; m++) for (int sz = 1; sz >= -1; sz -= 2) {
                    int z = get(sz * r, classes[m]);
                    if (z >= 0 && (sx > 0 || sy > 0 || sz > 0)) { pick[np][0] = sx; pick[np][1] = y; pick[np][2] = sy; pick[np][3] = z; pick[np][4] = sz; np++; }
                }
            }
        }
        if (!np) continue;
        int *p = pick[rnd() % np], e[3] = {x, p[1], p[3]}, sg[3] = {p[0], p[2], p[4]};
        Node old = n[i];
        if (!three) { e[0] = e[1]; sg[0] = sg[1]; e[1] = e[2]; sg[1] = sg[2]; }
        else {                                      /* two of the three are joined first */
            int f = rnd() % 3, a = (f + 1) % 3, b = (f + 2) % 3, j, sj = 1;
            if (n[e[a]].cls != n[e[b]].cls) { e[a] = unit(e[a], c); e[b] = unit(e[b], c); }
            if (sg[a] == sg[b]) { j = fresh(ADD, e[a], e[b]); sj = sg[a]; }
            else if (sg[f] > 0 && rnd() % 2) { j = sg[a] > 0 ? fresh(SUB, e[b], e[a]) : fresh(SUB, e[a], e[b]); sj = -1; }
            else j = sg[a] > 0 ? fresh(SUB, e[a], e[b]) : fresh(SUB, e[b], e[a]);
            e[1] = e[f]; sg[1] = sg[f]; e[0] = j; sg[0] = sj;
        }
        if (c == 0 && n[e[0]].cls && n[e[0]].cls == n[e[1]].cls) {
            int j = sg[0] == sg[1] ? fresh(ADD, e[0], e[1]) : sg[0] > 0 ? fresh(SUB, e[0], e[1]) : fresh(SUB, e[1], e[0]);
            n[i].op = SHIFT; n[i].a = n[i].b = j;
        } else {
            e[0] = unit(e[0], c); e[1] = unit(e[1], c);
            n[i].op = sg[0] == sg[1] ? ADD : SUB; n[i].a = sg[0] > 0 ? e[0] : e[1]; n[i].b = sg[0] > 0 ? e[1] : e[0];
        }
        float got = cost(), heat = hot * (1 - (float)it / steps) + 0.02f;
        if (got <= now || (rnd() % 100000) < 100000 * expf((now - got) / heat)) { now = got; if (now < top) { top = now; memcpy(best, n, sizeof n); } }
        else { n[i] = old; cost(); }
    }
    memcpy(n, best, sizeof n);
    cost();
    out[0] = no;
    for (int k = 0; k < no; k++) { Node *x = &n[order[k]]; int *o = out + 1 + 4 * k; o[0] = order[k]; o[1] = x->op; o[2] = x->a; o[3] = x->b; }
    return top;
}
