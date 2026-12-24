/* The search of moves.py: how a vector of sums is put together from the vectors at hand. It runs backwards from the target, best first. */
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#define E_ 8
#define V_ 24
#define H_ 40
#define N_ 60000
enum { ID, BC, PM, P2, ZERO, CONST };
enum { ADD, SUB, ADDX, SUBX, SET, NEW, MAD, SHL };
typedef struct { int8_t c[E_][V_]; uint8_t care, thin; } State;   /* thin: a later step counts on a narrow sum */
typedef struct { int8_t kind, a, b, idx[E_]; } Src;
typedef struct { int8_t op, sign; uint8_t mask; Src x, y; int8_t e[E_]; } Step;
typedef struct { float f, cost, lat; int parent; Step step; State st; } Node;
typedef struct { Src s; const int8_t *v[E_]; int8_t single[E_]; float price, lat; int w; } Offer;
typedef struct {
    int E, nv, nh, masks, loads, perms, mad, factor, bias, limit, nreg, cap, raw;   /* cap: the largest sum of sizes that a packed narrow vector holds; mad 2: of any sign, also in place of a mask; raw: values carry a constant, at most once in a sum */
    float alu, mul, shift, bcast, perm, late, lalu, lperm, lmul, lload, into;   /* into: the cost for a narrow vector to enter a wide sum */
    int8_t target[E_][V_], care, have[H_][E_][V_], kind[H_][E_];   /* kind: 0 nothing known, 1 one value, 2 a sum */
    int8_t given[H_], narrow[H_], width[H_], wv[V_];
    const float *p1, *p2, *l1, *l2;                                /* costs and latencies of permutations by index; negative: no instruction */
} In;
typedef struct { float cost, lat; Src base; int n; Step steps[40]; } Out;

static Node nodes[N_];
static int heap[N_], nn, hn, E, NV;
static uint64_t seen[1 << 16];
static const In *in;
static Out *best;
static int have_best;

static int terms(const int8_t *s) { int n = 0; for (int u = 0; u < NV; u++) n += s[u] != 0; return n; }
static int fits(const int8_t *s, const int8_t *v, int sign) {
    int any = 0;
    for (int u = 0; u < NV; u++) if (v[u]) { if (s[u] * v[u] * sign < v[u] * v[u]) return 0; any = 1; }
    return any;
}
static float guess(const State *s, int *most) {
    uint32_t plus = 0, minus = 0; int m = 0, hard = 0;
    for (int j = 0; j < E; j++) if (s->care >> j & 1) {
        int n = 0, pos = 0;
        for (int u = 0; u < NV; u++) { int c = s->c[j][u]; if (c) { n++; if (c > 0) plus |= 1u << u, pos = 1; else minus |= 1u << u; } }
        if (n > m) m = n;
        if (n && n + !pos > hard) hard = n + !pos;
    }
    *most = m;
    int k = (__builtin_popcount(plus) + __builtin_popcount(minus)) / 2;
    return 1.3f * in->alu * in->nreg * (hard - 1 > k ? hard - 1 : k);
}
static void up(int i) { while (i && nodes[heap[i]].f < nodes[heap[(i - 1) / 2]].f) { int t = heap[i]; heap[i] = heap[(i - 1) / 2]; heap[(i - 1) / 2] = t; i = (i - 1) / 2; } }
static int pop(void) {
    int top = heap[0], i = 0;
    heap[0] = heap[--hn];
    for (;;) {
        int a = 2 * i + 1, b = a + 1, m = i;
        if (a < hn && nodes[heap[a]].f < nodes[heap[m]].f) m = a;
        if (b < hn && nodes[heap[b]].f < nodes[heap[m]].f) m = b;
        if (m == i) return top;
        int t = heap[i]; heap[i] = heap[m]; heap[m] = t; i = m;
    }
}
static void push(int at, float c, float l, const State *st, const Step *step) {
    float cost = nodes[at].cost + c, lat = nodes[at].lat + l; int m;
    if (nn == N_ || (have_best && cost + in->late * lat >= best->cost)) return;
    if (in->raw && in->factor) {
        if (step->op == SHL && in->bias) return;
        for (int j = 0; j < E; j++) if (st->care >> j & 1 && terms(st->c[j])) {
            int k = 0;
            for (int u = 0; u < NV; u++) k += st->c[j][u] - (in->bias >> j & 1) * in->target[j][u];
            if (abs(k) > 1) return;
        }
    }
    Node *n = &nodes[nn];
    n->cost = cost, n->lat = lat, n->parent = at, n->step = *step, n->st = *st, n->f = cost + in->late * lat + guess(st, &m);
    heap[hn] = nn++; up(hn++);
}
static void done(int at, float c, float l, Src base, const Step *more) {
    float lat = nodes[at].lat + l, cost = nodes[at].cost + c + in->late * lat;
    if (have_best && cost >= best->cost) return;
    have_best = 1, best->cost = cost, best->lat = lat, best->base = base, best->n = 0;
    if (more) best->steps[best->n++] = *more;
    for (int i = at; nodes[i].parent >= 0 && best->n < 40; i = nodes[i].parent) best->steps[best->n++] = nodes[i].step;
}
static Offer src[400];
static int ns;
static void offer(const State *st, Src s) {
    Offer *o = &src[ns]; int use = 0, code = 0;
    if (ns == 400) return;
    o->s = s, o->w = in->width[s.a];
    for (int j = 0; j < E; j++) {
        int i = s.kind == ID ? j : s.kind == BC ? s.idx[0] : s.idx[j], v = s.kind == P2 && i >= E ? s.b : s.a;
        o->v[j] = i < 0 || !in->kind[v][i % E] ? 0 : in->have[v][i % E];
        o->single[j] = o->v[j] && in->kind[v][i % E] == 1;
        if (o->v[j] && st->care >> j & 1) for (int u = 0; u < NV; u++) use |= o->v[j][u] && st->c[j][u];
        code = code * (s.kind == P2 ? 2 * E + 1 : E + 1) + i + 1;
    }
    if (!use) return;
    o->price = o->lat = 0;
    if (s.kind == BC) o->price = in->bcast, o->lat = in->given[s.a] ? 0 : in->lload;
    if (s.kind >= PM) {
        const float *p = s.kind == PM ? in->p1 : in->p2, *l = s.kind == PM ? in->l1 : in->l2;
        o->price = p ? p[code] : in->perm, o->lat = p ? l[code] : in->lperm;
        if (o->price < 0) return;
        if (s.kind == P2 && in->width[s.b] > o->w) o->w = in->width[s.b];
    }
    for (int k = 0; k < ns; k++) {
        int same = src[k].price <= o->price;
        for (int j = 0; j < E && same; j++) same = !(st->care >> j & 1) || src[k].v[j] == o->v[j] || (src[k].v[j] && o->v[j] && !memcmp(src[k].v[j], o->v[j], NV));
        if (same) return;
    }
    ns++;
}
static void sources(const State *st) {
    ns = 0;
    for (int i = 0; i < in->nh; i++) offer(st, (Src){ID, i, 0, {0}});
    if (E == 1) return;
    for (int i = 0; i < in->nh; i++) if (in->loads || in->given[i]) for (int s = 0; s < E; s++) if (in->kind[i][s]) offer(st, (Src){BC, i, 0, {s}});
    if (!in->perms) return;
    static int8_t spot[2][H_][E_][E_], cnt[2][H_][E_], any[H_];
    for (int i = 0; i < in->nh; i++) {
        any[i] = 0;
        for (int g = 0; g < 2; g++) for (int j = 0; j < E; j++) {
            cnt[g][i][j] = 0;
            if (st->care >> j & 1) for (int s = 0; s < E; s++) if (in->kind[i][s] && fits(st->c[j], in->have[i][s], g ? -1 : 1)) spot[g][i][j][cnt[g][i][j]++] = s, any[i] = 1;
        }
    }
    for (int i = 0; i < in->nh; i++) if (any[i]) for (int g = 0; g < 3; g++) for (int turn = 0; turn < 2; turn++) {
        Src s = {PM, i, 0, {0}};
        for (int j = 0; j < E; j++) { int h = g < 2 ? g : cnt[0][i][j] ? 0 : 1; s.idx[j] = cnt[h][i][j] ? spot[h][i][j][turn % cnt[h][i][j]] : -1; }
        offer(st, s);
    }
    for (int a = 0; a < in->nh; a++) if (any[a]) for (int b = a + 1; b < in->nh; b++) if (any[b]) for (int g = 0; g < 2; g++) for (int first = 0; first < 2; first++) {
        Src s = {P2, a, b, {0}}; int from = 0;
        for (int j = 0; j < E; j++) {
            int x = cnt[g][a][j] ? spot[g][a][j][0] : -1, y = cnt[g][b][j] ? spot[g][b][j][0] + E : -1;
            s.idx[j] = first ? (y >= 0 ? y : x) : (x >= 0 ? x : y);
            if (s.idx[j] >= 0) from |= 1 << (s.idx[j] >= E);
        }
        if (from == 3) offer(st, s);
    }
}
/* What it costs more to join source y with what is left, where narrow vectors are packed. */
static float join(State *t, int w) {
    int wide = 0, any = 0;
    if (in->into == 0) return 0;
    for (int j = 0; j < E; j++) if (t->care >> j & 1) for (int u = 0; u < NV; u++) if (t->c[j][u]) any = 1, wide |= in->wv[u] > in->nreg;
    if (w == in->nreg && !wide) t->thin = 1;
    return any && wide != (w > in->nreg) ? in->into : 0;
}
static float mx(float a, float b) { return a > b ? a : b; }

int build(const In *input, Out *out) {
    in = input, best = out, have_best = 0, E = in->E, NV = in->nv, nn = 1, hn = 1, heap[0] = 0;
    memset(seen, 0, sizeof seen), memset(&nodes[0], 0, sizeof nodes[0]);
    memcpy(nodes[0].st.c, in->target, sizeof in->target), nodes[0].st.care = in->care, nodes[0].parent = -1;
    int limit = in->limit, full = (1 << E) - 1, bias = in->bias;
    Src zero = {ZERO}, cst = {CONST};
    while (hn && (limit > 0 || (!have_best && limit > -1500))) {
        int at = pop(), most;
        State st = nodes[at].st; float lat = nodes[at].lat;
        guess(&st, &most);
        if (have_best && nodes[at].cost + in->late * lat + in->alu * in->nreg * (most > 1 ? most - 1 : 0) >= best->cost) continue;
        uint64_t h = (st.care + 256 * st.thin) * 0x9e3779b97f4a7c15u;
        for (int j = 0; j < E; j++) if (st.care >> j & 1) for (int u = 0; u < NV; u++) h = (h ^ (uint8_t)st.c[j][u]) * 0x100000001b3u + j;
        h |= 1;
        int k = h >> 20 & 0xffff;
        while (seen[k] && seen[k] != h) k = (k + 1) & 0xffff;
        if (seen[k]) continue;
        seen[k] = h, limit--;
        if (!most) { done(at, 0, 0, bias ? cst : zero, 0); continue; }
        int filled = 0;
        for (int j = 0; j < E; j++) if (st.care >> j & 1 && terms(st.c[j])) filled |= 1 << j;
        int over = 0;                                  /* too large for a narrow vector: only the multiplier can have made it */
        if (in->into) {
            for (int j = 0; j < E; j++) if (st.care >> j & 1) { int s = 0; for (int u = 0; u < NV; u++) s += abs(st.c[j][u]); over |= s > in->cap; }
            for (int j = 0; j < E; j++) if (st.care >> j & 1) for (int u = 0; u < NV; u++) if (st.c[j][u] && in->wv[u] > in->nreg) over = 0, j = E;
            if (over && st.thin) continue;
        }
        sources(&st);
        for (int n = 0; n < ns; n++) {
            Offer *y = &src[n]; int same = 0, w = y->w; Step s = {0}; State t;
            for (int j = 0; j < E; j++) if (st.care >> j & 1 && y->v[j] && !memcmp(y->v[j], st.c[j], NV)) same |= 1 << j;
            s.x = y->s;
            if (same == st.care) {
                if (bias) s.op = ADD, s.mask = full, done(at, y->price * w + in->alu * in->nreg, y->lat + in->lalu, cst, &s);
                else done(at, y->price * w, y->lat, y->s, 0);
            } else if (same && !bias && !(filled & ~same)) {
                s.op = SET, s.mask = same, done(at, (y->s.kind == PM && in->masks ? y->price : y->price + in->alu) * w, y->lat + in->lalu, zero, &s);
            } else if (same & ~bias) {
                s.op = SET, s.mask = same & ~bias, t = st, t.care &= ~s.mask;
                push(at, join(&t, w) + (y->s.kind == PM && in->masks ? y->price : y->price + in->alu) * w, mx(in->lalu, y->lat + in->lalu - lat), &t, &s);
            }
            for (int sign = 1; sign >= -1 && !over; sign -= 2) {
                int fit = 0, many = 0, big = 0;
                for (int j = 0; j < E; j++) if (st.care >> j & 1 && y->v[j] && fits(st.c[j], y->v[j], sign)) {
                    fit |= 1 << j;
                    if (memcmp(y->v[j], st.c[j], NV) || sign < 0) many |= 1 << j;
                    if (y->single[j]) for (int u = 0; u < NV; u++) if (y->v[j][u] && abs(st.c[j][u]) > 1) big |= 1 << j;
                }
                if (!fit) continue;
                float extra = fit == st.care || in->masks ? 0 : in->alu;
                for (int way = 0; way < 2; way++) {
                    int sub = way ? many : fit;
                    if (!sub || (way && (sub == fit || !in->masks))) continue;
                    t = st;
                    for (int j = 0; j < E; j++) if (sub >> j & 1) for (int u = 0; u < NV; u++) t.c[j][u] -= sign * y->v[j][u];
                    s.op = sign > 0 ? ADD : SUB, s.mask = sub == st.care ? full : sub;
                    push(at, join(&t, w) + (y->price + in->alu + extra) * w, mx(in->lalu, y->lat + in->lalu - lat), &t, &s);
                }
                if (big && !(in->into && w == in->nreg)) {
                    int ones = 1;
                    t = st;
                    for (int j = 0; j < E; j++) {
                        s.e[j] = 0;
                        if (fit >> j & 1) for (int u = 0; u < NV; u++) if (y->v[j][u]) {
                            if (big >> j & 1) s.e[j] = 31 - __builtin_clz(abs(st.c[j][u]));
                            t.c[j][u] -= sign * y->v[j][u] * (1 << s.e[j]);
                        }
                        if (fit >> j & 1 && s.e[j] != 1) ones = 0;
                    }
                    if (ones) memset(s.e, 1, E);
                    s.op = sign > 0 ? ADDX : SUBX, s.mask = fit == st.care ? full : fit;
                    push(at, join(&t, w) + (y->price + in->alu + extra + (ones ? in->alu : in->shift)) * w, mx(in->lalu, y->lat + 2 * in->lalu - lat), &t, &s);
                    memset(s.e, 0, E_);
                }
            }
            if (in->mad && !st.thin && in->narrow[y->s.a] && (y->s.kind != P2 || in->narrow[y->s.b])) {
                int top = 0, pos = 0, neg = 0;
                t = st;
                for (int j = 0; j < E; j++) if (st.care >> j & 1 && y->single[j]) for (int u = 0; u < NV; u++) if (y->v[j][u]) {
                    int c = st.c[j][u];
                    if ((c < 0 && !in->factor && in->mad < 2) || (c > 15 && !in->into)) c = 0;
                    s.e[j] = c, t.c[j][u] -= c, pos |= c > 0, neg |= c < 0;
                    if (abs(c) > top) top = abs(c);
                }
                if (top > 1 || (pos && neg) || (over && top) || (top && in->mad == 2 && !in->masks && E > 1)) s.op = MAD, s.mask = full, push(at, in->into ? join(&t, in->nreg + 1) + in->into + (y->price + in->alu) * w : (y->price + in->mul) * w, mx(in->lmul, y->lat + in->lmul - lat), &t, &s);
            }
        }
        if (in->masks && E > 1) for (int a = 0; a < ns; a++) for (int b = 0; b < ns; b++) if (a != b && src[a].price + src[b].price <= in->perm) for (int sign = 1; sign >= -1; sign -= 2) {
            Offer *x = &src[a], *y = &src[b]; int fit = 0;
            if (sign > 0 && a > b) continue;
            for (int j = 0; j < E; j++) if ((st.care & ~bias) >> j & 1 && x->v[j] && y->v[j]) {
                int ok = terms(x->v[j]) && terms(y->v[j]);
                for (int u = 0; u < NV && ok; u++) ok = st.c[j][u] == x->v[j][u] + sign * y->v[j][u];
                fit |= ok << j;
            }
            if (!fit || fit == st.care) continue;
            Step s = {NEW, sign, fit, x->s, y->s}; State t = st;
            float c = in->alu * (x->w > y->w ? x->w : y->w) + x->price * x->w + y->price * y->w, l = mx(x->lat, y->lat) + in->lalu;
            t.care &= ~fit;
            c += join(&t, x->w > y->w ? x->w : y->w) + (x->w != y->w ? in->into : 0);
            if (!bias && !(filled & ~fit)) done(at, c, l, zero, &s);
            else push(at, c, mx(in->lalu, l - lat), &t, &s);
        }
        for (int way = 0; way < 2 && !over; way++) {
            Step s = {SHL}; State t = st; int any = 0, lo = 9, hi = 0, w = 0;
            for (int j = 0; j < E; j++) if (filled >> j & 1) {
                int e = 9;
                for (int u = 0; u < NV; u++) if (st.c[j][u]) { int z = __builtin_ctz(st.c[j][u]); if (z < e) e = z; if (in->wv[u] > w) w = in->wv[u]; }
                if (way && e > 1) e = 1, any |= 2;
                s.e[j] = e, any |= e > 0;
                for (int u = 0; u < NV; u++) t.c[j][u] /= 1 << e;
                if (e < lo) lo = e;
                if (e > hi) hi = e;
            }
            if (!(any & 1) || (way && !(any & 2))) continue;
            if (lo == hi) memset(s.e, hi, E);
            push(at, (lo == 1 && hi == 1 ? in->alu : in->shift) * w, in->lalu, &t, &s);
        }
    }
    return have_best;
}
