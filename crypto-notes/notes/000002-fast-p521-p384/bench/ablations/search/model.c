/* A model of an out-of-order core, cycle by cycle: dispatch in order, a queue, operations bound to a pipe when they enter a scheduler, the oldest ready one first.
 * Loads, moves and zeroings take no pipe.  Included by climb.c. */
static struct { int width, rob, shared, sched, nsq, loads[2], stores[2], load, forward[2], bypass[2], slow, intel, prf, level, clash, bus, early, own, delay, front, budget; } M;      /* stores: cycles for two */
static struct { int pipes[2], latency[2], cost; } C[40];
enum { MOST = 1 << 15, MADDCLASS = 3, FMACLASS = 4, ST = 4 };
typedef struct { int by, extra, floor; } Source;             /* ready at the result of operation by (or -1) plus extra, not before floor */
typedef struct { int at, unknown, result, waiting; short pipes, latency, cost, cls, quick, vector; Source end; int pipe; } Op;
static double flow;                                          /* the mean time at which results come, from the end of the pass before */
static double simulate(Block *b, Code *c, int open) {       /* cycles a pass; open: no limits but latencies */
    static Op op[MOST]; static struct { int who, extra, next; } wake[4 * MOST]; static Source reg[96], word[MAXV]; static u8 lbusy[4 * MOST + 999]; static int queue[5][256]; static u8 bus[4 * MOST + 999]; int pending[5] = {0}, turns[16] = {0}, lean = 0, held = 0, spent = 0, ago[4][5] = {0};
    int passes = b->loop ? 4 : 1, per = c->n + b->loop, total = per * passes, z = b->wide == 64, nwake = 0, sent = 0, entered = 0, retired = 0, n[5] = {0}, old[5] = {0}, busy[5] = {0}, turn = 0, flying = 0, queued = 0, mark[8] = {0};
    if (total > MOST) return 1e9;
    memset(lbusy, 0, 4 * total + 999); memset(bus, 0, 4 * total + 999); for (int k = 0; k < 96; k++) reg[k] = (Source){-1}; for (int k = 0; k < b->words; k++) word[k] = (Source){-1};
#define NEED(s, more) do { Source q = s; int e = q.extra + (more); if (q.floor > o->at) o->at = q.floor; if (q.by >= 0) { Op *p = &op[q.by]; \
        if (p->result < FAR) { if (p->result + e >= o->at) o->quick = p->latency == 1 && !e, o->at = p->result + e; } else wake[nwake].who = sent, wake[nwake].extra = e, wake[nwake].next = p->waiting, p->waiting = nwake++, o->unknown++; } } while (0)
#define BIND(s) do { int low = -1, next = -1, high = 0, m = o->pipes, *from = &turns[M.own ? m & 15 : 0]; \
        for (int j = 4; j >= 0; j--) if (m >> j & 1) { if (old[j] > high) high = old[j]; if (low < 0 || old[j] < old[low]) next = low, low = j; else if (next < 0 || old[j] < old[next]) next = j; } \
        if (M.intel || next < 0) s = low; \
        else if (high - old[low] >= (m == 15 ? M.level : M.level + 2) || (m != 15 && high - old[low] >= M.level - 1 && ++lean & 1)) s = m == 15 && old[next] - old[low] < M.level - 1 && ++lean & 1 ? next : low; \
        else for (int j = 0; s < 0; j++) if (m >> (*from + j & 3) & 1) s = *from + j & 3; } while (0)
#define TAKE(s) do { if (s < 4) turns[M.own ? o->pipes & 15 : 0] = s + 1; old[s] += M.intel; pending[s]++; } while (0)
    for (int t = 0; retired < total; t++) {
        if (t > 3 * total + 200) return 1e9;
        for (int k = 0; k < (open ? MOST : 8) && retired < sent; k++) { Op *o = &op[retired]; int done = o->result;
            if (!o->pipes) { done = o->end.floor; if (o->end.by >= 0) { int r = op[o->end.by].result; if (r >= FAR) break; if (r + o->end.extra > done) done = r + o->end.extra; } }
            if (done > t) break;
            flying -= o->vector; if (++retired % per == 0) mark[retired / per] = t; }
        int fused = 0;
        for (int p = 0; p < 5; p++) { ago[t & 3][p] = pending[p]; old[p] = ago[t - M.delay & 3][p];
            for (int k = 0, again = p == ST && M.stores[0] == 1 ? 2 : 1; k < n[p] && (open || (busy[p] <= t && !(p == ST && fused && M.clash))); k++) { Op *o = &op[queue[p][k]]; if (o->unknown || o->at > t || (M.bus && !open && bus[t + o->latency] >> p & 1)) continue;
                if (M.slow && o->quick && o->at == t && !open && p < ST) { int young = 0, mate = p ^ 2, me = queue[p][k]; for (int j = n[mate]; j-- && queue[mate][j] > me;) young++; if (young + n[p] - k > M.slow) continue; }
                o->result = t + o->latency; bus[o->result] |= 1 << p; pending[p]--; if (!open && (o->cost > 1 || !--again)) busy[p] = t + o->cost; fused |= p == 1 && o->cls == FMACLASS;
                for (int w = o->waiting; w >= 0; w = wake[w].next) { Op *x = &op[wake[w].who]; int r = o->result + wake[w].extra; x->unknown--; if (r >= x->at) x->quick = o->latency == 1 && !wake[w].extra, x->at = r; }
                memmove(&queue[p][k], &queue[p][k + 1], (--n[p] - k) * sizeof(int)); k--; } }
        for (int k = 0; k < (open ? MOST : M.width) && entered < sent; entered++) { Op *o = &op[entered]; if (!o->pipes) continue;
            int s = o->pipe; if (s < 0) BIND(s);
            if (open) { for (s = 0; n[s] > 250;) s++; if (s > 4) break; }
            else if (M.intel ? n[0] + n[1] + n[2] + n[ST] >= M.sched : s == ST ? n[ST] >= M.sched : n[s] + n[s ^ 2] >= M.sched) break;
            if (o->pipe < 0) TAKE(s);
            queue[s][n[s]++] = entered; if (o->at <= t) o->at = t + 1, o->quick = 0; queued--; k++; }
        for (int k = 0; k < (open ? 64 : M.front) && sent < total; k++, sent++) { int i = sent % per; Op *o = &op[sent];
            static Ins tail = {-2, -1, -1, -1}; Ins *x = i < c->n ? &c->i[i] : &tail; Form *f = x->form >= 0 ? &F[x->form] : 0; Unit *u = x->unit >= 0 ? &b->u[x->unit] : 0;
            int wide = f && f->width == 64, cls = f ? f->cls[x->var] : x->form == -1 ? u->cls : 0, vector = f && x->d >= 0, own = u && (!f || x->value >= 0 || x->d < 0);
            Home *h = x->home >= 0 ? &b->h[x->home] : 0; int stores = h && (f ? f->writes : u->writes), pipes = stores && f ? 1 << ST : C[cls].pipes[M.intel ? z : wide];
            if (open ? sent - retired >= 1200 : (sent - retired >= M.rob || (vector && flying >= M.prf) || (pipes && queued >= M.nsq))) break;
            if (x->form == -2 && x->d > 12 && !open) { if (k && !held) break; if ((held = !held)) break; }
            if (M.budget && !open && b->wide == 32) { if (spent > (t + 1L) * M.budget) break; if (spent < (t - 2L) * M.budget) spent = (t - 2L) * M.budget; spent += 100 * !!pipes + (h && !stores ? h->size > 8 ? 100 : 50 : 0); }
            if (!i) for (int q = 0; q < b->nh; q++) if (b->h[q].moving) for (int j = 0; j < b->h[q].words; j++) word[b->h[q].word + j] = (Source){-1};
            *o = (Op){t + 1, 0, FAR, -1, pipes, stores ? 1 : C[cls].latency[wide], stores ? (M.stores[h->size == 64] + 1) / 2 : wide ? C[cls].cost : 1, cls, 0, vector, {-1, 0, t + 1}, -1};
            if (pipes && M.early && !open) { int s = -1; BIND(s); TAKE(s); o->pipe = s; }
            Source v = {-1, 0, t + 1};
            if (h && !(stores && f)) { int a = t + 1, big = h->size == 64; if (!open) { while (lbusy[a] >= M.loads[big]) a++; lbusy[a] += big ? M.loads[0] / M.loads[1] : 1; }
                v.floor = a + M.load; for (int j = 0; j < h->words; j++) { Source w = word[h->word + j]; if (w.by > v.by) v.by = w.by, v.extra = w.extra; if (w.floor > v.floor) v.floor = w.floor; } }
            if (own) for (u64 m = u->rd; m; m &= m - 1) { Source w = reg[32 + __builtin_ctzll(m)]; if (pipes) NEED(w, 0); else if (w.by > v.by || w.floor > v.floor) v = w; }
            if (pipes) { NEED(v, 0); for (int j = 0; j < f->nsrc; j++) if (!(x->var && j == f->rm)) { Source w = reg[x->r[j]]; NEED(w, w.by >= 0 && op[w.by].cls == MADDCLASS && cls != MADDCLASS ? M.bypass[z] : 0); }
                if (stores) { Source w = reg[x->r[0]]; w.extra += M.forward[h->size == 64]; w.floor += M.forward[h->size == 64]; for (int j = 0; j < h->words; j++) word[h->word + j] = w; }
                v = (Source){sent, 0, 0}; queued++; }
            else { if (f && f->move && !x->var) v = reg[x->r[0]]; else if (f && f->nsrc && !h) v = reg[x->r[0]];
                v.extra += C[cls].latency[wide]; v.floor += C[cls].latency[wide]; o->end = v; o->result = 0;
                if (stores) for (int j = 0; j < h->words; j++) word[h->word + j] = (Source){v.by, v.extra + 5, v.floor + 5}; }
            if (vector) reg[x->d] = v, flying++;
            if (own) for (u64 m = u->wr; m; m &= m - 1) reg[32 + __builtin_ctzll(m)] = v; }
    }
    long sum = 0, many = 1; for (int k = total - per * (1 + b->loop); k < total - per * b->loop; k++) if (op[k].pipes) sum += op[k].result, many++;
    flow = sum / (double)many - (b->loop ? mark[2] : 0);
    return b->loop ? (mark[4] - mark[2]) / 2. : mark[1];
}
/* heat: the cycles that the code has to take for its weighted count of operations a cycle to stay under the threshold of the clock (cores.py).
 * paced: the aim of the search, in which each cycle short of that counts twice. */
static struct { double threshold, load, operand, broadcast, store, scalar, cls[40]; } H;
static double heat(Block *b, Code *c) { double s = 0;
    for (Ins *x = c->i; H.threshold && x < c->i + c->n; x++) { Form *f = x->form >= 0 ? &F[x->form] : 0;
        if (!f) { s += x->form == -1 ? H.scalar : 0; continue; }
        if (!f->move && !f->writes) s += H.cls[f->cls[x->var]];
        if (x->home >= 0) s += f->writes ? H.store : b->h[x->home].size <= 8 ? H.broadcast : f->move ? H.load : H.operand; }
    return H.threshold ? s / H.threshold : 0; }
static double paced(double cycles, double hot) { return fmax(cycles, 2 * hot - cycles); }
static double bound(Block *b, Code *c, char *why) {          /* from pipes, loads, stores and dispatch alone */
    double use[16] = {0}, loads = 0, stores = 0, best = (c->n + b->loop) / (double)M.width; strcpy(why, "dispatch");
    for (Ins *x = c->i; x < c->i + c->n; x++) { Form *f = x->form >= 0 ? &F[x->form] : 0; if (!f) continue;
        int wide = f->width == 64, cls = f->cls[x->var]; use[C[cls].pipes[M.intel ? b->wide == 64 : wide]] += wide ? C[cls].cost : 1;
        if (x->home >= 0) { int big = b->h[x->home].size == 64; if (f->writes) stores += M.stores[big] / 2.; else loads += 1. / M.loads[big]; } }
    for (int set = 1; set < 16; set++) { double s = 0; for (int m = 1; m < 16; m++) if (!(m & ~set)) s += use[m]; s /= __builtin_popcount(set); if (s > best + 1e-9) best = s, sprintf(why, "pipes %x", set); }
    if (loads > best) best = loads, strcpy(why, "loads");
    if (stores > best) best = stores, strcpy(why, "stores");
    return best;
}
