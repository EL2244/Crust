/* A start: a list schedule over three passes with pipes, latencies, a limit on live values, and chains of sums opened as they are needed.
 * The priorities are bred against the model, or against time where a timed search follows.  Included by climb.c. */
enum { PASSES = 3 };
typedef struct { int registers, urgent, ahead, parallel, lead, late; float *rank; } Plan;
static int timed;
static int (*user)[2], *ufirst, *lat_, *pipes_, *hold_;        /* users of each value: unit, operand */
static void survey(Block *b) {
    ufirst = realloc(ufirst, (b->nv + 2) * sizeof(int)); user = realloc(user, 4 * b->nu * sizeof *user); memset(ufirst, 0, (b->nv + 2) * sizeof(int));
    lat_ = realloc(lat_, 3 * b->nu * sizeof(int)); pipes_ = lat_ + b->nu; hold_ = pipes_ + b->nu;
    for (int u = 0; u < b->nu; u++) for (int k = 0; k < b->u[u].nsrc; k++) ufirst[b->u[u].src[k] + 2]++;
    for (int v = 0; v < b->nv; v++) ufirst[v + 2] += ufirst[v + 1];
    for (int u = 0; u < b->nu; u++) { Unit *x = &b->u[u]; for (int k = 0; k < x->nsrc; k++) { int *p = user[ufirst[x->src[k] + 1]++]; p[0] = u; p[1] = k; }
        Form *f = x->kind == VAL || x->kind == JOIN ? &F[b->s[x->sum].add[0]] : x->nform ? &F[x->form[0]] : 0; int wide = f && f->width == 64, c = f ? f->cls[f->rm == -2] : x->cls;
        lat_[u] = x->kind == STORE ? 0 : C[c].latency[wide]; pipes_[u] = x->kind == STORE ? 0 : C[c].pipes[M.intel ? b->wide == 64 : wide]; hold_[u] = wide ? C[c].cost : 1; } }
static int meets(Block *b, int h, int k) { return b->h[h].word < b->h[k].word + b->h[k].words && b->h[k].word < b->h[h].word + b->h[h].words; }
static void heights(Block *b, Genes *g, float *rank) {         /* the longest way from a unit to the end of the next pass */
    static float value[MAXV]; int fw = M.forward[b->wide == 64]; memset(value, 0, sizeof value);
    for (int round = 0; round <= b->loop; round++) {
        if (round) { for (int e = 0; e < b->ne; e++) if (b->e[e].in >= 0 && b->e[e].out >= 0 && value[b->e[e].in] > value[b->e[e].out]) value[b->e[e].out] = value[b->e[e].in]; }
        for (int u = b->nu - 1; u >= 0; u--) { Unit *x = &b->u[u]; float h = 0;
            if (x->kind == STORE) { for (int k = 0; k < x->nreader; k++) h = fmax(h, value[x->reader[k]] + fw);
                if (round && x->flags & 1) for (int v = 0; v < b->nv; v++) if (b->v[v].input && meets(b, b->v[v].home, x->home)) h = fmax(h, value[v] + fw); }
            else if (x->sum >= 0) h = value[b->s[x->sum].value] + lat_[u] + (x->kind == MADD ? 3 : 0);
            else if (x->dst >= 0) h = x->kind == PERM && !g->on[u] ? 0 : value[x->dst] + lat_[u];
            rank[u] = h; for (int k = 0; k < x->nsrc; k++) if (h > value[x->src[k]]) value[x->src[k]] = h; } } }
static int schedule(Block *b, Genes *g, Plan *P) {
    static int need[PASSES][MAXU], soon[PASSES][MAXU], start[PASSES][MAXU], chain[PASSES][MAXU], left[PASSES][MAXV], pool[PASSES * MAXU], made[MAXV], waitv[PASSES][MAXV], atv[PASSES][MAXV];
    static struct { int ready[CH], sign[CH], open, used, terms, done; } sum[PASSES][MAXU]; static u8 busy[1 << 16];
    int passes = b->loop ? PASSES : 1, n = 0, todo[PASSES] = {0}, live[PASSES] = {0}, idle[PASSES] = {0}, fw = M.forward[b->wide == 64], port = 0, nu = b->nu;
    memset(busy, 0, sizeof busy);
#define SKIP(i_) (b->u[i_].kind == NOP || b->u[i_].kind == JOIN || (b->u[i_].kind == PERM && !g->on[i_]))
#define ARRIVE(p_, v_, t_) do { int P_ = p_, V_ = v_; if ((t_) > atv[P_][V_]) atv[P_][V_] = (t_); if (!--waitv[P_][V_]) for (int q = ufirst[V_]; q < ufirst[V_ + 1]; q++) { int Y_ = user[q][0]; if (SKIP(Y_)) continue; \
        if (atv[P_][V_] > soon[P_][Y_]) soon[P_][Y_] = atv[P_][V_]; if (!--need[P_][Y_]) pool[n++] = P_ * nu + Y_; } } while (0)
    for (int p = 0; p < passes; p++) { memset(sum[p], 0, b->ns * sizeof **sum);
        for (int v = 0; v < b->nv; v++) { Value *x = &b->v[v]; atv[p][v] = left[p][v] = 0; waitv[p][v] = x->kind == MADE || x->kind == SUM || (x->perm >= 0 && g->on[x->perm]); }
        for (int e = 0; e < b->ne; e++) { Entry *x = &b->e[e]; if (x->in >= 0 && g->place[e] >= 0) { live[p]++; if (p && x->out != x->in && x->out >= 0) waitv[p][x->in]++; } if (x->out >= 0 && g->place[e] >= 0) left[p][x->out]++; }
        for (int u = 0; u < nu; u++) { Unit *x = &b->u[u]; start[p][u] = -1; soon[p][u] = need[p][u] = 0; if (SKIP(u)) continue;
            todo[p]++; if (x->sum >= 0) sum[p][x->sum].terms++;
            for (int k = 0; k < x->nsrc; k++) left[p][x->src[k]]++;
            if (x->kind == STORE) { for (int k = 0; k < x->nreader; k++) if (!(b->v[x->reader[k]].perm >= 0 && g->on[b->v[x->reader[k]].perm])) waitv[p][x->reader[k]]++; } } }
    for (int v = 0; v < b->nv; v++) { made[v] = -1; if (b->loop && b->v[v].input && !(b->v[v].perm >= 0 && g->on[b->v[v].perm])) for (int u = 0; u < nu; u++) if (b->u[u].kind == STORE && b->u[u].flags & 1 && meets(b, b->v[v].home, b->u[u].home)) made[v] = u;
        for (int e = 0; e < b->ne; e++) if (b->e[e].in == v && g->place[e] >= 0) made[v] = -1;
        for (int p = 1; p < passes; p++) waitv[p][v] += made[v] >= 0; }
    for (int p = 0; p < passes; p++) for (int u = 0; u < nu; u++) { Unit *x = &b->u[u]; if (SKIP(u)) continue;
        for (int k = 0; k < x->nsrc; k++) need[p][u] += waitv[p][x->src[k]] > 0;
        for (int k = 0; k < x->npred; k++) { Unit *y = &b->u[x->pred[k]]; need[p][u] += y->kind == FIXED || y->kind == STORE || (y->kind == OP && (y->home >= 0 || y->wr || x->wr)); }
        if (!need[p][u]) pool[n++] = p * nu + u; }
    for (int t = 0, oldest = 0; oldest < passes; t++) {
        if (t > 60000) return 0;
        for (int i = 1; i < n; i++) { int x = pool[i], j = i; for (; j && (pool[j - 1] / nu > x / nu || (pool[j - 1] / nu == x / nu && P->rank[pool[j - 1] % nu] < P->rank[x % nu])); j--) pool[j] = pool[j - 1]; pool[j] = x; }
        for (int p = oldest; p < passes; p++) { idle[p]++;
            for (int k = 0; k < b->ns; k++) { typeof(**sum) *s = &sum[p][k]; if (s->done || s->open <= (s->terms ? P->parallel < s->terms ? P->parallel : s->terms : 1) || (busy[t] & 15) == 15) continue;
                int a = -1, c = -1, j = 0; for (int i = 0; i < s->used; i++) if (s->sign[i] && s->ready[i] <= t && (a < 0 || !s->terms || s->sign[i] == s->sign[a])) { if (a < 0) a = i; else c = i; }
                if (c < 0) continue;
                while (b->u[b->s[k].unit[j]].kind != JOIN || b->u[b->s[k].unit[j]].joins != c) j++;
                int u = b->s[k].unit[j], free_ = pipes_[u] & ~busy[t]; if (!free_) continue;
                busy[t] |= 1 << (31 - __builtin_clz(free_)); start[p][u] = t; chain[p][u] = a; s->ready[a] = t + lat_[u] + P->late; if (s->sign[c] > 0) s->sign[a] = 1; s->sign[c] = 0; s->open--; live[p]--; idle[p] = 0;
                if (!s->terms && s->open == 1) { s->done = 1; int v = b->s[k].value; ARRIVE(p, v, s->ready[a]); for (int e = 0; p + 1 < passes && e < b->ne; e++) if (b->e[e].out == v && b->e[e].in >= 0 && g->place[e] >= 0) ARRIVE(p + 1, b->e[e].in, s->ready[a]); } } }
        int m = n, kept = 0; float lead = -1;
        for (int i = 0; i < m; i++) { int p = pool[i] / nu, u = pool[i] % nu, c = -1, pipes = pipes_[u], grow = 0, lat = lat_[u] + (P->late && lat_[u] == 1); Unit *x = &b->u[u]; typeof(**sum) *s = x->sum >= 0 ? &sum[p][x->sum] : 0;
            if (soon[p][u] > t || (p > oldest && todo[p - 1] > P->ahead)) goto keep;
            if (lead < 0) lead = P->rank[u];
            if (s) { int wait = FAR; for (int k = 0; k < s->used; k++) if (s->sign[k] && (x->kind == VAL || s->sign[k] == x->sign)) { if (s->ready[k] <= t) c = k; else if (s->ready[k] - t < wait) wait = s->ready[k] - t; }
                if (s->used < b->s[x->sum].chains && (x->kind == VAL ? c < 0 || s->open < P->parallel : c < 0 && (wait == FAR || (wait > 1 && p == oldest && lead - P->rank[u] <= P->urgent && s->open < P->parallel)))) { c = s->used; grow = 1; if (x->kind == VAL) pipes = lat = 0; }
                if (c < 0 && wait == FAR) for (int k = 0; k < s->used; k++) if (s->sign[k] && s->ready[k] <= t) c = k;
                if (c < 0) goto keep; }
            else grow = x->dst >= 0;
            for (int k = 0; k < x->nsrc; k++) { int same = 1, first = 1; for (int j = 0; j < x->nsrc; j++) if (j != k && x->src[j] == x->src[k]) same++, first &= j > k; grow -= first && left[p][x->src[k]] == same && b->v[x->src[k]].kind <= SUM; }
            if (grow > 0 && live[p] >= P->registers && idle[p] < 3) goto keep;
            int free_ = pipes & ~busy[t] & (hold_[u] > 1 ? ~busy[t + 1] : 15);
            if ((pipes && !free_) || (x->kind == STORE && port > 2 * t)) goto keep;
            if (pipes) { int q = 1 << (31 - __builtin_clz(free_)); busy[t] |= q; if (hold_[u] > 1) busy[t + 1] |= q; }
            if (x->kind == STORE) port = (port > 2 * t ? port : 2 * t) + M.stores[b->wide == 64];
            start[p][u] = t; todo[p]--; live[p] += grow; idle[p] = 0; for (int k = 0; k < x->nsrc; k++) left[p][x->src[k]]--;
            int v = x->dst, at = t + lat;
            if (s) { if (c == s->used) s->used++, s->open++, s->sign[c] = x->sign; else if (x->sign > 0) s->sign[c] = 1;
                chain[p][u] = c; s->ready[c] = at; v = -1; if (!--s->terms && s->open == 1) s->done = 1, v = b->s[x->sum].value; }
            if (v >= 0) { ARRIVE(p, v, at); for (int e = 0; p + 1 < passes && e < b->ne; e++) if (b->e[e].out == v && b->e[e].in >= 0 && b->e[e].in != v && g->place[e] >= 0) ARRIVE(p + 1, b->e[e].in, at); }
            if (x->kind == STORE) { for (int k = 0; k < x->nreader; k++) { int y = x->reader[k]; if (!(b->v[y].perm >= 0 && g->on[b->v[y].perm])) ARRIVE(p, y, t + fw); }
                for (int y = 0; p + 1 < passes && x->flags & 1 && y < b->nv; y++) if (made[y] == u) ARRIVE(p + 1, y, t + fw); }
            if (x->kind == FIXED || x->kind == STORE || x->kind == OP) for (int k = 0; k < x->nsucc; k++) { int y = x->succ[k]; if (SKIP(y) || (x->kind == OP && x->home < 0 && !x->wr && !b->u[y].wr)) continue;
                if (x->kind != STORE && at > soon[p][y]) soon[p][y] = at; if (!--need[p][y]) pool[n++] = p * nu + y; }
            continue;
            keep: pool[kept++] = pool[i]; }
        memmove(pool + kept, pool + m, (n - m) * sizeof(int)); n = kept + n - m;
        while (oldest < passes && !todo[oldest]) { int open = 0; for (int k = 0; k < b->ns; k++) open |= !sum[oldest][k].done; if (open) break; oldest++; } }
    static int key[MAXU], sorted[MAXU]; static u8 seen[MAXU]; int p = passes > 1, top = 0, low = FAR; n = 0;
    for (int u = 0; u < nu; u++) if (start[p][u] >= 0) { if (start[p][u] > top) top = start[p][u]; if (start[p][u] < low) low = start[p][u]; if (b->u[u].sum >= 0) g->chain[u] = chain[p][u]; }
    top += P->lead;
    for (int u = 0; u < nu; u++) if (start[p][u] >= 0) { int memory = b->u[u].home >= 0 && b->u[u].kind != STORE; for (int k = 0; k < b->u[u].nsrc; k++) memory |= b->v[b->u[u].src[k]].kind == MEM; start[p][u] += memory ? 0 : P->lead; }
        else if (b->u[u].kind == NOP) g->on[u] = 0;
    for (int u = nu - 1; u >= 0; u--) { int t = start[p][u]; if (t < 0) { t = b->u[u].kind == NOP ? low + rnd() % (top - low + 1) : top; for (int k = 0; k < b->u[u].nsucc; k++) if (key[b->u[u].succ[k]] / 3 < t) t = key[b->u[u].succ[k]] / 3; if (b->u[u].kind == JOIN) g->chain[u] = 0; }
        key[u] = 3 * t + (b->u[u].kind == NOP ? 2 : b->u[u].kind != VAL); seen[u] = 0; }
    static int count[1 << 18]; memset(count, 0, (3 * top + 6) * sizeof(int)); for (int u = 0; u < nu; u++) count[key[u] + 1]++;
    for (int k = 0; k < 3 * top + 4; k++) count[k + 1] += count[k];
    for (int u = 0; u < nu; u++) sorted[count[key[u]]++] = u;
    void visit(int u) { if (seen[u]) return; seen[u] = 1; for (int k = 0; k < b->u[u].npred; k++) visit(b->u[u].pred[k]); g->order[n++] = u; }
    for (int k = 0; k < nu; k++) visit(sorted[k]);
    return 1; }
static double modelled(Block *b, Code *c); static void accept(Block *b);
static void breed(Block *b, double seconds, int always) {
    survey(b); int regs = __builtin_popcount(b->regs); float *base = malloc(3 * b->nu * sizeof(float)); Plan best = {regs - 4, 4, 100, 2, 6, !!M.slow, base + b->nu}, P; double low = 1e9, start = now(), old = always ? 1e9 : timed ? paced(measure(-1, 32 * O.runs), hot(-1)) : modelled(b, b->c); long n = 0;
    heights(b, b->g, base); memcpy(best.rank, base, b->nu * sizeof(float));
    do { P = best; P.rank = base + 2 * b->nu; copy(b, 1, 0); Genes *g = &b->g[1]; int what = n ? rnd() % 20 : 99, flipped = 0;
        if (what == 0) P.registers = rnd() % 4 ? regs + 3 - rnd() % 16 : 99; if (what == 1) P.urgent = rnd() % 24; if (what == 2) P.ahead = rnd() % (1 + rnd() % 200); if (what == 3) P.parallel = 1 + rnd() % 4;
        if (what == 4 && O.free[3]) for (int u = 0, k = rnd() % 64; u < b->nu; u++) if (b->u[u].kind == PERM && (k == 0 || rnd() % 16 == 0)) g->on[u] = k == 0 ? n & 1 : !g->on[u], flipped = 1;
        if (what == 5 && b->free && b->ne && O.free[4]) { int e = rnd() % b->ne, r = rnd() % 32; for (int k = 0; k < b->ne; k++) if (g->place[k] == r) r = -1;
            if (b->e[e].reg < 0 && (g->place[e] >= 0 || (r >= 0 && b->regs >> r & 1 && !(r > 15 && (b->v[b->e[e].in].low || b->v[b->e[e].out].low))))) g->place[e] = g->place[e] >= 0 ? -1 : r; }
        memcpy(P.rank, best.rank, b->nu * sizeof(float));
        if (what == 6) P.lead = rnd() % 12; if (what == 7) P.late = rnd() & 1;
        if (what >= 9 && what < 99) { float size = 1 + rnd() % 12; int many = 1 + rnd() % 24; while (many--) { int u = rnd() % b->nu; float d = size * ((int)(rnd() % 201) - 100) / 100.;
            if (b->u[u].sum >= 0 && rnd() & 1) for (int k = 0; k < b->s[b->u[u].sum].nu; k++) P.rank[b->s[b->u[u].sum].unit[k]] += d; else P.rank[u] += d; } }
        for (int u = 0; u < 4 * b->nu; u++) g->use[u] = 0;
        if (schedule(b, g, &P) && build(b, g, &b->c[1])) { double x = timed ? phases() + measure(b - blocks, 4 * O.runs) : modelled(b, &b->c[1]); if (timed && x > 0 && (x = paced(x, hot(b - blocks))) <= low) x = paced(measure(b - blocks, 16 * O.runs), hot(b - blocks));
            if (x > 0 && x <= low + (timed ? 0.002 * low : 0.3) * (1 - (now() - start) / seconds)) { low = x; memcpy(best.rank, P.rank, b->nu * sizeof(float)); P.rank = best.rank; best = P; memcpy(b->g->on, g->on, b->nu); memcpy(b->g->place, g->place, b->ne);
                if (x < old) old = x, copy(b, 3, 1), always = -1; } }
    } while (++n < 20 || now() - start < seconds);
    if (always < 0) copy(b, 0, 3); else copy(b, 0, 2);
    build(b, b->g, b->c); printf("block %d: %ld list schedules; live values %d, urgent %d, ahead %d, chains %d, lead %d, late %d; %.1f\n", (int)(b - blocks), n, best.registers, best.urgent, best.ahead, best.parallel, best.lead, best.late, old); free(base); }
