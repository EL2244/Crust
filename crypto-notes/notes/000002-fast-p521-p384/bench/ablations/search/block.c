/* One block: from an order of units to instructions with registers, to bytes, and to a time in a model of the core.  Included by climb.c. */
enum { OP, STORE, FIXED, MADD, VAL, JOIN, PERM, NOP, IN = 0, MADE, SUM, MEM, ZERO, ONES, REG = 2, VVVV = 4, RM = 8, IS4 = 16, FAR = 1 << 28, RIP = 16, NONE = 17, CH = 8, MAXV = 1 << 15, MAXU = 1 << 14 };
typedef unsigned __int128 Set; static int first(Set s) { return (u64)s ? __builtin_ctzll(s) : 64 + __builtin_ctzll(s >> 64); }
static Set below(int n) { return n >= 128 ? ~(Set)0 : ((Set)1 << n) - 1; }
typedef struct { u8 head[8], imm[2]; int n, ni, scale; } Proto;
typedef struct { int nsrc, tied, rm, view, element, dfield, field[4], twin, cls[3], width, writes, move; Proto p[2][3]; } Form;
typedef struct { int base, index, scale; long disp; } Alt;
typedef struct { int size, word, words, moving, nalt, slot; Set slots; Alt alt[6]; } Home;      /* slots: those that it overlaps */
typedef struct { int width, kind, fp, home, load, fold, perm, low, input; } Value;
typedef struct { int value, chains, add[2], sub, width, nu, *unit; } Sum;
typedef struct { int kind, npred, *pred, nkill, *kill, nform, form[8], nsrc, src[4], dst, home, writes, sum, sign, joins, nofold, required, store, cls, flags, len, fix, nreader, *reader, nsucc, *succ; u64 rd, wr; u8 *bytes; long target; } Unit;
typedef struct { int in, out, reg, home, store, exit; } Entry;
typedef struct { short form, home, unit, value; signed char var, evex, pre, alt, d, r[4]; u8 len, fix, *code; } Ins;      /* form -1: fixed, -2: no-op; pre 1 {vex3}, 2 {disp32} */
typedef struct { short *order; signed char *chain, *hint, *enc, *on, *reg, *pref, *place, *slot; u8 *use; int pad, weight[2]; } Genes;      /* use: 1 fold, 2 load, 4 drop */
typedef struct { int n, pro, epi; Ins *i, *p, *e; int bytes; u64 hash; u8 *text; } Code;
typedef struct { int nu, nv, ns, nh, ne, nslot, own, loop, free, wide, evex, words; u32 regs; double weight; Unit *u; Value *v; Sum *s; Home *h; Entry *e; int *slot; u8 *edge; Genes g[4]; Code c[2]; size_t gsize; } Block;
static Form *F; static int nf, COPY[3][2], PUT[3][2], CLEAR[2], vexonly;
static struct { u8 b[16]; } nopb[16];
static int wi(int w) { return w >> 5; }

typedef struct { const int *form; int nform, nsrc, src[4], dst, unit, home, from[4], next[4]; } Step;      /* from: unit * 4 + operand that the source came from */
static Step S[MAXV]; static int ns;
static int nu_[MAXV], last_[MAXV], loc[MAXV], home_[MAXV], tgt[MAXV], wid[MAXV], holder[32], need[32], nvv; static u8 active[MAXU];
static Block *B; static Genes *G; static Ins *out; static int no, bad; static Set slots;

/* ---- the order becomes steps on values ---- */
static Step *step(const int *form, int nform, int unit, int dst, int n, int a, int fa, int b, int fb, int c, int fc) {
    Step *s = &S[ns++]; *s = (Step){form, nform, n, {a, b, c}, dst, unit, -1, {fa, fb, fc}}; return s; }
static int fresh(int width) { wid[nvv] = width; return nvv++; }
typedef struct { int acc, from, sign, left, wait, own; } Chain;
static Chain T[MAXU][CH];
static int zero[2];
static void add_value(Sum *s, Chain *c, int u, int v, int from, int sign) {
    if (!c->sign) { c->acc = v; c->from = from; c->sign = sign; c->own = 0; return; }
    int d = fresh(s->width);
    if (sign == c->sign) step(s->add, 2, u, d, 2, v, from, c->acc, c->from, 0, 0);
    else if (c->sign > 0) step(&s->sub, 1, u, d, 2, v, from, c->acc, c->from, 0, 0);
    else step(&s->sub, 1, u, d, 2, c->acc, c->from, v, from, 0, 0), c->sign = 1;
    c->acc = d; c->from = -1; c->own = 1;
}
static void done(Sum *s, int c, int u) {                    /* one member of chain c has been taken */
    Chain *t = T[s - B->s];
    if (--t[c].left) return;
    if (c) { if (t[c].wait >= 0) { int j = t[c].wait; add_value(s, &t[G->chain[j]], j, t[c].acc, t[c].from, t[c].sign); done(s, G->chain[j], j); } return; }
    if (t->sign < 0) step(&s->sub, 1, u, s->value, 2, t->acc, t->from, zero[0], -1, 0, 0);
    else if (t->own && S[ns - 1].dst == t->acc) S[ns - 1].dst = s->value;
    else step(&COPY[wi(s->width)][0], 1, u, s->value, 1, t->acc, t->from, 0, 0, 0, 0);
}
static void realize(void) {
    ns = 0; nvv = B->nv; zero[0] = nvv++; wid[zero[0]] = 16;
    for (int i = 0; i < B->nu; i++) active[i] = B->u[i].kind != STORE || B->u[i].required;
    for (int i = 0; i < B->nu; i++) if (B->u[i].kind == PERM && !(active[i] = G->on[i])) active[B->u[i].store] = 1;
    for (int e = 0; e < B->ne; e++) if (B->e[e].store >= 0) { if (G->place[e] < 0) active[B->e[e].store] = 1; else if (active[B->e[e].store]) { bad = 7; return; } }
    for (int k = 0; k < B->ns; k++) { Sum *s = &B->s[k]; Chain *t = T[k];
        for (int c = 0; c < s->chains; c++) t[c] = (Chain){0, 0, 0, 0, -1};
        for (int j = 0; j < s->nu; j++) if (B->u[s->unit[j]].kind != JOIN) t[G->chain[s->unit[j]]].left++;
        for (int c = s->chains - 1; c > 0; c--) for (int j = 0; j < s->nu; j++) { int u = s->unit[j];      /* a chain joins one with a lower number */
            if (B->u[u].kind == JOIN && B->u[u].joins == c && (active[u] = t[c].left > 0)) t[G->chain[u]].left++; } }
    for (int p = 0; p < B->nu; p++) { int i = G->order[p]; Unit *u = &B->u[i]; if (!active[i]) continue;
        Sum *s = &B->s[u->sum]; Chain *c = u->sum >= 0 ? &T[u->sum][G->chain[i]] : 0;
        switch (u->kind) {
        case VAL: add_value(s, c, i, u->src[0], 4 * i, u->sign); done(s, G->chain[i], i); break;
        case JOIN: { Chain *x = &T[u->sum][u->joins]; if (x->left) x->wait = i; else add_value(s, c, i, x->acc, x->from, x->sign), done(s, G->chain[i], i); break; }
        case MADD: { int d = fresh(s->width), same = c->sign == u->sign;
            step(u->form, u->nform, i, d, 3, u->src[0], 4 * i, u->src[1], 4 * i + 1, same ? c->acc : zero[0], same ? c->from : -1);
            if (same || !c->sign) c->acc = d, c->from = -1, c->sign = u->sign, c->own = 1; else add_value(s, c, i, d, -1, u->sign);
            done(s, G->chain[i], i); break; }
        default: { Step *t = step(u->form, u->nform, i, u->dst, u->nsrc, u->src[0], 4 * i, u->src[1], 4 * i + 1, u->src[2], 4 * i + 2); t->src[3] = u->src[3]; t->from[3] = 4 * i + 3; t->home = u->home; }
        } }
    for (int e = 0; e < B->ne; e++) { Entry *x = &B->e[e];      /* a carried register that waits in a slot: stored as soon as both values allow */
        if (x->reg < 0 || G->place[e] >= 0 || x->in == x->out) continue;
        int at = -1; for (int i = 0; i < ns; i++) { if (S[i].dst == x->out) at = i; for (int k = 0; k < S[i].nsrc; k++) if (S[i].src[k] == x->in) at = i; }
        memmove(S + at + 2, S + at + 1, (ns - at - 1) * sizeof *S); int n = ns; ns = at + 1;
        step(&PUT[wi(B->wide)][B->v[x->out].fp], 1, -1, -1, 1, x->out, -1, 0, 0, 0, 0)->home = B->slot[G->slot[e]]; ns = n + 1; }
}

/* ---- registers ---- */
static int kind(int v) { return v < B->nv ? B->v[v].kind : v == zero[0] ? ZERO : MADE; }
static int cheap(int v) { return home_[v] >= 0 || kind(v) >= ZERO; }
static int alt_of(Home *h, int scale, int vex2) { int best = 0, low = 99;
    for (int a = 0; a < h->nalt; a++) { Alt *x = &h->alt[a]; long d = x->disp;
        int c = x->base >= RIP ? 4 : !d && (x->base & 7) != 5 ? 0 : d % scale == 0 && d / scale >= -128 && d / scale < 128 ? 1 : 4;
        c += x->index != NONE || (x->base & 7) == 4 || x->base == NONE; c += vex2 && (x->base & 8 || (x->index != NONE && x->index & 8));
        if (c < low) low = c, best = a; }
    return best; }
static Ins *emit(int form, int var, int unit, int value, int d, const int *r, int home) {
    Form *f = &F[form]; Ins *x = &out[no++]; int high = d >= 16, enc = unit >= 0 ? G->enc[unit] : 0;
    *x = (Ins){form, home, unit, value, var, 0, 0, 0, d};
    for (int k = 0; k < f->nsrc; k++) x->r[k] = r[k], high |= r[k] >= 16;
    x->evex = high || !f->p[0][var].n || (enc == 1 && f->p[1][var].n);
    if (!f->p[x->evex][var].n) { bad = 1; return x; }
    int two = !x->evex && (f->p[0][var].head[1] & 31) == 1 && !(f->p[0][var].head[2] & 128);
    if (two && enc == 2) x->pre = 1; else if (two && !var && f->twin >= 0 && r[f->rm] >= 8 && r[F[f->twin].rm] < 8) x->form = f->twin;
    if (home >= 0) { x->alt = alt_of(&B->h[home], f->p[x->evex][var].scale, two && !x->pre); if (enc == 3 && (x->evex ? B->regs > 0xffff && (high || !f->p[0][var].n) : 1)) x->pre = 2; }
    return x; }
static void release(int v) { if (loc[v] >= 0) holder[loc[v]] = -1, loc[v] = -1; }
static int claims[128], guest[128], claimed[MAXV];             /* a slot is free while nothing claims it */
static void claim(int h, int n) { for (Set m = B->h[h].slots; m; m &= m - 1) { int k = first(m); if (claims[k] += n) slots &= ~((Set)1 << k); else slots |= (Set)1 << k; } }
static void settle(int v, int h) { if (claimed[v] >= 0) claim(claimed[v], -1); if ((claimed[v] = h) >= 0) claim(h, 1); }
static void leave(int v) { if (home_[v] >= 0 && B->h[home_[v]].slot >= 0 && guest[B->h[home_[v]].slot] == v) guest[B->h[home_[v]].slot] = -1; settle(v, -1); home_[v] = -1; }
static void bury(int v) { release(v); leave(v); }
static void save(int v, int unit) {
    if (cheap(v)) return;
    for (int k = 0; k < B->nslot && !slots; k++) if (guest[k] >= 0 && loc[guest[k]] >= 0) leave(guest[k]);      /* one that has a register gives up its slot */
    if (!slots) { bad = 2; return; }
    int k = first(slots); home_[v] = B->slot[k]; settle(v, home_[v]); guest[k] = v;
    emit(PUT[wi(wid[v])][v < B->nv && B->v[v].fp], 1, unit, -1, -1, &loc[v], home_[v]); }
static int foldable(int v, const Form *f) {
    if (home_[v] < 0 || f->rm < 0 || f->field[f->rm] != RM) return 0;
    int fold = kind(v) == MEM && home_[v] == B->v[v].home ? B->v[v].fold : 1;
    if (fold == 1) return (f->p[0][1].n || f->p[1][1].n) && f->view <= B->h[home_[v]].size && f->view <= wid[v];
    return fold && fold == f->element && f->p[1][2].n && f->view <= wid[v] ? 2 : 0; }
static void fetch(int v, int r, int unit), hold(int v, int r); static u32 reading;
static int take(int v, int at, u32 keep, int low, int want, int unit) {      /* a register for v, from step at on */
    u32 may = B->regs & ~keep & (low ? 0xffff : ~0u); int best = -1, second = -1, end = last_[v];
    if (tgt[v] >= 0 && may >> tgt[v] & 1) { int x = holder[tgt[v]];      /* one that sits here but is wanted elsewhere at the end goes there now */
        if (x >= 0 && last_[x] == ns && tgt[x] >= 0 && holder[tgt[x]] < 0 && !((keep | reading) >> tgt[x] & 1)) fetch(x, tgt[x], unit), release(x), hold(x, tgt[x]);
        if (holder[tgt[v]] < 0) best = tgt[v]; }
    for (int k = 0; k < 32 && best < 0; k++) { int r = (want + k) & 31;
        if (may >> r & 1 && holder[r] < 0) { if (need[r] <= at || need[r] >= end) best = r; else if (second < 0 || need[r] > need[second]) second = r; } }
    if (best < 0) best = second;
    if (best < 0) { long top = -1;
        for (int r = 0; r < 32; r++) if (may >> r & 1) { int x = holder[r]; long d = (long)(nu_[x] - at + 1) * (cheap(x) ? G->weight[kind(x) >= MEM] : slots ? 4 : 1); if (d > top) top = d, best = r; }
        if (best < 0) { bad = 3; return 0; }
        save(holder[best], unit); release(holder[best]); }
    return best; }
static void fetch(int v, int r, int unit) {                  /* v into register r, from wherever it is */
    int fp = v < B->nv && B->v[v].fp;
    if (loc[v] >= 0) emit(COPY[wi(wid[v])][fp], 0, unit, -1, r, &loc[v], -1);
    else if (kind(v) == ZERO) emit(CLEAR[fp], 0, unit, -1, r, 0, -1);
    else if (kind(v) == ONES) emit(B->v[v].load, 0, unit, -1, r, 0, -1);
    else if (home_[v] < 0) bad = 4;
    else if (kind(v) == MEM && home_[v] == B->v[v].home) emit(B->v[v].load, 1, unit, -1, r, 0, home_[v]);
    else emit(COPY[wi(wid[v])][fp], 1, unit, -1, r, &r, home_[v]); }
static void hold(int v, int r) { holder[r] = v; loc[v] = r; }
static void moves(int n, int *to, int *v) {                   /* v[k] into register to[k], all at once */
    u32 ends = 0; for (int k = 0; k < n; k++) ends |= 1u << to[k];
    for (int left = n; left && !bad;) { int moved = 0;
        for (int k = 0; k < n; k++) if (to[k] >= 0) { int x = holder[to[k]], wanted = 0;
            if (x == v[k]) { to[k] = -1; left--; moved = 1; continue; }
            for (int j = 0; j < n; j++) wanted |= to[j] >= 0 && j != k && v[j] == x && loc[x] == to[k];
            if (wanted) continue;
            fetch(v[k], to[k], -1); if (x >= 0 && loc[x] == to[k]) loc[x] = -1;
            holder[to[k]] = v[k]; if (loc[v[k]] < 0) loc[v[k]] = to[k];
            to[k] = -1; left--; moved = 1; }
        if (moved) continue;
        int r = 0, k = 0; while (to[k] < 0) k++;             /* a cycle: one value steps aside */
        for (; r < 32; r++) { int used = !((B->regs & ~ends) >> r & 1); for (int j = 0; j < n; j++) used |= to[j] >= 0 && loc[v[j]] == r; if (!used) break; }
        int x = holder[to[k]];
        if (r == 32) { slots &= below(B->own); save(x, -1); release(x); continue; }
        fetch(x, r, -1); holder[to[k]] = -1; if (holder[r] >= 0) release(holder[r]); hold(x, r); } }
static void allocate(Code *c) {
    int to[128], v[128], n = 0; out = c->i; no = 0; slots = below(B->nslot);
    for (int k = 0; k < nvv; k++) nu_[k] = FAR, last_[k] = -1, loc[k] = -1, tgt[k] = -1, home_[k] = claimed[k] = -1;
    for (int k = 0; k < 128; k++) claims[k] = 0, guest[k] = -1;
    for (int k = 0; k < B->nv; k++) { Value *x = &B->v[k]; wid[k] = x->width; if (x->kind == MEM && (x->perm < 0 || active[B->u[x->perm].store])) home_[k] = x->home; }
    for (int r = 0; r < 32; r++) holder[r] = -1, need[r] = -1;
    for (int e = 0; e < B->ne; e++) { Entry *x = &B->e[e]; int p = G->place[e];
        if (x->store >= 0 && !active[x->store]) home_[x->in] = -1;
        if (p < 0 && x->reg >= 0) claim(home_[x->in] = B->slot[G->slot[e]], 1);
        if (p >= 0 && x->in >= 0) hold(x->in, p);
        if (p >= 0 && x->out >= 0) { nu_[x->out] = last_[x->out] = ns; if (tgt[x->out] < 0) tgt[x->out] = p; to[n] = p; v[n++] = x->out; } }
    for (int i = ns - 1; i >= 0; i--) { Step *s = &S[i];
        for (int k = 0; k < s->nsrc; k++) s->next[k] = nu_[s->src[k]];
        for (int k = 0; k < s->nsrc; k++) { int x = s->src[k]; nu_[x] = i; if (last_[x] < 0) last_[x] = i; }
        if (s->dst >= 0 && tgt[s->dst] >= 0) { int t = F[s->form[0]].tied; need[tgt[s->dst]] = i;
            if (t >= 0 && s->next[t] == FAR && tgt[s->src[t]] < 0 && kind(s->src[t]) != ZERO) tgt[s->src[t]] = tgt[s->dst]; } }
    for (int e = 0; e < B->ne; e++) if (B->e[e].in >= 0 && nu_[B->e[e].in] == FAR) release(B->e[e].in);
    for (int k = 0; k < B->nv; k++) if (B->v[k].input && home_[k] >= 0 && nu_[k] < FAR) settle(k, home_[k]);
    for (int i = 0; i < ns && !bad; i++) { Step *s = &S[i]; int u = s->unit; Unit *U = u >= 0 ? &B->u[u] : 0; u32 keep = reading = 0;
        for (int k = 0; k < s->nsrc; k++) if (loc[s->src[k]] >= 0) keep |= 1u << loc[s->src[k]];
        if (U && U->kind == STORE) claim(U->home, 1);
        for (int k = 0; U && k < U->nkill; k++) { int x = U->kill[2 * k]; if (home_[x] != U->kill[2 * k + 1]) continue;
            if (nu_[x] < FAR && loc[x] < 0) { int r = take(x, i, keep, 0, G->pref[x], u); fetch(x, r, u); hold(x, r); keep |= 1u << r; }
            leave(x); }
        if (U && U->kind == STORE) { for (Set m = B->h[U->home].slots; m; m &= m - 1) { int k = first(m), x = guest[k]; if (x < 0) continue;
                if (loc[x] < 0) { int r = take(x, i, keep, 0, 0, u); fetch(x, r, u); hold(x, r); keep |= 1u << r; }
                leave(x); } }
        if (U && U->kind == FIXED) { out[no++] = (Ins){-1, U->home, u, -1, .len = U->len}; continue; }
        if (U && U->kind == NOP) { if (G->on[u]) out[no++] = (Ins){-2, -1, u, -1, .d = G->on[u], .len = G->on[u] >= 12 ? 1 + 4 * (G->on[u] > 12) : G->on[u] == 11 ? 2 : G->on[u]}; continue; }
        int best = 0, low = 999, var = 0, r[4] = {0}, hint = U ? G->hint[u] : 0;
        for (int j = 0; j < s->nform; j++) { int m = (j + hint) % s->nform, cost = 0, w = 0; Form *f = &F[s->form[m]];
            for (int k = 0; k < s->nsrc; k++) { int x = s->src[k], use = s->from[k] >= 0 ? G->use[s->from[k]] : 0;
                if (k == f->tied) cost += loc[x] < 0 ? 8 : s->next[k] == FAR || (use & 4 && cheap(x)) ? 0 : 10;
                else if (loc[x] >= 0) cost += loc[x] >= 16 && !f->p[1][0].n && f->rm != -2 ? 10 : 0;
                else if (k == f->rm && !(U && U->nofold) && !(use & 2) && (use & 1 || s->next[k] > i + 12) && (w = foldable(x, f))) {
                    for (int q = 0; q < s->nsrc; q++) if (q != k && s->src[q] == x) w = 0;
                    cost += w ? 1 : 10; }
                else cost += 10; }
            if (cost < low) low = cost, best = s->form[m], var = w; }
        Form *f = &F[best]; int vex = !f->p[1][f->rm == -2 ? 1 : var].n, d = -1;
        for (int k = 0; k < s->nsrc; k++) { int x = s->src[k]; if (k == f->tied || (var && k == f->rm)) continue;
            if (loc[x] < 0 || (vex && loc[x] >= 16)) { int q = take(x, i, keep, vex || (x < B->nv && B->v[x].low), x < B->nv ? G->pref[x] : 0, u); fetch(x, q, u); release(x); hold(x, q); keep |= 1u << q; }
            r[k] = loc[x]; }
        reading = keep;
        int want = U ? G->reg[u] : 0, lowd = vex || (s->dst >= 0 && s->dst < B->nv && B->v[s->dst].low);
        if (f->tied >= 0) { int k = f->tied, x = s->src[k], use = s->from[k] >= 0 ? G->use[s->from[k]] : 0;
            if (loc[x] >= 0 && !(vex && loc[x] >= 16) && (s->next[k] == FAR || (use & 4 && cheap(x)))) d = loc[x], release(x);
            else d = take(s->dst, i, keep, lowd, want, u), fetch(x, d, u);
            r[k] = d; }
        int home = var ? home_[s->src[f->rm]] : s->home;
        for (int k = 0; k < s->nsrc; k++) { int x = s->src[k]; nu_[x] = s->next[k];
            if (nu_[x] == FAR) release(x);
            else if (loc[x] >= 0 && s->from[k] >= 0 && G->use[s->from[k]] & 4 && (!U || U->kind != STORE)) save(x, u), release(x); }
        if (s->dst >= 0 && d < 0) { keep = 0; for (int k = 0; k < s->nsrc; k++) if (loc[s->src[k]] >= 0) keep |= 1u << loc[s->src[k]];
            d = take(s->dst, i, keep, lowd, want, u); }
        emit(best, f->rm == -2 ? 1 : var, u, s->dst < B->nv ? s->dst : -1, d, r, home);
        for (int k = 0; k < s->nsrc; k++) if (nu_[s->src[k]] == FAR) bury(s->src[k]);
        if (U && U->kind == STORE && nu_[s->src[0]] < FAR) { int x = s->src[0]; if (home_[x] < 0 && wid[x] <= B->h[home].size) home_[x] = home, settle(x, home); if (G->use[4 * u] & 4 && cheap(x)) release(x); }
        if (U && U->kind == STORE) { for (int k = 0; k < U->nreader; k++) { int x = U->reader[k]; if (nu_[x] < FAR && claimed[x] < 0) settle(x, B->v[x].home); } if (!U->flags) claim(U->home, -1); }
        if (s->dst >= 0) { if (holder[d] >= 0) release(holder[d]); release(s->dst); if (nu_[s->dst] < FAR) { hold(s->dst, d); if (U && G->use[4 * u] & 8 && slots) save(s->dst, u), release(s->dst); } } }
    moves(n, to, v); c->n = no; c->pro = c->epi = 0;
    if (!B->free || bad) return;
    for (int side = 0; side < 2; side++) { out = side ? c->e : c->p; no = n = 0;      /* before the loop, and after it */
        for (int r = 0; r < 32; r++) holder[r] = -1;
        for (int e = 0; e < B->ne; e++) { Entry *x = &B->e[e]; int p = G->place[e], a = side ? x->out : x->in, from = side ? p : x->reg, dest = side ? x->reg : p;
            if (a < 0 || (side && !x->exit)) continue;
            int y = fresh(wid[a] < B->wide ? B->wide : wid[a]), h = x->reg >= 0 ? (p < 0 ? B->slot[G->slot[e]] : -1) : x->home; loc[y] = claimed[y] = -1; home_[y] = from >= 0 ? -1 : h;
            if (from >= 0) hold(y, from);
            if (dest >= 0) { if (from < 0 && x->reg < 0) y = a, loc[y] = -1, home_[y] = h; to[n] = dest; v[n++] = y; }
            else if (from >= 0 && (x->reg >= 0 || !active[x->store])) emit(PUT[wi(B->h[h].size)][B->v[a].fp], 1, -1, -1, -1, &from, h); }
        moves(n, to, v); *(side ? &c->epi : &c->pro) = no; }
}

/* ---- bytes ---- */
static int encode(Block *b, Ins *x, u8 *o, long at) {
    if (x->form == -2) { memcpy(o, nopb[x->d].b, x->len); return x->len; }
    if (x->form == -1) { Unit *u = &b->u[x->unit]; memcpy(o, u->bytes, u->len); if (u->fix >= 0) { int32_t d = u->target - at; memcpy(o + (x->fix = u->fix), &d, 4); } return u->len; }
    Form *f = &F[x->form]; Proto *p = &f->p[x->evex][x->var]; u8 h[8], imm[2]; int m = p->n - 1, e = x->evex, n;
    memcpy(h, p->head, 8); memcpy(imm, p->imm, 2);
    int swap = f->move && !e && !x->var && !x->pre && x->r[0] >= 8 && x->d < 8;
    if (swap) h[m - 1] = h[m - 1] == 0x6f ? 0x7f : h[m - 1] + 1;
    for (int k = -1; k < f->nsrc; k++) { int w = k < 0 ? f->dfield : f->field[k], r = k < 0 ? x->d : x->r[k];
        if (k >= 0 && k == f->rm && x->var) continue;
        if (swap) w = REG + RM - w;
        if (w & REG) h[m] |= (r & 7) << 3, h[1] &= ~((r & 8) << 4 | (r & 16));
        if (w & VVVV) { h[2] &= ~((r & 15) << 3); if (e) h[3] &= ~((r & 16) >> 1); }
        if (w & RM) h[m] |= r & 7, h[1] &= ~((r & 8) << 2 | (r & 16) << 2);
        if (w & IS4) imm[p->ni - 1] |= r << 4; }
    Alt *a = x->var ? &b->h[x->home].alt[x->alt] : 0;
    if (a) { if (a->base < RIP) h[1] &= ~((a->base & 8) << 2); if (a->index != NONE) h[1] &= ~((a->index & 8) << 3); }
    if (!e && x->pre != 1 && (h[1] & 0x7f) == 0x61 && !(h[2] & 128)) o[0] = 0xc5, o[1] = (h[1] & 128) | (h[2] & 127), o[2] = h[3], o[3] = h[4], n = 4;
    else memcpy(o, h, 8), n = p->n;
    if (a) { u8 *q = &o[n - 1]; long d = a->disp; int sib = a->index != NONE || a->base == NONE || (a->base & 7) == 4, size;
        if (a->base == RIP) { *q |= 5; d -= at + n + 4 + p->ni; size = 4; x->fix = n; }
        else { size = a->base == NONE ? 4 : x->pre == 2 ? 4 : !d && (a->base & 7) != 5 ? 0 : d % p->scale == 0 && d / p->scale >= -128 && d / p->scale < 128 ? 1 : 4;
            *q |= (a->base == NONE ? 0 : size == 4 ? 128 : size << 6) | (sib ? 4 : a->base & 7);
            if (sib) o[n++] = __builtin_ctz(a->scale) << 6 | (a->index == NONE ? 4 : a->index & 7) << 3 | (a->base == NONE ? 5 : a->base & 7);
            if (size == 1) d /= p->scale; }
        int32_t w = d; memcpy(o + n, &w, 4); n += size; }
    memcpy(o + n, imm, 2); return n + p->ni;
}
static int build(Block *b, Genes *g, Code *c) {
    B = b; G = g; bad = 0; realize(); if (!bad) allocate(c); if (bad) return 0;
    u8 *o = c->text; u64 h = g->pad;
    for (int part = 0; part < 3; part++) { Ins *x = part == 0 ? c->i : part == 1 ? c->p : c->e;
        for (int n = part == 0 ? c->n : part == 1 ? c->pro : c->epi; n--; x++) x->code = o, o += x->len = encode(b, x, o, 0);
        h = h * 31 + (o - c->text); }
    c->bytes = o - c->text; memset(o, 0, 8);
    for (u64 *p = (u64 *)c->text; (u8 *)p < o; p++) h = (h ^ *p) * 0x9e3779b97f4a7c15, h ^= h >> 29;
    c->hash = h; return 1;
}
