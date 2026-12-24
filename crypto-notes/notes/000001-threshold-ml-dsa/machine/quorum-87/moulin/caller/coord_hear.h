/* Claims, tables and disputes (SPEC.md, COORDINATOR.md). */
static void cheat(findings *F, int p) { if (!memchr(F->cheat, p, F->nc)) F->cheat[F->nc++] = p; }
static void late(findings *F, int p) { if (!memchr(F->silent, p, F->ns)) F->silent[F->ns++] = p; }
static void dispute(findings *F, int p, int q) { if (F->np < 1024) F->pair[F->np][0] = p, F->pair[F->np++][1] = q; }
static int group(const findings *F) { return F->nk; }
void findings_clear(findings *F) { for (int k = 0; k < F->nk; k++) free(F->k[k].x.p); free(F->k); memset(F, 0, sizeof *F); }
static u8 *claimed(findings *F, int g, int slack, int i, int j, int ty, u64 n) { F->k = realloc(F->k, (F->nk + 1) * sizeof *F->k); claim *c = F->k + F->nk++;
  memset(c, 0, sizeof *c); c->i = i; c->j = j; c->group = g; c->slack = slack; c->x.p = malloc(c->x.n = n + 1); c->x.p[0] = ty; return c->x.p + 1; }
static void tagHash(u8 *o, const u8 *tag, const u8 *y, int j, int i) { u8 in[130]; memcpy(in, tag, 64); memcpy(in + 64, y, 64); in[128] = j; in[129] = i; stream(o, 64, 83, in, 130); }
static void claim_view(findings *F, int g, int slack, int i, int j, const u8 *y, int w, const u8 *tag) { u8 *x = claimed(F, g, slack, i, j, 0, 129);
  memcpy(x, y, 64); x[64] = w; tagHash(x + 65, tag, y, j, i); }
static void claim_echo(findings *F, int g, int slack, int i, int j, const u8 *th, const u8 *nm, u64 nn, const u8 *v, u64 vn, const u8 *tag) {
  u8 *x = claimed(F, g, slack, i, j, 1, 96 + nn + vn); memcpy(x, th, 64); memcpy(x + 64, nm, nn); memcpy(x + 64 + nn, v, vn); memcpy(x + 64 + nn + vn, tag, 32); }
static void claim_run(findings *F, int i, int j, const u8 *rid, const u8 *h) { u8 *x = claimed(F, group(F), 0, i, j, 2, 256); memcpy(x, rid, 64); memcpy(x + 64, h, 192); }
void findings_pairs(findings *F) { for (int k = 0; k < F->nk; k++) if (!F->k[k].slack) dispute(F, F->k[k].i, F->k[k].j);
  for (int k = 0, none = !(F->nc + F->np + F->ns); k < F->nk; k++) { if (none) late(F, F->k[k].i); free(F->k[k].x.p); }      /* empty answers, if nothing else was found */
  free(F->k); F->k = 0; F->nk = 0; }

void table_merge(table *t, const u8 *file, const buf *kept) { int f = file[8809] - 192, N = file[8810]; const u8 *v[128];
  for (int a = 0; a < N; a++) for (int b = a + 1; b < N; b++) if (!t->has[a][b]) { int n = 0;
    for (int l = 0; l < N; l++) if (kept[l].p && kept[l].n == 64 + 64ULL * N * (N - 1) && !memcmp(kept[l].p, file, 64)) v[n++] = kept[l].p + 64 + 64 * (a * (N - 1) + b - 1);
    t->full |= n > 2 * f;
    for (int u = 0; u < n; u++) { int c = 0; for (int w = 0; w < n; w++) c += !memcmp(v[u], v[w], 64);
      if (c > f) { t->has[a][b] = 1; memcpy(t->fp[a][b], v[u], 64); break; } } } }
/* Stores, reports and calls of the printed coordinator. */
enum { PUB = 1 << 20, SEC = 1 << 25, NAMED = 4, LATE = 132, CALLS = 260, LAST = 388, TAIL = 516 };
static u8 *blank(u64 n) { u8 *z = mmap(0, n, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0); if (z == MAP_FAILED) abort(); madvise(z, n, MADV_NOHUGEPAGE); return z; }
static int entryOf(buf *b) { if (!b->n) { free(b->p); b->p = 0; return 0; } int e = b->p[0]; memmove(b->p, b->p + 1, --b->n); return e; }
/* A case: a claim, or the row of i, with the store of the coordinator that decides it, the last report and the calls that wait. The n claims come first,
   then the N rows. A claim that waits has no store: it is made anew from in and ans, the answer to accuse. */
typedef struct { int i, j, state, same; u8 *z, dg[64], told[TAIL]; buf in, ans, call[128]; } plaint;
enum { WAIT, NONE, MADE, RUNS, OVER };
struct disputecoord { int f, N, rows, step, n, nc, cap, *of; u8 file[8813], out[128], *row[128], (*slots)[128][32]; table *t; findings *F; plaint *c; plea *call; };
static void plead(disputecoord *c, int to, int of, buf in) { if (c->nc == c->cap) c->call = realloc(c->call, (c->cap = 2 * c->cap + 64) * sizeof *c->call), c->of = realloc(c->of, c->cap * sizeof *c->of);
  c->call[c->nc] = (plea){to, in}; c->of[c->nc++] = of; }
static void bench(disputecoord *c, int p) { late(c->F, p); if (!c->out[p]) c->out[p] = 1; }
static buf judged(plaint *p, int e, const u8 *a, u64 n, const u8 *b, u64 m) { buf o; o.p = core(e, p->z, PUB, 0, 0, a, n, b, m, 0, 0, 0, 0, &o.n); return o; }
/* A wave of case k after a deadline; all names come from here. */
static void sitting(disputecoord *c, int k) { plaint *p = c->c + k; u8 one = 1; buf t = judged(p, H_NEXT, &one, 1, 0, 0); memcpy(p->told, t.p, t.n < TAIL ? t.n : TAIL); free(t.p);
  for (int l = 0; l < c->N; l++) { u8 a[2] = {(u8)l, 0}; free(p->call[l].p); p->call[l] = judged(p, H_CALL, a, 2, 0, 0); entryOf(p->call + l);
    if (p->told[NAMED + l]) cheat(c->F, l), c->out[l] = 2; } }
static void serve(disputecoord *c, int k) { for (int l = 0; l < c->N; l++) if (c->c[k].call[l].p) plead(c, l, k, c->c[k].call[l]), c->c[k].call[l].p = 0; }
static void opening(disputecoord *c, int k, const u8 *in, u64 n) { c->c[k].z = blank(PUB); free(judged(c->c + k, H_OPEN, in, n, c->file, 8813).p); sitting(c, k); }
static void anew(disputecoord *c, int k) { plaint *p = c->c + k; u8 i = p->i; opening(c, k, p->in.p, p->in.n); if (p->ans.p) free(judged(p, H_TAKE, p->ans.p, p->ans.n, &i, 1).p); sitting(c, k); }
static void shut(plaint *p) { if (p->z) munmap(p->z, PUB); p->z = 0; for (int l = 0; l < 128; l++) free(p->call[l].p), p->call[l].p = 0; }
static disputecoord *seated(const u8 *file, table *t, findings *F, int n) { disputecoord *c = calloc(1, sizeof *c); memcpy(c->file, file, 8813);
  c->f = file[8809] - 192; c->N = file[8810]; c->t = t; c->F = F; c->c = calloc((c->n = n) + 128, sizeof *c->c); return c; }
disputecoord *disputecoord_rows(const u8 *file, table *t, findings *F) { disputecoord *c = seated(file, t, F, 0); c->rows = 1; memset(t, 0, sizeof *t); c->slots = calloc(128 * c->N, sizeof *c->slots); return c; }
disputecoord *disputecoord_new(const u8 *file, table *t, findings *F, const u8 *out) { disputecoord *c = seated(file, t, F, F->nk);
  for (int i = 0; i < c->N; i++) c->out[i] = memchr(F->cheat, i, F->nc) ? 2 : !!out[i];
  for (int k = 0; k < c->n; k++) { plaint *p = c->c + k; claim *a = F->k + k; p->i = a->i; p->j = a->j; p->same = k; if (c->out[p->i] || c->out[p->j]) p->state = OVER;
    for (int u = k; u--;) if (F->k[u].i == a->i && F->k[u].j == a->j && F->k[u].x.n == a->x.n && !memcmp(F->k[u].x.p, a->x.p, a->x.n)) p->same = u; }
  return c; }
void disputecoord_free(disputecoord *c) { for (int k = 0; k < c->nc; k++) free(c->call[k].in.p);
  for (int k = 0; k < c->n + 128; k++) shut(c->c + k), free(c->c[k].in.p), free(c->c[k].ans.p);
  for (int i = 0; i < 128; i++) free(c->row[i]);
  free(c->slots); free(c->call); free(c->of); free(c->c); free(c); }
static u8 *fpOf(disputecoord *c, int i, int j) { int a = i < j ? i : j, b = i + j - a; table *t = c->t;      /* equal values at both ends are an entry */
  if (!t->has[a][b] && c->row[a] && c->row[b] && !memcmp(c->row[a] + 64 * (b - 1), c->row[b] + 64 * a, 64)) t->has[a][b] = 1, memcpy(t->fp[a][b], c->row[b] + 64 * a, 64);
  return t->has[a][b] ? t->fp[a][b] : 0; }
static void heard(disputecoord *c, const plea *q, int k, buf a) { u8 l = q->to; if (!a.p) return;
  if (k < 0) { if (a.n == 33 && a.p[0] == 1) memcpy(c->slots[128 * q->in.p[67] + q->in.p[66]][l], a.p + 1, 32); return; }      /* a pass for held */
  if (c->c[k].z) free(judged(c->c + k, H_TAKE, a.p, a.n, &l, 1).p); else c->c[k].ans = (buf){memcpy(malloc(a.n + 1), a.p, a.n), a.n};
  if (q->in.p[65] == 0 && a.n == 96ULL * (c->N - 1)) memcpy(c->row[l] = malloc(a.n), a.p, a.n); }
static void tabling(disputecoord *c, int s) { int N = c->N;
  for (u8 i = 0; i < N && s < 3; i++) { plaint *p = c->c + i; const u8 *said = p->told + LAST; if (s == 0) { opening(c, i, &i, 1); serve(c, i); continue; }
    sitting(c, i);
    if (s == 1) { for (int j = 0; j < i; j++) if (!fpOf(c, i, j)) c->F->open = 1;
      if (!c->row[i] && !c->out[i]) bench(c, i);
      for (int l = 0; l < N; l++) if (p->call[l].p) memcpy(p->dg, p->call[l].p + 68, 64), memcpy(c->slots[128 * l + i][i], p->call[l].p + 132, 32);
      serve(c, i); }
    else if (p->told[NAMED + i]) c->F->open = 1;
    else for (int j = 0; j < N; j++) if (said[j] == 1) for (int l = 0; l < N; l++) if (said[l] == 2) { u8 *x = memcpy(malloc(164), c->file, 64);
      x[64] = l; x[65] = 2; x[66] = i; x[67] = j; memcpy(x + 68, p->dg, 64); memcpy(x + 132, c->slots[128 * l + i][i], 32); plead(c, l, -1, (buf){x, 164}); } } }
buf disputecoord_put(const disputecoord *c, int j) { int N = c->N; buf b = {calloc(64 + 96ULL * N * (N - 1), 1), 64 + 96ULL * N * (N - 1)}; u8 *x = b.p + 64; memcpy(b.p, c->file, 64);
  for (int l = 0; l < N; l++, x += 64 * (N - 1)) if (c->row[l]) memcpy(x, c->row[l], 64 * (N - 1));
  for (int l = 0; l < N; l++) if (l != j) memcpy(x, c->slots[128 * j + l], 32 * N), x += 32 * N;
  return b; }
/* Steps: 0 all rows if an entry is missing, 1 accuse, 2 who owes a claim; then 3 witness, 4 show, 5 the end of the running disputes, again from 3. */
static void disputecall(disputecoord *c, int s) { findings *F = c->F; u8 busy[2][128] = {{0}};
  for (int k = 0; k < c->n + c->N; k++) { plaint *p = c->c + k; if (k < c->n ? p->state == RUNS && s > 3 : s == 1 && p->z) sitting(c, k);
    if (s == 2 && p->state == NONE && (anew(c, k), p->told[0])) p->state = MADE;
    if (s == 2) shut(p); }
  if (s == 1) for (int a = 0; a < c->N; a++) for (int b = 0; b < a; b++) if (c->row[a] && c->row[b] && !fpOf(c, a, b)) { if (c->t->full) bench(c, a), bench(c, b); else dispute(F, b, a); }      /* unequal rows */
  for (int k = 0; k < c->n; k++) { plaint *p = c->c + k; claim *a = F->k + k; int i = p->i, j = p->j; u8 *x, *y;
    if (s == 0 && p->state == WAIT && !fpOf(c, i, j)) { for (u8 l = 0; l < c->N; l++) if (c->out[l] != 2) opening(c, c->n + l, &l, 1), serve(c, c->n + l); return; }
    if (s == 1 && p->state == WAIT && p->same == k) { if (c->out[i] == 2 || c->out[j] == 2) { p->state = OVER; continue; }
      if (!(x = fpOf(c, i, j))) { if (!c->row[i]) bench(c, i); if (!c->row[j]) bench(c, j); p->state = OVER; continue; }
      y = malloc(163 + a->x.n); y[0] = 5; memcpy(y + 1, c->file, 64); y[65] = i; y[66] = j; memcpy(y + 67, x, 64); memcpy(y + 131, a->x.p, a->x.n); memcpy(y + 131 + a->x.n, a->ticket, 32);
      opening(c, k, p->in.p = y, p->in.n = 131 + a->x.n + 32 * (a->x.p[0] == 3)); serve(c, k); shut(p); p->state = NONE; }
    if (s == 2 && a->group == k) { int n = 0; for (int u = k; u < c->n; u++) n += F->k[u].group == k && c->c[c->c[u].same].state == NONE && c->c[c->c[u].same].told[2] && !c->out[F->k[u].j];
      busy[0][i] |= n > a->slack; }
    if (s == 3 && p->state == MADE) { if (c->out[i] || c->out[j]) p->state = OVER; else if (!busy[0][i] && !busy[1][j]) busy[0][i] = busy[1][j] = 1, p->state = RUNS, anew(c, k); }
    if (s < 5 && p->state == RUNS) serve(c, k);
    if (s == 5 && p->state == RUNS) { p->state = OVER; shut(p); if (c->out[i] == 2 || c->out[j] == 2) continue;
      if (p->told[LATE + j]) bench(c, j);
      if (p->told[LATE + i]) bench(c, i); } }
  if (s == 2) for (int i = 0; i < c->N; i++) if (busy[0][i] && c->out[i] != 2) bench(c, i); }
int disputecoord_next(disputecoord *c, const buf *ans, const plea **calls) {
  for (int k = 0; k < c->nc; k++) heard(c, c->call + k, c->of[k], ans[k]), free(c->call[k].in.p);
  for (c->nc = 0; !c->nc && c->step < 6;) { int s = c->step++;
    if (c->rows) tabling(c, s); else { disputecall(c, s); if (s == 3 && !c->nc) c->step = 6; if (s == 5) c->step = 3; } }
  if (!c->nc) { findings *F = c->F; int n = 0; for (int k = 0; k < F->ns; k++) if (!memchr(F->cheat, F->silent[k], F->nc)) F->silent[n++] = F->silent[k];
    F->ns = n; if (F->nc > c->f) F->nc = F->ns = F->np = 0, F->open = 2; }
  *calls = c->call; return c->nc; }
