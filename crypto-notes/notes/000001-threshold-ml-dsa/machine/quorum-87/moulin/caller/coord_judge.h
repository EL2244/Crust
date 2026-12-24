/* Findings in a batch (COORDINATOR.md), and the choice of sets. The record, with its scratch behind it, is kept by the coordinator's printed code for batches,
   which confirms each name of a batch (not those of note). */
enum { LEDGER = 1 << 19 };
int coord_quorum(coord *r, int T, int b, int N) { int n0 = T > 2 * r->f ? T : 2 * r->f + 1, h = (r->nS + b + 1) / 2, m = r->m; const u8 *t = r->task; u8 in[324], fp[8813]; u64 n;
  memcpy(in, t + 22 + m, 64); memcpy(in + 64, t + 1, 3); memcpy(in + 67, t + 20, m + 1); memcpy(fp, in, 64); memcpy(fp + 64, r->pk, 2592); memcpy(fp + 2656, t + 119 + m, 6144);
  memcpy(fp + 8800, t + 4, 8); memcpy(fp + 8808, (u8[]){T, 192 + r->f, N, b, 0}, 5); free(batchcoord(L_OPEN, r->ledger = blank(LEDGER + SEC), LEDGER, 0, 0, in, 68 + m, fp, 8813, 0, 0, 0, 0, &n));
  return h > n0 ? h : n0; }
static buf look(const coord *r, int e, buf a, buf b, buf c, buf d) { buf o; o.p = batchcoord(e, r->ledger, LEDGER, r->ledger + LEDGER, SEC, a.p, a.n, b.p, b.n, c.p, c.n, d.p, d.n, &o.n); return o; }
static int yes(buf o) { int v = o.n && o.p[0]; free(o.p); return v; }
static const buf none;
u64 coord_sheet(const coord *r, int n, const u8 *rq, u8 *o, u8 *yp) { buf x = look(r, L_SHEET, (buf){(u8 *)rq, 34 + 2 * n}, none, none, none); memcpy(o, x.p, x.n); free(x.p); memset(yp, 0, 16128);
  for (int u = 0; u < 1792 * n; u++) le(yp + 3 * u, 3, r->yp[3840 * (rq[32 + u / 1792 * 2] % 32) + u % 1792]);
  return x.n; }
/* The record of the reply y to round n; th and rid are those of the coordinator's record. */
static int noted(coord *r, int n, buf y) { u64 l = 64ULL * (n > 18 ? r->nS : r->m), c = n > 1 ? r->cw : l, k = c + 24 * (n > 1); u8 *x = calloc(k + l, 1); memcpy(x, y.p, c); memcpy(x + k, y.p + y.n - l, l);
  free(batchcoord(L_NOTE, r->ledger, LEDGER, 0, 0, x, k + l, 0, 0, 0, 0, 0, 0, &c)); free(x); memcpy(r->rid, r->ledger + 544, 64); memcpy(r->th, r->ledger + 24640 + 64 * n, 64); return r->ledger[0]; }
/* The last replies, if they hold echo tags: th of the tags, name, common part, and private parts from the symbols on, with sum and list. */
struct ju { int pairs; u8 th[64], nm, *com, *prv[256]; };
static void unheld(struct ju *u) { free(u->com); u->com = 0; for (int j = 0; j < 256; j++) free(u->prv[j]), u->prv[j] = 0; }
static void unjudge(coord *r) { if (r->ju) unheld(r->ju), free(r->ju), r->ju = 0; for (int j = 0; j < 128; j++) free(r->own[j]), r->own[j] = 0; }
void coord_keep(coord *r, int pairs) { if (r->batch) r->keep = 1, r->said = calloc(20, sizeof *r->said), r->prv = calloc(20, sizeof *r->prv), r->ju = calloc(1, sizeof *r->ju), r->ju->pairs = pairs; }
static int posOf(const coord *r, int p) { for (int i = 0; i < r->m; i++) if (r->pl[i] == p) return i; return -1; }
static u64 u4(const u8 *x) { u32 a; memcpy(&a, x, 4); return a; }
static const u8 *skipV(const u8 *x) { return x + 8 + lenP(u4(x)) + 3 * u4(x + 4); }
static const u8 *skipE(const u8 *x, int p, const u8 **at) { int n = x[0] | x[1] << 8; for (x += 2; n--; x = skipV(x + 1)) if (*x == p) *at = x + 1; return x; }
static void hold(coord *r, int n, const u8 *th, const buf *rep) { struct ju *u = r->ju; const u8 *z; unheld(u); if (n != 3 && n != 11 && n < 17) return;
  memcpy(u->th, th, 64); u->nm = n == 3 ? 0 : n == 11 ? 15 : n < 19 ? n - 16 : n - 10;
  for (int j = 0; j < r->nS; j++) { const u8 *e = skipV(rep[j].p), *w = skipE(e, -1, &z), *s, *g, *t; if (!j) memcpy(u->com = malloc(w - e), e, w - e);
    w += *w == 0 ? 1 : *w == 1 ? 65 : *w == 2 ? 5 + 3 * u4(w + 1) : 5 + lenP(u4(w + 1)); s = skipE(skipE(w, -1, &z), -1, &z); g = skipE(s, -1, &z); t = skipV(skipV(g));
    u64 l = rep[j].p + rep[j].n - t; memcpy(u->prv[j] = malloc(g - s + l), s, g - s); memcpy(u->prv[j] + (g - s), t, l); } }
/* The hash of the run key that position i sent for j in round 2. */
static const u8 *bind77(const coord *r, const buf *msg, int i, int j) { return msg[i].p + msg[i].n - 192ULL * (r->m - 1 - (j - (j > i))); }
int coord_round(coord *r, const buf *msg, buf *rep, int *blame) { int n = r->round; u8 th[64]; memcpy(th, r->th, 64); r->code = round_(r, msg, rep, blame); r->blame = *blame;
  if (!r->code && r->batch) { for (int i = 0; i < r->m && n == 2; i++) for (int j = 0; j < i; j++) if (memcmp(bind77(r, msg, i, j), bind77(r, msg, j, i), 192)) r->code = -9;
    if (!r->code && !noted(r, n, rep[0])) r->code = -10;
    if (r->code) { r->round = n; for (int j = 0; j < r->m; j++) free(rep[j].p), rep[j].p = 0, rep[j].n = 0; } }
  if (!r->code && r->ju) hold(r, n, th, rep);
  return r->code; }
/* The tag of sender j for i among g senders stands at this offset of the message of j. */
static u64 at(int j, int i) { return 64ULL * (i - (i > j)); }
static buf tagsFor(u8 *t, int g, int i, const buf *msg) { u8 *x = t; for (int j = 0; j < g; j++) if (j != i) memcpy(x, msg[j].p + at(j, i), 64), x += 64; return (buf){t, x - t}; }
static void sumFor(u8 *s, int g, int i, const buf *msg) { memset(s, 0, 64); for (int j = 0; j < g; j++) if (j != i) for (int t = 0; t < 64; t++) s[t] ^= msg[j].p[at(j, i) + t]; }
static void named(const coord *r, int i, int sure, findings *F) { if (sure) cheat(F, r->pl[i]); else F->open = 1; }
/* The answer of i has a false form, on the tags of g senders (0: none are read). */
static int unformed(const coord *r, int g, int i, int hand, const buf *msg) { u8 t[16384], k[2] = {(u8)i, (u8)hand}; return yes(look(r, L_FORM, msg[i], (buf){k, 2}, tagsFor(t, g, i, msg), r->keep ? r->binds[i] : none)); }
/* Round 19: a column that misses. Round 20: the message of i against the reply that was held. */
static void lists(const coord *r, int col, const buf *msg, findings *F) { int w = r->nS; u8 s[8192], h[8192], c[1152], u[2] = {(u8)col, (u8)(col >> 8)};
  for (int i = 0; i < w; i++) sumFor(s + 64 * i, w, i, msg), memcpy(h + 64 * i, msg[i].p + 64 * (w - 1), 64), memcpy(c + 9 * i, msg[i].p + 64 * w + 9 * col - 6 * (col / 23765), 9);
  buf o = look(r, L_LIST, (buf){u, 2}, (buf){s, 64 * w}, (buf){h, 64 * w}, (buf){c, 9 * w}); for (u64 i = 0; i < o.n; i++) if (o.p[i]) cheat(F, r->pl[i]);
  free(o.p); }
static int unloaded(const coord *r, int i, const buf *msg) { if (!r->ju) return 0;
  const u8 *p = r->ju->prv[i], *z, *t = skipE(p, -1, &z); u64 w = r->nS, a = t - p, l = 33 + 97 * w; u8 k[65] = {(u8)i}, *y = calloc(31 + a + l, 1); memcpy(y + 15, p, a); memcpy(y + 31 + a, t, l);
  sumFor(k + 1, w, i, msg); int v = yes(look(r, L_LOAD, (buf){y, 31 + a + l}, (buf){k, 65}, msg[i], (buf){r->own[i], msg[i].n - 96 * w + 32})); free(y); return v; }
/* Position i complains of a party: a claim on the tag in the last reply; without such a tag it is a false form. */
static void complaint(const coord *r, int i, const buf *msg, findings *F) { static const u8 nil[8]; const struct ju *u = r->ju; const u8 *v = nil, *t; int p = msg[i].p[0];
  if (!u) { if (unformed(r, 0, i, 0, msg)) cheat(F, r->pl[i]); else dispute(F, r->pl[i], p); return; }
  if (u->prv[i]) { skipE(u->com, p, &v); t = skipE(u->prv[i], p, &v);
    for (int n = t[0] | t[1] << 8, k = 0; k < n; k++) if (t[2 + 33 * k] == p) { claim_echo(F, group(F), 0, r->pl[i], p, u->th, &u->nm, 1, v, skipV(v) - v, t + 3 + 33 * k); return; } }
  named(r, i, unformed(r, 0, i, 0, msg), F); }
/* A last message whose zero bytes fail: tags against their hashes. The result is the number of claims. */
static int hashes(const coord *r, int g, int i, const buf *msg, const u8 *y, int w, findings *F) { int k = 0;
  for (int j = 0; j < g; j++) if (j != i) { u8 h[64]; tagHash(h, msg[j].p + at(j, i), y, r->pl[j], r->pl[i]);
    if (memcmp(h, msg[i].p + 64 * (g - 1) + 64 * (j - (j > i)), 64)) claim_view(F, group(F), 0, r->pl[i], r->pl[j], y, w, msg[j].p + at(j, i)), k++; }
  return k; }
static int opens(const coord *r, int g, int i, const buf *msg, const u8 *y, int w, u64 h) { u8 in[130], z[64]; sumFor(in, g, i, msg);
  memcpy(in + 64, y, 64); in[128] = r->pl[i]; in[129] = w; stream(z, 64, 82, in, 130); return !memcmp(z, msg[i].p + h, 64); }
static int any(const findings *F) { return F->nc + F->np + F->ns + F->nk + F->open; }
/* Nothing but a name that was not confirmed: the earlier messages are replayed. */
static int unsure(coord *r, const buf *msg, findings *F) { int n = r->upto--, ok = F->open && any(F) == 1 && r->keep && n > 2; for (int i = 0; i < r->m; i++) ok &= msg[i].n > 1;
  if (ok) F->open = 0; return ok; }
int coord_failed(coord *r, const buf *msg, buf *rep, findings *F) { int n = r->upto = r->round, g = 0, hand = 0, k; findings_clear(F);
  for (int i = 0; i < r->m; i++) rep[i].p = 0, rep[i].n = 0, g += sendsIn(r, n, i);
  if (!r->batch) return 0;
  for (int i = 0; i < g; i++) if (!msg[i].n) late(F, r->pl[i]); else if (msg[i].n == 1) complaint(r, i, msg, F);
    else if ((k = unformed(r, 0, i, 0, msg)) || (n > 2 && msg[i].n < 64ULL * g + 64ULL * (g - 1) * (n == 18 && i >= r->nS))) named(r, i, k, F);
  if (F->nc > r->f) { findings_clear(F); F->open = 1; return 0; }      /* the task of the coordinator is false */
  if (any(F)) return unsure(r, msg, F);
  if (r->code == -9) { for (int i = 0; i < g; i++) for (int j = 0; j < g; j++) if (i != j && memcmp(bind77(r, msg, i, j), bind77(r, msg, j, i), 192)) claim_run(F, r->pl[i], r->pl[j], r->rid, bind77(r, msg, j, i));
    return 0; }
  if (r->code == -3) { for (int i = 0; i < g; i++) { int last = n == 18 && i >= r->nS;
      if (opens(r, g, i, msg, r->th, 0, (64 + 64ULL * last) * (g - 1))) continue;
      if (last) { if (!hashes(r, g, i, msg, r->th, 0, F)) named(r, i, unformed(r, g, i, 0, msg), F); }
      else if (r->ju && !r->ju->pairs) { k = group(F); for (int j = 0; j < g; j++) if (j != i) claim_view(F, k, g - 2, r->pl[i], r->pl[j], r->th, 0, msg[j].p + at(j, i)); }
      else rep[i] = tagsFor(malloc(64 * g), g, i, msg), hand = 2; }
    return hand; }
  if ((r->code == -1 || r->code == -5) && r->blame >= 0) for (int i = 0; i < g; i++) if (unformed(r, g * (n > 2), i, 0, msg)) cheat(F, r->pl[i]);
  if (F->nc) return 0;
  if (r->code == -1 || r->code == -10) { F->open = 1; return r->blame >= 0 && unsure(r, msg, F); }
  for (k = 0; r->code == -8 && k < r->nc; k++) lists(r, r->col[k], msg, F);
  if (r->code == -8) for (int i = 0; i < r->nS; i++) if (r->off_[i] && unloaded(r, i, msg)) cheat(F, r->pl[i]);
  if (F->nc) return 0;
  if (r->keep && n >= 2 && n <= r->k + 7) return 1;
  F->open = 1; return 0; }
int coord_ready(coord *r, const buf *ans, findings *F) { findings_clear(F);
  for (int i = 0; i < r->nS; i++) if (!ans[i].p) late(F, r->pl[i]); else if (ans[i].n == 1) complaint(r, i, ans, F); else if (ans[i].n) named(r, i, unformed(r, 0, i, 0, ans), F);
  unjudge(r); return any(F); }
void coord_handed(coord *r, const buf *rep, const buf *ans, findings *F) {
  for (int i = 0; i < r->m; i++) if (rep[i].p) { int j = ans[i].n == 1 ? posOf(r, ans[i].p[0]) : -1;
    if (!ans[i].n) late(F, r->pl[i]); else if (j < 0 || j == i || !sendsIn(r, r->round, j)) named(r, i, unformed(r, 0, i, 1, ans), F); else dispute(F, r->pl[i], r->pl[j]); } }
/* The disclosure of position i on the tags of g places, then its messages up to round upto on the disclosed secrets. The result is 1 if one is false. */
static int replay(const coord *r, int g, int i, int upto, const buf *told) { u8 hd[608], k[16385] = {(u8)i}, *in = 0; u64 a, b, l = 1 + tagsFor(k + 1, g, i, told).n; headOf(r, i, 1, hd, &a, &b);
  u8 *z = blank(a + b); buf o; o.p = batchcoord(L_TELL, z, a, z + a, b, told[i].p, told[i].n, k, l, r->ledger, LEDGER, r->binds[i].p, r->binds[i].n, &o.n); int v = yes(o);
  for (int n = 2; n <= upto && !v; n++) { const u8 *s = r->said[n][i]; buf c = r->com[n - 1], p = r->prv[n - 1][i];
    if (n > 2) in = realloc(in, l = c.n + p.n), memcpy(in, c.p, c.n), memcpy(in + c.n, p.p, p.n), free(batchcoord(L_STEP, z, a, z + a, b, in, l, 0, 0, 0, 0, 0, 0, &o.n));
    o.p = batchcoord(L_SAME, z, a, z + a, b, s + 128, 64, s + 64, 64 * (n > 2 || r->m > 3), s, 64, 0, 0, &o.n); v = yes(o); }
  munmap(z, a + b); free(in); return v; }
void coord_replay(coord *r, const buf *told, findings *F) { int m = r->m, g = m, v[256]; u64 h = 128ULL * (m - 1);
  for (int i = 0; i < m; i++) { if (!told[i].n) late(F, r->pl[i]); if (told[i].n != h + 64 + r->binds[i].n / 3) g = 0; }
  for (int i = 0; i < g; i++) if (!opens(r, m, i, told, r->rid, 1, h)) hashes(r, m, i, told, r->rid, 1, F);
  for (int s = 0; s <= !!g && !F->nc; s++) {      /* disclosures first */
    EACH for (int i = 0; i < m; i++) v[i] = told[i].n && replay(r, g, i, s * r->upto, told);
    for (int i = 0; i < m; i++) if (v[i]) cheat(F, r->pl[i]); }
  F->open = !any(F); forget(r); }

/* Of those left out as late, the oldest first offender returns, else the oldest. */
static int back(chooser *c) { int k = 0; if (!c->nl) return 0;
  while (k < c->nl && c->stays[c->late[k]] > 1) k++;
  if (k == c->nl) k = 0;
  memmove(c->late + k, c->late + k + 1, --c->nl - k); return 1; }
int note(chooser *c, const findings *F, int failed) { int went = 0, n = 0; for (int i = 0; i < F->nc; i++) went += !c->id[F->cheat[i]], c->id[F->cheat[i]] = 1;
  for (int k = 0; k < F->np; k++) { int a = F->pair[k][0], b = F->pair[k][1], old = 0;
    for (int t = 0; t < c->nd; t++) old |= (c->disp[t][0] == a && c->disp[t][1] == b) || (c->disp[t][0] == b && c->disp[t][1] == a);
    if (!old && c->nd < 4096) c->disp[c->nd][0] = a, c->disp[c->nd++][1] = b, went++; }
  for (int i = 0; i < c->N; i++) { int k = 0; for (int t = 0; t < c->nd; t++) k += c->disp[t][0] == i || c->disp[t][1] == i; if (k > c->f && !c->id[i]) c->id[i] = 1, went++; }
  if (went) c->turn = 0;
  if (F->ns <= c->N - c->T) for (int s = 0; s < F->ns; s++) { int p = F->silent[s];      /* more than room at once: nobody is left out as late */
    if (!c->id[p] && !memchr(c->late, p, c->nl)) c->late[c->nl++] = p, c->stays[p] += c->stays[p] < 255, went++; }
  for (int k = c->nl; k--;) if (c->id[c->late[k]]) memmove(c->late + k, c->late + k + 1, --c->nl - k);
  for (int i = 0; i < c->N; i++) n += c->id[i];
  if (n > c->f || F->open == 2) { memset(c->id, 0, 128); c->nd = 0; return -1; }
  if (failed && !went) c->turn++, back(c);      /* no finding: another cover, and one returns */
  return went; }
void strike(chooser *c, const table *t) { for (int k = c->nd; k--;) { int a = c->disp[k][0], b = c->disp[k][1];
    if (t->has[a < b ? a : b][a < b ? b : a]) memmove(c->disp[k], c->disp[k + 1], 2 * (--c->nd - k)), c->turn = 0; } }
/* Adds to out a cover of all pairs with e parties that leaves room beside O, from number turn on in one order (near: ends in O first). */
static int cover(const chooser *c, const u8 *O, int near, u8 *out, int e, long *steps, int *no) { int t = 0, n = 0; while (t < c->nd && (out[c->disp[t][0]] || out[c->disp[t][1]])) t++;
  if (e < 0 || --*steps < 0) return 0;
  if (t == c->nd) { for (int i = 0; i < c->N; i++) n += O[i] || out[i]; return !e && (*no)++ >= c->turn && n <= c->N - c->T; }
  for (int k = 2; k--;) { int p = c->disp[t][k ^ (near && O[c->disp[t][0]])]; out[p] = 1; if (cover(c, O, near, out, e - 1, steps, no)) return 1; out[p] = 0; }
  return 0; }
static int least(chooser *c, const u8 *O, u8 *out) { int was = c->turn;
  for (int k = 0; k < 3; k++, c->turn = 0) for (int e = 0, no = 0; e <= c->f; e++) { long steps = 1 << 18; memcpy(out, c->id, 128);
    if (cover(c, O, k == 2, out, e, &steps, &no)) return c->turn = k < 2 ? no - 1 : was, 1; }
  return c->turn = was, 0; }
int choose(chooser *c, int want, u8 *S) { u8 O[128], u[128]; int n = 0;      /* one end of each pair stays out */
  for (;;) { for (int i = 0; i < 128; i++) O[i] = c->id[i] | c->away[i];
    for (int k = 0; k < c->nl; k++) O[c->late[k]] = 1;
    if (least(c, O, u)) break;
    if (!back(c)) return 0; }
  for (int i = 0; i < c->N && n < want; i++) if (!u[i] && !O[i]) S[n++] = i;
  return n >= c->T ? n : 0; }
