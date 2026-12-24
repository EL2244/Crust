/* The online phase (COORDINATOR.md, Part A): the moves of lean/Coordinator/Stage.lean on the printed coordinator. told is the last report; lk and whole serve the hints on encrypted shares of the response; may marks the kinds of claims that the answers can leave. */
struct phase { coord *r; int w, n; u8 *z, rq[40], skip[128], lk[128], kind[128], whole[128], may[128]; buf told; };
static buf phasecoord(phase *p, int e, const u8 *a, u64 n, const u8 *b, u64 m) { buf o; o.p = core(e, p->z, PUB, p->z + PUB, SEC, a, n, b, m, 0, 0, 0, 0, &o.n); return o; }
static int mark(const phase *p, int o) { return (u64)o < p->told.n ? p->told.p[o] : 0; }
phase *phase_new(coord *r, int n, const u8 *I, const u8 *U, const u8 *A, const u8 *skip, const u8 *M, size_t mn) { phase *p = calloc(1, sizeof *p); u8 s[27436], y[16128]; u64 l;
  p->r = r; p->w = r->nS; p->n = n; p->z = blank(PUB + SEC); memcpy(p->rq, U, 16); memcpy(p->rq + 16, A, 16); memcpy(p->rq + 32, I, 2 * n + 2); if (skip) memcpy(p->skip, skip, p->w);
  if (!(l = coord_sheet(r, n, p->rq, s, y))) memset(p->skip, 1, 128);      /* no record, no request */
  free(core(R_OPEN, p->z, PUB, p->z + PUB, SEC, p->rq, 34 + 2 * n, M, mn, s, l, y, 16128, &l)); return p; }
void phase_free(phase *p) { munmap(p->z, PUB + SEC); free(p->told.p); free(p); }
int phase_sig(const phase *p, u8 *sig) { if (p->told.n != TAIL + 4627) return 0; memcpy(sig, p->told.p + TAIL, 4627); return 1; }
int phase_chal(const phase *p) { return p->told.n >= TAIL && mark(p, 0) < 8 ? mark(p, 0) : -1; }
int phase_done(const phase *p) { return !!mark(p, 1); }
int phase_keyed(const phase *p, u8 *got) { int n = 0; for (int i = 0; i < p->w; i++) n += got[i] = mark(p, LAST + i) && !mark(p, NAMED + i); return n; }
static int wave(phase *p, const buf *ans, u8 late, call *out) { int w = p->w, f = p->r->f, to[128], nt = 0, calls = 0;
  for (u8 i = 0; i < w; i++) if (ans[i].p) free(phasecoord(p, R_TAKE, ans[i].p, ans[i].n, &i, 1).p), p->whole[i] |= p->kind[i] == 4 && ans[i].n,
    p->may[i] |= (u8[9]){0, 0, 1, 2 * !ans[i].n, 4 * !ans[i].n, 56}[p->kind[i]];
  free(p->told.p); p->told = phasecoord(p, R_NEXT, &late, 1, 0, 0);
  for (int i = 0; i < w; i++) if (mark(p, CALLS + i) == 4) p->lk[to[nt++] = i] = 0;
  for (int g = 0, s = 6 * p->rq[32 + 2 * p->n] * (f + 1); g < 2 * p->n && nt && !mark(p, 1); g++) if (mark(p, 0) == 8 || mark(p, 0) == g) { int c = 0;      /* each challenge goes to f + 1 holders */
    for (int i = 0; i < w; i++) c += p->whole[i] && !mark(p, NAMED + i) && p->lk[i] >> g & 1;
    for (int u = 0; c <= f && u < nt; u++, c++) p->lk[to[s++ % nt]] |= 1 << g; }
  for (int i = 0; i < w; i++) { u8 a[2] = {(u8)i, p->lk[i]}; out[i].in = phasecoord(p, R_CALL, a, 2, 0, 0); out[i].e = entryOf(&out[i].in);
    if (out[i].e) calls += (p->kind[i] = out[i].e == 8 ? 2 + out[i].in.p[1] % 4 : 7 - !!out[i].in.p[2]) < 7; }
  return mark(p, 2) ? 2 * phase_done(p) - 1 : calls ? 0 : 2; }
int phase_end(phase *p, const buf *ans, call *out) { return wave(p, ans, 1, out); }
int phase_next(phase *p, const buf *ans, call *out) { if (ans) return wave(p, ans, 0, out);
  for (u8 i = 0, n = 34 + 2 * p->n; i < p->w; i++) { out[i] = (call){7, {p->skip[i] ? 0 : memcpy(malloc(n), p->rq, n), n}}; if (p->skip[i]) free(phasecoord(p, R_TAKE, 0, 0, &i, 1).p); }
  return 0; }
void phase_found(phase *p, findings *F) { const u8 *pl = p->r->pl; findings_clear(F);
  for (u8 k = 0; k < 6; k++) for (u8 i = 0; i < p->w; i++) if (p->may[i] >> k & 1) for (int j = 0, g = group(F), e = k == 1 || k == 2; j < p->w; j++) { u8 a[3] = {i, (u8)j, k}; buf x = phasecoord(p, R_CLAIM, a, 3, 0, 0);
      if (x.n && !(e && mark(p, NAMED + j))) { u64 n = x.n - 1 - 32 * (x.p[0] == 3); memcpy(claimed(F, e ? g : group(F), e ? 2 * p->r->f - 1 : 0, pl[i], pl[j], x.p[0], n), x.p + 1, n);
        if (x.p[0] == 3) memcpy(F->k[F->nk - 1].ticket, x.p + 1 + n, 32); }
      free(x.p); }
  for (int i = 0; i < p->w; i++) if (mark(p, NAMED + i)) cheat(F, pl[i]); else if (mark(p, LATE + i) && !p->skip[i]) late(F, pl[i]);
  if (mark(p, 3) || F->nc > p->r->f) findings_clear(F), F->open = 2; }
