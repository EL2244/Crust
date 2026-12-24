/* Identification in a batch. */
static void cheat(findings *F, int p) { for (int i = 0; i < F->nc; i++) if (F->cheat[i] == p) return; F->cheat[F->nc++] = p; }
static void dispute(findings *F, int p, int q) { if (F->np < 1024) F->pair[F->np][0] = p, F->pair[F->np++][1] = q; }
static int posOf(const coord *r, int p) { for (int i = 0; i < r->m; i++) if (r->pl[i] == p) return i; return -1; }
/* Silence, complaints; the result is the number of findings. */
static int collect(const coord *r, int n, const buf *msg, findings *F) { int k = 0;
  for (int i = 0; i < r->m; i++) if (n < 0 || sendsIn(r, n, i)) { if (!msg[i].n) F->silent[F->ns++] = r->pl[i], k++;
    else if (msg[i].n == 1) { int j = posOf(r, msg[i].p[0]); if (j < 0 || j == i) cheat(F, r->pl[i]); else dispute(F, r->pl[i], r->pl[j]); k++; } }
  return k; }
/* The tag of sender j for i among g senders stands at this offset of the message of j. */
static u64 at(int j, int i) { return 48ULL * (i - (i > j)); }
/* A last message whose zero bytes fail: tags against their hashes. */
static void hashes(const coord *r, int g, int i, const buf *msg, const u8 *y, findings *F) { int k = 0;
  for (int j = 0; j < g; j++) if (j != i) { u8 in[114], h[64]; memcpy(in, msg[j].p + at(j, i), 48); memcpy(in + 48, y, 64); in[112] = r->pl[j]; in[113] = r->pl[i];
    stream(h, 64, 83, in, 114); if (memcmp(h, msg[i].p + 48 * (g - 1) + 64 * (j - (j > i)), 64)) dispute(F, r->pl[i], r->pl[j]), k++; }
  if (!k) cheat(F, r->pl[i]); }
static int opens(const coord *r, int g, int i, const buf *msg, const u8 *y, int w, u64 h, u8 *out, u64 l) { u8 in[114] = {0};
  for (int j = 0; j < g; j++) if (j != i) for (int t = 0; t < 48; t++) in[t] ^= msg[j].p[at(j, i) + t];
  memcpy(in + 48, y, 64); in[112] = r->pl[i]; in[113] = w; stream(out, l, 82, in, 114); int ok = 1;
  for (u64 t = 0; t < l; t++) out[t] ^= msg[i].p[h + t];
  for (int t = 0; t < 48; t++) ok &= !out[t];
  return ok; }
int coord_failed(coord *r, const buf *msg, buf *rep, findings *F) { int n = r->round, g = 0, hand = 0, k; memset(F, 0, sizeof *F);
  for (int i = 0; i < r->m; i++) rep[i].p = 0, rep[i].n = 0, g += sendsIn(r, n, i);
  if (!r->batch || collect(r, n, msg, F)) return 0;
  for (int i = 0; i < g && n > 2; i++) if (msg[i].n < 48ULL * g + 64ULL * (g - 1) * (r->kind == 4 && n == 18 && i >= r->nS)) cheat(F, r->pl[i]);
  if (F->nc) return 0;
  if (r->code == -3) { for (int i = 0; i < g; i++) { int last = r->kind == 4 && n == 18 && i >= r->nS; u8 z[48];
      if (opens(r, g, i, msg, r->th, 0, (48 + 64ULL * last) * (g - 1), z, 48)) continue;
      if (last) hashes(r, g, i, msg, r->th, F);
      else { rep[i].p = malloc(rep[i].n = 48 * (g - 1)); for (int j = k = 0; j < g; j++) if (j != i) memcpy(rep[i].p + 48 * k++, msg[j].p + at(j, i), 48); hand = 2; } }
    return hand; }
  if ((r->code == -1 || r->code == -5) && r->blame >= 0) { cheat(F, r->blame); return 0; }
  if (r->code == -1) { F->open = 1; return 0; }
  if (r->code == -8) for (int i = 0; i < r->nS; i++) if (r->off_[i]) cheat(F, r->pl[i]);
  if (F->nc) return 0;
  if (r->keep && n >= 2 && n <= r->k + 7) return 1;
  F->open = 1; return 0; }
void coord_handed(coord *r, const buf *rep, const buf *ans, findings *F) {
  for (int i = 0; i < r->m; i++) if (rep[i].p) { int j = ans[i].n == 1 ? posOf(r, ans[i].p[0]) : -1;
    if (!ans[i].n) F->silent[F->ns++] = r->pl[i]; else if (j < 0 || j == i) cheat(F, r->pl[i]); else dispute(F, r->pl[i], r->pl[j]); } }
/* The steps of position i on its disclosed secrets. The result is the first round whose message differs, or 99. chal gets the message of the last
   round of the check on a share of zeros, and on a share of ones. */
static int replay(const coord *r, int i, int upto, const u8 *ks0, u8 **chal) { u8 hd[608], nm[1], h[32], *ks = malloc(75040), *in = 0; u64 a, b, res[4] = {0}, to[4], fl[2];
  headOf(r, i, 1, hd, &a, &b); memcpy(ks, ks0, 75040); memcpy(hd + 544, r->ths[1], 64); a -= 104704; b -= 75040;
  u8 *px = calloc(a, 1), *sx = calloc(b, 1); u64 x, *pl = malloc(8 * 2320), *ix = malloc(8 * 1288); memcpy(&x, hd + 288, 8); int n = 2;
  p_j_efirst(px, a, sx, b, res, hd, ks); shake(h, 32, sx + x + 48, res[1] - 48, 0, 0);
  while (!memcmp(h, r->said[n][i], 32)) { if (n == upto) { n = 99; break; }
    hd[9] = n; memcpy(hd + 304, res + 2, 16); memset(pl, 0, 8 * 2320); memset(ix, 0, 8 * 1288); p_j_await(2, pl, nm, fl, hd);
    u64 l = r->com[n].n + r->prv[n][i].n; in = realloc(in, l); memcpy(in, r->com[n].p, r->com[n].n); memcpy(in + r->com[n].n, r->prv[n][i].p, r->prv[n][i].n);
    p_j_read(ix, pl, in, l); memcpy(hd + 544, r->ths[n], 64); p_j_peers(n + 1, to, hd); u64 o = 48 * to[2]; n++;
    if (n == r->k + 7) { u8 *p2 = malloc(a), *s2 = malloc(b); memcpy(p2, px, a); memcpy(s2, sx, b);
      for (int w = 0; w < 2; w++) { res[0] = o; if (w) { for (int t = 0; t < 2944; t++) ks[46368 + 8 * t] = 1; for (int t = 0; t < 1280; t++) ks[69920 + 4 * t] = 1; }
        p_j_enext(w ? p2 : px, a, w ? s2 : sx, b, res, hd, ks, r->pk, in, l, ix); memcpy(chal[w] = malloc(res[1]), (w ? s2 : sx) + x + o, res[1]); }
      free(p2); free(s2); n = res[1] == r->chal[i].n ? 99 : n; break; }
    res[0] = o; if (p_j_enext(px, a, sx, b, res, hd, ks, r->pk, in, l, ix) != 2) break;
    shake(h, 32, sx + x + o, res[1], 0, 0); }
  free(ks); free(in); free(px); free(sx); free(pl); free(ix); return n; }
void coord_replay(coord *r, const buf *told, findings *F) { int m = r->m, n = r->round, first[256], least = 99; u8 *ks = calloc(m, 75040), *chal[256][2] = {{0}};
  u64 h = 112ULL * (m - 1); if (collect(r, -1, told, F)) goto done;
  for (int i = 0; i < m; i++) { int c = i < r->nD ? r->Kc : 0, np = i < r->nD || r->kind == 4 ? m : r->nD; if (told[i].n != h + 48 + 64 * (c + np - (i < np))) cheat(F, r->pl[i]); }
  if (F->nc) goto done;
  for (int i = 0; i < m; i++) { int c = i < r->nD ? r->Kc : 0, np = i < r->nD || r->kind == 4 ? m : r->nD; u64 l = told[i].n - h; u8 *t = malloc(l), *k = ks + 75040 * i, in[130], d[192];
    if (!opens(r, m, i, told, r->rid, 1, h, t, l)) { hashes(r, m, i, told, r->rid, F); free(t); continue; }
    memcpy(k + 34080, t + 48, 64 * c); const u8 *y = t + 48 + 64 * c, *bd = r->binds[i];
    for (int s = 0; s < c; s++, bd += 192) { memcpy(in, k + 34080 + 64 * s, 64); memcpy(in + 64, r->nonce[i], 64); in[128] = r->pl[i]; in[129] = s;
      stream(d, 192, 78, in, 130); if (memcmp(d, bd, 192)) cheat(F, r->pl[i]); }
    for (int j = 0; j < np; j++) if (j != i) { memcpy(k + 17696 + 64 * r->pl[j], y, 64); memcpy(in, y, 64); memcpy(in + 64, r->rid, 64);
      in[128] = r->pl[i < j ? i : j]; in[129] = r->pl[i < j ? j : i]; stream(d, 192, 77, in, 130); if (memcmp(d, bd, 192)) cheat(F, r->pl[i]); y += 64; bd += 192; }
    free(t); }
  if (!F->nc && !F->np) for (int i = 0; i < m; i++) for (int j = 0; j < i; j++) if ((j < r->nD || r->kind == 4) &&
      memcmp(ks + 75040 * i + 17696 + 64 * r->pl[j], ks + 75040 * j + 17696 + 64 * r->pl[i], 64)) dispute(F, r->pl[j], r->pl[i]);
  if (F->nc || F->np) goto done;
  EACH for (int i = 0; i < m; i++) first[i] = replay(r, i, n, ks + 75040 * i, chal[i]);
  for (int i = 0; i < m; i++) if (first[i] < least) least = first[i];
  if (least < 99) { for (int i = 0; i < m; i++) if (first[i] == least) cheat(F, r->pl[i]); goto done; }
  if (n == r->k + 7) { u64 *v[256][3][2], x[128], y[128]; u8 off[128]; form f[256]; int ok = 1;      /* values that do not read the share are compared, the others decoded */
    for (int i = 0; i < m; i++) { f[i] = formOf(r, n, i); for (int w = 0; w < 3; w++) { const u8 *p = (w < 2 ? chal[i][w] : r->chal[i].p) + 48;
        for (int z = 0; z < 2; z++) v[i][w][z] = take(&p, f[i].e[z], z, &ok); }
      for (int z = 0; z < 2; z++) for (u64 t = 0; t < f[i].e[z]; t++) if (v[i][0][z][t] == v[i][1][z][t] && v[i][0][z][t] != v[i][2][z][t]) cheat(F, r->pl[i]); }
    for (int z = 0; z < 2 && !F->nc; z++) for (u64 t = 0; t < f[r->nS - 1].e[z] && !F->nc; t++) if (v[0][0][z][t] != v[0][1][z][t]) { u64 md = z ? QQ : PP; int bad = 0;
      for (int i = 0; i < r->nS; i++) x[i] = pt(r->pl[i]), y[i] = sub(v[i][2][z][t], v[i][0][z][t], md);
      if (decode(x, y, r->nS, r->f, 2 * r->f + 1, md, off)) { for (int i = 0; i < r->nS; i++) if (off[i]) cheat(F, r->pl[i]); } else bad = 1;
      F->open |= bad; }
    for (int i = 0; i < m; i++) for (int w = 0; w < 6; w++) free(v[i][w / 2][w % 2]); }
  if (!F->nc) F->open = 1;
done: for (int i = 0; i < m; i++) free(chal[i][0]), free(chal[i][1]);
  free(ks); forget(r); }

void note(chooser *c, const findings *F) { for (int i = 0; i < F->nc; i++) c->id[F->cheat[i]] = 1;
  for (int k = 0; k < F->np; k++) { int a = F->pair[k][0], b = F->pair[k][1], old = 0;
    for (int t = 0; t < c->nd; t++) old |= (c->disp[t][0] == a && c->disp[t][1] == b) || (c->disp[t][0] == b && c->disp[t][1] == a);
    if (!old && c->nd < 4096) c->disp[c->nd][0] = a, c->disp[c->nd++][1] = b; }
  for (int i = 0; i < c->N; i++) { int k = 0; for (int t = 0; t < c->nd; t++) k += c->disp[t][0] == i || c->disp[t][1] == i; if (k > c->f) c->id[i] = 1; }
  for (int s = 0; s < F->ns; s++) { int k = 0; for (int t = 0; t < c->nl; t++) if (c->late[t] != F->silent[s]) c->late[k++] = c->late[t]; c->late[k] = F->silent[s]; c->nl = k + 1; } }
/* Adds to out a cover of the pairs with at most e parties; steps bounds the search. */
static int cover(const chooser *c, u8 *out, int e, long *steps) { int t = 0; while (t < c->nd && (out[c->disp[t][0]] || out[c->disp[t][1]])) t++;
  if (e < 0 || --*steps < 0) return 0;
  if (t == c->nd) return 1;
  for (int k = 0; k < 2; k++) { out[c->disp[t][k]] = 1; if (cover(c, out, e - 1, steps)) return 1; out[c->disp[t][k]] = 0; }
  return 0; }
static int least(const chooser *c, const u8 *O, u8 *out) { int n = 0; for (int i = 0; i < c->N; i++) n += O[i];
  for (int e = 0; e <= c->N - c->T - n; e++) { long steps = 1 << 22; memcpy(out, O, 128); if (cover(c, out, e, &steps)) return 1; }
  return 0; }
int choose(const chooser *c, int want, u8 *S) { u8 O[128], t[128], u[128]; int n = 0; memcpy(O, c->id, 128);
  for (int k = c->nl; k--;) { int i = c->late[k], was = O[i]; O[i] = 1; if (!least(c, O, t)) { O[i] = was; break; } }
  if (!least(c, O, u)) return 0;
  for (int k = 0; k < c->nd; k++) { int a = c->disp[k][0], b = c->disp[k][1]; if (O[a] || O[b]) continue;      /* both ends of disjoint pairs stay out while there is room */
    O[a] = O[b] = 1; if (!least(c, O, t)) break; memcpy(u, t, 128); }
  for (int i = 0; i < c->N && n < want; i++) if (!u[i]) S[n++] = i;
  return n >= c->T ? n : 0; }
