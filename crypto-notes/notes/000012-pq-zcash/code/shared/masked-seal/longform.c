// The validator of Section S5: from a record to a long form, and from two long forms to a slot's committed lanes.
static F view(const Prog *P, u32 m, u64 lo, u64 hi) {
  if (!m) return _mm_set_epi64x(hi, lo);
  F r = F0; for (; lo; lo &= lo - 1) r = fx(r, P->mp[m][__builtin_ctzll(lo)]); for (; hi; hi &= hi - 1) r = fx(r, P->mp[m][64 + __builtin_ctzll(hi)]); return r;
}
#define LN(l) ((l) == NOL ? 0 : ln[l])
static F wire(const Prog *P, const Wire *w, const u64 *ln, const F *val, const u64 *pub) {
  if (w->kind == 2) return _mm_set_epi64x(0, pub[w->c]);
  if (w->kind != 1) return view(P, w->map, LN(w->ln[0]) ^ LN(w->ln[1]), LN(w->ln[2]) ^ LN(w->ln[3]));
  F r = P->k[w->c];
  for (u32 j = 0; j < w->xn; j++) r = fx(r, val[P->X[w->x0 + j]]);
  for (u32 j = 0; j < w->ln_; j++) r = fx(r, fm(P->k[P->L[w->l0 + j][1]], val[P->L[w->l0 + j][0]]));
  for (u32 j = 0; j < w->tn; j++) r = fx(r, fm(val[P->T[w->t0 + j][0]], val[P->T[w->t0 + j][1]]));
  return r;
}
static int constraints(const Prog *P, const u64 *ln, const F *val) {
  for (u32 i = 0; i < P->naz; i++) if (!fz(val[P->az[i]])) return 0;
  for (u32 i = 0; i < P->nfx; i++) { const u32 *l = P->fx[i].ln; if ((LN(l[0]) ^ LN(l[1]) ^ LN(l[4])) != P->fx[i].c[0] || (LN(l[2]) ^ LN(l[3]) ^ LN(l[5])) != P->fx[i].c[1]) return 0; }
  return 1;
}
static u32 lanes_of(const Prog *P) { return 50 * (P->nc + P->nh / 12 + 1); }
// ln = lanes (50 site + 2 lane for In, + 1 for Out); returns C_P
static int validate(const Prog *P, const u8 *b, u64 *ln) {
  u32 nl = lanes_of(P), last = NOL; u8 *made = calloc(P->nc, 1); F *val = malloc(16 * (size_t)P->nw + 16); static __thread LM co; u64 pub[16] = {0}; int ok = 1;
  memset(ln, 0, 8 * nl); memcpy(pub, b, 8 * (P->npub < 8 ? P->npub : 8));
#define GET(l) ((l) < nl ? ln[l] : 0)
  for (u32 i = 0; i < P->nop && ok; i++) { const Op *h = P->op + i; u64 x = GET(h->a), y = GET(h->b);
    if (h->op != 2 && h->op != 4 && h->d >= nl) continue;
    switch (h->op) {
    case 0: ok = h->a + (h->c & 15) <= P->rl && (h->c & 15) <= 8; if (ok) ln[h->d] = rd(b, h->a, h->c & 15) ^ y; break;
    case 1: ln[h->d] = h->c ^ x ^ y; break;
    case 2: { ok = h->d < P->nc; if (!ok) break; u64 a[25], *s = ln + 50 * h->d; for (int j = 0; j < 25; j++) a[j] = s[2 * j]; kp(a, 24); for (int j = 0; j < 25; j++) s[2 * j + 1] = a[j]; made[h->d] = 1; break; }
    case 3: if (h->c < 64 && x >> h->c & 1) for (int j = 0; j < 8; j += 2) if (h->d + j < nl && (u64)h->b + j < nl) { u64 t = ln[h->d + j]; ln[h->d + j] = ln[h->b + j]; ln[h->b + j] = t; } break;
    case 4: ok = (u64)h->b + 8 <= P->rl && x == rd(b, h->b, 8); break;
    case 5: { u32 n = h->b / 256; ln[h->d] = h->c ^ ((x >> h->b % 64) & (n >= 64 ? ~0ull : (1ull << n) - 1)); break; }
    } }
  for (u32 i = 0; i < P->nw && ok; i++) { const Wire *w = P->w + i;
    if (w->kind == 3) { F z = val[w->src];
      if (w->hint == 1) z = finv(z);
      if (w->hint == 2) { if (last != w->x0) { F c[128], inv[128]; last = w->x0; for (int j = 0; j < 128; j++) c[j] = fm(P->mp[P->emap][j % 16], val[P->X[w->x0 + j / 16]]); if (!lm_inv(c, inv)) { ok = 0; break; } lm_make(&co, inv); } z = lm_ap(&co, z); }
      z = view(P, w->c, z[0], z[1]); ln[w->ln[0]] = z[0]; ln[w->ln[2]] = z[1]; }
    val[i] = wire(P, w, ln, val, pub); }
  // a lane of a call that was written after the call would make In and Out disagree
  for (u32 c = 0; c < P->nc && ok; c++) { u64 a[25], *s = ln + 50 * c; for (int j = 0; j < 25; j++) a[j] = s[2 * j]; kp(a, 24); ok = made[c]; for (int j = 0; j < 25; j++) ok &= s[2 * j + 1] == a[j]; }
  ok = ok && constraints(P, ln, val); free(made); free(val); return ok;
}
// Group i of the list: checks both records and writes the Z committed lanes of its slot (Lemma 1, converse)
static int admit(const Image *I, const List *L, u32 i, const u8 *rv, const u8 *rs, u64 *W) {
#ifdef WITH_LANE
  u64 *at = malloc(16 * I->nlane + 8 * lanes_of(&I->S)); int good = !memcmp(rs, L->e + i, 32) && validate(&I->S, rs, at);
  for (u32 l = 0, next = 0; l < I->nlane; l++) if (I->pos[l] == next) W[next++] = at[2 * l];
  free(at); return good;
#endif
  const Prog *P = &I->P, *Q[2] = {&I->V, &I->S}; u32 u = bound(L, i), j = 0; int ok = !memcmp(rv, L->e + 2 * i, 32) && !memcmp(rs, L->e + 2 * i + 1, 32) && u >> I->la == 0;
  while (j <= u && j < L->na && memcmp(anchor(L, j), rv + 32, 32)) j++;
  if (!ok || j > u || j >= L->na) return 0;
  u64 *in = calloc(I->nlane, 8);
  for (int s = 0; s < 2 && ok; s++) { u64 *ln = malloc(8 * lanes_of(Q[s])); ok = validate(Q[s], s ? rs : rv, ln); u32 c0 = s ? I->V.nc : 0, h0 = s ? I->V.nh : 0;
    for (u32 l = 0; l < 25 * Q[s]->nc; l++) in[25 * c0 + l] = ln[2 * l];
    for (u32 h = 0; h < Q[s]->nh; h++) for (int e = 0; e < 2; e++) in[25 * (P->nc + (h0 + h) / 12) + (h0 + h) % 12 * 2 + e] = ln[50 * (Q[s]->nc + h / 12) + h % 12 * 4 + 2 * e];
    free(ln); }
  u64 x = j | (u64)u << 16; for (int d = 1; d < I->la; d++) x |= (u64)((j & ((1u << d) - 1)) > (u & ((1u << d) - 1))) << (32 + d);
  u32 h = P->nh - 1; in[25 * (P->nc + h / 12) + h % 12 * 2] = x;
  u32 next = 0; for (u32 l = 0; l < I->nlane; l++) if (I->pos[l] == next) W[next++] = in[l];   // the first lane at a position has no constant
  free(in); return ok;
}
