// evaluation for gk_run: forms coded as copy, xor, Frobenius power from an earlier power of the word, byte views; inverses of one run taken together
typedef struct {
  const Pg *P;
  u32 *c, *e, *iv, *run;
  F **bt;
  Vw *vw;
} Gx;
static Gx GXS[40];
static int ngx;
static Gx *gx_of(Px *x) {
  const Pg *P = x->P;
  R(i, ngx)
    if (GXS[i].P == P) return GXS + i;
  Gx *g = GXS + ngx;
  u32 nv = P->nview, *sq = malloc(4 * nv), *df = calloc(4, P->nword), *ls = calloc(4, P->nword);
  u8 *isc = calloc(1, P->nform);
  R(p, P->ns) isc[P->S[2][p]] = 1;
  {
    u64 *k = malloc(8 * nv);
    R(v, nv) {
      u64 h = 0;
      R(i, 128) h = h * 0x9e3779b97f4a7c15 + P->view[128 * v + i][0] + 3 * (u64)P->view[128 * v + i][1];
      k[v] = h;
    }
    R(u, nv) {
      F t[128];
      u64 h = 0;
      R(i, 128) t[i] = fs(P->view[128 * u + i]), h = h * 0x9e3779b97f4a7c15 + t[i][0] + 3 * (u64)t[i][1];
      sq[u] = -1;
      R(v, nv)
        if (k[v] == h && !memcmp(t, P->view + 128 * v, 2048)) sq[u] = v;
    }
    free(k);
  }
  // general entries: word, kind (0 plain, 1 constant, 2 product, 3 bytes with the coefficient inside, 4 view then product)
  u8 *fr = calloc(1, nv), *lj = calloc(1, P->nword);
  for (u32 v = sq[0], j = 1; ~v && v; v = sq[v]) fr[v] = j++;
  u32 *ht = calloc(8, 1 << 20), *l3 = calloc(16, 65536);
  g->c = malloc(16L * P->nform);
  g->bt = malloc(8 << 16);
  g->e = malloc(8L * P->nent);
  memcpy(g->e, x->ew, 8L * P->nent);
  g->vw = malloc(sizeof(Vw) * 4096);
  memcpy(g->vw, x->vw, sizeof(Vw) * nv);
  R(e, P->nent) {
    u32 y = g->e[2 * e + 1], h = y * 0x9e3779b1u >> 12;
    if (y >> 20 && y & 0xfffff && x->vw[y >> 20].n < 5) {
      while (ht[2 * h] && ht[2 * h] != y) h = h + 1 & 0xfffff;
      ht[2 * h] = y;
      if (ht[2 * h + 1] < 16 && ++ht[2 * h + 1] == 16 && nv < 4096) {
        Vw *w = g->vw + nv;
        *w = x->vw[y >> 20];
        w->t = aligned_alloc(64, 4096 * w->n);
        R(i, 256 * w->n) w->t[i] = fm(x->vw[y >> 20].t[i], P->coef[y & 0xfffff]);
        ht[2 * h + 1] = nv++ << 20;
      }
    }
  }
  R(e, P->nent) {
    u32 y = g->e[2 * e + 1], h = y * 0x9e3779b1u >> 12;
    while (ht[2 * h] && ht[2 * h] != y) h = h + 1 & 0xfffff;
    if (ht[2 * h + 1] >> 20) g->e[2 * e + 1] = ht[2 * h + 1];
  }
  R(v, nv) g->bt[v] = g->vw[v].t;
  for (u32 f = 1; f < P->nform; f++) {
    u32 a = P->fo[f], n = P->fo[f + 1] - a, *e = g->e + 2 * a, *c = g->c + 4 * f, id = 0, cs = 0, b2 = n == 2;
    R(i, n) {
      id += !e[2 * i + 1];
      if (!e[2 * i] && e[2 * i + 1] - 1 < 0xfffff) cs = i + 1;
      b2 &= !(e[2 * i + 1] & 0xfffff) && g->vw[e[2 * i + 1] >> 20].n < 3;
    }
    *c = 3;
    u32 j = n == 1 && !(e[1] & 0xfffff) && e[1] >> 20 < P->nview && !isc[f] ? fr[e[1] >> 20] : 0;
    if (id == n && n < 4) {
      *c = 0;
      R(i, 3) c[1 + i] = i < n ? e[2 * i] : P->nword;
    } else if (n == 2 && id && cs)
      *c = 5, c[1] = e[4 - 2 * cs], c[2] = e[2 * cs - 1];
    else if (j) {
      u32 d = j > lj[*e] ? lj[*e] : 0;
      if (j - d < 5) *c = 1, c[1] = d ? P->nword + ls[*e] : *e, c[2] = j - d;
      ls[*e] = f;
      lj[*e] = j;
    } else if (n == 1 && !(e[1] & 0xfffff) && e[1] >> 20 < P->nview && ({
                 int z = 0;
                 R(i, 128)
                   if (!fz(P->view[128 * (e[1] >> 20) + i])) z++, c[2] = i;
                 z == 1;
               }))
      *c = 7, c[1] = 16 * e[0] + c[2] / 8, c[3] = 128 * (e[1] >> 20) + c[2], c[2] &= 7;
    else if (n == 3 && id == 2 && !isc[f] && ({
               int z = e[1] ? 0 : e[3] ? 1 : 2;
               j = e[2 * z + 1] & 0xfffff || e[2 * z + 1] >> 20 >= P->nview ? 0 : fr[e[2 * z + 1] >> 20];
               cs = e[2 * z];
               c[1] = e[z ? 0 : 2];
               c[2] = e[z < 2 ? 4 : 2];
               j;
             })) {
      u32 *h = l3 + 4 * ((cs * 31 + c[1] * 7 + c[2]) & 65535);
      if (h[0] == cs && g->c[4 * h[1] + 1] == c[1] && g->c[4 * h[1] + 2] == c[2] && h[2] + 1 == j) *c = 6, c[3] = h[1];
      h[0] = cs;
      h[1] = f;
      h[2] = j;
    } else if (b2) {
      Vw *u = g->vw + (e[1] >> 20), *v = g->vw + (e[3] >> 20);
      if (u->n == v->n && P->nword < 1 << 24) {
        *c = (u->n == 2 ? 2 : 4) | u->b[u->n - 1] - *u->b << 8 | v->b[v->n - 1] - *v->b << 16;
        c[1] = 16 * e[0] + *u->b;
        c[2] = 16 * e[2] + *v->b;
        c[3] = e[1] >> 20 | e[3] >> 20 << 16;
      }
    }
  }
  free(ht);
  free(l3);
  free(fr);
  free(lj);
  u32 n = 0, s = 0, t0 = 0, t = 0;
  g->iv = malloc(4L * P->nop);
  g->run = calloc(4, P->nop);
  for (const u32 *p = P->op; *p; p += *p == 1 || *p == 7 ? 4 : *p == 5 ? 6 : *p == 6 ? 9 : 5) {
    t++;
    if (*p == 4) {
      u32 m = 0;
      for (u32 e = P->fo[p[3]]; e < P->fo[p[3] + 1]; e++)
        if (df[x->ew[2 * e]] > m) m = df[x->ew[2 * e]];
      if (!n || m >= t0 || n - s > 511) s = n, t0 = t;
      g->run[s]++;
      g->iv[n++] = p[3];
    }
    if (*p == 1 || *p == 4) df[p[1]] = t;
    if (*p == 2 && ~p[3]) df[p[3]] = t;
    if (*p == 7) df[p[2]] = t;
    if (*p == 5 || *p == 6)
      R(i, 4) df[p[*p == 5 ? 1 : 8] + i] = t;
  }
  free(sq);
  free(df);
  free(ls);
  free(isc);
  g->P = P;
  ngx++;
  return g;
}
AI F gx_ev(const Gx *x, const F *w, u32 f) {
  const Pg *P = x->P;
  F s = F0;
  for (u32 e = P->fo[f]; e < P->fo[f + 1]; e++) {
    u32 y = x->e[2 * e + 1], i = x->e[2 * e];
    F a = w[i];
    if (y >> 20) a = vap(x->vw + (y >> 20), w + i);
    s ^= y & 0xfffff ? fm(a, P->coef[y & 0xfffff]) : a;
  }
  return s;
}
// needs fv == w + nword (fv[0] = 0)
AI u32 gx_to(const Px *x, const Gx *g, const F *w, F *fv, u32 f, u32 n) {
  const u8 *b = (u8 *)w;
  for (const u32 *c = g->c + 4 * f; f < n; f++, c += 4) {
    u32 t = *c;
    if (!t)
      fv[f] = w[c[1]] ^ w[c[2]] ^ w[c[3]];
    else if (t == 1)
      fv[f] = fsn(w[c[1]], c[2]);
    else if (t == 6) {
      F s = w[c[1]] ^ w[c[2]];
      fv[f] = s ^ fs(fv[c[3]] ^ s);
    } else if (t == 7)
      fv[f] = g->P->view[c[3]] & _mm_set1_epi32(-(b[c[1]] >> c[2] & 1));
    else if (t == 5)
      fv[f] = w[c[1]] ^ g->P->coef[c[2]];
    else if (t == 3)
      fv[f] = gx_ev(g, w, f);
    else {
      const F *u = g->bt[c[3] & 65535], *v = g->bt[c[3] >> 16];
      F s = u[b[c[1]]] ^ v[b[c[2]]];
      if (t & 2) s ^= u[256 + b[c[1] + (t >> 8 & 15)]] ^ v[256 + b[c[2] + (t >> 16)]];
      fv[f] = s;
    }
  }
  return f;
}
static void gx_inv(const Px *x, const Gx *g, const F *w, u32 i, F *o) {
  F a[512], c = F1;
  int n = g->run[i];
  R(j, n) {
    o[j] = c;
    a[j] = gx_ev(g, w, g->iv[i + j]);
    if (!fz(a[j])) c = fm(c, a[j]);
  }
  c = finv(c);
  while (n--)
    if (fz(a[n]))
      o[n] = F0;
    else
      o[n] = fm(o[n], c), c = fm(c, a[n]);
}
// final state of one compression, rows in registers
AI void gx_b3(const F *a, const u32 *ct, F *s) {
  static const u32 I[7][16] __attribute__((aligned(64))) = {
      {0, 2, 4, 6, 1, 3, 5, 7, 8, 10, 12, 14, 9, 11, 13, 15}, {2, 3, 7, 4, 6, 10, 0, 13, 1, 12, 9, 15, 11, 5, 14, 8},
      {3, 10, 13, 7, 4, 12, 2, 14, 6, 9, 11, 8, 5, 0, 15, 1}, {10, 12, 14, 13, 7, 9, 3, 15, 4, 11, 5, 1, 0, 2, 8, 6},
      {12, 9, 15, 14, 13, 11, 10, 8, 7, 5, 0, 6, 2, 3, 1, 4}, {9, 11, 8, 15, 14, 5, 12, 1, 13, 0, 2, 4, 3, 10, 6, 7},
      {11, 5, 1, 8, 15, 0, 9, 6, 14, 2, 3, 7, 10, 12, 4, 13}};
  F p = a[0], q = a[1], r = _mm_loadu_si128((F *)B3IV), t = _mm_loadu_si128((F *)(ct + 4));
  V m = _mm512_inserti64x4(_mm512_castsi256_si512(_mm256_set_m128i(a[3], a[2])), _mm256_set_m128i(a[5], a[4]), 1);
#define GH(i, u, v) \
  p = _mm_add_epi32(_mm_add_epi32(p, _mm512_extracti32x4_epi32(y, i)), q); \
  t = _mm_ror_epi32(t ^ p, u); \
  r = _mm_add_epi32(r, t); \
  q = _mm_ror_epi32(q ^ r, v);
  _Pragma("GCC unroll 7")
  for (int i = 0; i < 7; i++) {
    V y = _mm512_permutexvar_epi32(*(V *)I[i], m);
    GH(0, 16, 12)
    GH(1, 8, 7)
    q = _mm_shuffle_epi32(q, 0x39);
    r = _mm_shuffle_epi32(r, 0x4e);
    t = _mm_shuffle_epi32(t, 0x93);
    GH(2, 16, 12)
    GH(3, 8, 7)
    q = _mm_shuffle_epi32(q, 0x93);
    r = _mm_shuffle_epi32(r, 0x4e);
    t = _mm_shuffle_epi32(t, 0x39);
  }
  s[0] = p;
  s[1] = q;
  s[2] = r;
  s[3] = t;
}
