// a mechanical check of a program, run when it is loaded. 0 = pass, else the number of the rule broken
#define CS(n, c) \
  do { \
    if (!(c)) { \
      r = n; \
      goto out; \
    } \
  } while (0)
static int cs_lg(long n) {
  int k = 0;
  while (1L << k < n) k++;
  return k;
}
// form f = the listed words, each under the identity with coefficient 1, plus the entries of form g
static int cs_is(const Pg *P, u32 f, u32 g, u32 a, u32 b) {
  u32 n = 0, e = P->fo[g];
  for (u32 k = P->fo[f]; k < P->fo[f + 1]; k++) {
    const u32 *t = P->atom + 3 * P->ent[2 * k];
    if (t[2] == a || t[2] == b) {
      if (P->phi[2 * t[1] + 1] || P->ent[2 * k + 1]) return 0;
      if (n >> (t[2] != a) & 1) return 0;
      n |= 1 << (t[2] != a);
    } else if (e == P->fo[g + 1] || memcmp(P->ent + 2 * k, P->ent + 2 * e++, 8))
      return 0;
  }
  return n == 1 + 2 * (a != b) && e == P->fo[g + 1];
}
int pg_census(const Pg *P) {
  int r = 0;
  long no = (long)P->nu << P->inb % 16, nin = 0;
  u32 fi = 1, nc = 0, nd = 0;
  u8 *pl = 0, *df = 0, *su = 0, *xu = 0, *cu = 0;
  static const u32 IV[4] = {0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A};
  CS(1, P->inb == 9 && P->C < 64 && P->H < 128 && P->nword && P->nview && P->ncoef && P->nform && P->voff <= P->nx &&
            P->pad[1] <= P->nx && P->nu == P->C + (P->H + 1) / 2 + 1 && P->nu <= 64 && P->sp >= 13 &&
            P->sp <= 12 + GB2 && P->ns <= 1u << P->sp && P->nx <= 1u << P->sp && P->npub <= 2048 &&
            P->pad[0] < P->npub && P->nclm <= 64 IF_RANKED(<< (P->pad[0] > 31)) && !P->cls[12] && P->cls[0] < P->ns &&
            P->nop && !P->op[P->nop - 1]);
  pl = calloc(no * 52 + 2048, 1);
  df = calloc(P->nword, 1);
  su = calloc(P->ns, 1);
  xu = calloc(P->nx + 1, 1);
  cu = calloc(1024L * P->C + 64, 1);
  for (int s = 1; s < 13; s++) CS(1, P->cls[s] <= P->cls[s - 1] && !((P->cls[s] | P->cls[s - 1]) & (1 << s) - 1));
  for (int i = 0; i < 8; i++) CS(1, P->gb[i] <= GMX[i]);
  CS(2, fe(P->coef[0], F1) && !P->fo[0] && !P->fo[1] && P->fo[P->nform] == P->nent &&
            P->loc[0] == (P->nu - 1 << P->inb + 12 | 52));
  for (int i = 0; i < 128; i++) CS(2, fu(P->view[i]) == (u128)1 << i);
  for (u32 w = 0; w < P->nword; w++) {
    u32 o = P->loc[w] >> 12, p = P->loc[w] & 4095, u = o >> P->inb;
    CS(3, p < 20   ? u < P->C
          : p < 52 ? u >= P->C && 2 * (u - P->C) + (p > 35) < P->H
                   : p - 52 < P->npub && o == P->nu - 1 << P->inb);
    CS(3, !pl[p < 52 ? o * 52L + p : no * 52 + p - 52]++);
  }
  for (u32 i = 0; i < P->npub; i++) CS(3, pl[no * 52 + i]);
  for (u32 a = 0; a < P->nphi; a++) CS(4, P->phi[2 * a] < 52 + P->npub && P->phi[2 * a + 1] < P->nview);
  for (u32 a = 0; a < P->natom; a++) {
    const u32 *t = P->atom + 3 * a;
    CS(4, t[0] < no && t[2] < P->nword && t[1] < P->nphi && (t[0] << 12 | P->phi[2 * t[1]]) == P->loc[t[2]]);
    CS(5, P->phi[2 * t[1]] < 52 || !P->phi[2 * t[1] + 1]);
  }
  for (u32 f = 0; f < P->nform; f++) CS(2, P->fo[f] <= P->fo[f + 1]);
  for (u32 e = 0; e < P->nent; e++) CS(2, P->ent[2 * e] < P->natom && P->ent[2 * e + 1] < P->ncoef);
  for (int j = 0; j < 4; j++)
    for (u32 p = 0; p < (j < 3 ? P->ns : P->nx); p++) CS(2, P->S[j][p] < P->nform);
  for (u32 i = 0; i < P->nfac; i++) CS(17, P->fac[i].off <= P->nx && P->fac[i].len <= 512);
  *df = 1;
#define DEF(w) \
  CS(6, (w) < P->nword && !df[w]); \
  df[w] = 1;
#define EVC(n, c, o) \
  CS(7, n >= fi && n <= P->nform); \
  for (; fi < n; fi++) \
    for (u32 e = P->fo[fi]; e < P->fo[fi + 1]; e++) { \
      u32 w = P->atom[3 * P->ent[2 * e] + 2]; \
      CS(7, df[w] || fi == c && w == o); \
    }
#define ROW1(q) (q[0] == 2 && q[2] == 1 && !~q[3] && q[1] < P->ns)
  for (const u32 *p = P->op, *q; *p; p = q) {
    CS(1, *p < 8 && *p != 3); // the opcodes are 1, 2 and 4 to 7
    q = p + (*p == 1 || *p == 7 ? 4 : *p == 5 ? 6 : *p == 6 ? 9 : 5);
    CS(1, q + (*p == 5 ? 10 : *p == 4 || *p == 1 && p[2] != 16 ? 5 : 0) < P->op + P->nop);
    if (*p == 1) {
      DEF(p[1])
      nin += p[2];
      u32 l = P->loc[p[1]] & 4095;
      CS(6, l < 12 || l >= 20 && l <= 52 + P->pad[0]);
      if (p[2] == 16)
        CS(8, !~p[3]);
      else {
        CS(8, p[2] - 1 < 15 && p[3] < P->ncoef && q[0] == 2 && !q[2] && !~q[3] && q[1] < P->ns);
        u32 c = P->S[2][q[1]], *e = P->ent + 2 * P->fo[c];
        CS(8, P->fo[c + 1] - P->fo[c] == 2);
        u32 *t = P->atom + 3 * e[2];
        CS(8, !P->atom[3 * e[0] + 2] && e[1] == p[3] && t[2] == p[1] && !(fu(P->coef[p[3]]) << 128 - 8 * p[2]));
        for (u32 i = 0; i < 128; i++)
          CS(8, fu(fm(P->coef[e[3]], P->view[128 * P->phi[2 * t[1] + 1] + i])) == (u128)(i >= 8 * p[2]) << i);
      }
    }
    if (*p == 2) {
      int s = cs_lg(p[2]);
      CS(9, s < 13 && !(p[1] & (1 << s) - 1) && p[1] >= P->cls[s] && p[1] < (s ? P->cls[s - 1] : P->ns));
      u32 c = P->S[2][p[1]], n = 0;
      CS(7, !~p[3] || c >= fi);
      EVC(p[4], c, p[3])
      for (u32 i = 0; i < 1 << s; i++) {
        u32 k = p[1] + i;
        CS(9, !su[k]++ && (!i || !P->S[2][k]) && (i < p[2] || !(P->S[0][k] | P->S[1][k])));
        CS(7, P->S[0][k] < fi && P->S[1][k] < fi && c < fi && (!~p[3] || P->S[0][k] != c && P->S[1][k] != c));
      }
      if (~p[3]) {
        for (u32 e = P->fo[c]; e < P->fo[c + 1]; e++) {
          const u32 *t = P->atom + 3 * P->ent[2 * e];
          if (t[2] == p[3]) n += 1 + P->phi[2 * t[1] + 1] + P->ent[2 * e + 1];
        }
        CS(10, n == 1);
        DEF(p[3])
        n = P->loc[p[3]] & 4095;
        CS(6, n < 12 || n >= 20 && n < 52 || n > 52 + P->pad[0]);
      }
    }
    if (*p == 4) {
      EVC(p[4], 0, 0)
      DEF(p[1])
      CS(11, p[2] < fi && p[3] < fi && ROW1(q) && cs_is(P, P->S[0][q[1]], 0, p[1], p[1]) && P->S[1][q[1]] == p[3] &&
                 P->S[2][q[1]] == p[2]);
      CS(12, P->fo[p[2] + 1] == P->fo[p[2]] + 1 && P->fo[p[3] + 1] > P->fo[p[3]]);
      u32 a = P->fo[p[2]], w = P->atom[3 * P->ent[2 * a] + 2];
      CS(12, !fz(P->coef[P->ent[2 * a + 1]]) && (!w || df[w] == 2 && cs_is(P, p[2], 0, w, w)));
      a = P->fo[p[3]];
      w = P->atom[3 * P->ent[2 * a] + 2];
      while (a < P->fo[p[3] + 1] && P->atom[3 * P->ent[2 * a] + 2] == w) a++;
      if (w && a == P->fo[p[3] + 1]) df[w] = 2;
    } // a nonzero linear form of w alone: w != 0
    if (*p == 5) {
      EVC(p[5], 0, 0)
      nin += 32;
      for (int i = 0; i < 4; i++) {
        DEF(p[1] + i)
      }
      CS(13, p[2] < fi && p[3] < fi && p[4] < fi && P->fo[p[2] + 1] == P->fo[p[2]] + 1 && !P->ent[2 * P->fo[p[2]] + 1]);
      const F *v = P->view + 128 * P->phi[2 * P->atom[3 * P->ent[2 * P->fo[p[2]]] + 1] + 1];
      int n = 0;
      for (int i = 0; i < 128; i++) n += fz(v[i]) ? 0 : fe(v[i], F1) ? 1 : 2;
      CS(13, n == 1);
      for (int j = 0; j < 2; j++) {
        const u32 *z = q + 5 * j;
        CS(14, ROW1(z) && P->S[0][z[1]] == p[2] && cs_is(P, P->S[1][z[1]], 0, p[1] + j, p[1] + 2 + j) &&
                   cs_is(P, P->S[2][z[1]], p[3 + j], p[1] + j, p[1] + j));
      }
    }
    if (*p == 6) {
      u32 k = p[1] >> 3;
      nc++;
      CS(15, p[1] < 1024 * P->C && !cu[p[1]]++ && !memcmp(P->ct + 8 * k, IV, 16));
      for (u32 g = 0; g < 10; g++) {
        u32 w = g < 6 ? p[2 + g] : p[8] + g - 6;
        if (g < 6)
          CS(7, w < P->nword && df[w]);
        else {
          DEF(w)
        }
        CS(15, P->loc[w] == (((k >> 7 << 3 | p[1] & 7) << 6 | k >> 1 & 63) << 12 | 2 * g + (k & 1)));
      }
    }
    if (*p == 7) {
      EVC(p[3], 0, 0)
      DEF(p[2])
      CS(16, p[1] == nd++ && p[1] < P->nclm);
      const Clm *c = P->clm + p[1];
      CS(16, c->tab < TMAX && c->val == P->voff + p[1] && c->val < P->nx && cs_is(P, P->S[3][c->val], 0, p[2], p[2]));
      for (u32 g = 0; g < 8; g++)
        if (~c->fac[g]) {
          CS(16, c->fac[g] < P->nfac);
          const Fac *f = P->fac + c->fac[g];
          CS(16, f->grp == g && f->off + f->len <= P->nx);
          for (u32 i = 0; i < f->len; i++) CS(7, P->S[3][f->off + i] < fi);
        }
    }
  }
  EVC(P->nform, 0, 0)
  CS(1, nin == P->nin && nc == P->ncall && nd == P->nclm);
  for (u32 i = 0, n; i < nd; i++) { // tables.c has room for 64 claims on the same factors
    for (u32 j = n = 0; j < nd; j++) n += !memcmp(P->clm[i].fac, P->clm[j].fac, 32);
    CS(16, n <= 64);
  }
  for (u32 w = 0; w < P->nword; w++) {
    u32 l = P->loc[w], o = l >> 12;
    CS(6, df[w] IF_RANKED(|| P->pad[0] == 32 && w < 33));
    CS(15, (l & 4095) > 19 || cu[(o >> 9 << 7 | (o & 63) << 1 | l & 1) << 3 | o >> 6 & 7]);
  }
  for (u32 p = 0; p < P->ns; p++) CS(9, su[p] || !(P->S[0][p] | P->S[1][p] | P->S[2][p]));
  for (u32 m = 0; m < P->nfac + 2; m++) {
    Fac f = m < P->nfac ? P->fac[m] : m > P->nfac ? (Fac){9, P->pad[1], P->pad[2]} : (Fac){8, P->voff, P->nclm};
    if (!f.len) continue;
    u32 z = f.grp > 8 ? f.len : 1 << cs_lg(f.len);
    CS(17, f.grp > 8 ? !(f.off & 2047) && z <= 2048
                     : !(f.off & z - 1) && (m == P->nfac || f.grp < 8 && f.len <= 1u << P->gb[f.grp]));
    CS(17, f.off + z <= P->nx);
    for (u32 i = 0; i < z; i++) CS(17, !xu[f.off + i]++ && (i < f.len || !P->S[3][f.off + i]));
  }
  for (u32 i = 0; i < P->nx; i++) CS(17, xu[i] || !P->S[3][i]);
out:
  free(pl);
  free(df);
  free(su);
  free(xu);
  free(cu);
  return r;
}
