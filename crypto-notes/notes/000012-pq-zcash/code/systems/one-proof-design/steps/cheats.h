// Cheating provers for the tests, in the build with -DHOOKS. In step.c: FORCE=n proves with false constraints and carries
// the error on (0 not at all, -1 past the check of claims, 1 to 3 past as many more), WIRES does so in the packed layers,
// LAZY skips grinding, FAIL=n fails the tests of the first n attempts at a block proof, STOP=n aborts the first n attempts.
extern int tr_lazy, ly_mend;
// CALL=b: a false hash call. Flips bit b of the committed output of run 0's call that gives the first exported word (Cm in
// the block proof), and the same bit of that word, so that the program's constraints still hold.
static void false_call(F *st, int b) {
  u32 w = 0, a, i = f.mask ? B_CM : P->pad[0];
  while (P->loc[w] % 4096 != 53 + i) w++;
  for (const u32 *p = P->op; *p; p += *p == 1 || *p == 7 ? 4 : *p == 5 ? 6 : *p == 6 ? 9 : 5)
    if (*p == 2) {
      u32 c = P->S[2][p[1]], x = 0, y = 0;
      for (u32 e = P->fo[c]; e < P->fo[c + 1]; e++) *(P->atom[3 * P->ent[2 * e] + 2] == w ? &x : &y) = P->atom[3 * P->ent[2 * e] + 2];
      if (x && (f.mask ? !~p[3] : p[3] == w)) a = y;
    }
  u32 o = P->loc[a] >> 12, q = ppos(P->loc[a] % 4096, b);
  if (P->loc[a] % 4096 > 19) abort();
  ((u64 *)(BLK(IN, 4 * (o >> 9) + (q >> 11), 0) + 32 * (o & 63) + (q >> 6 & 31)))[o >> 6 & 7] ^= 1ULL << (q & 63);
  st[i] ^= uf((u128)1 << b);
}
// TABLE=c: gives claim c the value of its table that makes the one failing check of a false child hold
static Pg *Q0;
static void false_table(const Pg *Q, int c) {
  extern F tb_sh[128];
  F *y = big(16L * (Q->nword + Q->nform + 4)), e;
  memset(tb_sh, 0, sizeof tb_sh);
  if (gk_run(Q, *in, y, y + Q->nword, -1, er, -1) != 1) return;
  e = er[1];
  tb_sh[c] = F1;
  if (gk_run(Q, *in, y, y + Q->nword, -1, er, -1)) tb_sh[c] = fm(e, finv(e ^ er[1]));
  if (Q == P) return;
  gk_run(Q, *in, y, y + Q->nword, -1, er, -1); // the claims read zeros, so the shifts are the whole values
  for (const u32 *p = Q->op; *p; p += *p == 1 || *p == 7 ? 4 : *p == 5 ? 6 : *p == 6 ? 9 : 5)
    if (*p == 7) tb_sh[p[1]] = y[p[2]];
}
// FD=hex: proves under another digest. ALIAS=t:a.pg: takes program a for table t. MOVED=n:a.pg, where a is this format's
// program: moves the claims' forms down by n slots, which leaves zeros where the verifier reads them.
static void other_format(void) {
  char *s;
  if (s = getenv("FD")) R(i, 32) sscanf(s + 2 * i, "%2hhx", (u8 *)f.fd + i);
  if (s = getenv("ALIAS")) tb_prog(atoi(s), pg_load(strchr(s, ':') + 1));
  if (s = getenv("MOVED")) {
    Q0 = pg_load(strchr(s, ':') + 1);
    R(i, P->nx) P->S[3][i] = i + atoi(s) < P->nx ? Q0->S[3][i + atoi(s)] : 0;
  }
}
// EMPTY=a.pg,b.pg,..: the format that a universal step over these classes verifies if all its selectors are zero. Its
// digest and its program's table are zero, so that any statement passes; constants of calls stay where the classes agree.
static void empty(char *s) {
  u32 d[16] = {0}; // word j % 8 of the calls of parity j / 8
  for (s = strtok(s, ","); s; s = strtok(0, ",")) {
    Pg *Q = pg_load(s);
    R(i, 1024 * P->C) d[i % 16] |= P->ct[i] ^ Q->ct[i];
  }
  R(i, 1024 * P->C) P->ct[i] &= ~d[i % 16];
  R(i, 4) memset(P->S[i], 0, 4L * (i < 3 ? P->ns : P->nx));
  u32 *p = P->op;
  P->nin = 0;
  for (u32 i = 1; i < P->npub; i++, p += 4, P->nin += 16)
    R(w, P->nword)
      if (P->loc[w] % 4096 == 52 + i) memcpy(p, (u32[]){1, w, 16, -1}, 16);
  *p = 0;
  memset(f.fd, 0, 32);
}
// t input out: the hash calls of one run of the verifier, or of the format's program: constants, key, message, output
static long trace(const u8 *x, const char *o) {
  const Pg *Q = VP ? VP : P;
  F *y = big(16L * (Q->nword + Q->nform + 4));
  if (gk_run(Q, x, y, y + Q->nword, -1, er, -1)) return 0;
  FILE *g = fopen(o, "wb");
  for (const u32 *p = Q->op; *p; p += *p == 1 || *p == 7 ? 4 : *p == 5 ? 6 : *p == 6 ? 9 : 5)
    if (*p == 6) {
      F *s = y + p[8], z[4] = {s[0] ^ s[2], s[1] ^ s[3], s[2] ^ y[p[2]], s[3] ^ y[p[3]]};
      fwrite(Q->ct + (p[1] & -8) + 4, 16, 1, g);
      R(i, 6) fwrite(y + p[2 + i], 16, 1, g);
      fwrite(z, 64, 1, g);
    }
  fclose(g);
  return Q->ncall;
}
// x proof out: if a single check fails, looks from the end of the proof for words that move its error and trip no other
// check, and solves for the bits to flip. It succeeds when opened columns are not tied to their roots.
static long mend(u8 *x, long n, const char *o) {
  if (run(x) != 1) return 0;
  F s = er[0];
  u128 e = fu(er[1]), b[128] = {0}, c[128] = {0};
  long at[128], k = 0, tried = 0;
  for (long j = n - 16; j > 0 && k < 128 && tried++ < 1500; j -= 16)
    for (int i = 0; i < 128 && k < 128; i++) {
      x[j + i / 8] ^= 1 << i % 8;
      long r = run(x);
      x[j + i / 8] ^= 1 << i % 8;
      if (r != 1 || !fe(er[0], s) || fu(er[1]) == e) break;
      u128 d = fu(er[1]) ^ e, m = (u128)1 << k;
      for (int t = 128; t-- && d;)
        if (d >> t & 1) {
          if (!b[t]) {
            b[t] = d, c[t] = m, at[k++] = 8 * j + i;
            break;
          }
          d ^= b[t], m ^= c[t];
        }
    }
  u128 m = 0;
  for (int t = 128; t--;)
    if (e >> t & 1) e ^= b[t], m ^= c[t];
  R(i, k)
    if (m >> i & 1) x[at[i] / 8] ^= 1 << at[i] % 8;
  if (run(x)) return 0;
  FILE *g = fopen(o, "wb");
  fwrite(x, 1, n, g);
  fclose(g);
  return n;
}
