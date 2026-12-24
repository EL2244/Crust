// test IMAGE LIST RECORDS [flips]: an honest seal, altered seals and lists, false rows and false lane words, with controls.
#include "seal.c"
static u8 *slurp(const char *p, size_t *n) { FILE *f = fopen(p, "rb"); if (!f) { perror(p); exit(2); } fseek(f, 0, SEEK_END); *n = ftell(f); rewind(f); u8 *b = mem(*n + 64); if (fread(b, 1, *n, f) != *n) exit(2); fclose(f); return b; }
static u64 rs = 1;
static u64 rnd(void) { u64 z = rs += 0x9e3779b97f4a7c15; z = (z ^ z >> 30) * 0xbf58476d1ce4e5b9; z = (z ^ z >> 27) * 0x94d049bb133111eb; return z ^ z >> 31; }
static Image I; static List L; static u8 o[4][56], sec[32], salt[32], a[1 << 19], b[1 << 19]; static Dg code; static int bad;
static void line(const char *what, int got, int of, int want) { printf("%-78s %d of %d%s\n", what, got, of, got == want ? "" : "  FAILED"); bad += got != want; }
// one attempt that goes on after the lane's failed checks, and is then verified
static int forced(const u64 *W) {
  Prover v = {.W = W}; u64 k1[8], k2[8]; Dg sid = session(&I, &L, salt); Tr t = {.prover = 1, .b = b + 32, .len = (1 << 18) - 1, .budget = ~0ull}; memcpy(b, salt, 32);
  witness(&v, &I, &L); key1(k1, 0, o[0], sec, code); key2(k2, k1, sid, v.dg); masks(L.f, &v.tab, k2, sid); tr_start(&t, sid);
  int ok = run(&t, &I, &L, &v); prover_free(&v); return ok && seal_verify(&I, &L, b, 32 + t.pos);
}
int main(int c, char **v) {
  if (c < 4) return puts("test IMAGE LIST RECORDS [flips]"), 2;
  size_t n, nl, nr; seal_start(); u8 *m = slurp(v[1], &n), *l = slurp(v[2], &nl), *r = slurp(v[3], &nr); int flips = c > 4 ? atoi(v[4]) : 300, k;
  if (!seal_load(&I, m, n) || !read_list(&I, &L, l, nl)) return 2;
  prover_load(&I); size_t rl = I.S.rl, Z = I.Z; u64 *W = mem(8 * Z * L.nc); setenv("FORCE", "1", 1);
  if (nr < rl * L.nc) return puts("too few records"), 2;
  k = 0; for (u32 i = 0; i < L.nc; i++) k += admit(&I, &L, i, 0, r + rl * i, W + Z * i);
  line("groups admitted", k, L.nc, L.nc);
  size_t len = seal_prove(&I, &L, W, salt, o, sec, code, a); line("honest seal accepted", len && seal_verify(&I, &L, a, len), 1, 1);
  k = 0; for (int i = 0; i < flips; i++) { size_t p = i < flips / 2 ? rnd() % len : rnd() % 32768; a[p] ^= 1 << i % 8; k += seal_verify(&I, &L, a, len); a[p] ^= 1 << i % 8; }
  line("seals with a flipped bit accepted", k, flips, 0);
  line("seals cut or extended by a byte accepted", seal_verify(&I, &L, a, len - 1) + seal_verify(&I, &L, a, len + 1), 2, 0);
  k = 0; for (int i = 0; i < 20; i++) { size_t p = 8 + rnd() % (nl - 8); l[p] ^= 1; k += read_list(&I, &L, l, nl) && seal_verify(&I, &L, a, len); l[p] ^= 1; }
  read_list(&I, &L, l, nl); line("lists with a flipped bit accepted", k, 20, 0);
  // Words 0 to 447 of a row hold the response, which only the lane reads
  int with = 0, without = 0;
  for (int i = 0; i < 4; i++) { u64 *w = W + rnd() % L.nc * Z + I.pos[I.word[rnd() % 448 + i % 2 * I.nword / 2] / 2], x = 1ull << rnd() % 64;
    *w ^= x; with += forced(W); setenv("SKIP", "rows", 1); without += forced(W); unsetenv("SKIP"); *w ^= x; }
  line("committed rows with a false response accepted", with, 4, 0);
  line("control: the same, with the check after the rounds on the rows left out", without, 4, 4);
  k = 0; for (int i = 0; i < 6; i++) { char s[16]; sprintf(s, "%d", (int)(rnd() % I.nword)); setenv("WORD", s, 1); setenv("SKIP", "rows", 1); k += forced(W); unsetenv("WORD"); unsetenv("SKIP"); }
  line("lane run on a word other than the committed one, that check left out, accepted", k, 6, 0);
  k = 0; for (int i = 0; i < 6; i++) { u64 *w = W + rnd() % L.nc * Z + rnd() % Z, x = 1ull << rnd() % 64; *w ^= x; k += forced(W); *w ^= x; }
  line("witnesses with a flipped bit anywhere accepted", k, 6, 0);
  fclose(stderr); static Image J; u32 *x[] = {(u32 *)I.word + 5, (u32 *)I.word - 9000, (u32 *)(m + 1024) + 14, (u32 *)(m + 1024) + 3};
  k = 0; for (int i = 0; i < 4; i++) { u32 old = *x[i]; *x[i] = (u32[]){old + 1, 1 << 23, old - 1, 96}[i]; k += load_image(&J, m, n); *x[i] = old; }
  line("files loaded with a wrong lane, matrix entry, number of columns or of slots", k, 4, 0);
  return bad;
}
