// test IMAGE LIST RECORDS [DIR]: honest seals, altered seals, lists and files, false witnesses, cheating provers, stops and repeated randomness.
// The keys and the salt are zero. One forged seal of each kind is written to DIR, for other verifiers.
#define TEST
#include "seal.c"
static u8 *slurp(const char *p, size_t *n) { FILE *f = fopen(p, "rb"); if (!f) { perror(p); exit(2); } fseek(f, 0, SEEK_END); *n = ftell(f); rewind(f); u8 *b = mem(*n + 64); if (fread(b, 1, *n, f) != *n) exit(2); fclose(f); return b; }
static u64 rs = 1; static u64 rnd(void) { u64 z = rs += 0x9e3779b97f4a7c15; z = (z ^ z >> 30) * 0xbf58476d1ce4e5b9; z = (z ^ z >> 27) * 0x94d049bb133111eb; return z ^ z >> 31; }
static Image I; static List L; static u8 o[4][56], sec[32], salt[32], a[1 << 19], b[1 << 19]; static Dg code; static int bad;
static void line(const char *what, int got, int of, int want) { printf("%-62s %d of %d%s\n", what, got, of, got == want ? "" : "  FAILED"); fflush(stdout); bad += got != want; }
// one attempt with no check of its own seal, and a chosen budget for grinding
static size_t attempt(const u64 *W, u64 budget, u8 *out) {
  Prover v = {.W = W}; u64 k1[8], k2[8]; Dg sid = session(&I, &L, salt); Tr t = {.prover = 1, .b = out + 32, .len = (1 << 18) - 1, .budget = budget}; memcpy(out, salt, 32);
  witness(&v, &I, &L); key1(k1, 0, o[0], sec, code); key2(k2, k1, sid, v.dg); masks(L.f, &v.tab, k2, sid); tr_start(&t, sid);
  int ok = run(&t, &I, &L, &v); prover_free(&v); return ok ? 32 + t.pos : 0;
}
static const char *dir;
static int forged(const u64 *W, const char *name) {   // 1 if the verifier accepts, or if there is no seal to try
  size_t n = attempt(W, ~0ull, b); char p[999];
  if (dir && name && n) { snprintf(p, sizeof p, "%s/%s", dir, name); FILE *f = fopen(p, "wb"); fwrite(b, 1, n, f); fclose(f); }
  return !n || seal_verify(&I, &L, b, n); }
static int false_witness(u64 *W, size_t at, u64 x) { static int kept; W[at] ^= x; int r = forged(W, kept++ ? 0 : "false-witness"); W[at] ^= x; return r; }
// a list of nc groups and nt tail entries, all 1 but entry zero, closed by ones if marked, and cut by some bytes
static int list_loads(u32 nc, u32 nt, int marked, int zero, int cut) {
  size_t n = 8 + 32 * (2 * (size_t)nc + nt); u8 *b = malloc(n); List x; memset(b, 1, n); memcpy(b, &nc, 4); memcpy(b + 4, &nt, 4);
  if (marked) memset(b + n - 32, 255, 32);
  if (zero >= 0) memset(b + 8 + 32 * zero, 0, 32);
  int r = read_list(&I, &x, b, n - cut); free(b); return r; }
int main(int c, char **v) {
  size_t n, nl, nr; seal_start(); u8 *m = slurp(v[1], &n), *l = slurp(v[2], &nl), *r = slurp(v[3], &nr); int flips = 300, k; dir = c > 4 ? v[4] : 0;
  if (!seal_load(&I, m, n) || !read_list(&I, &L, l, nl)) return 2;
  prover_load(&I); size_t rl = I.V.rl + I.S.rl, Z = I.Z; u64 *W = mem(8 * Z * L.nc), *w = mem(8 * Z); const Prog *P = &I.P;
  k = 0; for (u32 i = 0; i < L.nc; i++) k += admit(&I, &L, i, r + rl * i, r + rl * i + I.V.rl, W + Z * i);
  line("groups admitted", k, L.nc, L.nc);
  k = 0; for (int i = 0; i < 40; i++) { size_t p = rnd() % rl; r[p] ^= 1 << i % 8; k += admit(&I, &L, 0, r, r + I.V.rl, w); r[p] ^= 1 << i % 8; }
  line("records with a flipped bit admitted", k, 40, 0);
  // another digest or item in the list; another constant in a lane constraint or a sum, or another place in a comparison
  u32 q = 0; while (q + 1 < I.V.nop && I.V.op[q].op != 4) q++;
  u8 *at[] = {l + 8, l + 40, (u8 *)I.V.fx + 32, (u8 *)I.V.fx + 40, (u8 *)&I.V.w[I.V.az[I.V.naz - 1]].c, I.V.op[q].op == 4 ? (u8 *)I.V.op + 24 * q + 12 : l + 9};
  k = 0; for (int i = 0; i < 6; i++) { *at[i] ^= 1; k += admit(&I, &L, 0, r, r + I.V.rl, w); *at[i] ^= 1; }
  line("records admitted under an altered list or program", k, 6, 0);
  size_t len = seal_prove(&I, &L, W, salt, o, sec, code, a); line("honest seal accepted", len && seal_verify(&I, &L, a, len), 1, 1);
  k = 0; for (int i = 0; i < flips; i++) { size_t p = i < flips / 2 ? rnd() % len : rnd() % 32768; a[p] ^= 1 << i % 8; k += seal_verify(&I, &L, a, len); a[p] ^= 1 << i % 8; }
  line("seals with a flipped bit accepted", k, flips, 0);
  line("seals cut or extended by a byte accepted", seal_verify(&I, &L, a, len - 1) + seal_verify(&I, &L, a, len + 1), 2, 0);
  k = 0; for (int i = 0; i < 20; i++) { size_t p = 8 + rnd() % (nl - 8); l[p] ^= 1; k += read_list(&I, &L, l, nl) && seal_verify(&I, &L, a, len); l[p] ^= 1; }
  read_list(&I, &L, l, nl); line("lists with a flipped bit accepted", k, 20, 0);
  // false witnesses: a bit of a call, a bit of a hint, and the index, the bound and a borrow in the last hint
  u32 h = P->nh - 1, ix = I.pos[25 * (P->nc + h / 12) + h % 12 * 2]; k = 0;
  for (int i = 0; i < 6; i++) k += false_witness(W, rnd() % L.nc * Z + (i < 4 ? rnd() % Z : I.pos[25 * P->nc + rnd() % 24]), 1ull << rnd() % 64);
  line("witnesses with a flipped bit accepted", k, 6, 0);
  k = 0; for (int i = 0; i < 4; i++) k += false_witness(W, ix, (u64[]){1, 1 << 16, 1ull << 33, 1ull << 60}[i]);
  line("wrong index, bound, borrow or spare bit accepted", k, 4, 0);
  if (L.marked) { uint16_t *u = (uint16_t *)(L.e + 2 * L.nc + L.na), old; u32 i = 0; while (i < L.nc && !(W[Z * i + ix] & 0xffff)) i++;
    if (i < L.nc) { u32 j = W[Z * i + ix] & 0xffff; old = u[i]; u[i] = j - 1; k = admit(&I, &L, i, r + rl * i, r + rl * i + I.V.rl, w);
      u64 x = j | (u64)(j - 1) << 16; for (int d = 1; d < I.la; d++) x |= (u64)((j & ((1u << d) - 1)) > ((j - 1) & ((1u << d) - 1))) << (32 + d);
      k += false_witness(W, Z * i + ix, W[Z * i + ix] ^ x); u[i] = old; line("index above its bound admitted or accepted", k, 2, 0); } }
  // cheating provers on a true witness
  const char *name[] = {0, "grinding-skipped", "long-nonce", "false-value", "false-slope", "other-table", "false-product", "false-row"}; int of = k = 0;
  for (CHEAT = 1; CHEAT < CHEATS; CHEAT++) for (AT = 0; AT < 25; AT++) if (applies(L.f) || (CHEAT <= LONG_NONCE && (AT == L.f->X || AT == L.f->X + 1 || AT == L.f->X + 5))) of++, k += forged(W, name[CHEAT]);
  CHEAT = 0; line("seals with one false message or nonce accepted", k, of, 0);
  u32 top = 1 << I.la, big = I.f[I.nf - 1].n;
  line("well-formed lists read", list_loads(1, 1, 0, -1, 0) + list_loads(big, top, 0, 2 * big, 0) + list_loads(17, top + 3, 1, -1, 0), 3, 3);
  line("malformed lists read", list_loads(0, 1, 0, -1, 0) + list_loads(1, 0, 0, -1, 0) + list_loads(big + 1, 1, 0, -1, 0) + list_loads(2, top + 1, 0, -1, 0) + list_loads(2, 1, 0, 0, 0) + list_loads(2, 1, 0, 3, 0)
    + list_loads(17, top + 2, 1, -1, 0) + list_loads(17, top + 4, 1, -1, 0) + list_loads(1, 1, 1, -1, 0) + list_loads(1, 2, 0, -1, 32) + list_loads(0, 0, 0, -1, 1), 11, 0);
  read_list(&I, &L, l, nl);
  // an attempt is a function of its arguments and its key, for any number of threads
  k = 0; for (int t = 1; t <= 3; t++) { omp_set_num_threads(t); k += seal_prove(&I, &L, W, salt, o, sec, code, b) == len && !memcmp(a, b, len); }
  line("repeated randomness gives the same bytes (1, 2, 3 threads)", k, 3, 3);
  k = 0; for (int i = 0; i < 3; i++) { u8 *p = (u8 *[]){o[0], sec, (u8 *)&code}[i]; *p ^= 1; size_t x = seal_prove(&I, &L, W, salt, o, sec, code, b); *p ^= 1; k += x && memcmp(a + 32, b + 32, 32); }
  line("other system bytes, secret or code give another root", k, 3, 3);
  k = 0; for (u64 cap = 1 << 10; cap < 1 << 22; cap <<= 4) k += !attempt(W, cap, b);
  line("attempts stopped by a small cap on grinding", k, 3, 3);
  // circuit files that must be refused on loading
  fclose(stderr); static Image J; u32 *x[] = {(u32 *)I.pull[2].a, (u32 *)I.cov[3].a, (u32 *)I.tv[4].a, (u32 *)I.tw[1].a, (u32 *)I.t0[5].a + 1, (u32 *)I.ord.a + I.ord.n - 1, &((Wire *)P->w)[P->az[0]].x0,
    (u32 *)(m + 1024) + 14, (u32 *)(m + 1024) + 15, (u32 *)(m + 1024) + 16, (u32 *)(m + 1024) + 30, (u32 *)(m + 1024) + 7};
  k = 0; for (int i = 0; i < 12; i++) { u32 old = *x[i]; *x[i] = i == 6 ? P->nx : old - 1; k += load_image(&J, m, n); *x[i] = old; }
  line("altered schedules, programs and formats loaded", k, 12, 0);
  return bad;
}
