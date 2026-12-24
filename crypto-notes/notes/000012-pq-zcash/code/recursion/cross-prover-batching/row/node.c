// node p LN wires m reps [out]: admit up to m submissions and aggregate 2^LN of them      node v LN out: validate      node d wires m: Coins and Check alone
// node t LN wires k: tests      node c LN wires bad mask..: force a bad proof into the batch, with the checks in each mask off
// node o LN wires odd mask..: aggregate proofs made with an altered hash, under that hash
// SPOIL=k flips a bit in the last path of every k-th submission, which only the hashes of Check detect.
#include "batch.h"
#include <sys/resource.h>
static u64 rs = 88172645463325252ULL; static u64 rn(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs * 0x2545F4914F6CDD1DULL; }
static u8 *wires, *rec, *pf; static size_t pl; static int m, read_;
static int cmpd(const void* a, const void* b) { double x = *(double*)a, y = *(double*)b; return x < y ? -1 : x > y; }
static double wall(void) { return nanos() * 1e-6; }
static void run(void) { lap0 = now(); read_ = admit(wires, m, rec); if (read_ < 0) puts("nothing to batch"), exit(8); pl = batch_prove(rec, pf, 16 << 20); }
static void redo(int i, int c) { u64 s[25]; V *a = IN + ((size_t)(i >> 3) * NCP + c) * 25, *o = OUT + ((size_t)(i >> 3) * NCP + c) * 25; for (int l = 0; l < 25; l++) s[l] = ((u64*)(a + l))[i & 7]; kp(s, HR); for (int l = 0; l < 25; l++) ((u64*)(o + l))[i & 7] = s[l]; }
static void load(const char* fn) { wires = big((size_t)m * RWIRE + 4096); FILE* f = fopen(fn, "rb"); if (!f || fread(wires, RWIRE, m, f) != m) puts("short file"), exit(9); fclose(f); }
int main(int c, char** v) { int md = v[1][0]; char fn[256];
  if (md == 'd') { check_init(); m = atoi(v[3]); load(v[2]); static Kept k[8]; Kept* kk[8]; double best = 1e9; int ok;
    for (int r = 0; r < 5; r++) { double t = now(); ok = 0; for (int i = 0; i + 8 <= m; i += 8) { int bad = 0; for (int j = 0; j < 8; j++) { Chal ch; const u8* w = wires + (size_t)RWIRE * (i + j); kk[j] = k + j; k[j].wire = w; if (!coins(w, &ch) || check_algebra(w, &ch, k + j)) bad |= 1 << j; }
      ok += 8 - __builtin_popcount(bad | check_hashes(kk, 0, 0)); } t = now() - t; if (t < best) best = t; }
    double t = 0; for (int i = 0; i < m; i++) { Chal ch; u16 x[RT]; coins(wires + (size_t)RWIRE * i, &ch); for (int s = 0; s < RT; s++) x[s] = PT[ch.pos[s]]; t -= now(); pin_table(&ch); pin_values(x, k->W); t += now(); }
    printf("direct check: %d of %d accepted | %.1f us per proof, eight at a time, of which the multipliers of g %.1f\n", ok, m, best * 1e3 / m, t * 1e3 / m); return 0; }
  double up = wall(); front_init(atoi(v[2]), md != 'v'); up = wall() - up; rec = big((size_t)n * REC + 4096); pf = big(16 << 20);
  if (md == 'v') { sprintf(fn, "%s.rec", v[3]); FILE* f = fopen(fn, "rb"); real = fread(rec, REC, n, f); if (ftell(f) != (long)real * REC || fgetc(f) != EOF) real = 0;      // more than n records, or part of one
    sprintf(fn, "%s.pi", v[3]); f = fopen(fn, "rb"); pl = fread(pf, 1, 16 << 20, f); double t[7], bt[6], b = 1e9; int r;
    for (int k = 0; k < 7; k++) { double a = now(); r = batch_verify(rec, pf, pl); t[k] = now() - a; if (t[k] < b) b = t[k], memcpy(bt, vt, 48); } qsort(t, 7, 8, cmpd);
    printf("validate n %d real %d: result %d, batch proof %zu bytes, %.0f per proof | us per proof best %.1f median %.1f; ms front %.2f wallets %.2f layers %.2f opening %.2f\n", n, real, r, pl, (double)pl / n, b * 1e3 / n, t[3] * 1e3 / n, bt[0], bt[1], bt[2], bt[3]); return r != 1; }
  m = md == 'p' ? atoi(v[4]) : n; load(v[3]); if (getenv("SPOIL")) for (int i = 0; i < m; i += atoi(getenv("SPOIL"))) wires[(size_t)(i + 1) * RWIRE - 1] ^= 1;
  if (md == 'p') { int reps = atoi(v[5]); double t[64], b = 1e18, bl[16]; for (int k = 0; k < reps; k++) { memset(lap, 0, sizeof lap); double a = wall(); run(); t[k] = wall() - a; if (t[k] < b) b = t[k], memcpy(bl, lap, sizeof lap); } qsort(t, reps, 8, cmpd);
    printf("aggregate rounds %d n %d: read %d admitted %d, front end %zu bytes, layers %zu, opening %zu | ms per proof best %.3f median %.3f; us", HR, n, read_, real, part[0], part[1] - part[0], part[2] - part[1], b / n, t[reps / 2] / n);
    const char* nm[13] = {"coins", "algebra", "hashes", "absorb", "commit", "products", "cross", "fold4", "rounds", "weights", "fold", "layers", "open"}; for (int i = 0; i < 13; i++) printf(" %s %.1f", nm[i], bl[i] * 1e3 / n);
    struct rusage ru; getrusage(RUSAGE_SELF, &ru); printf("; start-up %.2f s, memory %.2f GB\n", up / 1e3, ru.ru_maxrss * 1.024e-6);
    if (c > 6) { sprintf(fn, "%s.rec", v[6]); FILE* f = fopen(fn, "wb"); fwrite(rec, REC, real, f); fclose(f); sprintf(fn, "%s.pi", v[6]); f = fopen(fn, "wb"); fwrite(pf, 1, pl, f); fclose(f); } else printf("validator %d\n", batch_verify(rec, pf, pl)); return 0; }
  if (md == 'c') { FILE* f = fopen(v[4], "rb"); if (fread(wires + (size_t)(n / 2 + 1) * RWIRE, RWIRE, 1, f) != 1) return 9; run(); printf("admitted %d of %d, validator %d; forced in:", real, m, batch_verify(rec, pf, pl));
    skip = 63; for (int k = 5; k < c; k++) for (lie = 0; lie < 5; lie++) { ablate = atoi(v[k]); lax = 7; run(); lax = ablate & 64 ? 7 : 0; printf(" [%d %d: %d]", ablate, lie, batch_verify(rec, pf, pl)); } puts(""); return 0; }
  if (md == 'o') { printf("admitted %d of %d; under the altered hash", admit(wires, m, rec) < 0 ? 0 : real, m); odd = atoi(v[4]);
    for (int k = 5; k < c; k++) { ablate = atoi(v[k]); run(); printf(" [%d: %d]", ablate, real == n ? batch_verify(rec, pf, pl) : -9); } puts(""); return 0; }
  int K = atoi(v[4]), acc = 0, tot = 0; run(); printf("honest: admitted %d, validator %d\n", real, batch_verify(rec, pf, pl));
  printf("invalid challenges (tau 0, zeta in B, xi or tau xi in K64): validator"); for (plant = 1; plant < 5; plant++) printf(" %d", batch_verify(rec, pf, pl)); plant = 0; puts("");
  for (int k = 0; k < 8 * K; k++) { size_t i = k % 4 == 0 ? rn() % part[0] : k % 4 == 1 ? part[0] + rn() % (part[1] - part[0]) : k % 4 == 2 ? part[1] + rn() % (part[2] - part[1]) : rn() % 600; u8 b = 1 << rn() % 8; pf[i] ^= b; acc += batch_verify(rec, pf, pl) == 1; pf[i] ^= b; }
  printf("flips in the batch proof accepted %d/%d\n", acc, 8 * K); acc = 0;
  for (int k = 0; k < K; k++) { size_t i = rn() % ((size_t)n * REC); rec[i] ^= 4; acc += batch_verify(rec, pf, pl) == 1; rec[i] ^= 4; }
  printf("flips in statements and stubs accepted %d/%d; truncated %d, extended %d", acc, K, batch_verify(rec, pf, pl - 1), batch_verify(rec, pf, pl + 1)); real--; printf(", last record dropped %d\n", batch_verify(rec, pf, pl)); acc = 0;
  for (int k = 0; k < 32 * K; k++) { size_t o = (size_t)(rn() % n) * RWIRE + (k & 1 ? rn() % RWIRE : rn() % W_G); u8 b = 1 << rn() % 8; wires[o] ^= b; admit(wires, m, rec); acc += real != n - 1; wires[o] ^= b; }
  printf("flips in submissions admitted %d/%d\n", acc, 32 * K); acc = 0;
  for (int k = 0; k < K; k++) { int d = 1 + rn() % (n - 1), cnt = 0; size_t o[4096]; for (int i = 0; i < n; i++) if (rn() % (n - i) < d - cnt) wires[o[cnt++] = (size_t)i * RWIRE + (k & 1 ? W_SIB + rn() % (RWIRE - W_SIB) : rn() % RWIRE)] ^= 2;
    run(); acc += real == n - d && batch_verify(rec, pf, pl) == 1; while (cnt) wires[o[--cnt]] ^= 2; }
  printf("random subsets spoiled, dropped and padded: valid batches %d/%d\n", acc, K); acc = 0; skip = 63;
  for (int k = 0; k < 2 * K; k++) { size_t o = (size_t)(rn() % n) * RWIRE + REC + (k % 4 == 3 ? rn() % (W_G - REC) : rn() % (RWIRE - REC)); wires[o] ^= 16; lie = k % 4; run(); acc += batch_verify(rec, pf, pl) == 1; wires[o] ^= 16; }
  printf("changed bodies forced in, accepted %d/%d\n", acc, 2 * K); acc = 0; skip = 0; int dead = 0;
  // one committed bit changed: rate, padding, capacity, paths, top of the tree, chain; the output recomputed or not
  for (int k = 0; k < 4 * K; k++) { admit(wires, m, rec); int i = rn() % n, cc = k % 8 == 7 ? NCALL + rn() % (NCP - NCALL) : k % 8 == 6 ? K_NODE + rn() % (K_G - K_NODE) : k % 8 == 4 ? K_CHAIN + rn() % 4 : rn() % NCALL, l = k % 4 == 1 ? 16 + rn() % 9 : rn() % 25;
    ((u64*)(IN + ((size_t)(i >> 3) * NCP + cc) * 25 + l))[i & 7] ^= 1ULL << rn() % 64; if (k % 8 != 5) redo(i, cc); lie = k / 8 % 4; pl = batch_prove(rec, pf, 16 << 20); int r = batch_verify(rec, pf, pl) == 1;
    if (cc >= NCALL) { dead += r; memset(IN + ((size_t)(i >> 3) * NCP + cc) * 25, 0, 1600); redo(i, cc); } else acc += r, tot++; }
  printf("changed input bits accepted %d/%d (changes in the padding calls, which have no weight: %d)\n", acc, tot, dead); lie = 0;
  // a changed salt under unchanged nodes breaks only a path constraint, and a changed sibling, hashed up to the chain, only the equality with the stub
  for (int k = 0; k < 4; k++) { ablate = k == 1 ? 4 : k == 3 ? 256 * 8 : 0; int i = rn() % n, s = rn() % RT; size_t o = (size_t)i * RWIRE + W_SIB + rn() % (RWIRE - W_SIB); if (k > 1) wires[o] ^= 1, skip = 32; admit(wires, m, rec);
    if (k < 2) { V *a = IN + ((size_t)(i >> 3) * NCP + s * BLK(LEAF)) * 25, *b = OUT + (a - IN); u64 d[25] = {1};
      for (int cc = 0; cc < BLK(LEAF); cc++, a += 25, b += 25) { for (int l = 0; l < 25; l++) ((u64*)(a + l))[i & 7] ^= d[l], d[l] = ((u64*)(b + l))[i & 7]; redo(i, s * BLK(LEAF) + cc); for (int l = 0; l < 25; l++) d[l] ^= ((u64*)(b + l))[i & 7]; } }
    pl = batch_prove(rec, pf, 16 << 20); printf("%s, checks off %d: validator %d\n", k < 2 ? "changed salt" : "changed sibling", ablate, batch_verify(rec, pf, pl)); if (k > 1) wires[o] ^= 1, skip = 0; }
  ablate = 0; run(); printf("honest again %d\n", batch_verify(rec, pf, pl)); }
