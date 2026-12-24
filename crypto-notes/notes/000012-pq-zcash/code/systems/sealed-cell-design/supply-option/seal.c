// seal FILE LOG_SLOTS time [CELLS [RUNS]]: admits the cells of a file made by values, seals them and checks the seal.
// seal FILE LOG_SLOTS faults K: planted faults.
// The short seal reads its keel from KEEL (a line of seal_shapes.out) and the arrangement of its outer table from LAYOUT.
#include "params.h"
#ifndef LONG
#include "outer.h"
#endif
#include "block.h"
#include "front.h"
#include <sys/resource.h>
extern double g_t, g_n, g_e; extern int ob_calls[2];
enum { ROOM = 1 << 21, INDEX = 4, CELLS = 8, PORTS = 56, GATES = PORTS + 128, LINK_IN = PORTS + 256 };      // places in a record and in a body
static int n, real; static u8 *pf, *live; static const u8** rec; static size_t len;
static u64 state = 88172645463325252ULL;
static u64 rn() { state ^= state << 13; state ^= state >> 7; state ^= state << 17; return state * 0x2545F4914F6CDD1DULL; }
static u32 field(int i, int at) { return *(u32*)(rec[i] + at); }
static int load() { int bad = 0; for (int i = 0; i < real; i++) bad += !!fr_admit(i, rec[i], rec[i] + pk->nrec); fr_seal(real); return bad; }
static void prove() { len = fr_prove(0, pf, ROOM); }
static int check() { return fr_verify(real, live, rec, 0, 0, pf, len) == 1; }
static void whole() { while (field(real - 1, INDEX) + 1 < field(real - 1, CELLS)) real--; }
static int cmp(const void* a, const void* b) { double x = *(double*)a, y = *(double*)b; return x < y ? -1 : x > y; }
static double peak() { struct rusage u; getrusage(RUSAGE_SELF, &u); return u.ru_maxrss / 1e6; }
static void shape() {
#ifndef LONG
  char* e = getenv("KEEL"); int v[40], k = 0;
  for (; *e; e += *e == ',') v[k++] = strtol(e, &e, 10);
  ks.l = v[0]; ks.J = v[1]; ks.g = v[2]; ks.b = v[3]; ks.bh = v[4];
  for (int i = 1; i <= ks.l; i++) ks.lr[i] = v[2 + 3 * i], ks.t[i] = v[3 + 3 * i], ks.cp[i] = v[4 + 3 * i];
  sscanf(getenv("LAYOUT"), "%d,%d,%d,%d", ks.lay, ks.lay + 1, ks.lay + 2, ks.lay + 3);
#endif
}
// The table of one slot, with call c recomputed
static u64* lane(V* table, int slot, int c, int l) { return (u64*)(table + ((long)(slot >> 3) * CH * 64 + c) * 25 + l) + (slot & 7); }
static void redo(int slot, int c) { V *p = fr_in + ((long)(slot >> 3) * CH * 64 + c) * 25, *o = fr_out + (p - fr_in); memcpy(o, p, 1600); kp8(o, HR); }

static void faults(int K, int LN) {
  int bad = load(), accepted = 0, tried = 0; prove();
  printf("%d cells: refused by Check %d, seal accepted %d\n", real, bad, check());
  for (int k = 0; k < 8 * K; k++) { size_t i = k & 1 ? rn() % len : rn() % fr_sz[0]; u8 b = 1 << rn() % 8; pf[i] ^= b; accepted += check(); pf[i] ^= b; }
  printf("flipped bits of the seal accepted %d/%d; shortened %d, extended %d\n", accepted, 8 * K, fr_verify(real, live, rec, 0, 0, pf, len - 1) == 1, fr_verify(real, live, rec, 0, 0, pf, len + 1) == 1);
  accepted = 0; for (int k = 0; k < 4 * K; k++) { u8 *p = (u8*)rec[rn() % real] + rn() % pk->nrec, b = 1 << rn() % 8; *p ^= b; accepted += check(); *p ^= b; }
  printf("flipped bits of a record accepted %d/%d\n", accepted, 4 * K); load();
  static const int first[] = {0, 10, 13, 20, 30, 60, 61, 62}; accepted = 0;
  for (int k = 0; k < 8 + LN; k++, tried++) { fr_lie = k < 8 ? first[k] : 32 + k; prove(); accepted += check(); }
  fr_lie = -1; printf("one false message of the front end accepted %d/%d\n", accepted, tried);
  accepted = bad = 0;
  for (int k = 0; k < 2 * K; k++) { u8 *p = (u8*)rec[rn() % real] + pk->nrec + (k & 1 ? rn() % pk->nbody : PORTS + rn() % 384), b = 1 << rn() % 8; *p ^= b; bad += load(); prove(); accepted += check(); *p ^= b; }
  printf("changed bodies and ports forced in: refused by Check %d, accepted %d/%d\n", bad, accepted, 2 * K);
  accepted = 0;
  for (int k = 0; k < 4 * K; k++) { load(); int i = rn() % n, c = k % 4 == 3 ? pk->calls - 2 - rn() % 3 : rn() % (pk->calls - 1), l = k % 4 == 0 ? 16 : k % 4 == 1 ? 17 + rn() % 8 : rn() % 25;
    *lane(fr_in, i, c, l) ^= 1ULL << (k % 4 == 0 ? 48 + rn() % 16 : rn() % 64); if (k % 8 != 6) redo(i, c); prove(); accepted += check(); }
  printf("one bit of the table changed, the calls of the ties among them: accepted %d/%d\n", accepted, 4 * K);
  int j = 0, k; while (field(j, CELLS) != 2 || field(j, INDEX)) j++;
  for (k = j + 2; field(k, CELLS) != 2 || field(k, INDEX);) k++;
  const u8* x = rec[j + 1]; rec[j + 1] = rec[k + 1]; rec[k + 1] = x; bad = load(); prove();
  printf("second cells of two transactions exchanged: refused by Check %d, accepted %d\n", bad, check()); rec[k + 1] = rec[j + 1]; rec[j + 1] = x;
  int all = real; real = j + 1; load(); prove(); printf("half a transaction accepted %d\n", check());
  real = all - 11; whole(); load(); prove(); printf("%d cells and %d repeats of slot 0 accepted %d\n", real, n - real, check());
}

int main(int c, char** a) {
  int LN = atoi(a[2]), timing = !strcmp(a[3], "time"), runs = c > 5 ? atoi(a[5]) : 1; static u8 table[32768 + 32];
  n = 1 << LN; real = timing && c > 4 ? atoi(a[4]) : n;
  FILE* f = fopen(a[1], "rb"); fread(table, 1, sizeof table, f); f_init(); shape(); fr_init(SET, table, LN, 0, 1);
  size_t w = pk->nrec + pk->nbody; u8* all = big(w * n); pf = big(ROOM); live = malloc(n); rec = malloc(8 * n); memset(live, 1, n);
  if (fread(all, w, real, f) != real) return 9;
  for (int i = 0; i < real; i++) rec[i] = all + w * i;
  whole();
  if (!timing) return faults(atoi(a[4]), LN), 0;
  double tp[64], tv[64], admit = 0; int bad, ok;
  for (int k = 0; k < runs; k++) {
    memset(fr_tm, 0, sizeof fr_tm); g_t = g_n = g_e = 0; double t = now(); bad = load(); admit = now() - t; prove(); tp[k] = now() - t - g_t + g_t * g_e / g_n;
    memset(fr_tm, 0, sizeof fr_tm); t = now(); ok = check(); tv[k] = now() - t;
  }
  qsort(tp, runs, 8, cmp); qsort(tv, runs, 8, cmp);
  printf("set %d, %d rounds, %d slots, %d cells: calls %d, fixed constraints %d, refused by Check %d, accepted %d, bytes %zu", SET, HR, n, real, pk->calls, pk->nfix, bad, ok, len);
#ifndef LONG
  printf(", outer calls %d %d", ob_calls[0], ob_calls[1]);
#endif
  printf("\n");
  if (runs > 1) printf("  proving %.2f ms per cell with grinding at its mean, of which checking the bodies %.2f; checking the seal %.0f ms; peak memory %.1f GB\n", tp[runs / 2] / real, admit / real, tv[runs / 2], peak());
}
