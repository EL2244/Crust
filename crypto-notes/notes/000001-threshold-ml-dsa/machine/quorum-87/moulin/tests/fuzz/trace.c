/* In the place of batchcoord.c: keeps all calls (TRC) and tests their premises (TRL). */
#define batchcoord batchcoord_real
#include "batchcoord.c"
#undef batchcoord
#include <stdio.h>
#include <pthread.h>
static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER; static FILE *tf, *lf;
static int zero(const uint8_t *p, uint64_t n) { for (uint64_t i = 0; i < n; i++) if (p[i]) return 0; return 1; }
uint8_t *batchcoord(int e, uint8_t *pub, uint64_t pn, uint8_t *sec, uint64_t sn, const uint8_t *a, uint64_t an, const uint8_t *b, uint64_t bn,
              const uint8_t *c, uint64_t cn, const uint8_t *d, uint64_t dn, uint64_t *n) {
  pthread_mutex_lock(&mu);
  if (!tf) tf = fopen(getenv("TRC"), "ab"), lf = fopen(getenv("TRL"), "a");
  const uint8_t *p[6] = {pub, sec, a, b, c, d}; uint64_t l[6] = {pn, sn, an, bn, cn, dn};
  for (int i = 0; i < 6; i++) { if (!p[i] && l[i]) fprintf(lf, "PREMISE e%d null array %d with length %lu\n", e, i, l[i]);
    if (l[i] >> 40) fprintf(lf, "PREMISE e%d array %d length %lx\n", e, i, l[i]);
    for (int j = 0; j < i; j++) if (p[i] && p[j] && l[i] && l[j] && p[i] < p[j] + l[j] && p[j] < p[i] + l[i]) fprintf(lf, "PREMISE e%d arrays %d %d overlap\n", e, j, i); }
  if (e == 0 && (pn != 1 << 19 || sn || !zero(pub, pn))) fprintf(lf, "PREMISE open store\n");
  if (e >= 1 && e <= 5 && pn != 1 << 19) fprintf(lf, "PREMISE ledger size\n");
  if (e >= 3 && e <= 5 && sn != 1 << 25) fprintf(lf, "PREMISE scratch size\n");
  if (e == 3 && (bn != 2 || b[1] > 1)) fprintf(lf, "PREMISE form msg\n");
  if (e == 4 && bn < 1) fprintf(lf, "PREMISE load msg\n");
  if (e == 5 && an != 2) fprintf(lf, "PREMISE list inp\n");
  if (e == 6 && (bn < 1 || cn != 1 << 19 || !zero(pub, pn < 1 << 20 ? pn : 1 << 20))) fprintf(lf, "PREMISE tell\n");
  if (e == 8 && (an != 64 || bn != 64 || cn != 64)) fprintf(lf, "PREMISE same\n");
  uint64_t h[8] = {e, (uint64_t)pub, pn, sn, an, bn, cn, dn}; int big = 0; for (int i = 2; i < 6; i++) big |= (l[i] >> 30) || (!p[i] && l[i]);
  if (!big) { fwrite(h, 8, 8, tf); for (int i = 2; i < 6; i++) if (l[i]) fwrite(p[i], 1, l[i], tf); fflush(tf); }
  uint8_t *o = batchcoord_real(e, pub, pn, sec, sn, a, an, b, bn, c, cn, d, dn, n);
  fprintf(lf, "e%d pn %lu sn %lu in %lu %lu %lu %lu -> %lu %d\n", e, pn, sn, an, bn, cn, dn, *n, *n ? o[0] : -1); fflush(lf);
  pthread_mutex_unlock(&mu); return o; }
