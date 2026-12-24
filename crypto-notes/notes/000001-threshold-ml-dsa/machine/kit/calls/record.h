/* The end of a copy that mark.py writes. If TAPE names a file, a call is written to TAPE-ENTRY-N if it sets a new mark, reaches a new commit or, at a small cost, has a new form.
   What counts as known is read from the file TAPE_FROM and written to TAPE_TO.
   A call on the tape: struct tape_head, the four inputs, then the pages (place, 4096 bytes) in which its stores differ from those that an earlier call left in the slot, or from zeros. */
#include <fcntl.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
struct tape_head { char name[16]; uint64_t store[2], input[4], pages, refuse, slot, fresh, dry; };      /* dry: the slot keeps the stores as they were before the call */
typedef void tape_entry(const prog_io *, prog_work *, uint8_t *, uint64_t, uint8_t *, uint64_t, const uint8_t *, uint64_t, const uint8_t *, uint64_t, const uint8_t *, uint64_t, const uint8_t *, uint64_t);
static struct { pthread_mutex_t lock; FILE *file; struct { unsigned char seen[sizeof tape_mark], commits[sizeof tape_mark]; uint16_t forms[1 << 20]; } known; uint16_t looks[1 << 20]; uint64_t form; const prog_io *io;
  uint8_t *before[2]; uint64_t room[2]; struct { uint64_t n[2]; uint8_t *p[2]; } last[4]; int next; } tape = {PTHREAD_MUTEX_INITIALIZER};
static void tape_mix(uint64_t x) { tape.form = (tape.form ^ x) * 0x9e3779b97f4a7c15u; tape.form ^= tape.form >> 29; }
static void tape_size(uint64_t n) { tape_mix(n < 8 ? n : 72 - __builtin_clzll(n)); }      /* lengths count by their order */
static int tape_often(uint16_t *count, int most) { count += tape.form >> 44; return *count >= most || !++*count; }
static void tape_known(const char *file, char program, const char *how) { char f[4096]; FILE *x; if (!file) return; snprintf(f, sizeof f, "%s-%c", file, program == 'h' ? 'r' : program);
  if ((x = fopen(f, how))) *how == 'r' ? fread(&tape.known, sizeof tape.known, 1, x) : fwrite(&tape.known, sizeof tape.known, 1, x), fclose(x); }
static void tape_reveal(void *c, uint8_t *p, uint64_t n) { uint64_t x = 0; memcpy(&x, p, n < 8 ? n : 8); tape_size(n); if (n <= 8 && x < 256) tape_mix(x); tape.io->reveal(c, p, n); }
static void tape_reply(void *c, const uint8_t *o, uint64_t n, const uint8_t *s, uint64_t m) { tape_size(n); tape_size(m); if (n && n < 4) tape_mix(*o); tape.io->reply(c, o, n, s, m); }
static void tape_fork(void) { tape.file = 0; memset(tape.last, 0, sizeof tape.last); tape.next = 0; }
static uint64_t tape_pages(struct tape_head *h, uint8_t **from, int write) { static const uint8_t zero[4096]; uint64_t n = 0;
  for (uint64_t s = 0; s < 2; s++) for (uint64_t a = 0; a < h->store[s]; a += 4096) if (memcmp(from ? from[s] + a : zero, tape.before[s] + a, 4096)) {
    uint64_t place = a | s; n++; if (write) fwrite(&place, 8, 1, tape.file), fwrite(tape.before[s] + a, 4096, 1, tape.file); }
  return n; }
static void tape_write(struct tape_head *h, const uint8_t *const *in, const uint8_t *const *now, uint64_t most) {
  for (int i = 0; !tape.file; i++) { char f[4096]; snprintf(f, sizeof f, "%s-%c-%d", getenv("TAPE"), h->name[0] == 'h' ? 'r' : h->name[0], i);
    int d = open(f, O_WRONLY | O_CREAT | O_EXCL, 0600); if (d >= 0) tape.file = fdopen(d, "w"); else if (i > 99999) abort(); }
  h->pages = tape_pages(h, 0, 0); h->fresh = 1; h->slot = tape.next % 4;
  for (int k = 0; k < 4; k++) if (tape.last[k].p[0] && !memcmp(tape.last[k].n, h->store, 16)) { uint64_t n = tape_pages(h, tape.last[k].p, 0); if (n <= h->pages) h->pages = n, h->slot = k, h->fresh = 0; }
  if (h->pages > most) return;
  uint8_t **last = tape.last[h->slot].p; tape.next += h->fresh;
  fwrite(h, sizeof *h, 1, tape.file); for (int i = 0; i < 4; i++) fwrite(in[i], 1, h->input[i], tape.file);
  tape_pages(h, h->fresh ? 0 : last, 1); fflush(tape.file);
  for (int s = 0; s < 2; s++) { if (h->fresh) free(last[s]), last[s] = calloc((tape.last[h->slot].n[s] = h->store[s]) + 4096, 1); memcpy(last[s], now[s], h->store[s]); } }
__attribute__((weak, visibility("hidden"))) uint8_t **tape_kept;      /* set by play.c, which holds the stores before the call */
__attribute__((weak, visibility("hidden"))) int tape_dry;
static void tape_call(const char *name, tape_entry *f, const prog_io *io, prog_work *w, uint8_t *pub, uint64_t pn, uint8_t *sec, uint64_t sn,
                      const uint8_t *a, uint64_t an, const uint8_t *b, uint64_t bn, const uint8_t *c, uint64_t cn, const uint8_t *d, uint64_t dn) {
  const char *to = getenv("TAPE"); if (!to || !*to) { f(io, w, pub, pn, sec, sn, a, an, b, bn, c, cn, d, dn); return; }
  if (!tape_kept) pthread_mutex_lock(&tape.lock);
  if (!tape.io) pthread_atfork(0, 0, tape_fork), tape_known(getenv("TAPE_FROM"), *name, "r");
  struct tape_head h = {"", {pn, sn}, {an, bn, cn, dn}, 0, 0, 0, 0, tape_dry}; strncpy(h.name, name, 15); const uint8_t *now[2] = {pub, sec}, *in[4] = {a, b, c, d};
  tape.form = 1 + 2 * (tape_dry > 1 ? tape_dry : 0); tape_mix(name[2] + 256u * name[3] + 65536u * name[4]); tape_mix(pn ? *pub : 256); tape_size(pn); tape_size(an); tape_mix(an > 1 && *name != 'c' ? a[1] : 256);
  int look = (*name != 'j' || !pn || pn >> 12) && (tape_kept || !tape_often(tape.looks, pn + sn >> 20 ? 400 : 20000));      /* not on stores that a control has cut, and not too often on large ones */
  for (int s = 0; look && s < 2; s++) if (tape_kept) tape.before[s] = tape_kept[s]; else { if (tape.room[s] < h.store[s] + 4096) free(tape.before[s]), tape.before[s] = malloc(tape.room[s] = h.store[s] + 4096);
    memcpy(tape.before[s], now[s], h.store[s]); memset(tape.before[s] + h.store[s], 0, 4096); }
  prog_io own = {io->ctx, io->commit, tape_reveal, tape_reply, io->reveal32}; tape.io = io; tape_commit = 0; memset(tape_mark, 0, sizeof tape_mark);
  f(&own, w, pub, pn, sec, sn, a, an, b, bn, c, cn, d, dn);
  if (look) { int fresh = 0; tape_mix(pn ? *pub : 256);
    for (unsigned i = 0; i < sizeof tape_mark; i++) fresh |= tape_mark[i] > tape.known.seen[i], tape.known.seen[i] |= tape_mark[i];
    h.refuse = !tape.known.commits[tape_commit]; tape.known.commits[tape_commit] = 1;
    if (fresh || h.refuse || (!(tape_dry == 1 && *name == 'c') && !tape_often(tape.known.forms, 1))) tape_write(&h, in, tape_dry ? (void *)tape.before : now, fresh || h.refuse || tape_dry > 1 ? ~0ull : 64), tape_known(getenv("TAPE_TO"), *name, "w"); }
  if (!tape_kept) pthread_mutex_unlock(&tape.lock); }
/* If LIST names a file: calls number 1, 2, 4, 8 and so on of each procedure with short arguments, as lines for ../drv */
static void tape_list(const char *name, uint64_t call, int numbers, const uint64_t *v, int arrays, const void *const *a, const uint64_t *bytes) {
  static FILE *f; uint64_t all = 0; for (int i = 0; i < arrays; i++) all += bytes[i];
  if (!getenv("LIST") || all >> 18 || (all >> 13 && call > 4)) return;
  if (!f) f = fopen(getenv("LIST"), "w");
  fprintf(f, "proc %s", name); for (int i = 0; i < numbers; i++) fprintf(f, " %lx", v[i]);
  for (int i = 0; i < arrays; i++) { fputs(bytes[i] ? " " : " -", f); for (uint64_t k = 0; k < bytes[i]; k++) fprintf(f, "%02x", ((const uint8_t *)a[i])[k]); }
  fputc('\n', f); }
/* The two sides of up to 256 comparisons in the last call, first those whose borders have been met least */
__attribute__((weak, visibility("hidden"))) int tape_sides(const unsigned char *seen, uint64_t (*to)[2]) { int n = 0; if (!seen) seen = tape.known.seen;
  for (int all = 0; all < 2 && n < 8; all++) for (const unsigned *k = tape_near; *k && n < 256; k++) { const unsigned char *m = tape_mark + 3 * *k, *s = seen + 3 * *k;
    if ((m[0] | m[1] | m[2] | m[3] | m[4]) && (all || !s[0] || !s[1] || !s[2])) memcpy(to[n++], tape_side[*k], 16); }
  return n; }
#define X(e) void prog_##e(const prog_io *io, prog_work *w, uint8_t *p, uint64_t pn, uint8_t *s, uint64_t sn, const uint8_t *a, uint64_t an, const uint8_t *b, uint64_t bn, \
  const uint8_t *c, uint64_t cn, const uint8_t *d, uint64_t dn) { tape_call(#e, tape_##e, io, w, p, pn, s, sn, a, an, b, bn, c, cn, d, dn); }
TAPE_ENTRIES
#undef X
