/* drive.c: reads calls (entry, then sheet, inp, msg, priv, coins, each after its length in 4 bytes) and writes for each the reply, its secret part and the revealed bytes, each after its length.
   Linked with caller/checks.c it runs the tests of the calling program, on arrays of exact lengths, and ends if a call changes the sheet, leaves workspace or does not commit and reply once.
   With -DOLD it is linked with a reference. With -DTAINT, under valgrind, priv and coins count as undefined until they are revealed. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifdef TAINT
#include <valgrind/memcheck.h>
#define hide(p, n) VALGRIND_MAKE_MEM_UNDEFINED(p, n)
#define show(p, n) VALGRIND_MAKE_MEM_DEFINED(p, n)
#else
#define hide(p, n)
#define show(p, n)
#endif
typedef uint8_t u8; typedef uint64_t u64;
static u8 out[1 << 20], sec[1 << 16], shown[1 << 16]; static u64 on, sn, vn; static int commits, replies;
static void say(const u8 *p, uint32_t n) { fwrite(&n, 4, 1, stdout); fwrite(p, 1, n, stdout); }
#ifdef OLD
void old(int e, const u8 *s, u64 sn_, const u8 *a, u64 an, const u8 *b, u64 bn, const u8 *c, u64 cn, const u8 *d, u64 dn, u8 *out, u64 *on, u8 *sec, u64 *sn);
#else
static int commit(void *x, u8 *p, u64 n, const u8 *s, u64 m) { (void)x; (void)p; (void)n; (void)s; (void)m; commits++; return 1; }
static void reveal(void *x, u8 *p, u64 n) { (void)x; show(p, n); if (n == 8 && !(*p >> 1) && !memcmp(p + 1, "\0\0\0\0\0\0", 7)) n = 1; memcpy(shown + vn, p, n); vn += n; }      /* a bit comes as a word */
static void reply(void *x, const u8 *o, u64 n, const u8 *s, u64 m) { (void)x; replies += commits; memcpy(out, o, on = n); memcpy(sec, s, sn = m); show(sec, m); }
static void reveal32(void *x, uint32_t *p, u64 n) { (void)x; (void)p; (void)n; abort(); }
static const struct { void *x, *f[4]; } io = {0, {(void *)commit, (void *)reveal, (void *)reply, (void *)reveal32}};
extern const u64 checks_room;
void checks(int e, const void *io, void *work, u8 *pub, u64 pn, u8 *sec, u64 sn, const u8 *a, u64 an, const u8 *b, u64 bn, const u8 *c, u64 cn, const u8 *d, u64 dn);
#endif
int main(void) { int e; u8 *a[5], z[1]; uint32_t n[5];
  while ((e = getchar()) >= 0) { for (int i = 0; i < 5; i++) if (fread(n + i, 4, 1, stdin) != 1 || !(a[i] = (u8 *)malloc(n[i] + !n[i]) + !n[i]) || fread(a[i], 1, n[i], stdin) != n[i]) return 2;
    on = sn = vn = commits = replies = 0;
#ifdef OLD
    old(e, a[0], n[0], a[1], n[1], a[2], n[2], a[3], n[3], a[4], n[4], out, &on, sec, &sn);
#else
    static u8 *w; u8 *was = malloc(n[0]); if (!w) w = calloc(1, checks_room);
    memcpy(was, a[0], n[0]); hide(a[3], n[3]); hide(a[4], n[4]); checks(e, &io, w, a[0], n[0], z, 0, a[1], n[1], a[2], n[2], a[3], n[3], a[4], n[4]);
    if (commits != 1 || replies != 1 || memcmp(was, a[0], n[0]) || *w || memcmp(w, w + 1, checks_room - 1)) return 3;
    free(was);
#endif
    say(out, on); say(sec, sn); say(shown, vn); fflush(stdout); for (int i = 0; i < 5; i++) free(a[i] - !n[i]); }
  return 0; }
