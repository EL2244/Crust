/* Binds the printed C to the runner. The build gives ENTRIES = X(name) X(name) ... */
#include <string.h>
#include "prog.h"
#include "ct.h"
static int commit(void *c, uint8_t *pub, uint64_t n, const uint8_t *sec, uint64_t m) { (void)c; return ct_commit(pub, n, sec, m); }
static void reveal(void *c, uint8_t *p, uint64_t n) { (void)c; ct_reveal(p, n); }
static void reply(void *c, const uint8_t *o, uint64_t n, const uint8_t *s, uint64_t m) { (void)c; ct_reply(o, n, s, m); }
static void reveal32(void *c, uint32_t *p, uint64_t n) { (void)c; ct_reveal((uint8_t *)p, 4 * n); }
static const prog_io io = {0, commit, reveal, reply, reveal32};
const uint64_t ct_work_bytes = PROG_WORK_BYTES;
#define X(e) #e,
static const char *names[] = {ENTRIES 0};
#undef X
int ct_find(const char *e) { for (int i = 0; names[i]; i++) if (!strcmp(e, names[i])) return i; return -1; }
void ct_call(int e, const ct_args *a) {
  int i = 0;
#define X(n) if (e == i++) prog_##n(&io, a->work, a->pub, a->pub_len, a->sec, a->sec_len, a->inp, a->inp_len, a->msg, a->msg_len, a->priv, a->priv_len, a->coins, a->coins_len);
  ENTRIES
}
