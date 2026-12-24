/* What the runner needs from a build of the printed code (adapt.c or adapt.rs), and what it gives back. */
#include <stdint.h>
typedef struct ct_args { void *work; uint8_t *pub; uint64_t pub_len; uint8_t *sec; uint64_t sec_len; const uint8_t *inp; uint64_t inp_len; const uint8_t *msg; uint64_t msg_len;
                         const uint8_t *priv; uint64_t priv_len; const uint8_t *coins; uint64_t coins_len; } ct_args;
int ct_find(const char *entry);                 /* number of the entry, or -1 */
void ct_call(int entry, const ct_args *a);
extern const uint64_t ct_work_bytes;
int ct_commit(uint8_t *pub, uint64_t n, const uint8_t *sec, uint64_t m);
void ct_reveal(uint8_t *p, uint64_t len);
void ct_reply(const uint8_t *out, uint64_t len, const uint8_t *outsec, uint64_t seclen);
void prog_fault(void);
extern uint64_t ct_g;
void ct_event(uint64_t site, uint64_t value);
