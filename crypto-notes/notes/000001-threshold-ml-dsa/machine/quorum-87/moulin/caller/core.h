/* The printed coordinator behind one call. pub and sec are the store: zeros at the start, 2^20 and 2^25 bytes for a phase,
   2^20 and 0 for a dispute. The reply is copied to a new block, which the caller frees; *n gets its length. One call at a time for each thread. */
#ifndef CORE_H
#define CORE_H
#include <stdint.h>
enum { R_OPEN, R_TAKE, R_NEXT, R_CALL, R_CLAIM, H_OPEN, H_TAKE, H_NEXT, H_CALL };
uint8_t *core(int e, uint8_t *pub, uint64_t pn, uint8_t *sec, uint64_t sn, const uint8_t *a, uint64_t an, const uint8_t *b, uint64_t bn,
              const uint8_t *c, uint64_t cn, const uint8_t *d, uint64_t dn, uint64_t *n);
uint64_t core_print(const uint8_t **p), core_stack(void);      /* the stack that a call needs */
#endif
