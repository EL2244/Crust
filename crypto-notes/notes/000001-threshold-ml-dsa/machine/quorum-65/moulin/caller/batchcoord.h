/* The printed code of the coordinator for a batch (../gen-batch) behind one call; replies as in core.h. The record has 2^18 bytes, zeros at the start; sec is empty for open and note,
   else 2^25 bytes of any content. A replay has a store of zeros with the sizes of a process, and only reads the record. Hints have the lengths of the statements. */
#ifndef BATCHCOORD_H
#define BATCHCOORD_H
#include <stdint.h>
enum { L_OPEN, L_NOTE, L_SHEET, L_FORM, L_LOAD, L_LIST, L_TELL, L_STEP, L_SAME };
uint8_t *batchcoord(int e, uint8_t *pub, uint64_t pn, uint8_t *sec, uint64_t sn, const uint8_t *a, uint64_t an, const uint8_t *b, uint64_t bn,
               const uint8_t *c, uint64_t cn, const uint8_t *d, uint64_t dn, uint64_t *n);
uint64_t batchcoord_print(const uint8_t **p), batchcoord_stack(void);
#endif
