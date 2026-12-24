// Distinct valid one-cell payments, from libonecell.a. All calls but cell_world may run on several threads.
#include <stddef.h>
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
// part: the number of signature checks ("4"), or "value" or "authority"; n payments under one anchor; fd is the format's digest, which the
// items hash; mints names a file that keeps the first notes for later runs, or is null
void *cell_world(const char *part, size_t blocks, uint64_t seed, size_t n, const uint64_t fd[4], const char *mints);
void *cell_draft(const void *world, size_t i);                // builds payment i < n
void cell_approve(const void *world, size_t i, void *draft);  // its device reviews and signs
void cell_free(void *draft);
// writes blocks * 34 words and the item; returns 1 if the witness is valid
int cell_witness(const void *world, const void *draft, uint64_t *out, uint64_t item[4]);
void cell_item(const void *world, const void *draft, uint64_t item[4]);  // as a validator computes it from the transaction
size_t cell_bytes(const void *draft, uint8_t *out, size_t room);         // the transaction; returns its length
#ifdef __cplusplus
}
#endif
