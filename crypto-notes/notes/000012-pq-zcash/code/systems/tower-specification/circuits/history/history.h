// history.h: the history proof as the circuit of V sees it. One build serves one format (history4096_*, history16384_*).
// A variable is a column of the verifier's text (Lean: HiddenChild.stm): 256 b + j is word j of call b for 166 <= j < 188, and a hint for
// j >= 193; variables 193..247 are the statement and the mask.
#pragma once
#include <stddef.h>
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
enum {
  HISTORY_STATEMENT = 54, // words: hist (4), nonce (2), then eight ports (key 4, lo, on)
  HISTORY_READ = 372,     // words of one read: 62 x (word 4, number, bit)
  HISTORY_PROOF = 24576   // room for a proof, in words
};
#define HISTORY_API(p)                                                                                                                     \
  /* fixes the chain id; call once, before the others */                                                                                   \
  void p##_open(const uint64_t chain_id[4]);                                                                                               \
  /* proves n reads, run after run; may raise the nonce; returns the proof's words, or 0 if the reads do not fit */                        \
  size_t p##_prove(uint64_t *statement, const uint64_t *reads, size_t n, uint64_t *proof);                                                 \
  /* the number of variables; value needs that many words */                                                                               \
  size_t p##_variables(void);                                                                                                              \
  /* verifies, and writes the value of every variable; returns the number of failed checks */                                              \
  int p##_values(const uint64_t *statement, const uint64_t *proof, size_t words, uint64_t *value);
HISTORY_API(history4096)
HISTORY_API(history16384)
#ifdef __cplusplus
}
#endif
