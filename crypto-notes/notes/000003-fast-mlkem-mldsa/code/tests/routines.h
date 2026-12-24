/* The routines called by the top-level operations, as one table per target (c/table.inc, in test builds). */
#ifndef FASTPQ_ROUTINES_H
#define FASTPQ_ROUTINES_H
#include "machine.h"
typedef const uint8_t *bytes;
typedef struct {
  int width, hat, key_factor;
  void (*slot)(uint64_t lone[25], const uint64_t *s, int j);
  void (*seed[5])(uint64_t *, size_t, bytes, const uint64_t *), (*clear)(uint64_t *, size_t); /* 4_72 4_136 4_168 8_72 8_136 */
  void (*run[9])(uint64_t *, uint8_t *, bytes, bytes, size_t, size_t), (*chain[3])(uint64_t *, uint8_t *, bytes, bytes, size_t);
  void (*one)(uint64_t *), (*one136)(uint64_t *, bytes, size_t), (*one168)(uint64_t *, bytes, size_t);
  size_t (*sample)(kem_poly *, bytes, size_t, size_t), (*unpack12)(kem_poly *, bytes);
  void (*prepare)(kem_factor *, const kem_poly *), (*pack12)(uint8_t *, const kem_poly *);
  struct { /* for K = 2, 3, 4 */
    void (*noise_ntt)(kem_poly *, bytes, kem_poly *), (*noise_prepare)(kem_factor *, bytes, kem_poly *);
    void (*expand_ntt)(kem_poly *, bytes, kem_poly *), (*expand_prepare)(kem_factor *, bytes, kem_poly *);
    void (*key_row)(uint8_t *, const kem_poly *, const kem_factor *, const kem_poly *);
    void (*encrypt_u)(uint8_t *, const kem_poly *, const kem_factor *, bytes, kem_poly *);
    void (*encrypt_v)(uint8_t *, const kem_poly *, const kem_factor *, bytes, bytes, kem_poly *);
    void (*decrypt)(uint8_t *, const kem_poly *, const kem_factor *, bytes, kem_poly *);
    void (*u_with)(uint8_t *, const kem_poly *, const kem_factor *, bytes, kem_poly *, KEM_LONE);
    void (*v_with)(uint8_t *, const kem_poly *, const kem_factor *, bytes, bytes, kem_poly *, KEM_LONE);
    void (*decrypt_with)(uint8_t *, const kem_poly *, const kem_factor *, bytes, kem_poly *, KEM_LONE);
    void (*select)(uint8_t *, bytes, bytes, bytes, bytes);
  } set[3];
  /* samplers that need more output continue from a state, which is placed in a slot */
  void (*entries)(kem_poly *, const uint64_t *lone, bytes, size_t slot);
  int (*entry)(int32_t *, const uint64_t *lone, bytes, size_t slot, size_t at);
  int (*challenge)(uint16_t *, const uint64_t *lone, bytes, size_t slot, size_t tau);
} routines;
#endif
