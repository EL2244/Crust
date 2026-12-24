#include <stdint.h>
void fastpq_mlkem768_keygen_avx2(uint8_t *ek, uint8_t *dk, const uint8_t *seed) {}
int fastpq_mlkem768_encaps_avx2(uint8_t *c, uint8_t *key, const uint8_t *ek, const uint8_t *m) { return 0; }
int fastpq_mlkem768_decaps_avx2(uint8_t *key, const uint8_t *c, const uint8_t *dk) { return 0; }
int fastpq_mlkem768_prepare_ek_avx2(void *made, const uint8_t *ek) { return 1; }
int fastpq_mlkem768_prepare_dk_avx2(void *made, const uint8_t *dk) { return 1; }
void fastpq_mlkem768_keygen_prepared_avx2(uint8_t *ek, void *made, const uint8_t *seed) {}
void fastpq_mlkem768_encaps_prepared_avx2(uint8_t *c, uint8_t *key, const void *made, const uint8_t *m) {}
void fastpq_mlkem768_decaps_prepared_avx2(uint8_t *key, const uint8_t *c, const void *made) {}
