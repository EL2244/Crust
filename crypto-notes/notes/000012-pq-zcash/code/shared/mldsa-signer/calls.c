// Image that times one ML-KEM-1024 encapsulation and one KMAC256 call on 100 bytes.
#include "mlkem.h"
#include "shake.h"
static kem_work w; static u32 m[32]; static sponge h;
void _start(void) {
  kem_key(&w, m); MARK(1); kem_encaps(&w, m, m + 8); MARK(2);
  kmac256_init(&h, (u8 *)m, 32, "test"); sp_absorb(&h, m, 100); kmac256_end(&h, m, 32); MARK(3); MARK(99);
}
