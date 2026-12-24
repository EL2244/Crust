/* On a Cortex-M4 the sponge of arith.h is that of shared/device-kit. */
#include "shake.h"
void *memcpy(void *, const void *, unsigned), *memset(void *, int, unsigned);
typedef sponge kctx;
#define k_init sp_init
#define k_abs sp_absorb
#define k_fin(h) sp_end(h, PAD_SHAKE)
#define k_finc(h) sp_end(h, PAD_CSHAKE)
#define k_sq(o, n, h) sp_squeeze(h, o, n)
