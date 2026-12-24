/* Key generation as a function of two arguments, for programs that time single calls: public_key(point, k). */
#include <stdlib.h>
#include "fastp.h"

static __attribute__((aligned(64))) fastp_curve curve;
static __attribute__((aligned(64))) fastp_work work;

__attribute__((constructor)) static void start(void)
{
    if (fastp_init(&curve, &work, BITS, fastp_cpu()))
        abort();
}

int public_key(uint8_t *point, const uint8_t *k) { return fastp_public_key(&curve, &work, point, k); }
