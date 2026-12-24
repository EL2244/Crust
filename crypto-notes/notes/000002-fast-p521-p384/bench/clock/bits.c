/* The answer of fastp_cpu with the bits of DROP cleared and those of ADD set, for the builds of pauses.sh. */
#include "fastp.h"
unsigned __real_fastp_cpu(void);
unsigned __wrap_fastp_cpu(void) { return (__real_fastp_cpu() & ~(unsigned)(DROP)) | (ADD); }
