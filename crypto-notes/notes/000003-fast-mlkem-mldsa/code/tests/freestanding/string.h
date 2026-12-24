/* For make check-selects, which compiles for platforms whose C library is not installed. */
#include <stddef.h>
void *memcpy(void *, const void *, size_t), *memset(void *, int, size_t);
int memcmp(const void *, const void *, size_t);
