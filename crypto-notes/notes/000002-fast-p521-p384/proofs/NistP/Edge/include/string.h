/* What the readings use of this header.  memcpy and memset are operations of the language; memcmp is outside. */
#ifndef EDGE_STRING
#define EDGE_STRING
#include <stddef.h>
void *memcpy(void *d, const void *s, size_t n);
void *memset(void *d, int v, size_t n);
void *memmove(void *d, const void *s, size_t n);
int memcmp(const void *a, const void *b, size_t n);
static inline size_t strlen(const char *s) { size_t n = 0; while (s[n]) n++; return n; }
#endif
