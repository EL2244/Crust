/* The part of this header that the parsed code uses.  memcmp is external, the others are operations of the language. */
void *memcpy(void *d, const void *s, unsigned long n);
void *memset(void *d, int v, unsigned long n);
void *memmove(void *d, const void *s, unsigned long n);
int memcmp(const void *a, const void *b, unsigned long n);
