#include <stddef.h>
#include <string.h>
void fastpq_edge_wipe_portable(void *p, size_t bytes) {
  memset(p, 0, bytes);
  __asm__ volatile("" : : "r"(p) : "memory");
}
