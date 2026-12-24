/* Stands in for getrandom in the test builds of the shell: the next draw gives the 32 bytes set by coins_set, later ones come from the kernel. */
#define _GNU_SOURCE
#include <string.h>
#include <sys/syscall.h>
#include <unistd.h>
static unsigned char next[32]; static int set;
void coins_set(const unsigned char *p) { memcpy(next, p, 32); set = 1; }
ssize_t getrandom(void *p, size_t n, unsigned flags) { if (!set || n != 32) return syscall(SYS_getrandom, p, n, flags); memcpy(p, next, 32); set = 0; return 32; }
