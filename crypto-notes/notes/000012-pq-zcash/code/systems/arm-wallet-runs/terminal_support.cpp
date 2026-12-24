// What verifiers.sh links in place of the x86 assembly of terminal-layers/keccak_wide.h and of OpenMP.
#include <string.h>
#include "keccak4.h"
struct Z { unsigned long w[8]; };
static void eight(const Z *s, Z *o, const unsigned long *rc, long n) {
    auto f = *rc == 1 ? keccak4 : keccak4_12;
    f(s, o, n), f(s->w + 4, o->w + 4, n);
}
extern "C" {
void kx_a(const Z *a, Z *o, const unsigned long *rc) { eight(a, o, rc, 25); }
void kx_d(const Z *a, Z *o, const unsigned long *rc) { eight(a, o, rc, 4); }
void kx_e(const Z *a, Z *o, const unsigned long *rc) { Z t[25]; eight(a, t, rc, 25), *o = t[4]; }
void kx_b(const Z *a, Z *o, const unsigned long *rc, const Z *tag) {
    Z s[25] = {};
    memcpy(s, o, 4 * 64), memcpy(s + 4, a, 16 * 64), s[20] = *tag, eight(s, o, rc, 4);
}
int omp_get_max_threads() { return 1; }
int omp_get_thread_num() { return 0; }
void omp_set_num_threads(int) {}
}
