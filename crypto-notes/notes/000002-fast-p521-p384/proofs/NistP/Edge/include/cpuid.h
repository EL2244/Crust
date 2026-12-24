/* The header of gcc and clang over one function outside: register 0 to 3 (eax, ebx, ecx, edx) of CPUID for a leaf and a subleaf.
 * __cpuid leaves ecx as it is, and is for leaves that don't read it: it names no subleaf (0xffffffff).  Operands have 32 bits. */
#ifndef EDGE_CPUID
#define EDGE_CPUID
unsigned __edge_cpuid(unsigned leaf, unsigned sub, int reg);
#define __cpuid_count(leaf, sub, a, b, c, d) \
  do { \
    unsigned __leaf = (leaf), __sub = (sub); \
    if (sizeof(leaf) != 4 || sizeof(sub) != 4 || sizeof(a) != 4 || sizeof(b) != 4 || sizeof(c) != 4 || sizeof(d) != 4) __builtin_trap(); \
    (a) = __edge_cpuid(__leaf, __sub, 0), (b) = __edge_cpuid(__leaf, __sub, 1), (c) = __edge_cpuid(__leaf, __sub, 2), (d) = __edge_cpuid(__leaf, __sub, 3); \
  } while (0)
#define __cpuid(leaf, a, b, c, d) __cpuid_count(leaf, 0xffffffff, a, b, c, d)
static inline int __get_cpuid(unsigned leaf, unsigned *a, unsigned *b, unsigned *c, unsigned *d) {
  unsigned top = __edge_cpuid(leaf & 0x80000000, 0, 0);
  if (top == 0 || top < leaf) return 0;
  __cpuid(leaf, *a, *b, *c, *d);
  return 1;
}
#endif
