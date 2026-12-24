// library.cpp: the fast prover behind one C function, for callers that build rows and verify on their own.
// Compile with -DLIBRARY -DENTRY=name, and with -DSERVICE for the service proof. Each build lives in a namespace of its own.
#include <immintrin.h>
#ifdef _OPENMP
#include <omp.h>
#endif
#include <malloc.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <algorithm>
#include <array>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <map>
#include <mutex>
#include <string>
#include <vector>
#define CAT_(a, b) a##b
#define CAT(a, b) CAT_(a, b)
namespace ENTRY {
#include "prover.h"
static std::map<std::string, Shape *> shapes;
struct View {
  const Rw *p;
  size_t n;
  const Rw *data() const { return p; }
  size_t size() const { return n; }
  const Rw &operator[](size_t i) const { return p[i]; }
};
} // namespace ENTRY
// shape "fb,t,d,g;..[:wr,wf]" for 4 columns of 2^LR rows; format = the constant in the tags; fd = start string; st = 54 words;
// rows = n rows, n a multiple of 16. Writes at most cap words and returns their number, or 0 if a challenge is degenerate,
// 64 * 2^g nonces do not meet g ground bits, or the search for a basis fails. With OpenMP, a failed search ends the program instead.
extern "C" size_t CAT(ENTRY, _prove)(const char *shape, int LR, uint64_t format, const uint64_t *pk, const uint64_t *fd, const uint64_t *st,
                                     const uint64_t *rows, size_t n, uint64_t *out, size_t cap) {
  using namespace ENTRY;
  static int ready;
  if (!ready++) hc_init(), pcs_init();
  quiet = 1;
  Fmt f = {4, 2, NSL, LR};
  Shape *&s = shapes[std::to_string(LR) + " " + shape];
  if (!s) s = new Shape(f, shape);
  FORMAT = format;
  memcpy(PK, pk, 32);
  Tr t;
  memcpy(t.st, fd, 32);
  View r = {(const Rw *)rows, n};
  try {
    if (!child_prove(t, f, *s, *(const St *)st, r) || t.pf.size() > cap) return 0;
  } catch (int) {
    return 0;
  }
  memcpy(out, t.pf.data(), 8 * t.pf.size());
  return t.pf.size();
}
// For tests of a verifier: plants fault number k of fast/commit.h in later proofs (0: none), and with solve sends the value w that the first check asks for.
extern "C" void CAT(ENTRY, _plant)(int k, int solve) { ENTRY::pcs_cheat = k, ENTRY::fixw = solve; }
