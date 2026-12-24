// arena.h: one arena for the prover's large blocks (first fit; empty between proofs; returned to the system unless -DKEEP)
#pragma once
#include <sys/mman.h>
#include <map>
#include <mutex>
#include <cstring>
#include <cstdlib>
#ifndef AMIN
#define AMIN 1 << 18
#endif
namespace ar {
static char *b;
static size_t hi;
static std::map<size_t, size_t> u;
static std::mutex m;
enum : size_t { N = 1ul << 30 };
static void *get(size_t n, int z) {
  void *q;
  size_t o = 0, d;
  n = n + 4095 & ~4095ul;
  if (n < AMIN) {
  no:
    if (posix_memalign(&q, 4096, n)) abort();
    return z ? memset(q, 0, n) : q;
  }
  {
    std::lock_guard<std::mutex> g(m);
    if (!b) {
      b = (char *)mmap(0, N, 3, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
      if (b == MAP_FAILED) {
        b = 0;
        goto no;
      }
      madvise(b, N, MADV_HUGEPAGE);
    }
    for (auto &x : u) {
      if (x.first - o >= n) break;
      o = x.first + x.second;
    }
    if (o + n > N) goto no;
    u[o] = n;
    d = o < hi ? std::min(n, hi - o) : 0;
    hi = std::max(hi, o + n);
  }
  if (z) _Pragma("omp parallel for if(d>>23)") for (size_t i = 0; i < d; i += 1 << 21) memset(b + o + i, 0, std::min(d - i, 1ul << 21));
  return b + o;
}
static void put(void *p) {
  if (!b || size_t((char *)p - b) >= N) return free(p);
  std::lock_guard<std::mutex> g(m);
  u.erase((char *)p - b);
}
struct Use {
  ~Use() {
#ifndef KEEP
    std::lock_guard<std::mutex> g(m);
    if (u.empty() && hi) madvise(b, hi, MADV_DONTNEED), hi = 0;
#endif
  }
};
} // namespace ar
