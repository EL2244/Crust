// grind_rate.cpp: tries per second of a node's search for a nonce, which is one BLAKE2b call a try, eight at a time (AVX-512).
// g++ -O2 -march=native grind_rate.cpp -o grind_rate && ./grind_rate
#define GBP "pq group G  "
#include "../../shared/group-proof/blake2b.h"
#include <chrono>
#include <immintrin.h>
int main() {
  GBV w[16], o[1], z = {0}, x = {0, 1, 2, 3, 4, 5, 6, 7};
  for (int i = 0; i < 16; i++)
    w[i] = z + 0x9e3779b97f4a7c15ULL * (i + 1);
  w[15] = x << 32;
  u64 n = 1ULL << 28, hits = 0;
  auto t = std::chrono::steady_clock::now();
  for (u64 k = 0; k < n; k += 8, w[15] += 8ULL << 32) {
    B2(GBV, 1)
    hits += __builtin_popcount(_mm512_testn_epi64_mask((__m512i)o[0], _mm512_set1_epi64((1 << 20) - 1)));
  }
  double s = std::chrono::duration<double>(std::chrono::steady_clock::now() - t).count();
  printf("%.1f million tries a second (%llu of %llu tries have 20 zero bits)\n", n / s / 1e6, (unsigned long long)hits, (unsigned long long)n);
}
