// The commitment and check (G) of commit.c, for the smaller set, under names that proofs.cpp can call.
#define main commit_tests
#include "commit.c"

static Set smaller = {"smaller", 2, 11072, 7, 7.8, 0};

// Takes the key's coefficients, by row, column and power, and stores each ring element a as (-a, a).
void vc_set_key(const uint64_t *key) {
  int n = (smaller.kappa + 1) * (smaller.m / 64);
  smaller.key = aligned_alloc(64, n * 128 * 8);
  for (int e = 0; e < n; e++)
    for (int i = 0; i < 64; i++) {
      smaller.key[e * 128 + 64 + i] = key[e * 64 + i];
      smaller.key[e * 128 + i] = -(i64)key[e * 64 + i];
    }
}
void vc_commit(int64_t value, int8_t *r, int64_t *x, int64_t *cv) { commit(&smaller, value, r, x, cv); }
int vc_check(int p, int weight, int64_t (*cv)[200], const int8_t *r, const int64_t *x) {
  return check(&smaller, p, weight, cv, r, x);
}
