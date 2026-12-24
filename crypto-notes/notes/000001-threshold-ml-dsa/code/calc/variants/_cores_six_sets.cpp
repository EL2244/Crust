// The search behind _cores_six_sets.txt, which cores_six_sets.py --search compiles and runs.
// It goes through the sets of 17 among 25, one of each class under turns. While the family does not grow to such a set, it adds a set of six that
// shares five parties with the largest union so far, with its 25 turns. It prints one set of each orbit as a mask of bits, in the order of the search.
// The order of std::shuffle depends on the library, so another library may find another family.
#include <algorithm>
#include <cstdio>
#include <random>
#include <vector>
using namespace std;
typedef unsigned U;
const int N = 25, F = 8, SHARED = 5, SIZE = 6;
const U ALL = (1u << N) - 1;
U turn(U m, int r) { return ((m << r) | (m >> (N - r))) & ALL; }
template <class T> void subsets(U m, int k, U acc, T &&f) {
  if (k == 0) { f(acc); return; }
  if (__builtin_popcount(m) < k) return;
  U b = m & -m;
  subsets(m ^ b, k - 1, acc | b, f);
  subsets(m ^ b, k, acc, f);
}
U grow(U H, const vector<U> &family) {  // the largest union inside H, from the first four starts
  vector<U> in;
  for (U m : family) if (!(m & ~H)) in.push_back(m);
  U best = 0;
  for (size_t s = 0; s < in.size() && s < 4 && best != H; s++) {
    U u = in[s];
    for (bool moved = true; moved;) {
      moved = false;
      for (U m : in) if ((m & ~u) && __builtin_popcount(m & u) >= SHARED) { u |= m; moved = true; }
    }
    if (__builtin_popcount(u) > __builtin_popcount(best)) best = u;
  }
  return best;
}
int main() {
  mt19937 rng(5);
  vector<U> family, classes;
  subsets(ALL, F, 0, [&](U x) {
    for (int r = 1; r < N; r++) if (turn(x, r) < x) return;
    classes.push_back(x);
  });
  for (U x : classes)
    for (U H = ALL ^ x, u; (u = grow(H, family)) != H;) {
      vector<int> inside, outside;
      for (int i = 0; i < N; i++) if (H >> i & 1) (u >> i & 1 ? inside : outside).push_back(i);
      shuffle(inside.begin(), inside.end(), rng);
      shuffle(outside.begin(), outside.end(), rng);
      int fresh = u ? SIZE - SHARED : SIZE;
      U m = 0;
      for (int i = 0; i < fresh; i++) m |= 1u << outside[i];
      for (int i = 0; i < SIZE - fresh; i++) m |= 1u << inside[i];
      vector<U> orbit;
      for (int r = 0; r < N; r++) orbit.push_back(turn(m, r));
      sort(orbit.begin(), orbit.end());
      family.insert(family.end(), orbit.begin(), orbit.end());
      printf("%x\n", orbit[0]);
    }
}
