// All codes of one shape with five additions on M dealers (proofs/large-lines.md, section 1): which of them have no short word on at most f dealers?
// Shapes, for g the product of the factors 1 + X^e:  0: x1 + X^r x2 g, four factors.  1: x1 + (X^r x2 + X^s x3) g, three factors, r < s.
// 2: x1 + (X^s x1 + X^r x2) g, three factors. Exponents run over 1 <= e1 <= e2 <= ... <= M/2, and shifts over all values.
// A short word is a sum of up to four lines with signs. It is a word over the integers, so it serves for each modulus.
// usage: five_additions M f shape step     Prints each code that is left, the counts and, for each length of word, the first code that falls and each step-th after it, with the word.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef uint64_t u64;
typedef int8_t vec __attribute__((vector_size(64)));
static int M, f, shape, n, E[4], at[4], sg[4], terms;
static u64 full, alive[64], any, step, codes, fell[5], left;
static vec col[64];      // col[i][s] = g[i - s]: what line i adds to b[s]
static inline u64 down(u64 x, int r) { return r ? (x >> r | x << (M - r)) & full : x; }      // bit j of the result is bit j + r of x
static inline int count(u64 x) { return __builtin_popcountll(x); }
static inline u64 support(vec b) { u64 w[8], out = 0; memcpy(w, &b, 64);
  for (int i = 0; i < 8; i++) out |= (((w[i] & 0x7f7f7f7f7f7f7f7f) + 0x7f7f7f7f7f7f7f7f | w[i]) >> 7 & 0x0101010101010101) * 0x0102040810204080 >> 56 << 8 * i;
  return out; }
static void show(const char *what, int s, int r) { printf("%s %d %d %d %d |", what, M, shape, s, r); for (int i = 0; i < n; i++) printf(" %d", E[i]); }
// alive[s] holds the shifts r that are left beside s. Dealer j is live if its entry of x1 is not zero, or b[j + r], or in shape 1 b[j + s].
static void try(vec b) { u64 B = support(b), A = 0, turned[64];
  if (count(B) > f) return;
  for (int i = 0; i < terms; i++) A |= 1ull << at[i];
  for (int r = 0; r < M; r++) turned[r] = down(B, r);
  for (u64 x = any; x; x &= x - 1) { int s = __builtin_ctzll(x); u64 C = shape ? A | turned[s] : A;
    if (shape == 2) for (int i = 0; i < terms; i++) if (sg[i] + b[(at[i] + s) % M] == 0) C &= ~(1ull << at[i]);
    if (count(C) > f) continue;
    for (u64 y = alive[s]; y; y &= y - 1) { int r = __builtin_ctzll(y);
      if (count(C | turned[r]) > f) continue;
      alive[s] &= ~(1ull << r);
      if (fell[terms]++ % step == 0) { show("word", s, r); printf(" |"); for (int i = 0; i < terms; i++) printf(" %d", sg[i] * (at[i] + 1)); puts(""); } }
    if (!alive[s]) any &= ~(1ull << s); } }
// The first line of a word stands at 0, and a turn of the word puts its longest gap last.
static void words(int i, vec b, int gap) {
  if (i == terms) { try(b); return; }
  for (at[i] = at[i - 1] + 1; at[i] < M && any; at[i]++) { int g = at[i] - at[i - 1] > gap ? at[i] - at[i - 1] : gap;
    if (M - at[i] < g) break;
    sg[i] = 1; words(i + 1, b + col[at[i]], g); sg[i] = -1; words(i + 1, b - col[at[i]], g); } }
static void all_shifts(void) { int g[64] = {1}, t[64];
  for (int i = 0; i < n; i++) { for (int j = 0; j < M; j++) t[j] = g[j] + g[(j - E[i] + M) % M]; memcpy(g, t, sizeof g); }
  for (int i = 0; i < M; i++) for (int s = 0; s < 64; s++) col[i][s] = s < M ? g[(i - s + M) % M] : 0;
  any = 0;
  for (int s = 0; s < (shape ? M : 1); s++) { alive[s] = shape == 1 ? (1ull << s) - 1 : full; codes += count(alive[s]); any |= (u64)(alive[s] != 0) << s; }
  for (terms = 1; terms <= 4 && any; terms++) words(1, col[0], 0);
  for (u64 x = any; x; x &= x - 1) for (u64 y = alive[__builtin_ctzll(x)]; y; y &= y - 1) { left++; show("left", __builtin_ctzll(x), __builtin_ctzll(y)); puts(""); } }
static void exponents(int i) { if (i == n) { all_shifts(); return; } for (E[i] = i ? E[i - 1] : 1; E[i] <= M / 2; E[i]++) exponents(i + 1); }
int main(int c, char **z) { if (c != 5) { fputs("usage: five_additions M f shape step\n", stderr); return 2; } M = atoi(z[1]); f = atoi(z[2]); shape = atoi(z[3]); step = atoll(z[4]); if (M < 1 || M > 63 || step < 1 || shape < 0 || shape > 2) { fputs("need 1 <= M <= 63, step >= 1, shape 0..2\n", stderr); return 2; } n = shape ? 3 : 4; full = (1ull << M) - 1; sg[0] = 1;
  exponents(0);
  printf("counts %lu %lu %lu %lu %lu %lu\n", codes, fell[1], fell[2], fell[3], fell[4], left); }
