// Exhaustive checks of Lemmas XR, UH and UC of Appendix D (Poseidon variant), Section 2.
// The weights come from the lane table that the circuit uses, and the rounding from mldsa.h.
#include "driver.h"
using namespace ml;

static int failures;
static void report(const char* what, bool ok) {
  printf("%-76s %s\n", what, ok ? "holds" : "FAILS");
  failures += !ok;
}

// The value that a lane reads from n bits of a row, starting at bit b0.
static i64 reading(const i64* weight, int b0, int n, u64 bits) {
  i64 s = 0;
  for (int u = 0; u < n; u++)
    if (bits >> u & 1) s += weight[b0 + u];
  return s;
}

// True if the values reached by the allowed patterns of n bits are exactly [lo, hi].
template <class G> static bool exact(const i64* w, int b0, int n, i64 lo, i64 hi, G allowed) {
  std::vector<bool> seen(hi - lo + 1);
  for (u64 b = 0; b < 1ULL << n; b++) {
    if (!allowed(b)) continue;
    i64 v = reading(w, b0, n, b);
    if (v < lo || v > hi) return false;
    seen[v - lo] = true;
  }
  return std::find(seen.begin(), seen.end(), false) == seen.end();
}

static void lemma_x() {
  i64 w[7][64];
  au::table(w);
  auto all = [](u64) { return true; };
  for (int half = 0; half < 2; half++)
    report(half ? "XR: z in bits 20-39 takes exactly [-B, B]" : "XR: z in bits 0-19 takes exactly [-B, B]",
           exact(w[au::LZ_ + half], 20 * half, 20, -ZB, ZB, all));
  const i64* x = w[au::LX_];  // bits 0-17 lo, 18 s, 19 h+, 20 h-
  report("XR: lo takes exactly [0, g2]", exact(x, 0, 18, 0, G2, all));
  report("XR: e takes exactly [-2 g2 + 3, 2 g2 - 2]", exact(x, 0, 21, -2 * G2 + 3, 2 * G2 - 2, all));
  report("XR: the same with h+ + h- <= 1",
         exact(x, 0, 21, -2 * G2 + 3, 2 * G2 - 2, [](u64 b) { return b >> 19 != 3; }));
  report("XR: e takes exactly (-g2, g2] with h+ = h- = 0",
         exact(x, 0, 19, -G2 + 1, G2, all));
}

// For every w1 and every e of the wide range, some hint makes UseHint return w1,
// and no hint is needed while e is in the narrow range.
static void lemma_v() {
  bool ok = true;
  u64 cases = 0, extra = 0, extra_elsewhere = 0;
  for (int w1 = 0; w1 < 16; w1++)
    for (i64 e = -2 * G2 + 3; e <= 2 * G2 - 2; e++, cases++) {
      i32 y = mq(2LL * G2 * w1 + e);
      bool narrow = e > -G2 && e <= G2, plain = useh(0, y) == w1;
      ok &= narrow ? plain : plain || useh(1, y) == w1;
      if (!narrow && plain) {  // the relation counts a hint that the standard does not need
        extra++;
        extra_elsewhere += !(w1 == 0 && e == -G2);
      }
    }
  printf("UH: %llu pairs (w1, e)\n", cases);
  report("UH: UseHint returns w1, with no hint in the narrow range", ok);
  report("UH: the one extra hint of the strict count is at (0, -g2)", extra == 1 && !extra_elsewhere);
}

static i64 binom(int n, int k) {
  i64 r = 1;
  for (int i = 1; i <= k; i++) r = r * (n - k + i) / i;
  return r;
}

// The recurrence of Ch on n positions, in the field. Returns r + (L - 1)/2.
static F support_number(int n, u64 support, const F& C, const F* inverse) {
  F L = C, r = F0;
  for (int k = n - 1; k >= 0; k--) {
    int prefix = __builtin_popcountll(support & ((2ULL << k) - 1));
    F T = L * (F1 - fu(prefix) * inverse[k + 1]), u = support >> k & 1 ? L : F0;
    r += u;
    L = T - u;
  }
  return r + (L - F1) * inverse[2];
}

static void lemma_c() {
  F inverse[32];
  for (int i = 1; i < 32; i++) inverse[i] = inv(fu(i));
  bool ok = true;
  u64 supports = 0;
  for (int n = 2; n <= 20; n++) {
    std::vector<std::vector<bool>> seen(n + 1);
    for (int k = 0; k <= n; k++) seen[k].assign(binom(n, k), false);
    for (u64 s = 0; s < 1ULL << n; s++, supports++) {
      int k = __builtin_popcountll(s);
      F v = can(support_number(n, s, fu(binom(n, k)), inverse));
      bool in_range = !(v.l[1] | v.l[2] | v.l[3]) && v.l[0] < seen[k].size();
      ok &= in_range && !seen[k][v.l[0]];
      if (in_range) seen[k][v.l[0]] = true;
    }
  }
  printf("UC: %llu supports on 2 to 20 positions, every weight\n", supports);
  report("UC: supports of one weight map one-to-one onto [0, C)", ok);

  std::vector<u64> with_top, without_top;  // the example in the text: five positions, weight 2
  for (u64 s = 0; s < 32; s++)
    if (__builtin_popcountll(s) == 2)
      (s >> 4 ? with_top : without_top).push_back(lo64(support_number(5, s, fu(10), inverse)));
  std::sort(without_top.begin(), without_top.end());
  report("UC: five positions, weight 2: 0 to 5 without the top, 9 down to 6 with it",
         without_top == std::vector<u64>{0, 1, 2, 3, 4, 5} &&
             with_top == std::vector<u64>{9, 8, 7, 6});

  // At full size: the signer's map agrees with the last equation of Ch on random words.
  au::consts();
  int good = 0, undefined = 0, trials = 20000;
  for (int i = 0; i < trials; i++) {
    F h[2] = {hashF("h0", i) * hashF("k", i), hashF("h1", i) * hashF("k", i)};
    int8_t c[256];
    u8 sign[256];
    u64 q;
    if (!au::unrank(h, c, sign, &q)) { undefined++; continue; }
    F L = au::CF, r = F0;
    int prefix = 0;
    bool signs = true;
    for (int k = 0; k < 256; k++) prefix += c[k] != 0, signs &= !c[k] || c[k] == 1 - 2 * sign[k];
    int weight = prefix;
    for (int k = 255; k >= 0; k--) {
      F T = L * (F1 - fu(prefix) * au::IP[k]), u = c[k] ? L : F0;
      r += u;
      L = T - u;
      prefix -= c[k] != 0;
    }
    F rhs = r + r + L - F1 + (au::CF + au::CF) * (fu(q) * fu(4) + fu(sign[254] + 2 * sign[255]));
    good += weight == TAU && signs && rhs == h[0] + h[0];
  }
  printf("UC: %d random pairs of words, %d outside the map\n", trials, undefined);
  report("UC: the signer's challenge satisfies Ch", good + undefined == trials);

  // Probability that the map is undefined: h0 >= 4 Q' C or h1 >= 2^254.
  mpz_class gap0 = au::PZ - 4 * au::QZ * au::CZ, gap1 = au::PZ - (mpz_class(1) << 254);
  printf("UC: the map is undefined with probability 2^%.1f; Q' has %.1f bits\n",
         log2((gap0.get_d() + gap1.get_d()) / au::PZ.get_d()), log2(au::QZ.get_d()));
}

int main() {
  setup();
  lemma_x();
  lemma_v();
  lemma_c();
  return failures;
}
