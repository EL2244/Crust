/* Key recovery for x -> chi(k + x) = (k + x)^g, p = l g + 1, from the answers at 0, ..., Q - 1, with targets from the involutions a -> c - a.
   (k + a)(k + c - a) = u + s(a) with u = k (k + c) and s(a) = a (c - a), and s(a) - s(b) = (a - b)(c - a - b). For three points s1, s2, s3,
     T = (u + s1)(s2 - s3) / ((u + s2)(s1 - s3)),   T - 1 = (u + s3)(s2 - s1) / ((u + s2)(s1 - s3)),
   so chi(T) and chi(T - 1) are known. chi(T) = 1 is a collision in the list of chi(u + s) / chi(s - s3) for one pair (c, s3).
   A guess is an element w of the kernel, looked up as chi(w - 1). Here g = 2 C with C prime and l is odd, so one entry serves T and 1 / T.
   The guesses do not depend on the key: one sequence of guesses runs against the tables of all keys.
   Run: cc -O2 involution_toy.c -lm && ./a.out */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef uint64_t u64; typedef unsigned __int128 u128;
enum { KEYS = 24, QMAX = 1 << 10, SLOTS = 1 << 12, BUCKETS = 1 << 22 };

static u64 p, pinv, one, r2, l, g;  /* residues are kept in Montgomery form */
static u64 mul(u64 a, u64 b) { u128 t = (u128)a * b; u64 r = (t + (u128)((u64)t * pinv) * p) >> 64; return r >= p ? r - p : r; }
static u64 add(u64 a, u64 b) { return a + b >= p ? a + b - p : a + b; }
static u64 sub(u64 a, u64 b) { return a >= b ? a - b : a + p - b; }
static u64 power(u64 a, u64 e) { u64 r = one; for (; e; e >>= 1, a = mul(a, a)) if (e & 1) r = mul(r, a); return r; }
static u64 num(u64 a) { return mul(a % p, r2); }
static u64 inv(u64 a) { return power(a, p - 2); }
static u64 chi(u64 a) { return power(a, g); }
static void modulus(u64 n) {
  p = n; pinv = 1; for (int i = 0; i < 6; i++) pinv *= 2 - n * pinv;
  pinv = -pinv; one = ((u128)1 << 64) % n; r2 = (u128)one * one % n;
}
static int prime(u64 n) {  /* Miller-Rabin with a set of bases that decides all n below 2^64; n is odd and above 37 */
  static const int bases[] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};
  u64 d = n - 1; int s = 0; modulus(n);
  for (; !(d & 1); d >>= 1) s++;
  for (int i = 0; i < 12; i++) {
    u64 x = power(num(bases[i]), d); int ok = x == one;
    for (int j = 0; j < s && !ok; j++, x = mul(x, x)) ok = x == p - one;
    if (!ok) return 0;
  }
  return 1;
}
static u64 seed = 1;
static u64 rnd(void) { u64 z = seed += 0x9e3779b97f4a7c15; z = (z ^ z >> 30) * 0xbf58476d1ce4e5b9; z = (z ^ z >> 27) * 0x94d049bb133111eb; return z ^ z >> 31; }
static unsigned hash(u64 v, unsigned n) { return (v * 0x9e3779b97f4a7c15 >> 32) & (n - 1); }

typedef struct { u64 v; int key, c, a1, a2, a3, next; } entry;
static entry *E; static int entries, room, Q, bucket[BUCKETS];
static u64 key[KEYS], y[KEYS][QMAX], yi[KEYS][QMAX], d[QMAX], di[QMAX];  /* answers, symbols of small integers, and their inverses */
static int low(int c) { return c < Q ? 0 : c - Q + 1; }                  /* the pairs {a, c - a} have low(c) <= a <= c / 2 */
static u64 s(int c, int a) { return num((u64)a * (c - a)); }

/* Fills the table of key t from the longest lists on, in at most budget steps. Returns the steps; adds the expected number of targets. */
static double table(int t, double budget, double *expect) {
  static u64 f[QMAX]; static int head[SLOTS], next[QMAX]; double steps = 0;
  for (int i = 0; i < 2 * Q - 1; i++) {
    int c = Q - 1 + (i & 1 ? (i + 1) / 2 : -i / 2), lo = low(c), hi = c / 2, n = hi - lo;
    for (int a3 = lo; a3 <= hi && n > 2; a3++) {
      if (steps + n > budget) return steps;
      steps += n; *expect += (double)n * (n - 1) / l; memset(head, -1, sizeof head);
      for (int a1 = lo; a1 <= hi; a1++) {
        if (a1 == a3) continue;
        f[a1] = mul(mul(y[t][a1], y[t][c - a1]), mul(di[abs(a1 - a3)], di[c - a1 - a3]));
        unsigned h = hash(f[a1], SLOTS);
        for (int a2 = head[h]; a2 >= 0; a2 = next[a2]) {
          if (f[a2] != f[a1]) continue;
          u64 v = mul(mul(mul(y[t][a3], y[t][c - a3]), mul(d[a1 - a2], d[c - a1 - a2])),
                      mul(mul(yi[t][a2], yi[t][c - a2]), mul(di[abs(a1 - a3)], di[c - a1 - a3])));
          if (entries == room) E = realloc(E, (room = 2 * room + 1024) * sizeof *E);
          unsigned b = hash(v, BUCKETS);
          E[entries] = (entry){v, t, c, a1, a2, a3, bucket[b]}; bucket[b] = entries++;
        }
        next[a1] = head[h]; head[h] = a1;
      }
    }
  }
  return steps;
}

/* Solves A (u + s1) = B (u + s2) for u, tests u on a fourth point, and recovers k by a square root. */
static int test(const entry *e, u64 A, u64 B, u64 *k) {
  int c = e->c, a = low(c); const u64 *ans = y[e->key];
  u64 n = sub(mul(B, s(c, e->a2)), mul(A, s(c, e->a1))), m = sub(A, B);
  while (a == e->a1 || a == e->a2 || a == e->a3) a++;
  if (!m || chi(add(n, mul(m, s(c, a)))) != mul(chi(m), mul(ans[a], ans[c - a]))) return 0;
  u64 r = power(add(mul(num(4), mul(n, inv(m))), num((u64)c * c)), (p + 1) / 4);  /* (2 k + c)^2 = 4 u + c^2, and p = 3 mod 4 */
  for (int i = 0; i < 2; i++, r = sub(0, r)) {
    int j = 0; *k = mul(sub(r, num(c)), num((p + 1) / 2));
    while (j < 8 && chi(add(*k, num(j))) == ans[j]) j++;
    if (j == 8) return 1;
  }
  return 0;
}

static void run(int lb, int gb, int qb, int all) {
  l = (1ull << lb) + 1; Q = 1 << qb; entries = 0; memset(bucket, -1, sizeof bucket);
  for (g = (1ull << gb) + 2; !prime(g / 2) || !prime(l * g + 1);) g += 4;
  u64 h; do h = power(num(rnd()), l); while (power(h, 2) == one || power(h, g / 2) == one);  /* generates the kernel */
  for (int a = 1; a < Q; a++) d[a] = chi(num(a)), di[a] = inv(d[a]);
  double steps = 0, expect = 0, guesses = 0, wrong = 0, balance = sqrt(2. * p / Q);
  for (int t = 0; t < KEYS; t++) {
    key[t] = num(rnd());
    for (int a = 0; a < Q; a++) y[t][a] = chi(add(key[t], num(a))), yi[t][a] = inv(y[t][a]);  /* the queries */
    steps += table(t, all ? INFINITY : balance, &expect);
  }
  int done[KEYS] = {0}, open = KEYS, right = 0; u64 w = one, k;
  for (u64 i = 1; open && i < g; i++) {
    w = mul(w, h); u64 v = chi(sub(w, one));
    for (int j = bucket[hash(v, BUCKETS)]; j >= 0; j = E[j].next) {
      const entry *e = E + j;
      if (e->v != v || done[e->key]) continue;
      u64 s3 = s(e->c, e->a3), A = sub(s(e->c, e->a2), s3), B = sub(s(e->c, e->a1), s3);
      if (test(e, A, mul(w, B), &k) || test(e, mul(w, A), B, &k)) done[e->key] = 1, open--, guesses += i, right += k == key[e->key];
      else wrong++;
    }
  }
  steps /= KEYS; expect /= KEYS; guesses /= KEYS; wrong /= KEYS;
  double q4 = pow(Q, 4), targets = 2. * entries / KEYS, total = 2. * Q + steps + guesses + 4 * wrong;  /* a false match takes two tests of two evaluations */
  printf("log2 p %.1f l %.1f g %.1f Q %.1f; %s; recovered %d of %d keys\n", log2(p), log2(l), log2(g), log2(Q), all ? "all lists" : "sqrt(2 p / Q) steps", right, KEYS);
  printf("  log2 of the means: steps %.1f, targets %.1f (expected %.1f), guesses %.1f (g / targets %.1f), false matches %.1f (g / (2 l) %.1f), total %.1f\n",
         log2(steps), log2(targets), log2(expect), log2(guesses), log2(g / targets), log2(wrong), log2(g / 2. / l), log2(total));
  printf("  formulas: Q^3 / 6 %.1f, Q^4 / (16 l) %.1f, 16 p / Q^4 %.1f, sqrt(2 p / Q) %.1f; g / Q %.1f, with the divisors of 2 %.1f\n",
         log2(pow(Q, 3) / 6), log2(q4 / 16 / l), log2(16 * (p / q4)), log2(balance), log2((double)g / Q), log2(g / 4. / Q));
}

int main(void) { run(15, 37, 8, 1); run(18, 41, 10, 0); }
