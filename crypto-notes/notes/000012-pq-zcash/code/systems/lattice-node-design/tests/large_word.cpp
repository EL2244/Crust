// Lemma N of the lattice merge proof under a planted key: a chunk whose commitment has a word near p.
// Build with -DREAL -DHOOKS.
#include "forger.h"

static Poly set;
// Changes the key's first entry in one slot, so that the first word of the low column's commitment is the target.
static void plant(const F& word) {
  static int8_t* c = al<int8_t>(NC);
  static F *key = al<F>(4 * NC), a[64];
  F u[256], row[64];
  cells(c, set.data(), 4096);
  Col k = c;
  commit(&k, 1, u);
  for (int i = 0; i < 64; i++) row[i] = fi(c[i]);
  ntt64(row);
  memcpy(a, KA, 2048);
  ntt64(a);
  a[0] += (word - u[0]) * inv(row[0]);
  intt64(a);
  memcpy(key, KA, 32 * 4 * NC), memcpy(key, a, 2048);
  key_edit = [] { memcpy(KA, key, 32 * 4 * NC); };
  keygen(), chkinit(), rebuild(0);
}
// Whether the header is the one that the names computed outside the circuit give.
static bool native(const O& o) {
  static F h[16], s[8192];
  Request r = chunk(set);
  r.p.s3 = set.data();
  mk::run(r.p, 0, 0, 0, 0, h, s);
  return !memcmp(h, o.hd(), sizeof h);
}

int main() {
  init();
  set = from_roots({fu(7)});
  O *o = nO(), *r = nO();
  plant(F{{P0 - 5, P1, 0, P3}});
  forge(chunk(set), *o);
  release(o, *r);
  const char *plain = Decide(*o), *released = Decide(*r);
  bool named = native(*o);
  printf("a word of p - 5: %s; native name: %s; release: %s\n", verdict(plain), named ? "yes" : "no",
         verdict(released));
  // A word just below 2^254 has a second reading that passes CANON.
  plant(F{{-5ULL, -1ULL, -1ULL, P3 - 1}});
  HOOK = [](At w, void* a, void*) {
    if (w != AT_NAME) return;
    u64* x = (u64*)a;
    unsigned char c = _subborrow_u64(0, x[0], P0, x);
    c = _subborrow_u64(c, x[1], P1, x + 1);
    c = _subborrow_u64(c, x[2], 0, x + 2);
    x[3] = (x[3] - c) | 1ULL << 62;
  };
  forge(chunk(set), *o);
  const char *inner = decide(*o), *parsed = Decide(*o);
  bool other = !native(*o);
  printf("a word of 2^254 - 5 in its second reading: circuit %s; another name: %s; parser %s\n", verdict(inner),
         other ? "yes" : "no", verdict(parsed));
  release(o, *r);
  const char *hidden = Decide(*r), *sealed = final_proof(*r);
  printf("a release under that name: %s; its final proof: %s\n", verdict(hidden), verdict(sealed));
  fflush(stdout);
  _exit(plain || released || !named || inner || !other || !parsed || hidden || sealed);
}
