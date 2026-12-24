// The overhead of true randomness for a release. Usage: randomness REPEATS Times a rerandomization from the key
// stream only and from the key stream XOR a pool in memory, and the rate of RDSEED. Link with
// -Wl,--wrap=EVP_EncryptUpdate, through which every draw of the generator passes.
#include "driver.h"
#include <unistd.h>

static const unsigned char* pool;
extern "C" int __real_EVP_EncryptUpdate(EVP_CIPHER_CTX*, unsigned char*, int*, const unsigned char*, int);
extern "C" int __wrap_EVP_EncryptUpdate(EVP_CIPHER_CTX* c, unsigned char* out, int* n, const unsigned char* in,
                                        int len) {
  if (pool && MD) in = pool, pool += len;  // the generator encrypts zeros, or else the next bytes of the pool
  return __real_EVP_EncryptUpdate(c, out, n, in, len);
}

static void print(const char* label, std::vector<double> t) {
  std::sort(t.begin(), t.end());
  printf("%-44s n %zu %.1f / %.1f ms\n", label, t.size(), 1e3 * t[0], 1e3 * t[t.size() / 2]);
}

int main(int, char** argv) try {
  int repeats = atoi(argv[1]);
  init();
  Led ledger;
  Acct wallet = acct(1), peer = acct(2);
  Held note = {&wallet, rnd(), rnd(), rnd(), 500};
  Plan p = plan(ledger, {{note, 0}}, std::vector<Ou>(2, Ou{&peer, 1, 1}), {&wallet, &peer}, 100, 50, 0);
  O* release = part(0, p, 0, okobj(0, wallet, p), 1);
  std::vector<unsigned char> stored((size_t)(repeats + 8) * (12 << 20), 1);
  const unsigned char* next = stored.data();
  std::vector<double> t[2];
  for (int r = 0; r < 2 * repeats; r++) {  // in turns, each release on a part of the pool not read before
    Fr frame;
    pool = r & 1 ? next : 0;
    double start = now();
    one1(0, S_ID, release, 0, 1);
    t[r & 1].push_back(now() - start);
    if (pool) next = pool;
    if (next > stored.data() + stored.size() - (96 << 20)) throw Err{"pool exhausted"};
  }
  print("release from the key stream", t[0]);
  print("release from the key stream XOR a pool", t[1]);
  double start = now();
  u64 n = 0, x, sum = 0;
  while (n < 250000)
    if (_rdseed64_step(&x)) n++, sum += x;
  printf("RDSEED: %.1f MB per second\n", 8 * n / (now() - start) / 1e6 + !sum);
  fflush(stdout);
  _exit(0);
} catch (Err& e) {
  printf("FAILED: %s\n", e.e);
  return 1;
}
