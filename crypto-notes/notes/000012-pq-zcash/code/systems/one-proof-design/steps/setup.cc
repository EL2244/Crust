// setup circuit shape file.. : the table H0 of the calls that a node makes at setup, and the test that it is not bad.
// Run in a registry's folder. It loads the validator as step.c does, with every use of BLAKE3 (b3, wrapped by the linker)
// repeated call by call, hashes the further files, and repeats the SHAKE128 calls that name the wallet proof's circuit.
#include <algorithm>
#include <cmath>
#include "circuit.h"
extern "C" {
void __real_b3(void *, size_t, const void *, size_t), setup_load(void), setup_call(const uint32_t *, const uint32_t *, uint64_t, uint32_t, uint32_t, uint32_t *);
}
using namespace wallet;
struct Call {
  u32 digest[8], input[4]; // the input by 128 bits of a keyed hash of it
  auto operator<=>(const Call &) const = default;
};
static std::vector<Call> made[2];
static long own, oracle;
static const u32 IV[8] = {0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19};
static void call(const u32 *cv, const u32 *m, u64 t, u32 len, u32 fl, u32 *o) {
  u32 x[16] = {u32(t), u32(t >> 32), len, fl}, y[16], z[16];
  Call e;
  setup_call(cv, m, t, len, fl, y);
  memcpy(x + 8, cv, 32);
  setup_call(IV, x, 0, 64, 64, z);
  setup_call(z, m, 0, 64, 64, z);
  memcpy(e.digest, y, 32), memcpy(e.input, z, 16);
  own += !memcmp(y, cv, 32) || !memcmp(y, m, 32) || !memcmp(y, m + 8, 32);
  oracle += !!(fl & 16); // the oracle's classes are keyed
  made[0].push_back(e);
  memcpy(o, y, 32);
}
static void tree(const u8 *p, size_t n, u64 chunk, bool root, u32 *o) {
  if (n <= 1024) {
    memcpy(o, IV, 32);
    for (size_t i = 0; !i || i < n; i += 64) {
      u32 m[16] = {};
      size_t l = std::min<size_t>(64, n - i);
      memcpy(m, p + i, l);
      call(o, m, chunk, l, !i | (i + 64 >= n) * (2 | root * 8), o);
    }
    return;
  }
  size_t h = 1024;
  while (2 * h < n) h *= 2;
  u32 m[16];
  tree(p, h, chunk, false, m), tree(p + h, n - h, chunk + h / 1024, false, m + 8);
  call(IV, m, 0, 64, 4 | root * 8, o);
}
extern "C" void __wrap_b3(void *out, size_t ol, const void *in, size_t n) {
  std::array<u32, 8> d;
  __real_b3(out, ol, in, n);
#pragma omp critical
  {
    tree((const u8 *)in, n, 0, true, d.data());
    if (memcmp(d.data(), out, 32)) abort();
  }
}
static void sponge(Digest &s, u64 kind, const u64 *w, size_t n) {
  for (size_t o = 0; o < n; o += MESSAGE_LANES) {
    u64 x[25] = {s[0], s[1], s[2], s[3]};
    for (size_t i = 0; i < MESSAGE_LANES && o + i < n; i++) x[4 + i] = w[o + i];
    x[TAG_LANE] = tag(kind, 0, o / MESSAGE_LANES);
    Call e = {{}, {u32(o), u32(kind)}}; // the tag names the call
    u64 y[25];
    memcpy(y, x, 200);
    keccak_f(y);
    for (int i = 0; i < 20; i += 4) own += !memcmp(y, x + i, 32);
    own += !(y[21] | y[22] | y[23] | y[24]);
    memcpy(e.digest, y, 32), memcpy(s.data(), y, 32);
    made[1].push_back(e);
    memcpy(e.digest, y + 21, 32), e.input[2] = 1; // the output capacity, for property (I) of Lemma 7
    made[1].push_back(e);
  }
}
int main(int c, char **v) {
  if (c < 3) return puts("setup circuit shape file.."), 2;
  setup_load();
  for (int i = 3; i < c; i++) {
    auto w = read_words(v[i]);
    u8 d[32];
    __wrap_b3(d, 32, w.data(), 8 * w.size());
  }
  auto file = read_words(v[1]);
  Circuit k(Shape::parse(v[2]), file);
  const Format &f = k.format;
  u64 options = 4 + 32 * f.salt_words() + 512 * (f.mode / 4 % 2) + 1024 * f.extra_words;
  u64 shape[16] = {0x4c4e, u64(f.block_bits), u64(f.queries), u64(f.depth), u64(f.root_bits), u64(f.seeds), u64(f.agreement), u64(f.point_grind),
                   u64(std::max(4, f.margin)), file.size(), 24, f.id, options, f.network, f.branch, f.chain_id};
  u64 lengths[2] = {file.size(), k.expanded.size()};
  Digest s{};
  sponge(s, SHAPE, shape, 16), sponge(s, CIRCUIT, file.data(), file.size()), sponge(s, EXPANDED, k.expanded.data(), k.expanded.size());
  sponge(s, LENGTHS, lengths, f.network ? 2 : 0);
  if (s != k.digest) return puts("the circuit's digest differs"), 1;
  double total = 0;
  for (int i = 0; i < 2; i++) {
    auto &t = made[i];
    size_t calls = t.size() >> i, clash = 0, hit = 0;
    std::sort(t.begin(), t.end());
    t.erase(std::unique(t.begin(), t.end()), t.end());
    for (size_t j = 0; j < t.size(); j++) {
      static const u32 zero[8] = {};
      clash += j && !memcmp(t[j].digest, t[j - 1].digest, 32);
      hit += !memcmp(t[j].digest, zero, 32) || !memcmp(t[j].digest, IV, 32);
    }
    total += t.size() >> i;
    printf("%s: %zu calls, %zu distinct; shared digests %zu, digests zero or the IV %zu\n", i ? "SHAKE128" : "BLAKE3", calls, t.size() >> i, clash, hit);
  }
  printf("digests equal to a window of their own input, or zero capacities: %ld; calls in a class of the oracle: %ld\n", own, oracle);
  printf("H0 has 2^%.2f entries\n", log2(total));
}
