// One build of the Poseidon variant's signer, with a planted fault chosen by -DBUILD=0..4.
// "signer_build FILE" signs 300 messages under one seed with rnd = 0 and writes the signatures.
// "signer_build FILE1 FILE2" looks for one mask that met two challenges, and recovers s1 from it.
// -DNOBD leaves the firmware digest bd out of the mask seed.
#include <algorithm>
#include <cstdint>
#ifndef BUILD
#define BUILD 0
#endif

// 0 and 1: honest (the script compiles them with different flags). 2: all signs inverted.
// 3: positions reversed. 4: one sign inverted, except on the self-test's message.
static void fault(int8_t* c, bool test_vector) {
  if (BUILD == 2)
    for (int i = 0; i < 256; i++) c[i] = -c[i];
  if (BUILD == 3) std::reverse(c, c + 256);
  if (BUILD == 4 && !test_vector) {
    int8_t* first = std::find_if(c, c + 256, [](int8_t x) { return x != 0; });
    *first = -*first;
  }
}
#define SIGN_FAULT(c, m) fault(c, m == F1)
#include "driver.h"
using namespace ml;

const int MESSAGES = 300;
static Sig sig[2][MESSAGES];

static bool load(Sig* s, const char* name) {
  FILE* f = fopen(name, "rb");
  bool ok = f && fread(s, sizeof(Sig), MESSAGES, f) == MESSAGES;
  if (f) fclose(f);
  return ok;
}

// The mask y = z - c s1. The test knows the key, so it can tell whether two masks are equal.
static void mask(i32 y[][256], const Sig& s, const Key& k) {
  i32 cs[256];
  for (int r = 0; r < LL; r++) {
    cmul(cs, s.c, k.s1[r]);
    for (int j = 0; j < 256; j++) y[r][j] = s.z[r][j] - cs[j];
  }
}

// The attacker's side: if c - c' = d X^k, then z - z' = d X^k s1, so s1 can be read off.
static bool recovers(const Sig& a, const Sig& b, const Key& k) {
  int at = -1, differ = 0;
  for (int i = 0; i < 256; i++)
    if (a.c[i] != b.c[i]) at = i, differ++;
  if (differ != 1) return false;
  int d = a.c[at] - b.c[at];
  for (int r = 0; r < LL; r++)
    for (int j = 0; j < 256; j++) {
      int i = (j + at) & 255, sign = j + at < 256 ? 1 : -1;
      if (sign * (a.z[r][i] - b.z[r][i]) != d * k.s1[r][j]) return false;
    }
  return true;
}

int main(int argc, char** argv) {
  if (argc != 2 && argc != 3) return fputs("usage: signer_build FILE | signer_build FILE1 FILE2\n", stderr), 2;
  posinit();
  static au::Dev device;
  u8 seed[32] = {7}, rnd[32] = {};
  au::devkey(device, seed, 0);
  if (argc == 2) {
    for (int i = 0; i < MESSAGES; i++)
      if (!au::devsign(sig[0][i], device, hashF("message", i), fu(5), rnd)) {
        printf("build %d fails the self-test and does not sign\n", BUILD);
        return 0;
      }
    FILE* f = fopen(argv[1], "wb");
    if (!f || fwrite(sig[0], sizeof(Sig), MESSAGES, f) != MESSAGES || fclose(f)) return perror(argv[1]), 1;
    printf("build %d passes the self-test and signs %d messages\n", BUILD, MESSAGES);
    return 0;
  }
  if (!load(sig[0], argv[1]) || !load(sig[1], argv[2])) return 1;
  int same_mask = 0, two_challenges = 0, keys = 0;
  for (int i = 0; i < MESSAGES; i++) {
    static i32 y[2][LL][256];
    for (int b = 0; b < 2; b++) mask(y[b], sig[b][i], device.k);
    if (memcmp(y[0], y[1], sizeof y[0])) continue;
    same_mask++;
    if (!memcmp(sig[0][i].c, sig[1][i].c, 256)) continue;
    two_challenges++;
    keys += recovers(sig[0][i], sig[1][i], device.k);
  }
  printf("%s, %s: same mask on %d of %d messages, with two challenges on %d, s1 recovered from %d\n",
         argv[1], argv[2], same_mask, MESSAGES, two_challenges, keys);
}
