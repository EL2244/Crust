// print_hashes.cc: prints the hidden layers' hash on test strings, for check_hashes.py.
// A line is: rounds, form (0 chained blocks, 1 framed sponge, 2 a tree node by the eight-way code), length, tag, digest.
// Byte i of a string is 7 i + 3.
#include "base.h"

static void line(int rounds, int form, int len, u64 tag, const void *digest) {
  printf("%d %d %d %016lx ", rounds, form, len, tag);
  for (int i = 0; i < 32; i++) printf("%02x", ((const u8 *)digest)[i]);
  puts("");
}

int main() {
  vector<u8> m(2048);
  for (size_t i = 0; i < m.size(); i++) m[i] = 7 * i + 3;
  for (int rounds : {12, 24}) {
    for (int form : {0, 1})
      for (int len : {1, 32, 159, 160, 161, 288, 289, 327, 328, 1302}) {
        Spm mode(form);
        u64 tag = ktag(1, 4, 0, len);
        line(rounds, form, len, tag, khash(&m[0], len, rounds, tag).data());
      }
    Z a[25] = {};
    u64 tag = ktag(0, 3, 2, 77), out[4];
    kabs(a, &m[0], 0, TL);
    a[TL] = _mm512_set1_epi64(tag);
    kx_b(a + 4, a, RC + 24 - rounds, a + TL);
    for (int i = 0; i < 4; i++) out[i] = a[i][5];
    line(rounds, 2, 160, tag, out);
  }
}
