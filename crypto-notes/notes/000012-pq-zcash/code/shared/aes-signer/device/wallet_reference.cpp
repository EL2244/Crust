// wallet_reference NET PARAMETERS.. : reads lines "seed message noise bid word" in hex and prints "key signature valid" from the reference signer of the suite on the include path.
// With -DHIDDEN=file the signature is made under a commitment derived from word, by the code for the outer bytes in that file, for the relation -DREL.
#ifdef HIDDEN
#define main outer_test
#include HIDDEN
#undef main
#else
#include "relation.h"
#endif
static void unhex(const char *s, void *p) { for (int i = 0; i < 32; i++) sscanf(s + 2 * i, "%2hhx", (u8 *)p + i); }
static void hex(const void *p, size_t n) { for (size_t i = 0; i < n; i++) printf("%02x", ((const u8 *)p)[i]); }
int main(int c, char **v) {
  fields(); Rel S = relS(); Par P{}; D net; unhex(v[1], &net);
  for (int i = 2; i < c; i++) (&P.fmt)[i - 2] = atoi(v[i]);
#ifdef HIDDEN
  Hid H(REL(), P, net);
#else
  P.init(S); D gid = P.gid(S, net);
#endif
  char t[5][65];
  while (scanf("%64s %64s %64s %64s %64s", t[0], t[1], t[2], t[3], t[4]) == 5) {
    D in[5], z, zc, key; u8 pk[32]; Bytes sig; for (int i = 0; i < 5; i++) unhex(t[i], in + i);
    keygen(S, in[0], net, 0, z, zc, pk); for (int i = 0; i < 4; i++) key.w[i] = pack(pk + 8 * i);
#ifdef HIDDEN
    vector<K> u, w; D word; H.sign(in[0], 0, in[3], in[1], in[4], D{}, D{}, in[2], u, w, word, sig); bool ok = H.check(in[1], u, w, word, sig);
#else
    sign(S, P, gid, in[3], zc, (u8 *)&z, pk, (u8 *)&in[1], in[4], in[2], sig); bool ok = verify(S, P, gid, key.w, (u8 *)&in[1], sig);
#endif
    hex(&key, 32); printf(" "); hex(&sig[0], sig.size()); printf(" %d\n", ok);
  }
}
