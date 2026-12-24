/* ML-KEM against the NIST and Wycheproof vectors, with encoded and with prepared keys. */
#include "vectors.h"
#define SAME(p, f) !memcmp(p, f.b, f.n)

#define SET(N)                                                                                                        \
  static int set##N(unsigned cpu, field *f) {                                                                         \
    enum { EK = FASTPQ_MLKEM##N##_EK, DK = FASTPQ_MLKEM##N##_DK, CT = FASTPQ_MLKEM##N##_CT };                         \
    static fastpq_mlkem##N##_ek pe;                                                                                   \
    static fastpq_mlkem##N##_dk pd;                                                                                   \
    uint8_t ek[EK], dk[DK], ct[CT], key[32], ek2[EK], ct2[CT], key2[32], m[32] = {0};                                 \
    const char *kind = f[0].text + 4;                                                                                 \
    int ok = f[2].text[0] == '1';                                                                                     \
    if (!strcmp(kind, "keygen")) {                                                                                    \
      fastpq_mlkem##N##_keygen(cpu, ek, dk, f[2].b);                                                                  \
      fastpq_mlkem##N##_keygen_prepared(cpu, ek2, &pd, f[2].b);                                                       \
      fastpq_mlkem##N##_encaps(cpu, ct, key, ek, m);                                                                  \
      fastpq_mlkem##N##_decaps_prepared(key2, ct, &pd);                                                               \
      return SAME(ek, f[3]) && SAME(ek2, f[3]) && SAME(dk, f[4]) && !memcmp(key, key2, 32);                           \
    }                                                                                                                 \
    if (!strcmp(kind, "encaps") || !strcmp(kind, "check-ek")) {                                                       \
      int full = kind[0] == 'e';                                                                                      \
      if (f[3].n != EK || (full && f[4].n != 32))                                                                     \
        return !ok;                                                                                                   \
      int a = fastpq_mlkem##N##_encaps(cpu, ct, key, f[3].b, full ? f[4].b : m), b = fastpq_mlkem##N##_prepare_ek(cpu, &pe, f[3].b); \
      if (a != ok || b != ok || !ok)                                                                                  \
        return a == ok && b == ok;                                                                                    \
      fastpq_mlkem##N##_encaps_prepared(ct2, key2, &pe, full ? f[4].b : m);                                           \
      return !memcmp(ct, ct2, CT) && !memcmp(key, key2, 32) && (!full || (SAME(ct, f[5]) && SAME(key, f[6])));        \
    }                                                                                                                 \
    if (!strcmp(kind, "decaps-seed")) {                                                                               \
      if (f[3].n != 64 || f[5].n != CT)                                                                               \
        return !ok;                                                                                                   \
      fastpq_mlkem##N##_keygen(cpu, ek, dk, f[3].b);                                                                  \
      fastpq_mlkem##N##_keygen_prepared(cpu, ek2, &pd, f[3].b);                                                       \
      fastpq_mlkem##N##_decaps_prepared(key2, f[5].b, &pd);                                                           \
      return ok && fastpq_mlkem##N##_decaps(cpu, key, f[5].b, dk) && SAME(ek, f[4]) && SAME(key, f[6]) && SAME(key2, f[6]); \
    }                                                                                                                 \
    int full = kind[0] == 'd';                                                                                        \
    if (f[3].n != DK || (full && f[4].n != CT))                                                                       \
      return !ok;                                                                                                     \
    memset(ct, 0, CT);                                                                                                \
    int a = fastpq_mlkem##N##_decaps(cpu, key, full ? f[4].b : ct, f[3].b), b = fastpq_mlkem##N##_prepare_dk(cpu, &pd, f[3].b); \
    if (a != ok || b != ok || !ok)                                                                                    \
      return a == ok && b == ok;                                                                                      \
    fastpq_mlkem##N##_decaps_prepared(key2, full ? f[4].b : ct, &pd);                                                 \
    return !memcmp(key, key2, 32) && (!full || SAME(key, f[5]));                                                      \
  }
SET(512)
SET(768)
SET(1024)

static int each(unsigned cpu, field *f, int n) {
  int set = atoi(f[1].text);
  return n >= 4 && (set == 512 ? set512 : set == 768 ? set768 : set1024)(cpu, f);
}

int main(int count, char **words) {
  return run_files(count > 1 ? words[1] : "../vectors", (const char *[]){"acvp_kem.txt", "wycheproof_kem.txt", "edge_kem.txt", 0}, each);
}
