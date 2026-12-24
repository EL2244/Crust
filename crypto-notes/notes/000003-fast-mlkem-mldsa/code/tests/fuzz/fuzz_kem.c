/* ML-KEM with changed keys and ciphertexts. Because the implicit rejection hides the decryption of a wrong ciphertext, the
 * ciphertext is made for the changed key. Adding a constant to every second coefficient of an encoded polynomial adds a multiple
 * of 1 or X to t, moving the decryption noise to the values where a message bit flips. */
#define CORPUS "tests/fuzz/kem.txt"
#include "fuzz.h"
enum { Q = 3329 };

/* FIPS 203, Algorithms 9 and 10, the latter for back = 1 */
static int zeta[128];
static void ntt(int *f, int back) {
  for (int step = 0, m = back ? 128 : 0; step < 7; step++)
    for (int n = back ? 2 << step : 128 >> step, start = 0; start < 256; start += 2 * n)
      for (int z = zeta[back ? --m : ++m], j = start; j < start + n; j++) {
        int a = f[j], b = back ? f[j + n] : z * f[j + n] % Q;
        f[j] = (a + b) % Q, f[j + n] = back ? (b - a + Q) * z % Q : (a - b + Q) % Q;
      }
}

/* Which of the four values next to a change of the message bit occur in decryption (Algorithm 15) */
static unsigned edges(const uint8_t *dk, const uint8_t *ct, int k, int du, int dv) {
  int u[256], w[256] = {0};
  unsigned found = 0;
  if (!zeta[0])
    for (int i = 0, z = 1; i < 128; i++, z = z * 17 % Q)
      zeta[(i * 0x0202020202ull & 0x010884422010ull) % 1023 / 2] = z; /* bit reversal, as in Anderson's Bit Twiddling Hacks */
  for (int i = 0; i < k; i++) {
    for (int j = 0; j < 256; j++)
      u[j] = (get(ct, 256 * i + j, du) * Q + (1 << (du - 1))) >> du;
    ntt(u, 0);
    for (int j = 0; j < 256; j += 2) {
      int a = get(dk, 256 * i + j, 12) % Q, b = get(dk, 256 * i + j + 1, 12) % Q, gamma = j & 2 ? Q - zeta[64 + j / 4] : zeta[64 + j / 4];
      w[j] = (w[j] + a * u[j] + b * u[j + 1] % Q * gamma) % Q, w[j + 1] = (w[j + 1] + a * u[j + 1] + b * u[j]) % Q;
    }
  }
  ntt(w, 1);
  for (int j = 0; j < 256; j++) {
    int x = (((get(ct + 32 * du * k, j, dv) * Q + (1 << (dv - 1))) >> dv) + Q - w[j] * 3303 % Q) % Q;
    found |= (x == 832) | (x == 833) << 1 | (x == 2496) << 2 | (x == 2497) << 3;
  }
  return found;
}

#define KEM(N, K, DU, DV)                                                                                               \
  static void kem##N(void) {                                                                                            \
    enum { EK = FASTPQ_MLKEM##N##_EK, DK = FASTPQ_MLKEM##N##_DK, CT = FASTPQ_MLKEM##N##_CT };                           \
    static const part of_dk[] = {{0, 256 * K, 12, {0, Q / 2, Q, 4095}, 0}, {384 * K, 256 * K, 12, {0, Q / 2, Q, 4095}, 0}, \
                                 {384 * K, 256 * K, 12, {250, 300, 350, 400}, Q}, {768 * K, 96, 8, {0, 1, 128, 255}, 0}}; \
    static const part of_ct[] = {{0, 256 * K, DU, {0, 1, 1 << (DU - 1), (1 << DU) - 1}, 0},                             \
                                 {32 * DU * K, 256, DV, {0, 1, 1 << (DV - 1), (1 << DV) - 1}, 0}};                      \
    static fastpq_mlkem##N##_ek reduced;                                                                                \
    uint8_t seed[64], m[32], dk[DK], ek[EK], ct[CT], key[32], want[32], *a, *b, *h = dk + DK - 64;                      \
    fastpq_mlkem##N##_ek *pe;                                                                                           \
    fastpq_mlkem##N##_dk *pd;                                                                                           \
    text(seed, 64), text(m, 32), KEM_KEYGEN(N, ek, dk, seed), result(1, ek, EK, dk, DK);                                \
    EACH {                                                                                                              \
      fastpq_mlkem##N##_keygen(cpu, a = OUT(0, EK), b = OUT(1, DK), IN(2, seed, 64));                                   \
      CHECK(!memcmp(a, ek, EK) && !memcmp(b, dk, DK));                                                                  \
    }                                                                                                                   \
    int changed = change(dk, of_dk, 4, 0);                                                                              \
    memcpy(ek, dk + 384 * K, EK);                                                                                       \
    if (number(1) % 4)                                                                                                  \
      hash(SHA3_256, h, 32, ek, EK, 0, 0);                                                                              \
    int ok = KEM_ENCAPS(N, ct, key, ek, m);                                                                             \
    EACH {                                                                                                              \
      GIVES(fastpq_mlkem##N##_encaps(cpu, a = OUT(0, CT), b = OUT(1, 32), IN(2, ek, EK), IN(3, m, 32)), ok, a, ct, CT); \
      CHECK(WROTE(ok, b, key, 32));                                                                                     \
      PREPARES(fastpq_mlkem##N##_prepare_ek(cpu, KEY(4, pe), IN(5, ek, EK)), ok, 4);                                    \
      GIVES(fastpq_mlkem##N##_encaps_prepared(a = OUT(6, CT), b = OUT(7, 32), pe, IN(8, m, 32)), ok, a, ct, CT);        \
      CHECK(WROTE(ok, b, key, 32));                                                                                     \
    }                                                                                                                   \
    if (!ok) { /* decapsulation does not check t: encapsulate with the reduced key and the hash that dk holds */        \
      for (size_t i = 0; i < 256 * K; i++)                                                                              \
        set(ek, i, 12, get(ek, i, 12) % Q);                                                                             \
      CHECK(fastpq_mlkem##N##_prepare_ek(0, &reduced, ek));                                                             \
      hash(SHA3_256, want, 32, ek, EK, 0, 0);                                                                           \
      CHECK(!memcmp(reduced.bytes + 32, want, 32));                                                                     \
      memcpy(reduced.bytes + 32, h, 32), fastpq_mlkem##N##_encaps_prepared(ct, key, &reduced, m);                       \
    }                                                                                                                   \
    change(ct, of_ct, 2, 1);                                                                                            \
    int valid = KEM_DECAPS(N, want, ct, dk);                                                                            \
    EACH {                                                                                                              \
      GIVES(fastpq_mlkem##N##_decaps(cpu, a = OUT(0, 32), IN(1, ct, CT), IN(2, dk, DK)), valid, a, want, 32);           \
      PREPARES(fastpq_mlkem##N##_prepare_dk(cpu, KEY(3, pd), IN(4, dk, DK)), valid, 3);                                 \
      GIVES(fastpq_mlkem##N##_decaps_prepared(a = OUT(5, 32), IN(6, ct, CT), pd), valid, a, want, 32);                  \
      if (changed)                                                                                                      \
        continue;                                                                                                       \
      fastpq_mlkem##N##_keygen_prepared(cpu, b = OUT(7, EK), KEY(8, pd), IN(9, seed, 64)), input_from_now(8);           \
      GIVES(fastpq_mlkem##N##_decaps_prepared(a = OUT(10, 32), IN(11, ct, CT), pd), 1, a, want, 32);                    \
      CHECK(!memcmp(b, ek, EK));                                                                                        \
    }                                                                                                                   \
    int same = valid && !memcmp(key, want, 32);                                                                         \
    made[changes++] = OTHER + (same ? edges(dk, ct, K, DU, DV) : 0);                                                    \
    outcome(K - 2, (unsigned)(4 * ok + 2 * valid + same));                                                              \
  }
KEM(512, 2, 10, 4) KEM(768, 3, 10, 4) KEM(1024, 4, 11, 5)

static void run(void) { (void (*[])(void)){kem512, kem768, kem1024}[number(1) % 3](); }
