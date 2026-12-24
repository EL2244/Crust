/* The coordinator's hashes for files and links, on the printed permutation: SHA3-512, 64 bytes of SHAKE256, HMAC-SHA3-512. */
static void sponge(uint8_t out[64], uint64_t rate, uint64_t pad, const uint8_t *a, uint64_t n, const uint8_t *b, uint64_t m) {
  uint64_t s[25] = {0}, p = 0;
  for (int k = 0; k < 2; k++, a = b, n = m) while (n) { uint64_t c = p % 8 == 0 && n >= 8 ? 8 : 1, w = a[0];
    if (c == 8) w |= (uint64_t)a[1] << 8 | (uint64_t)a[2] << 16 | (uint64_t)a[3] << 24 | (uint64_t)a[4] << 32 | (uint64_t)a[5] << 40 | (uint64_t)a[6] << 48 | (uint64_t)a[7] << 56;
    s[p / 8] ^= w << 8 * (p % 8); a += c; n -= c; if ((p += c) == rate) { p_keccak_f(s); p = 0; } }
  s[p / 8] ^= pad << 8 * (p % 8); s[rate / 8 - 1] ^= (uint64_t)0x80 << 56; p_keccak_f(s);
  for (int i = 0; i < 64; i++) out[i] = (uint8_t)(s[i / 8] >> 8 * (i % 8));
  for (int i = 0; i < 25; i++) ((volatile uint64_t *)s)[i] = 0;
}
void sha3_512(uint8_t out[64], const uint8_t *a, uint64_t n) { sponge(out, 72, 6, a, n, a, 0); }
void digest(uint8_t out[64], const uint8_t *a, uint64_t n, const uint8_t *b, uint64_t m) { sponge(out, 136, 31, a, n, b, m); }
void hmac(uint8_t out[64], const uint8_t key[64], const uint8_t *a, uint64_t n) {
  uint8_t k[72];
  for (int i = 0; i < 72; i++) k[i] = (uint8_t)((i < 64 ? key[i] : 0) ^ 0x36);
  sponge(out, 72, 6, k, 72, a, n);
  for (int i = 0; i < 72; i++) k[i] ^= 0x36 ^ 0x5c;
  sponge(out, 72, 6, k, 72, out, 64);
  for (int i = 0; i < 72; i++) ((volatile uint8_t *)k)[i] = 0;
}
