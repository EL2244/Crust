#include <stddef.h>
#include <stdint.h>
#include <string.h>
void fastpq_keccak_one136(uint64_t *s, const uint8_t *in, size_t count);
static inline __attribute__((always_inline)) uint64_t word_from(const uint8_t *p) {
  uint64_t w;
  memcpy(&w, p, 8);
  return w;
}
static inline __attribute__((always_inline)) void pad(uint8_t block[136], const uint8_t *end, size_t length, uint8_t domain) {
  size_t left = length % 136;
  memcpy(block, end - left, left);
  memset(block + left, 0, 136 - left);
  block[left] = domain;
  block[135] |= 0x80;
}
static inline __attribute__((always_inline)) void add_bytes(uint64_t *s, size_t at, const uint8_t *in, size_t n) {
  for (; n > 0 && at % 8; n--, at++)
    s[at / 8] ^= (uint64_t)*in++ << at % 8 * 8;
  for (; n >= 8; n -= 8, at += 8, in += 8)
    s[at / 8] ^= word_from(in);
  for (; n > 0; n--, at++)
    s[at / 8] ^= (uint64_t)*in++ << at % 8 * 8;
}
static void spread(int8_t c[256], const uint16_t *offsets, size_t tau) {
  memset(c, 0, 256);
  for (size_t n = 0; n < tau; n++)
    c[-offsets[n] & 255] = offsets[n] > 256 ? -1 : 1;
}
static inline __attribute__((always_inline)) void short_state(uint64_t state[25], const uint8_t *bytes, size_t length) {
  uint8_t block[136];
  pad(block, bytes + length, length, 0x1f);
  for (int i = 0; i < 25; i++)
    state[i] = i < 17 ? word_from(block + 8 * i) : 0;
}
static void absorb(uint64_t state[25], const uint8_t *in, size_t blocks) {
  for (size_t n; blocks; blocks -= n, in += 136 * n)
    fastpq_keccak_one136(state, in, n = blocks < 12 ? blocks : 12);
}
static void message_state(uint64_t state[25], const uint8_t *tr, int domain, const uint8_t *context, size_t context_length,
                                     const uint8_t *text, size_t length) {
  uint8_t head[136 * 3];
  size_t n = 66 + context_length, part = 135 - (n + 135) % 136, left = length;
  if (!length)
    text = head;
  memcpy(head, tr, 64);
  head[64] = (uint8_t)domain, head[65] = (uint8_t)context_length;
  if (context_length)
    memcpy(head + 66, context, context_length);
  part = left < part ? left : part;
  if (part)
    memcpy(head + n, text, part);
  n += part, left -= part;
  if (n < 136) {
    short_state(state, head, n);
    return;
  }
  uint8_t last[136];
  memset(state, 0, 200);
  fastpq_keccak_one136(state, head, n / 136);
  absorb(state, text + part, left / 136);
  if (n % 136)
    pad(last, head + n, n, 0x1f);
  else
    pad(last, text + length, left, 0x1f);
  add_bytes(state, 0, last, 136);
}
static void pack_hints(uint8_t *y, const uint8_t *bits, size_t k, size_t omega) {
  size_t n = 0;
  memset(y, 0, omega);
  for (size_t i = 0; i < k; i++) {
    for (size_t at = 0; at < 256; at += 64)
      for (uint64_t word = word_from(bits + 32 * i + at / 8); word; word &= word - 1)
        y[n++] = (uint8_t)(at + (size_t)__builtin_ctzll(word));
    y[omega + i] = (uint8_t)n;
  }
}
static int unpack_hints(uint8_t *bits, const uint8_t *y, size_t k, size_t omega) {
  size_t n = 0;
  memset(bits, 0, 32 * k);
  for (size_t i = 0; i < k; i++) {
    if (y[omega + i] < n || y[omega + i] > omega)
      return 0;
    for (size_t first = n; n < y[omega + i]; n++) {
      if (n > first && y[n - 1] >= y[n])
        return 0;
      bits[32 * i + y[n] / 8] |= (uint8_t)(1 << y[n] % 8);
    }
  }
  for (; n < omega; n++)
    if (y[n])
      return 0;
  return 1;
}
