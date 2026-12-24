#include <stddef.h>
#include <stdint.h>
#include <string.h>
typedef struct {
  __attribute__((aligned(64))) uint64_t state[25];
  unsigned cpu, rate, at, domain, squeezing;
} fastpq_sha3;
void fastpq_one136(uint64_t *s, const uint8_t *in, size_t count), fastpq_one168(uint64_t *s, const uint8_t *in, size_t count);
static const uint8_t nothing[136];
static void keccak_one(uint64_t s[25]) { fastpq_one136(s, nothing, 1); }
static inline __attribute__((always_inline)) uint64_t word_from(const uint8_t *p) {
  uint64_t w;
  memcpy(&w, p, 8);
  return w;
}
static inline __attribute__((always_inline)) void add_bytes(uint64_t *s, size_t at, const uint8_t *in, size_t n) {
  for (; n > 0 && at % 8; n--, at++)
    s[at / 8] ^= (uint64_t)*in++ << at % 8 * 8;
  for (; n >= 8; n -= 8, at += 8, in += 8)
    s[at / 8] ^= word_from(in);
  for (; n > 0; n--, at++)
    s[at / 8] ^= (uint64_t)*in++ << at % 8 * 8;
}
static inline __attribute__((always_inline)) size_t absorb_at(uint64_t *s, size_t rate, size_t at, const uint8_t *in, size_t length) {
  while (length > 0) {
    size_t n = rate - at;
    if (at == 0 && length >= n && (n == 136 || n == 168)) {
      size_t count = length / n < 12 ? length / n : 12;
      (n == 136 ? fastpq_one136 : fastpq_one168)(s, in, count);
      n *= count;
    } else {
      n = length < n ? length : n;
      add_bytes(s, at, in, n);
      at += n;
      if (at == rate)
        keccak_one(s), at = 0;
    }
    in += n, length -= n;
  }
  return at;
}
static inline __attribute__((always_inline)) size_t squeeze_at(uint64_t *s, size_t rate, size_t at, uint64_t domain, size_t begun, uint8_t *out, size_t length) {
  if (!begun) {
    s[at / 8] ^= domain << at % 8 * 8;
    s[rate / 8 - 1] ^= (uint64_t)1 << 63;
    at = rate;
  }
  while (length > 0) {
    if (at == rate)
      keccak_one(s), at = 0;
    size_t n = rate - at < length ? rate - at : length;
    memcpy(out, (const uint8_t *)s + at, n);
    at += n, out += n, length -= n;
  }
  return at;
}
void fastpq_sha3_absorb(fastpq_sha3 *h, const uint8_t *in, size_t length) {
  size_t at = absorb_at(h->state, h->rate, h->at, in, length);
  h->at = (unsigned)at;
}
void fastpq_sha3_squeeze(fastpq_sha3 *h, uint8_t *out, size_t length) {
  size_t at = squeeze_at(h->state, h->rate, h->at, h->domain, h->squeezing, out, length);
  h->at = (unsigned)at, h->squeezing = 1;
}
