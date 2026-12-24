// A libFuzzer target for verify.c. An input holds the lengths of key, message and context in two bytes each, then
// these three and the signature. Each field gets a buffer of its exact size.
#define main vectors_main
#include "checked.h"
#include "verify.c"

int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size) {
  if (size < 6) return 0;
  Bytes f[4];
  size_t at = 6;
  for (int i = 0; i < 4; i++) {
    size_t n = i < 3 ? get(data + 2 * i, 2) : size;
    if (n > size - at) n = size - at;
    uint8_t *b = (uint8_t *)malloc(1 + n) + 1;
    memcpy(b, data + at, n);
    f[i] = (Bytes){b, n};
    at += n;
  }
  verify(f[0], f[1], f[2], f[3]);
  for (int i = 0; i < 4; i++) free((void *)(f[i].p - 1));
  return 0;
}
