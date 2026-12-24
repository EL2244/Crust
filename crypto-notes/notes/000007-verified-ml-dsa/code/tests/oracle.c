/* Hands each call of SHAKE in a build of rig.py to the test, if it has set a hook. frame: a word, pointer and length of each part, pointer and length of the output. */
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
static void (*hook)(int, uint8_t *, uint64_t, const uint8_t *, uint64_t);
void lib_hook(void (*f)(int, uint8_t *, uint64_t, const uint8_t *, uint64_t)) { hook = f; }
int oracle(int shake128, int parts, const uint64_t *frame) {
  if (!hook) return 0;
  uint64_t n = 0;
  for (int k = 0; k < parts; k++) n += frame[2 + 2 * k];
  uint8_t *in = malloc(n + 1), *p = in;
  for (int k = 0; k < parts; k++) { memcpy(p, (const void *)frame[1 + 2 * k], frame[2 + 2 * k]); p += frame[2 + 2 * k]; }
  hook(shake128, (uint8_t *)frame[1 + 2 * parts], frame[2 + 2 * parts], in, n);
  free(in);
  return 1;
}
