/* The squarings of bench/ablations/verification for the programs here. With -DRECORD each place of a rare carry is recorded. */
#include <stdint.h>
#ifdef RECORD
uint64_t places[64][3];
int count;
#define RARE(x, c, w) (places[count][0] = (x), places[count][1] = (c), places[count++][2] = (w))
#endif
#include "squarings384.h"
#define V uint64_t
#define LO(s, a, b) (s + ((a) * (b) & 0xfffffffffffff))
#define HI(s, a, b) (s + (uint64_t)((u128)((a) & 0xfffffffffffff) * ((b) & 0xfffffffffffff) >> 52))
#define NAME(f) f
#define HEAD static
#include "squarings521.h"

void branch384(uint64_t (*x)[6]) { squarings384(x, 1, BRANCH, 1); }
void lossy384(uint64_t (*x)[6]) { squarings384(x, 1, LOSSY, 1); }
void lossy521(uint64_t *x) { ten(x, 1); }
void pair384(uint64_t (*x)[6], long n) { squarings384(x, 2, LOSSY, n); }
