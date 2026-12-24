/* Random numbers, and buffers that end (or begin) at a guard page or lie across a multiple of 4 GiB. */
#include <sys/mman.h>
#include <unistd.h>
#include "across.h"

static uint64_t state_ = 0x9e3779b97f4a7c15;
static uint64_t random64(void) {
  state_ ^= state_ << 13, state_ ^= state_ >> 7, state_ ^= state_ << 17;
  return state_ * 0x2545f4914f6cdd1d; /* Marsaglia's xorshift with Vigna's multiplier */
}
static void fill(void *p, size_t n) {
  for (size_t i = 0; i < n; i++)
    ((uint8_t *)p)[i] = (uint8_t)(random64() >> 32);
}

/* Buffer i of a test case: n random bytes, placed before the upper guard page if end is set and after the lower one otherwise.
 * While across is set, a multiple of 4 GiB lies at a random place in the buffer. */
static int across;
static void *guarded(int i, size_t n, int end) {
  static uint8_t *area[32], *multiple[32];
  size_t page = (size_t)sysconf(_SC_PAGESIZE), room = (65536 + page - 1) / page * page;
  if (!area[i]) {
    area[i] = (uint8_t *)mmap(0, room + 2 * page, PROT_NONE, MAP_PRIVATE | MAP_ANON, -1, 0) + page;
    mprotect(area[i], room, PROT_READ | PROT_WRITE);
  }
  uint8_t *p = end ? area[i] + room - n : area[i];
  if (across && (multiple[i] || (multiple[i] = multiple_of_4_gib(room))))
    p = multiple[i] - (end ? n % 64 : 0) - 64 * (random64() % (n / 64 + 1));
  fill(p, n);
  return p;
}
