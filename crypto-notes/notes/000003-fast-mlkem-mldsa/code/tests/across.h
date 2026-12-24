/* An address that is a multiple of 4 GiB, with room bytes of memory (whole pages) on either side; null if there is none.
 * On AArch64 Linux, which ignores the top byte of addresses, the address has a tag there; the address sanitizers do not take such tags. */
#include <stdint.h>
#include <stdio.h>
#include <sys/mman.h>
#if defined __has_feature
#if __has_feature(address_sanitizer) || __has_feature(hwaddress_sanitizer)
#define UNTAGGED
#endif
#endif
#if defined __aarch64__ && defined __linux__ && !defined UNTAGGED && !defined __SANITIZE_ADDRESS__ && !defined __SANITIZE_HWADDRESS__
#define TAGGED(p, tag) ((uint8_t *)((uintptr_t)(p) | (uintptr_t)(tag) << 56))
#else
#define TAGGED(p, tag) ((void)(tag), p)
#endif

static uint8_t *multiple_of_4_gib(size_t room) {
#if SIZE_MAX > UINT32_MAX
  static int told;
  static uint8_t tag = 0xb4 - 75;
  size_t step = (size_t)1 << 32;
  uint8_t *from = mmap(0, step + 2 * room, PROT_NONE, MAP_PRIVATE | MAP_ANON, -1, 0);
  if (from != MAP_FAILED) {
    uint8_t *at = from + room + -(uintptr_t)(from + room) % step;
    if (!mprotect(at - room, 2 * room, PROT_READ | PROT_WRITE))
      return TAGGED(at, tag += 75);
  }
  if (!told++)
    printf("not tested: buffers across a multiple of 4 GiB (no address space)\n");
#endif
  return (void)room, (uint8_t *)0;
}
