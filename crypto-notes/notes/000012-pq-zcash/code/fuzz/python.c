// The loop for functions in Python, which python.py loads. Python counts its own branches in the table.
#include <stddef.h>
#include <stdint.h>

enum { SLOTS = 1 << 16 };
void __sanitizer_cov_8bit_counters_init(uint8_t *, uint8_t *);
void __sanitizer_cov_pcs_init(const uintptr_t *, const uintptr_t *);
uint8_t branches[SLOTS];
static uintptr_t places[2 * SLOTS];

__attribute__((constructor)) static void table(void) {
    for (size_t i = 0; i < SLOTS; i++) places[2 * i] = (1 << 20) + i;
    __sanitizer_cov_8bit_counters_init(branches, branches + SLOTS);
    __sanitizer_cov_pcs_init(places, places + 2 * SLOTS);
}

void feed(const unsigned char *input, size_t length, void (*again)(const unsigned char *, size_t)) {}
