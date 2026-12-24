/* The Keccak routines of s2n-bignum as operations for solo: 100 calls each, as in kernels.c. */
#include <stdint.h>
#include <string.h>

typedef uint64_t u64;
static u64 __attribute__((aligned(64))) rc[24], states[100];

#define TIME(name, ...)                                                     \
    void sha3_##name(u64 *, ...);                                           \
    static void name(void) {                                                \
        for (int i = 0; i < 100; i++) sha3_##name(states, rc, ##__VA_ARGS__); \
    }
#define ROW(name, sha3) {#name "/100", name, sha3},

#ifdef __x86_64__
static const u64 __attribute__((aligned(64)))
RHO8[4] = {0x0605040302010007, 0x0e0d0c0b0a09080f, 0x1615141312111017, 0x1e1d1c1b1a19181f},
RHO56[4] = {0x0007060504030201, 0x080f0e0d0c0b0a09, 0x1017161514131211, 0x181f1e1d1c1b1a19};
TIME(keccak_f1600) TIME(keccak4_f1600) TIME(keccak4_f1600_alt, RHO8, RHO56)
#define LIST ROW(keccak_f1600, 0) ROW(keccak4_f1600, 0) ROW(keccak4_f1600_alt, 0)
static int has_sha3(void) { return 0; }
#else
#include <sys/auxv.h>
TIME(keccak_f1600) TIME(keccak_f1600_alt) TIME(keccak_f1600_alt2) TIME(keccak2_f1600) TIME(keccak2_f1600_alt)
TIME(keccak4_f1600) TIME(keccak4_f1600_alt) TIME(keccak4_f1600_alt2)
#define LIST ROW(keccak_f1600, 0) ROW(keccak_f1600_alt, 1) ROW(keccak_f1600_alt2, 0) ROW(keccak2_f1600, 1) \
    ROW(keccak2_f1600_alt, 1) ROW(keccak4_f1600, 1) ROW(keccak4_f1600_alt, 0) ROW(keccak4_f1600_alt2, 1)
static int has_sha3(void) { return !!(getauxval(AT_HWCAP) & HWCAP_SHA3); }
#endif

static const struct op {
    const char *name;
    void (*run)(void);
    int sha3; /* needs the SHA-3 instructions */
} ALL[] = {LIST};
static const struct op *chosen[sizeof ALL / sizeof *ALL];
static int count;

void kb_setup(void) {
    /* FIPS 202, Algorithms 5 and 6. */
    for (int i = 0, r = 1; i < 24 * 7; i++, r = r << 1 ^ (r & 0x80 ? 0x171 : 0)) rc[i / 7] |= (u64)(r & 1) << ((1 << i % 7) - 1);
    for (unsigned i = 0; i < sizeof ALL / sizeof *ALL; i++)
        if (!ALL[i].sha3 || has_sha3()) chosen[count++] = ALL + i;
}
int kb_n(void) { return count; }
const char *kb_name(int i) { return chosen[i]->name; }
void kb_op(int i) { chosen[i]->run(); }
