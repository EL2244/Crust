/* The routines of the crate as operations for solo, called through their symbols at n = 976.
 * An operation is what one FrodoKEM-976 operation asks of the routine, or a count of calls that its name gives. */
#include <stdint.h>
#include <string.h>

#define ALIGNED __attribute__((aligned(64)))
typedef uint64_t u64;
typedef uint8_t u8;
enum { N = 976, STREAM = 116, RATE = 136, BLOCKS = 12 };

static const u64 ALIGNED RC[24] = {
    0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000, 0x000000000000808b,
    0x0000000080000001, 0x8000000080008081, 0x8000000000008009, 0x000000000000008a, 0x0000000000000088,
    0x0000000080008009, 0x000000008000000a, 0x000000008000808b, 0x800000000000008b, 0x8000000000008089,
    0x8000000000008003, 0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
    0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008};
static const uint16_t CDF[12] = {5638, 15915, 23689, 28571, 31116, 32217, 32613, 32731, 32760, 32766, 32767, 32767};
static u8 ALIGNED out[16 * N], s[16 * N], rk[176], stream[STREAM * RATE], input[STREAM * RATE];
static u8 ALIGNED scratch[32 * N + 31000], rows[24 * 2112];
static u64 ALIGNED states[100];

#define F(name) fastfrodo_frodo_##name
#define K(name) fastfrodo_sha3_keccak##name
#define HUNDRED(call) for (int i = 0; i < 100; i++) call

#ifdef __x86_64__
enum { STRIDE = 2112 };
static u64 ALIGNED table[136], counts[80];

/* name/0 is the product alone. In name/116 the interleaved Keccak squeezes 116 blocks. */
#define AES(name)                                                                        \
    void F(name)(u8 *, const u8 *, const u8 *, u8 *, u8 *, u64);                         \
    static void name##_0(void) { F(name)(out, s, rk, stream, scratch, N | (u64)RATE << 32); } \
    static void name##_116(void) { F(name)(out, s, rk, stream, scratch, N | STREAM << 16 | (u64)RATE << 32); }
#define EACH_AES(M) M(aes_as_vnni) M(aes_sa_vnni) M(aes_as_wino) M(aes_sa_wino) M(aes_as_vl) M(aes_sa_vl) \
    M(aes_as_vaes) M(aes_sa_vaes) M(aes_as_aesni) M(aes_sa_aesni)
EACH_AES(AES)

/* All 976 rows: 12 blocks each. */
#define SHAKE(name, lanes)                                          \
    void F(name)(u8 *, const u8 *, const u64 *, u64, u64, u64);     \
    static void name(void) {                                        \
        for (int i = 0; i < N; i += lanes) F(name)(rows, rk, RC, i, BLOCKS, STRIDE); \
    }
SHAKE(shake_rows8, 8) SHAKE(shake_rows4_vl, 4) SHAKE(shake_rows4_avx2, 4)

/* All 976 rows, from the same stored ones. */
#define ROWS(v, count)                                                                   \
    void F(rows_as_##v)(u8 *, const u8 *, const u8 *, u64, u64, u64);                    \
    void F(rows_sa_##v)(u8 *, const u8 *, const u8 *, u64, u64);                         \
    static void rows_as_##v(void) {                                                      \
        for (int i = 0; i < N; i += count) F(rows_as_##v)(out + 16 * i, s, rows, N, STRIDE, count); \
    }                                                                                    \
    static void rows_sa_##v(void) {                                                      \
        for (int i = 0; i < N; i += count) F(rows_sa_##v)(out, s + 2 * i, rows, N, STRIDE); \
    }
ROWS(vnni, 8) ROWS(vl, 8) ROWS(avx2, 4)

/* 116 blocks. */
void F(sponge2)(u64 *, const u64 *, const u8 *, u8 *, u64, u64);
static void sponge2_both(void) { F(sponge2)(states, table, input, stream, STREAM, RATE | RATE << 16); }
static void sponge2_absorb(void) { F(sponge2)(states, table, input, stream, STREAM, RATE); }
static void sponge2_squeeze(void) { F(sponge2)(states, table, input, stream, STREAM, RATE << 16); }

void F(sample)(u8 *, const void *, u64), K(_f1600_x1_scalar)(u64 *, const u64 *), K(_f1600_x1_avx512)(u64 *, const u64 *);
void K(_f1600_x2_avx2)(u64 *, const u64 *, const u64 *);
static void sample(void) { F(sample)(out, CDF, 16 * N); }
static void keccak_f1600_x1_scalar(void) { HUNDRED(K(_f1600_x1_scalar)(states, RC)); }
static void keccak_f1600_x1_avx512(void) { HUNDRED(K(_f1600_x1_avx512)(states, RC)); }
static void keccak_f1600_x2_avx2(void) { HUNDRED(K(_f1600_x2_avx2)(states, RC, counts)); }

static int vl(void) { return __builtin_cpu_supports("avx512vl"); }
static int vnni(void) { return __builtin_cpu_supports("avx512vnni"); }
static int vaes(void) { return __builtin_cpu_supports("vaes"); }
static int runs(const char *name) {
    int aes = !strncmp(name, "aes", 3);
    if (strstr(name, "aesni") || strstr(name, "avx2")) return 1;
    if (strstr(name, "vaes")) return vaes();
    if (aes || !strncmp(name, "rows", 4)) return vnni() && (!aes || vaes());
    return strstr(name, "shake") || strstr(name, "sponge2") || strstr(name, "avx512") ? vl() : 1;
}

static void prepare(void) {
    static const u64 RHO[25] = {0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14};
    for (int i = 0; i < 40; i++) {
        int x = i / 4 % 5, y = 2 * (i / 20) + i % 2;
        table[i] = RHO[(x + 3 * y) % 5 + 5 * x];
    }
    for (int i = 0; i < 80; i++) {
        int x = i / 8 % 5, y = 1 + 2 * (i / 40) + i / 2 % 2, count = RHO[(x + 3 * y) % 5 + 5 * x];
        counts[i] = i % 8 < 4 ? count : 64 - count;
    }
    for (int i = 40; i < 136; i += 2) table[i] = RC[(i - 40) / 4];
}

#define AES_ROWS(name) {#name "/0", name##_0}, {#name "/116", name##_116},
#define ROW(name) {#name, name},
#define LIST EACH_AES(AES_ROWS) ROW(shake_rows8) ROW(shake_rows4_vl) ROW(shake_rows4_avx2) \
    ROW(rows_as_vnni) ROW(rows_sa_vnni) ROW(rows_as_vl) ROW(rows_sa_vl) ROW(rows_as_avx2) ROW(rows_sa_avx2) \
    ROW(sponge2_both) ROW(sponge2_absorb) ROW(sponge2_squeeze) ROW(sample) \
    {"keccak_f1600_x1_scalar/100", keccak_f1600_x1_scalar}, {"keccak_f1600_x1_avx512/100", keccak_f1600_x1_avx512}, \
    {"keccak_f1600_x2_avx2/100", keccak_f1600_x2_avx2},

#else
#include <sys/auxv.h>
enum { STRIDE = 168 * BLOCKS };
static u8 ALIGNED tables[4][32 * N + 256]; /* for sa_mla, as_mla, sa_dot, as_dot */

/* name/c is the whole product, with c states permuted in each tile. */
#define TILES(name, t, step, count)                                                           \
    static void name##_##count(void) {                                                        \
        for (int i = 0; i < N; i += step) F(name)(out + 16 * i, tables[t], rk, N, i, states, count, RC); \
    }
#define TILE(name) void F(name)(u8 *, u8 *, const u8 *, u64, u64, u64 *, u64, const u64 *);
TILE(sa_mla) TILE(as_mla) TILE(sa_dot) TILE(as_dot)
TILES(sa_mla, 0, 8, 0) TILES(sa_mla, 0, 8, 1) TILES(sa_mla, 0, 8, 2)
TILES(as_mla, 1, 8, 0) TILES(as_mla, 1, 8, 1) TILES(as_mla, 1, 8, 2)
TILES(sa_dot, 2, 8, 0) TILES(sa_dot, 2, 8, 1) TILES(sa_dot, 2, 8, 2)
TILES(as_dot, 3, 4, 0) TILES(as_dot, 3, 4, 1)

/* All 976 rows, from the same stored ones. */
#define ROWS(v, t)                                                                            \
    void F(prep_##v)(u8 *, const u8 *, const u8 *, u64, u64);                                 \
    void F(rows_as_##v)(u8 *, const u8 *, u64, const u8 *, u64);                              \
    void F(rows_sa_##v)(u8 *, const u8 *, u64, const u8 *, u64, u64);                         \
    static void prep_##v(void) { F(prep_##v)(tables[t], s, rk, N, 1); }                       \
    static void rows_as_##v(void) {                                                           \
        for (int i = 0; i < N; i += 4) F(rows_as_##v)(out + 16 * i, rows, STRIDE, tables[t], N); \
    }                                                                                         \
    static void rows_sa_##v(void) {                                                           \
        for (int i = 0; i < N; i += 16) F(rows_sa_##v)(out, rows, STRIDE, tables[t] + 32 * i, N, 16); \
    }
ROWS(mla, 0) ROWS(dot, 2)

/* 100 calls of 12 blocks. */
void F(squeeze2)(u8 *, u64, const u64 *, u64, const u64 *), F(squeeze3)(u8 *, u64, const u64 *, u64, const u64 *);
void F(squeeze4)(u8 *, u64, const u64 *, u64, const u64 *);
static void squeeze2(void) { HUNDRED(F(squeeze2)(rows, STRIDE, states, BLOCKS, RC)); }
static void squeeze3(void) { HUNDRED(F(squeeze3)(rows, STRIDE, states, BLOCKS, RC)); }
static void squeeze4(void) { HUNDRED(F(squeeze4)(rows, STRIDE, states, BLOCKS, RC)); }

void F(sample)(u8 *, u64, const void *);
static void sample(void) { F(sample)(out, 16 * N, CDF); }
void K(_f1600_x1_scalar)(u64 *, const u64 *), K(_f1600_x1_sha3)(u64 *, const u64 *);
static void keccak_f1600_x1_sha3(void) { HUNDRED(K(_f1600_x1_sha3)(states, RC)); }
static void keccak_f1600_x1_scalar(void) { HUNDRED(K(_f1600_x1_scalar)(states, RC)); }

static int runs(const char *name) {
    int sha3 = strstr(name, "squeeze2") || strstr(name, "squeeze3") || strstr(name, "sha3");
    return !sha3 || getauxval(AT_HWCAP) & HWCAP_SHA3;
}

static void prepare(void) {
    F(prep_mla)(tables[0], s, rk, N, 1);
    F(prep_mla)(tables[1], s, rk, N, 1 << 16);
    F(prep_dot)(tables[2], s, rk, N, 1);
    F(prep_dot)(tables[3], s, rk, N, 1 << 16);
}

#define T(name, count) {#name "/" #count, name##_##count},
#define ROW(name) {#name, name},
#define H(name) {#name "/100", name},
#define LIST T(sa_mla, 0) T(sa_mla, 1) T(sa_mla, 2) T(as_mla, 0) T(as_mla, 1) T(as_mla, 2) T(sa_dot, 0) T(sa_dot, 1) \
    T(sa_dot, 2) T(as_dot, 0) T(as_dot, 1) ROW(prep_mla) ROW(prep_dot) ROW(rows_as_mla) ROW(rows_sa_mla) \
    ROW(rows_as_dot) ROW(rows_sa_dot) H(squeeze2) H(squeeze3) H(squeeze4) ROW(sample) \
    H(keccak_f1600_x1_scalar) H(keccak_f1600_x1_sha3)
#endif

static const struct op {
    const char *name;
    void (*run)(void);
} ALL[] = {LIST};
static const struct op *chosen[sizeof ALL / sizeof *ALL];
static int count;

static u8 next(void) {
    static u64 x = 1;
    x = x * 6364136223846793005 + 1442695040888963407;
    return x >> 56;
}

void kb_setup(void) {
    for (int i = 0; i < 8 * N; i++) ((int16_t *)s)[i] = next() % 21 - 10;
    for (unsigned i = 0; i < sizeof rk; i++) rk[i] = next();
    for (unsigned i = 0; i < sizeof rows; i++) rows[i] = next();
    for (unsigned i = 0; i < sizeof input; i++) input[i] = next();
    prepare();
    for (unsigned i = 0; i < sizeof ALL / sizeof *ALL; i++)
        if (runs(ALL[i].name)) chosen[count++] = ALL + i;
}
int kb_n(void) { return count; }
const char *kb_name(int i) { return chosen[i]->name; }
void kb_op(int i) { chosen[i]->run(); }
