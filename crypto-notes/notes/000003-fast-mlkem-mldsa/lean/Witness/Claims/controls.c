/* Small functions, right and wrong, for C.lean. */
#include <stddef.h>
#include <stdint.h>

size_t fastpq_coin(void);
void fastpq_sink(size_t x);
void fastpq_routine(uint8_t *out, const uint8_t *in);
static const uint8_t zeros[2] = {0, 0};

/* out[0] = in[1] if in[0] is odd, else 0 */
static void masked(uint8_t *out, const uint8_t *in) { out[0] = in[1] & -(in[0] & 1); }
static void branched(uint8_t *out, const uint8_t *in) { if (in[0] & 1) out[0] = in[1]; else out[0] = 0; }
static void compared(uint8_t *out, const uint8_t *in) { out[0] = in[1] & -((in[0] & 1) != 0); }
static void indexed(uint8_t *out, const uint8_t *in) { out[0] = (in[1] & -(in[0] & 1)) | zeros[in[0] & 1]; }
static void shifted(uint8_t *out, const uint8_t *in) { out[0] = in[1] >> (8 - 8 * (in[0] & 1)); }
static void divided(uint8_t *out, const uint8_t *in) { out[0] = in[1] / (256 - 255 * (in[0] & 1)); }
static void wrong(uint8_t *out, const uint8_t *in) { out[0] = in[1]; }
static void idle(uint8_t *out, const uint8_t *in) { (void)out; (void)in; }
static void writes_past(uint8_t *out, const uint8_t *in) { masked(out, in); out[1] = 0; }
static void writes_input(uint8_t *out, uint8_t *in) { masked(out, in); in[0] = 0; }
static void reads_past(uint8_t *out, const uint8_t *in) { masked(out, in); out[0] |= in[2] & 0; }
static void reads_output(uint8_t *out, const uint8_t *in) { out[0] = (out[0] & 0) | (in[1] & -(in[0] & 1)); }
static void reads_local(uint8_t *out, const uint8_t *in) { uint8_t t[1]; masked(out, in); out[0] |= t[0] & 0; }
static void overflows(uint8_t *out, const uint8_t *in) { out[0] = in[1] & ((0x7fffffff + (in[0] & 1)) >> 31); }
static void forever(uint8_t *out, const uint8_t *in) { for (;;) {} }
static void twice(uint8_t *out, const uint8_t *in) { for (int i = 0; i < 2; i++) masked(out, in); }
static void passes_secret(uint8_t *out, const uint8_t *in) { fastpq_sink(in[0]); masked(out, in); }
static void delegates(uint8_t *out, const uint8_t *in) { fastpq_routine(out, in); }
static void flips(uint8_t *out, const uint8_t *in) { if (fastpq_coin()) masked(out, in); else masked(out, in); }

/* Copies a secret byte and returns 1 if the public byte is not zero, else returns 0. */
static int checks_first(uint8_t *out, const uint8_t *in, const uint8_t *ok) { if (!ok[0]) return 0; out[0] = in[0]; return 1; }
static int clears(uint8_t *out, const uint8_t *in, const uint8_t *ok) { out[0] = in[0]; if (ok[0]) return 1; out[0] = 0; return 0; }
static int leaves(uint8_t *out, const uint8_t *in, const uint8_t *ok) { out[0] = in[0]; return ok[0] != 0; }
static int refuses(uint8_t *out, const uint8_t *in, const uint8_t *ok) { (void)out; (void)in; (void)ok; return 0; }
static int accepts(uint8_t *out, const uint8_t *in, const uint8_t *ok) { (void)ok; out[0] = in[0]; return 1; }

/* Eight bytes of scratch memory. */
static void keeps_word(const uint8_t *in, uint64_t *scratch) { scratch[0] = in[0]; }
static void keeps_pointer(const uint8_t *in, const uint8_t **scratch) { scratch[0] = in; }

/* Copies the byte that the stored pointer points to. */
static void follows(uint8_t *out, const uint8_t *const *list) { out[0] = list[0][0]; }
static void follows_indexed(uint8_t *out, const uint8_t *const *list) { out[0] = list[0][0] | zeros[list[0][0] & 1]; }
