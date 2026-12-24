/* Small functions that leave or clear their local objects, for Left.lean. */
#include <stddef.h>
#include <stdint.h>
#include <string.h>

static void wipes(uint8_t *out, const uint8_t *in) { uint8_t t[16]; memcpy(t, in, 16); memcpy(out, t, 16); memset(t, 0, 16); }
static void keeps(uint8_t *out, const uint8_t *in) { uint8_t t[16]; memcpy(t, in, 16); memcpy(out, t, 16); }
static void wipes_short(uint8_t *out, const uint8_t *in) { uint8_t t[16]; memcpy(t, in, 16); memcpy(out, t, 16); memset(t, 0, 15); }
static void wipes_late(uint8_t *out, const uint8_t *in) { uint8_t t[16]; memcpy(t, in, 16); memcpy(out, t, 16); memset(t + 1, 0, 15); }
static void wipes_other(uint8_t *out, const uint8_t *in) { uint8_t t[16], u[16]; memcpy(t, in, 16); memcpy(u, t, 16); memcpy(out, u, 16); memset(t, 0, 16); }
static void calls_wipes(uint8_t *out, const uint8_t *in) { wipes(out, in); }
static void calls_keeps(uint8_t *out, const uint8_t *in) { keeps(out, in); }
static void then_wipes(uint8_t *out, const uint8_t *in) { keeps(out, in); wipes(out, in); }
static size_t length(const uint8_t *in) { uint8_t t[16]; memcpy(t, in, 16); return 16; }
static void in_argument(uint8_t *out, const uint8_t *in) { memcpy(out, in, length(in)); }
static void in_condition(uint8_t *out, const uint8_t *in) { if (length(in)) memcpy(out, in, 16); }
static size_t sixteen(size_t n) { return n; }
static void in_call(uint8_t *out, const uint8_t *in) { memcpy(out, in, sixteen(length(in))); }
static size_t in_return(uint8_t *out, const uint8_t *in) { memcpy(out, in, 16); return length(in); }
static void returns_early(uint8_t *out, const uint8_t *in) { uint8_t t[16]; memcpy(t, in, 16); memcpy(out, t, 16); if (out) return; memset(t, 0, 16); }
static void first_turn(uint8_t *out, const uint8_t *in) {
  for (int i = 0; i < 2; i++) { uint8_t t[16]; memcpy(t, in, 16); memcpy(out, t, 16); if (i) memset(t, 0, 16); }
}
static void last_turn(uint8_t *out, const uint8_t *in) {
  for (;;) { uint8_t t[16]; memcpy(t, in, 16); memcpy(out, t, 16); break; }
}
static void between_turns(uint8_t *out, const uint8_t *in) { for (size_t i = 0; i < 16; i += length(in)) memcpy(out, in, 16); }
static void in_branch(uint8_t *out, const uint8_t *in) { if (out) keeps(out, in); }
static void nine(uint8_t *out, const uint8_t *in) { uint8_t t[9]; memcpy(t, in, 9); memcpy(out, in, 16); }
static void eight(uint8_t *out, const uint8_t *in) { uint8_t t[8]; memcpy(t, in, 8); memcpy(out, in, 16); }
static void allocates(uint8_t *out, const uint8_t *in) { uint8_t *t = __builtin_alloca(16); memcpy(t, in, 16); memcpy(out, t, 16); }
/* Bytes 4 to 11 of the input are left. */
static void keeps_middle(uint8_t *out, const uint8_t *in) { uint8_t t[16]; memcpy(t, in, 16); memcpy(out, t, 16); memset(t, 0, 4); memset(t + 12, 0, 4); }
/* What the buffer for the result held before the call is left. */
static void keeps_old(uint8_t *out, const uint8_t *in) { uint8_t t[16]; memcpy(t, out, 16); memcpy(out, in, 16); }
/* Clears no stack. */
static void fastpq_edge_clear_portable(size_t kib) { uint8_t *p = __builtin_alloca(1024 * kib); (void)p; }
