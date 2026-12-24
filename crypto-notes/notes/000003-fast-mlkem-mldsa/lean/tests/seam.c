/* The machine side of Seam.lean: calls a function of the library on a copy of some memory. seam.sh writes symbols.inc and short.inc.
   With -DSERVE it is a program that makes these calls for a process on another architecture, which starts it by the command in SERVER. */
#include <stdint.h>
#include <unistd.h>
#include <stdlib.h>
#include <string.h>
#ifdef __x86_64__
#define FASTPQ_X86
#else
#define FASTPQ_ARM
#endif
#include "kept.h"
typedef uint64_t u64;
typedef u64 any(u64, u64, u64, u64, u64, u64, u64, u64, u64, u64);
#define F(name) any name;
#include "symbols.inc"
#undef F
#define F(name) {#name, name},
static const struct { const char *name; any *f; } symbols[] = {
#include "symbols.inc"
};
/* The linker substitutes these wrappers for the samplers, in the library and in this file. Argument b holds the bytes.
   As in Seam.lean, a portable sampler that is refused writes nothing. */
#define SHORT(name, refused) \
  any __real_##name; \
  u64 __wrap_##name(u64 a, u64 b, u64 c, u64 d) { \
    int no = getenv("SHORT") && *(uint8_t *)b % 8 == 0; \
    if (no && strstr(#name, "_portable") && !strstr(#name, "challenge")) return refused; \
    u64 v = __real_##name(a, b, c, d, 0, 0, 0, 0, 0, 0); \
    return no ? refused : v; \
  }
#include "short.inc"
#ifdef COVER
/* libgcov asks for this name, which the C library that Lean links against does not have. */
long __isoc23_strtol(const char *s, char **end, int base) { return strtol(s, end, base); }
#endif
static _Alignas(4096) uint8_t arena[1 << 22];

/* Calls the function on the arena; 0 if there is no such function. */
static int call(const char *name, const void *words, size_t n, u64 *value) {
  u64 a[10];
  memcpy(a, kept.noise, sizeof a); /* the arguments that are not used */
  memcpy(a, words, n);
  for (size_t i = 0; i < sizeof symbols / sizeof *symbols; i++)
    if (!strcmp(symbols[i].name, name)) {
#ifdef FASTPQ_X86
      kept.wide = strstr(name, "avx512") || strstr(name, "zen") ? 2 : !!strstr(name, "avx2");
#endif
      *value = CALL(symbols[i].f)(a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9]);
      return 1;
    }
  return 0;
}

static int from, to = 1;
static void move(int out, void *p, size_t n) {
  for (ssize_t k; n; p = (char *)p + k, n -= k)
    if ((k = out ? write(to, p, n) : read(from, p, n)) <= 0) _exit(!!out);
}
typedef struct { char name[64]; u64 size, count, words[10], found, value; } request;

#ifdef SERVE
int main(void) {
  u64 base = (u64)arena;
  move(1, &base, 8);
  for (request r;;) {
    move(0, &r, sizeof r);
    if (r.size > sizeof arena || r.count > sizeof r.words || !memchr(r.name, 0, sizeof r.name)) abort();
    move(0, arena, r.size);
    r.found = call(r.name, r.words, r.count, &r.value);
    move(1, &r, sizeof r), move(1, arena, r.size);
  }
}
#else
#include <lean/lean.h>
u64 seam_base(lean_obj_arg unit) {
  static u64 base;
  int a[2], b[2];
  if (base || !getenv("SERVER")) return base ? base : (u64)arena;
  pipe(a), pipe(b);
  if (!fork()) dup2(a[0], 0), dup2(b[1], 1), close(a[1]), execl("/bin/sh", "sh", "-c", getenv("SERVER"), (char *)0);
  close(b[1]), to = a[1], from = b[0], move(0, &base, 8);
  return base;
}

lean_obj_res seam_noise(size_t n, u64 seed) {
  lean_object *r = lean_alloc_sarray(1, n, n);
  for (size_t i = 0; i < n; i++) lean_sarray_cptr(r)[i] = (seed = seed * 6364136223846793005u + 1442695040888963407u) >> 56; /* Knuth's MMIX generator */
  return r;
}

/* The memory after the call, followed by the value; nothing if there is no such function. */
lean_obj_res seam_call(b_lean_obj_arg name, b_lean_obj_arg memory, b_lean_obj_arg words) {
  request q = {.size = lean_sarray_size(memory), .count = lean_sarray_size(words)};
  if (q.size > sizeof arena || q.count > sizeof q.words) abort();
  strncpy(q.name, lean_string_cstr(name), sizeof q.name - 1), memcpy(q.words, lean_sarray_cptr(words), q.count);
  memcpy(arena, lean_sarray_cptr(memory), q.size);
  if (seam_base(0) == (u64)arena)
    q.found = call(q.name, q.words, q.count, &q.value);
  else {
    u64 size = q.size, count = q.count;
    move(1, &q, sizeof q), move(1, arena, q.size), move(0, &q, sizeof q);
    /* The server runs the code under test, which may be faulty: its answer has the request's sizes or ends the run. */
    if (q.size != size || q.count != count) abort();
    move(0, arena, q.size);
  }
  if (!q.found) return lean_alloc_sarray(1, 0, 0);
  lean_object *r = lean_alloc_sarray(1, q.size + 8, q.size + 8);
  memcpy(lean_sarray_cptr(r), arena, q.size), memcpy(lean_sarray_cptr(r) + q.size, &q.value, 8);
  return r;
}
#endif
