/* Calls touch only the memory that fastp.h and machine.h give them, and read secrets in the processor's mode for
 * secrets (Linux on x86-64 and AArch64). Every buffer lies against a page that faults, and inputs are read-only.
 * Besides: INVERT stops early on public numbers alone (by the clock), and stores its limbs under the mask. */
#define _GNU_SOURCE
#include "oracle.h"
#if !defined(__linux__) || !(defined(__x86_64__) || defined(__aarch64__))
static void test(int steps) { (void)steps, puts("SKIPPED: guards"); }
#else
#include <signal.h>
#include <sys/mman.h>
#include <sys/wait.h>
#include <ucontext.h>
#include <unistd.h>

#ifdef __x86_64__
#define MODE(u) (u)->uc_mcontext.fpregs->mxcsr
#define MODE_WANTED (strcmp(real->name, "portable") ? 0x1fbf : 0x1f80)
#else
#define MODE(u) ((u)->uc_mcontext.pstate >> 24 & 1)
#define MODE_WANTED (c->constants[CPU] & FASTP_DIT ? 1 : 0)
#endif
enum { ROOM = 1 << 19, PAINT = 0xa5 };
static const field *real;
static int behind; /* the page that faults lies behind the buffer, or before it */

/* A room lies between two pages that fault. place puts n bytes at one end of it: a copy of from, or paint. */
typedef struct { uint8_t *at; } fence;
static void *place(fence *r, const void *from, size_t n, int prot) {
  size_t page = (size_t)sysconf(_SC_PAGESIZE);
  if (!r->at) r->at = (uint8_t *)mmap(0, ROOM + 2 * page, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0) + page;
  uint8_t *p = behind ? r->at + ROOM - n : r->at;
  mprotect(r->at, ROOM, PROT_READ | PROT_WRITE);
  from ? memcpy(p, from, n) : memset(p, PAINT, n);
  mprotect(r->at, ROOM, prot);
  return p;
}

/* fenced runs the machine on the program up to END, the tables that it names and the memory, each in a room. */
static int fenced(const uint64_t *program, uint64_t *w, const uint64_t *tables, const uint8_t *in0, const uint8_t *in1,
                  uint8_t *out) {
  static fence rooms[3];
  size_t length = 0, words = 0;
  while ((program[length++] & 255) != END)
    if ((program[length - 1] & 255) == SCAN) {
      size_t end = (uint32_t)program[length] + (program[length] >> 32) * (size_t)real->entry;
      words = end > words ? end : words, length++;
    } else if ((program[length - 1] & 255) == CHORD || (program[length - 1] & 255) == CHORDBY) {
      length++;
    }
  uint64_t *copy = place(&rooms[0], w, 8 * MEMORY, PROT_READ | PROT_WRITE);
  int status = real->run(place(&rooms[1], program, 8 * length, PROT_READ), copy,
                         words ? place(&rooms[2], tables, 8 * words, PROT_READ) : tables == text_of(c) ? tables : 0, in0, in1, out);
  memcpy(w, copy, 8 * MEMORY);
  return status;
}

static void painted(const void *from, const void *to, const char *what) {
  for (const uint8_t *p = from; p < (const uint8_t *)to; p++)
    if (*p != PAINT) FAIL("%s is written %d bytes before its end", what, (int)((const uint8_t *)to - p));
}
static const uint64_t *end_of(const uint64_t *tables, int kind) { return tables + c->shapes[kind].at[c->shapes[kind].count + !c->shapes[kind].once]; }

/* The calls of public.h. */
static void further(const fastp_curve *fresh, fastp_work *w, const uint8_t *point, const uint8_t *digest, size_t length,
    const uint8_t *rs, const uint8_t *blind) {
  static fence r[9];
  enum { RW = PROT_READ | PROT_WRITE, MANY = 48 };
  static uint8_t bytes[MANY * 6 * 66];
  size_t size = (size_t)c->size, part = length % 66;
  for (size_t i = 0; i < 8 * 66; i++) bytes[i] = (uint8_t)(i % size ? random_word() : 0);
  fastp_extra *e = place(&r[0], 0, sizeof *e, RW);
  int bad = fastp_extend(fresh, e);
  mprotect(r[0].at, ROOM, PROT_READ);
  const uint8_t *d = place(&r[1], bytes, 8 * size, PROT_READ), *digests = place(&r[2], bytes, 8 * part, PROT_READ);
  uint8_t *out = place(&r[3], 0, 16 * size, RW);
  bad |= fastp_sign8(fresh, e, w, out, d, d, digests, part) | fastp_public_keys8(fresh, e, w, out, d);
  for (size_t i = 0; i < 8; i++) bytes[(size + 1) * i] = 2, memcpy(bytes + (size + 1) * i + 1, out + 2 * size * i, size);
  bad |= fastp_decompress(fresh, e, w, out, place(&r[4], bytes, 8 * (size + 1), PROT_READ), 8);
  bad |= fastp_check_point(fresh, w, point) | fastp_multiply(fresh, e, w, place(&r[5], 0, 2 * size, RW), d, point, blind);
  out = place(&r[3], 0, 12 * size, RW);
  bad |= fastp_multiples(fresh, e, w, out, point, 6) | fastp_verify_multiples(fresh, e, w, out, 6, digest, length, rs);
  bad |= fastp_verify_even(fresh, e, w, point, digest, length, rs);
  memset(bytes, 0, sizeof bytes);
  for (size_t i = 0; i < MANY; i++) { /* h = 0 and R = [s]G */
    uint8_t *x = bytes + 6 * size * i;
    for (size_t j = 1; j < size; j++) x[4 * size + j] = (uint8_t)random_word();
    fastp_public_key(fresh, w, x, x + 4 * size);
    x[5 * size - 1] ^= 1;
    fastp_public_key(fresh, w, x + 2 * size, x + 4 * size);
  }
  const uint8_t *claims = place(&r[6], bytes, MANY * 6 * size, PROT_READ);
  bad |= fastp_check_claims(fresh, e, w, place(&r[7], 0, sizeof(fastp_room), RW), claims, place(&r[8], d, 16 * MANY / 2, PROT_READ), MANY / 2);
  bad |= fastp_check_claims(fresh, e, w, place(&r[7], 0, sizeof(fastp_room), RW), claims, place(&r[8], claims, 16 * MANY, PROT_READ), MANY);
  bad |= fastp_check_claim(fresh, e, w, claims + (MANY - 1) * 6 * size);
  if (bad) FAIL("a further call fails");
}

/* All calls, with the work area skew words from the end of its room. What the types have to spare stays as it was. */
static void test_bounds(int skew) {
  static fence r[11];
  enum { RW = PROT_READ | PROT_WRITE };
  size_t size = (size_t)c->size, length = (size_t)below(140);
  uint8_t bytes[140];
  for (int i = 0; i < 140; i++) bytes[i] = (uint8_t)(i % c->size ? random_word() : 0);
  uint8_t *area = place(&r[0], 0, sizeof work + 8 * (size_t)skew, RW), *area_end = area + sizeof work + 8 * skew;
  fastp_work *w = (fastp_work *)(area + (behind ? 0 : 8 * skew));
  fastp_curve *fresh = place(&r[1], 0, sizeof storage, RW);
  fastp_key *k = place(&r[2], 0, sizeof *k, RW);
  fastp_peer *p = place(&r[3], 0, sizeof *p, RW);
  const uint8_t *d = place(&r[4], bytes, size, PROT_READ), *nonce = place(&r[5], bytes + size, size, PROT_READ);
  const uint8_t *digest = place(&r[6], bytes, length, PROT_READ), *blind = place(&r[7], bytes + 1, 32, PROT_READ);
  uint8_t *point = place(&r[8], 0, 2 * size, RW), *rs = place(&r[9], 0, 2 * size, RW), *x = place(&r[10], 0, size, RW);
  int bad = fastp_init(fresh, w, c->bits, (unsigned)c->constants[CPU]);
  painted(end_of(((curve *)fresh)->store + c->base[SECRET], SECRET), fresh + 1, "the curve");
  mprotect(r[1].at, ROOM, PROT_READ);
  bad |= fastp_public_key(fresh, w, point, d);
  mprotect(r[8].at, ROOM, PROT_READ);
  bad |= fastp_sign(fresh, w, rs, d, nonce, digest, length);
  mprotect(r[9].at, ROOM, PROT_READ);
  bad |= fastp_prepare_key(fresh, w, k, point) | fastp_prepare_peer(fresh, w, p, point, blind);
  painted(end_of(((key *)k)->tables, PUBLIC), &((key *)k)->stamp, "the room for a key's tables");
  painted(((key *)k)->point + 2 * size, k + 1, "the key");
  painted(end_of(((peer *)p)->tables, SECRET), &((peer *)p)->stamp, "the room for a peer's tables");
  if (sizeof(peer) != sizeof *p) FAIL("other tests find the seed at the end of a peer");
  mprotect(r[2].at, ROOM, PROT_READ), mprotect(r[3].at, ROOM, PROT_READ);
  bad |= fastp_verify(fresh, w, point, digest, length, rs) | fastp_verify_prepared(fresh, w, k, digest, length, rs);
  bad |= fastp_ecdh(fresh, w, x, d, point, blind) | fastp_ecdh_prepared(fresh, w, x, d, p);
  bad |= !fastp_ecdh(fresh, w, x, d, rs, blind);
  if (bad) FAIL("a call fails");
  further(fresh, w, point, digest, length, rs, blind);
  memory *used = memory_of(c, w);
  painted(area, used, "the room before the memory");
  painted(end_of(used->tables, ONCE), used->piece, "the room for tables in the work area");
  painted(used + 1, area_end, "the work area");
}

/* The mode is read where a call first reads each secret, and where it first writes its result. */
static struct { uint8_t *at; unsigned mode; } seen[4];
static void on_fault(int signal, siginfo_t *info, void *u) {
  for (int i = 0; i < 4; i++)
    if (seen[i].at && (uintptr_t)info->si_addr - (uintptr_t)seen[i].at < ROOM) {
      seen[i].mode = (unsigned)MODE((ucontext_t *)u);
      mprotect(seen[i].at, ROOM, PROT_READ | PROT_WRITE);
      return;
    }
  FAIL("signal %d at %p", signal, info->si_addr);
}

static void test_mode(void) {
  static fence r[4];
  static fastp_peer friend;
  uint8_t d[66] = {0, 1}, point[132];
  if (fastp_public_key(&storage, &work, point, d) || fastp_prepare_peer(&storage, &work, &friend, point, d)) FAIL("keys");
  for (int call = 0; call < 4; call++) {
    uint8_t *b[4]; /* the output, d, k, the digest */
    for (int i = 0; i < 4; i++) b[i] = place(&r[i], point, 132, PROT_READ | PROT_WRITE), seen[i].at = r[i].at, seen[i].mode = ~0u;
    b[1][0] = b[2][0] = 0;
    for (int i = 0; i < 4; i++) mprotect(r[i].at, ROOM, PROT_NONE);
#ifdef __x86_64__
    __builtin_ia32_ldmxcsr(0x1f80);
#endif
    int status = call == 0   ? fastp_public_key(&storage, &work, b[0], b[1])
                 : call == 1 ? fastp_ecdh(&storage, &work, b[0], b[1], point, d)
                 : call == 2 ? fastp_ecdh_prepared(&storage, &work, b[0], b[1], &friend)
                             : fastp_sign(&storage, &work, b[0], b[1], b[2], b[3], 48);
    for (int i = 0; i < (call == 3 ? 4 : 2); i++)
      if (status || seen[i].mode != MODE_WANTED) FAIL("call %d: status %d, mode %x at buffer %d", call, status, seen[i].mode, i);
  }
}

/* INVERT stops early only if it is told that its input is public. On 0 it can stop after the first of 31 passes. */
static void test_inversion(void) {
  double least[2] = {1e9, 1e9};
  *slot(T0) = nought;
  for (int i = 0; i < 40; i++) {
    struct timespec from, to;
    clock_gettime(CLOCK_MONOTONIC, &from);
    RUN(op(REPEAT, 20, 0, 0, 0), op(INVERT, c->limbs | i % 2 << 4, SLOT * T1 | 31 << 11, SLOT * T0, SLOT * N), op(NEXT, 0, 0, 0, 0));
    clock_gettime(CLOCK_MONOTONIC, &to);
    double time = (double)(to.tv_sec - from.tv_sec) + 1e-9 * (double)(to.tv_nsec - from.tv_nsec);
    if (time < least[i % 2]) least[i % 2] = time;
  }
  if (least[0] < 3 * least[1]) FAIL("INVERT takes %g s on a secret, %g s on a public number", least[0], least[1]);
}

/* Where Apple's cores may run, INVERT stores its limbs under the alternating-bit mask (veil): for 0 the mask alone is left. */
static void invert_zero(void) { RUN(op(INVERT, c->limbs, SLOT * T1 | c->passes << 11, SLOT * T0, SLOT * N)); }
static void test_veil(void) {
  static uint64_t stack[8192];
  static ucontext_t here, there;
  int veils = 0;
  memset(stack, 0, sizeof stack), memset(slot(T0), 0, 8 * (FIELD_AT - SLOT * T0));
  getcontext(&there);
  there.uc_stack = (stack_t){.ss_sp = stack, .ss_size = sizeof stack}, there.uc_link = &here;
  makecontext(&there, invert_zero, 0);
  swapcontext(&here, &there);
  for (int i = 0; i < 8192; i++) veils += (stack[i] == 0x5555555555555555) + (i < FIELD_AT && m.w[i] == 0x5555555555555555);
  if (veils_limbs() && veils < c->limbs) FAIL("INVERT leaves %d words of its veil", veils);
}

/* A call whose stack ends early stops at the page that faults, and writes nothing beyond it. */
static int which;
static void one_call(void) {
  static uint8_t d[66] = {0, 1}, point[132], out[132];
  which == 0   ? fastp_public_key(&storage, &work, point, d)
  : which == 1 ? fastp_ecdh(&storage, &work, out, d, point, point)
  : which == 2 ? fastp_sign(&storage, &work, out, d, d, d, 48)
               : fastp_verify(&storage, &work, point, d, 48, point);
}
static void test_stack(void) {
  enum { PAGES = 20 };
  static ucontext_t here, there;
  size_t page = (size_t)sysconf(_SC_PAGESIZE);
  uint8_t *stack = mmap(0, 2 * PAGES * page, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANONYMOUS, -1, 0), *end = stack + PAGES * page;
  which = 0, one_call(); /* the point for the others */
  memset(stack, PAINT, PAGES * page);
  for (which = 0; which < 4; which++)
    for (size_t size = 128; size < PAGES * page; size += size < 2 * page ? 128 : page / 2 + 64) { /* the machine's own frame, then below it */
      pid_t child = fork();
      if (!child) {
        signal(SIGSEGV, SIG_DFL);
        mprotect(end - page, page, PROT_NONE);
        getcontext(&there);
        there.uc_stack = (stack_t){.ss_sp = end, .ss_size = size}, there.uc_link = &here;
        makecontext(&there, one_call, 0);
        swapcontext(&here, &there);
        _exit(0);
      }
      waitpid(child, 0, 0);
      painted(stack, end, "the memory beyond the stack");
    }
  munmap(stack, 2 * PAGES * page);
}

static void test(int steps) {
  static uint8_t other[65536];
  field f = *field_of(c);
  (void)steps;
  sigaltstack(&(stack_t){.ss_sp = other, .ss_size = sizeof other}, 0);
  sigaction(SIGSEGV, &(struct sigaction){.sa_sigaction = on_fault, .sa_flags = SA_SIGINFO | SA_ONSTACK}, 0);
  real = field_of(c);
  test_inversion();
  test_veil();
  test_stack();
  test_mode();
  fastp_init(&storage, &work, c->bits, (unsigned)c->constants[CPU] | (all & FASTP_DIT));
  test_mode();
  memset(seen, 0, sizeof seen);
  for (behind = 0; behind < 2; behind++) {
    for (int skew = 0; skew < 8; skew++) test_bounds(skew);
    f.run = fenced, fastp_fields[c->field] = &f;
    test_bounds(0);
    fastp_fields[c->field] = real;
  }
  behind = 0;
}
#endif
