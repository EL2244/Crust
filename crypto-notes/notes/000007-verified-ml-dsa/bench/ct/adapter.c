/* The adapter for tools/ct.  -DSET=44, 65 or 87; -DLIB=name; with -DPARTS the procedures of parts.h, else the entries and the shell on them.
 *
 * Each operation has a script of the reveals that it has to make: a digit is a verdict, and r, p, t, c, z, h are rho, a pattern of accepted
 * half-bytes, t1, c~, z and the hint.  Fixed values are written over them, so that all calls take one path unless something else leaks.
 * With the argument "taint" each byte of a public result steers a jump, workspace and frames are on the heap, and the shell's system calls
 * are answered here.  With "stale" the workspace also holds secrets before the call. */
#define _GNU_SOURCE
#include <errno.h>
#include <stdlib.h>
#include <string.h>
#ifndef __APPLE__ /* there the shell does not build */
#include <sys/auxv.h>
#include <sys/syscall.h>
#endif
#include "ct.h"
#include "ml_dsa.h"
#include "mldsa.h"
typedef uint8_t u8;
typedef uint64_t u64;
#define TEXT_(x) #x
#define TEXT(x) TEXT_(x)
#define JOIN_(a, b, c) a##b##c
#define JOIN(a, b, c) JOIN_(a, b, c)
enum { ROOM = 1 << 18, SK = JOIN(MLDSA, SET, _SK), PK = JOIN(MLDSA, SET, _PK), SIG = JOIN(MLDSA, SET, _SIG) };

enum { K = (PK - 32) / 320, C = SET == 44 ? 32 : SET == 65 ? 48 : 64, Z = SET == 44 ? 2304 : SET == 65 ? 3200 : 4480 };

static int taint, stale, dit;
static u8 public[8192], pattern[512], hint[256 * K];
static const char *script;
static u64 replied;
static u8 *kept; /* the first bytes of each reveal go to the output, so that it differs among inputs */

static void reveal(void *ctx, u8 *p, u64 n) {
    char c = *script;
    u64 want = c == 'r' ? 32 : c == 'p' ? 512 : c == 't' ? PK - 32 : c == 'c' ? C : c == 'z' ? Z : c == 'h' ? 256 * K : c ? 8 : 0;
    if (n != want) abort();
    (void)ctx, script++, ct_public(p, n);
    memcpy(kept, p, 8), kept += 8;
    memcpy(p, c == 'p' ? pattern : c == 'h' ? hint : n == 8 ? (u8[8]){(u8)(c - '0')} : public, n);
}
static void steer(const void *p, u64 n) {
    for (u64 i = 0; taint && i < n; i++)
        if (((const u8 *)p)[i] == 77) __asm__ volatile("nop");
}
static void reply(void *ctx, const u8 *out, u64 n, const u8 *secret, u64 m) { (void)ctx, (void)secret, (void)m, replied = n, steer(out, n); }
static const mldsa_io io = {0, reveal, reply};

/* The mode that the shell sets, or the one that was there before. */
static u64 mode(u64 to) {
    u64 old = 0;
#if defined(__x86_64__)
    old = __builtin_ia32_stmxcsr(), __builtin_ia32_ldmxcsr(to), __builtin_ia32_lfence();
#define STEADY 0x1fbf
#else
    if (dit) __asm__ volatile("mrs %0, s3_3_c4_c2_5\n msr s3_3_c4_c2_5, %1\n dsb nsh\n isb" : "=&r"(old) : "r"(to) : "memory");
#define STEADY (1 << 24)
#endif
    return old;
}

#ifdef PARTS
enum { END, VALUE, WORD, IN, OUT, MATRIX, RAMP, PUBLIC };
struct part { const char *name, *inputs, *script; int result; u64 (*call)(u64 *); struct { u64 kind, n; } arg[10]; };
#define PART(op, ...) u64 call_##op(u64 *);
#include "parts.h"
#undef PART
#define PART(op, inputs, script, result, ...) {#op, inputs, script, result, call_##op, {__VA_ARGS__}},
static const struct part parts[] = {
#include "parts.h"
};
static uint32_t matrix[56 * 256] __attribute__((aligned(64)));
static uint16_t ramp[256] __attribute__((aligned(64)));

/* out: the result, the arrays, and from op->len on the frame. */
static int run(const struct ct_op *op, u8 *out, const u8 *in) {
    const struct part *p = op->arg;
    u64 *frame = taint ? malloc(ROOM) : (void *)(out + op->len);
    u8 *at = out + 64;
    frame[0] = (u64)&io, script = p->script, kept = out + 8;
    for (int i = 0; p->arg[i].kind != END; i++) {
        u64 kind = p->arg[i].kind, n = p->arg[i].n;
        if (kind == WORD) memcpy(frame + i + 1, in, 8), in += 8;
        else frame[i + 1] = kind == VALUE ? n : kind == MATRIX ? (u64)matrix : kind == RAMP ? (u64)ramp : kind == PUBLIC ? (u64)public : (u64)at;
        if (kind == IN) memcpy(at, in, n), in += n;
        if (kind == IN || kind == OUT) at += (n + 63) & ~63ul;
    }
    mode(STEADY), ct_mark();
    u64 result = p->call(frame);
    if (p->result) memcpy(out, &result, 8);
    return *script;
}
static struct ct_op ops[sizeof parts / sizeof *parts];
static void list(void) {
    for (u64 i = 0, x = 1; i < 56 * 256; i++) x = x * 6364136223846793005 + 1442695040888963407, matrix[i] = (x >> 33) % 8380417;
    for (int i = 0; i < 256; i++) ramp[i] = i;
    for (size_t i = 0; i < sizeof parts / sizeof *parts; i++) {
        size_t len = 64;
        for (int j = 0; parts[i].arg[j].kind != END; j++)
            if (parts[i].arg[j].kind == IN || parts[i].arg[j].kind == OUT) len += (parts[i].arg[j].n + 63) & ~63ul;
        ops[i] = (struct ct_op){TEXT(SET), parts[i].name, parts[i].inputs, len + ROOM, 0, 0, 0, run, parts + i, len};
    }
}

#else
typedef void entry(const mldsa_io *, mldsa_work *, const u8 *, u64, const u8 *, u64, const u8 *, u64, const u8 *);
struct whole { entry *f; u64 priv, msg, reply; const char *script; };
static int run(const struct ct_op *op, u8 *out, const u8 *in) {
    const struct whole *w = op->arg;
    u8 *work = taint ? malloc(ROOM) : out;
    for (int i = 0; stale && i < ROOM; i += 32) memcpy(work + i, in, 32);
    script = w->script, kept = out + ROOM, replied = -1;
    if (!w->reply) memcpy(kept, in, 8); /* a refused call shows nothing */
    u64 old = mode(STEADY);
    ct_mark();
    w->f(&io, (void *)work, public, 0, public + 64, w->msg, in + 32, w->priv, in);
    if (taint) mode(old);
    return *script || replied != w->reply;
}

#ifndef __APPLE__
/* The shell is linked with via_ in place of mldsa_ in its calls of entries. */
static const mldsa_io *shells;
static void shown(void *ctx, u8 *p, u64 n) { reveal(ctx, p, n), shells->reveal(ctx, p, n); }
static void both(void *ctx, const u8 *out, u64 n, const u8 *secret, u64 m) { reply(ctx, out, n, secret, m), shells->reply(ctx, out, n, secret, m); }
#define VIA(e) void via_##e(const mldsa_io *s, mldsa_work *w, const u8 *a, u64 b, const u8 *c, u64 d, const u8 *f, u64 g, const u8 *h) { \
    const mldsa_io mine = {s->ctx, shown, both}; \
    shells = s, mldsa_##e(&mine, w, a, b, c, d, f, g, h); }
VIA(keygen) VIA(sign) VIA(sign_mu) VIA(quick) VIA(quick_mu)

static const u8 *coins;
long __wrap_getrandom(void *p, size_t n, unsigned flags) { (void)flags, memcpy(p, coins, n); return n; }
long __real_syscall(long, long, long, long, long);
long __wrap_syscall(long number, long a, long b, long c, long d) {
    return taint && number == SYS_rt_sigprocmask ? 0 : __real_syscall(number, a, b, c, d);
}
int __real_pthread_getattr_np(unsigned long, void *);
int __wrap_pthread_getattr_np(unsigned long a, void *b) { return taint ? ENOSYS : __real_pthread_getattr_np(a, b); }

#define F(x) JOIN(mldsa, SET, _##x)
static int call(int which, u8 *out, const u8 *in) {
    switch (which) {
    case 0: return F(keygen)(out, out + PK, out + PK + SK);
    case 1: return F(keygen_from_seed)(out, out + PK, in);
    case 2: return F(sign)(out, public, 90, public + 128, 8, in + 32, 0);
    case 3: return F(sign)(out, public, 90, public + 128, 8, in + 32, MLDSA_QUICK | MLDSA_DETERMINISTIC);
    case 4: return F(sign_mu)(out, public, in + 32, MLDSA_DETERMINISTIC);
    default: return F(sign_mu)(out, public, in + 32, MLDSA_QUICK);
    }
}
static int shell(const struct ct_op *op, u8 *out, const u8 *in) {
    coins = in, script = op->arg, kept = out + PK + SK + 32;
    int status = call(op->len, out, in);
    steer(&status, sizeof status), steer(out, op->len < 2 ? PK : SIG);
    return status || *script;
}
#endif

#define KEY(s, t) "Seed1:32,rho=32,Seed2:32,tr=64,Packed_s:" #s ",Packed_t:" #t /* coins and sk */
#define SIGNER (SET == 44 ? KEY(768, 1664) : SET == 65 ? KEY(1408, 2496) : KEY(1440, 3328))
#define MAKER (SET == 44 ? "rppppppppt" : SET == 65 ? "rpppppppppppt" : "rpppppppppppppppt")
#define EACH "r" "c0" "c10" "c110" "c111zh" /* four attempts: each test fails once */
#define ENTRY(name, e, inputs, ...) {TEXT(SET), name, inputs, ROOM + 256, 0, 0, 0, run, &(struct whole){mldsa_##e, __VA_ARGS__}, 0}
#define SHELL(name, inputs, call, script) {TEXT(SET), "shell_" name, inputs, PK + SK + 32 + 256, 0, 0, 0, shell, script, call}
static const struct ct_op ops[] = {
    ENTRY("keygen", keygen, "Seed:32", 0, 0, PK, MAKER), ENTRY("sign", sign, SIGNER, SK, 100, SIG, "r1czh"), ENTRY("quick", quick, SIGNER, SK, 100, SIG, EACH),
    ENTRY("sign_mu", sign_mu, SIGNER, SK, 64, SIG, "r0001czh"), ENTRY("quick_mu", quick_mu, SIGNER, SK, 64, SIG, "rc111zh"),
    ENTRY("sign_short", sign_mu, SIGNER, SK, 63, 0, ""), ENTRY("quick_short", quick, SIGNER, SK - 1, 100, 0, ""),
#ifndef __APPLE__
    SHELL("keygen", "Seed:32", 0, MAKER), SHELL("keygen_from_seed", "Seed:32", 1, MAKER), SHELL("sign", SIGNER, 2, "r1czh"),
    SHELL("quick", SIGNER, 3, EACH), SHELL("sign_mu", SIGNER, 4, "r01czh"), SHELL("quick_mu", SIGNER, 5, "rc111zh"),
#endif
};
static void list(void) {}
#endif

static const struct ct_lib lib = {CT_ABI, TEXT(LIB), sizeof ops / sizeof *ops, ops};
const struct ct_lib *ct_open(const char *arg) {
    for (size_t i = 0; i < sizeof public; i++) public[i] = i * 37;
    for (size_t i = 0; i < sizeof pattern; i++) pattern[i] = "\3\1\3\0\2\3\0"[i % 7];
    for (size_t i = 0; i < sizeof hint; i++) hint[i] = i % 61 == 0;
#if defined(__APPLE__)
    dit = 1;
#elif defined(__aarch64__)
    dit = getauxval(AT_HWCAP) >> 24 & 1;
#endif
    stale = !strcmp(arg, "stale"), taint = stale || !strcmp(arg, "taint");
    list();
    return &lib;
}
