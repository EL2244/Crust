/* The processor's side: a traced child, whose image is the linked program, runs single instructions from given states. */
#define _GNU_SOURCE
#include <lean/lean.h>
#include <elf.h>
#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/auxv.h>
#include <sys/mman.h>
#include <sys/ptrace.h>
#include <sys/syscall.h>
#include <sys/uio.h>
#include <sys/user.h>
#include <sys/wait.h>
#include <unistd.h>
typedef uint64_t u64; typedef unsigned char u8;
static unsigned long base(void) { static unsigned long b; if (!b) b = getenv("BASE") ? strtoul(getenv("BASE"), 0, 16) : 0x20000000; return b; }      /* where the shared memory lies */
#define BASE base()
#define SHM (16ul << 20)
#define N 288
static pid_t pid, leader; static int pm, fd; static u8 *shm; static u64 sysat, seen[N], fpmask, srmask;
static void die(const char *s) { perror(s); exit(3); }
static long pt(long r, void *a, void *d) { long e = ptrace(r, pid, a, d); if (e < 0) { fprintf(stderr, "ptrace %ld %p: ", r, a); die(""); } return e; }
static size_t rs(long r, long nt, void *p, size_t n) { struct iovec v = {p, n}; pt(r, (void *)nt, &v); return v.iov_len; }
static int stop(void) { int st; if (waitpid(pid, &st, __WALL) < 0) die("wait"); if (!WIFSTOPPED(st)) { fprintf(stderr, "child gone %x\n", st); exit(3); } return WSTOPSIG(st); }
static u64 s;
/* SplitMix64 */
static u64 rnd(void) { u64 z = s += 0x9e3779b97f4a7c15; z = (z ^ z >> 30) * 0xbf58476d1ce4e5b9; z = (z ^ z >> 27) * 0x94d049bb133111eb; return z ^ z >> 31; }
static u8 xs[1 << 15] __attribute__((aligned(64))), xo[1 << 15] __attribute__((aligned(64))); static size_t xn;
static struct user_regs_struct g0, gi;   /* at the start; as last set */
static u64 xseed;                        /* for the state that the model does not have */
#ifdef __x86_64__
#include <cpuid.h>
static unsigned off[10]; static u64 xcr0;
#define R(g) {&g.rax, &g.rcx, &g.rdx, &g.rbx, &g.rsp, &g.rbp, &g.rsi, &g.rdi, &g.r8, &g.r9, &g.r10, &g.r11, &g.r12, &g.r13, &g.r14, &g.r15}
static void probe(void) { unsigned a, b, c, d; for (int i = 2; i < 10; i++) { __cpuid_count(13, i, a, b, c, d); off[i] = a ? b : 0; }
  __asm__("xgetbv" : "=a"(a), "=d"(d) : "c"(0)); xcr0 = a; xn = rs(PTRACE_GETREGSET, NT_X86_XSTATE, xs, sizeof xs);
  for (int l = 0; l < 21; l++) seen[l] = 1;
  int z = (xcr0 & 0xe0) == 0xe0;
  for (int l = 24; l < N; l++) seen[l] = z || (l >= 32 && l < 160 && l % 8 < 4); }
static u8 *lane(u8 *x, int r, int l) { return r >= 16 ? x + off[7] + 64 * (r - 16) + 8 * l : l < 2 ? x + 160 + 16 * r + 8 * l : l < 4 ? x + off[2] + 16 * r + 8 * (l - 2) : x + off[6] + 32 * r + 8 * (l - 4); }
static void put(const u64 *p, u64 pc, int df) {
  struct user_regs_struct g = g0; unsigned long long *r[] = R(g); for (int i = 0; i < 16; i++) *r[i] = p[i];
  u64 k = s; s = xseed; u64 e = rnd();
  g.rip = pc; g.orig_rax = -1; g.eflags = 0x202 | p[16] | p[17] << 6 | p[18] << 7 | p[19] << 11 | (e & 0x14) | (df ? e & 0x400 : 0);
  *(uint16_t *)xs = 0x37f; *(uint16_t *)(xs + 2) = e >> 16 & 0x7f00; xs[4] = e >> 32;
  for (int i = 0; i < 8; i++) { *(u64 *)(xs + 32 + 16 * i) = rnd(); *(u64 *)(xs + 40 + 16 * i) = rnd() & 0xffff; }
  s = k; *(uint32_t *)(xs + 24) = p[20];
  for (int l = 24; l < N; l++) if (seen[l]) *(u64 *)(l < 32 ? xs + off[5] + 8 * (l - 24) : lane(xs, (l - 32) / 8, l % 8)) = p[l];
  *(u64 *)(xs + 512) |= xcr0 & 0xe7;
  gi = g; pt(PTRACE_SETREGS, 0, &g); rs(PTRACE_SETREGSET, NT_X86_XSTATE, xs, xn); }
static void get(u64 *p) {
  struct user_regs_struct g; pt(PTRACE_GETREGS, 0, &g); rs(PTRACE_GETREGSET, NT_X86_XSTATE, xo, sizeof xo);
  unsigned long long *r[] = R(g); for (int i = 0; i < 16; i++) p[i] = *r[i];
  p[16] = g.eflags & 1; p[17] = g.eflags >> 6 & 1; p[18] = g.eflags >> 7 & 1; p[19] = g.eflags >> 11 & 1; p[20] = *(uint32_t *)(xo + 24);
  for (int l = 24; l < N; l++) if (seen[l]) p[l] = *(u64 *)(l < 32 ? xo + off[5] + 8 * (l - 24) : lane(xo, (l - 32) / 8, l % 8));
  p[N] = g.rip; u64 x = 0;     /* bits: 1 other flags than CF PF AF ZF SF OF, 2 segments, 4 x87, 8 PKRU; 256 PF, 512 AF changed */
  if ((g.eflags ^ gi.eflags) & ~0x108d5ul) x |= 1;
  if (g.fs_base != gi.fs_base || g.gs_base != gi.gs_base || g.cs != gi.cs || g.ss != gi.ss || g.ds != gi.ds || g.es != gi.es || g.fs != gi.fs || g.gs != gi.gs) x |= 2;
  if (memcmp(xs, xo, 5)) x |= 4; for (int i = 0; i < 8; i++) if (memcmp(xs + 32 + 16 * i, xo + 32 + 16 * i, 10)) x |= 4;
  if (off[9] && (xcr0 & 512) && memcmp(xs + off[9], xo + off[9], 4)) x |= 8;
  x |= ((g.eflags ^ gi.eflags) >> 2 & 1) << 8 | ((g.eflags ^ gi.eflags) >> 4 & 1) << 9;
  p[N + 2] = x; p[N + 5] = *(u64 *)(xo + 512); p[N + 6] = g.eflags; }
static void adopt(void) { pt(PTRACE_GETREGS, 0, &gi); rs(PTRACE_GETREGSET, NT_X86_XSTATE, xs, sizeof xs); }
static u64 inject(u64 n, u64 a, u64 b, u64 c, u64 d, u64 e, u64 f) { struct user_regs_struct g = g0;
  g.rax = n; g.rdi = a; g.rsi = b; g.rdx = c; g.r10 = d; g.r8 = e; g.r9 = f; g.rip = sysat; g.orig_rax = -1;
  pt(PTRACE_SETREGS, 0, &g); pt(PTRACE_SINGLESTEP, 0, 0); stop(); pt(PTRACE_GETREGS, 0, &g); return g.rax; }
static const u8 pat[] = {0x0f, 0x05}, trapb[] = {0xcc}; enum { STEP = 1 };
static void shape(u64 *p, int fp) { for (int i = 16; i < 20; i++) p[i] = rnd() & 1; u64 r = rnd();
  p[20] = fp ? 0x1fbf : (r & 3) == 0 ? 0x1f80 | (r >> 8 & 0x3f) : (r & 3) == 1 ? 0x1fbf : r >> 8 & 0xffff; }
static void getg(void) { pt(PTRACE_GETREGS, 0, &g0); }
#define PC(g) g.rip
#else
#include <asm/ptrace.h>
static int vq, dit; static u64 tls0;
#define X(n) (32 + 8 * (n) + 7)
#define V(n, l) (32 + 8 * (n) + (l))
static void probe(void) { u64 h = getauxval(AT_HWCAP); dit = h >> 24 & 1;
  if (h >> 22 & 1) { rs(PTRACE_GETREGSET, NT_ARM_SVE, xs, sizeof xs); vq = ((struct user_sve_header *)xs)->vl / 16; }
  for (int l = 16; l < 21; l++) seen[l] = 1;
  for (int n = 0; n < 32; n++) { for (int l = 0; l < (vq > 1 ? 4 : 2); l++) seen[V(n, l)] = 1; seen[X(n)] = 1; if (n < 16 && vq) seen[V(n, 4)] = 1; }
  seen[V(31, 5)] = 1; seen[V(31, 6)] = dit; rs(PTRACE_GETREGSET, NT_ARM_TLS, &tls0, 8); if (vq > 2) die("vector length");
  if (getenv("NOPAC")) { long k = 0; rs(PTRACE_SETREGSET, 0x40a, &k, 8); } }      /* NT_ARM_PAC_ENABLED_KEYS */
static u64 ffr;
static void put(const u64 *p, u64 pc, int df) {
  struct user_regs_struct g = g0; for (int i = 0; i < 31; i++) g.regs[i] = p[X(i)];
  g.sp = p[V(31, 5)]; g.pc = pc; g.pstate = (g0.pstate & 0x1000) | p[18] << 31 | p[17] << 30 | p[16] << 29 | p[19] << 28 | (dit ? p[V(31, 6)] << 24 : 0);
  gi = g; rs(PTRACE_SETREGSET, NT_PRSTATUS, &g, sizeof g);
  if (vq) { struct user_sve_header *h = (void *)xs; memset(xs, 0, SVE_PT_SIZE(vq, SVE_PT_REGS_SVE)); h->size = h->max_size = SVE_PT_SIZE(vq, SVE_PT_REGS_SVE); h->vl = h->max_vl = 16 * vq; h->flags = SVE_PT_REGS_SVE;
    for (int n = 0; n < 32; n++) memcpy(xs + SVE_PT_SVE_ZREG_OFFSET(vq, n), p + V(n, 0), 16 * vq);
    for (int n = 0; n < 16; n++) memcpy(xs + SVE_PT_SVE_PREG_OFFSET(vq, n), p + V(n, 4), 2 * vq);
    ffr = (1ul << xseed % (16 * vq + 1)) - 1; memcpy(xs + SVE_PT_SVE_FFR_OFFSET(vq), &ffr, 2 * vq);
    memcpy(xs + SVE_PT_SVE_FPSR_OFFSET(vq), p + X(31), 4); memcpy(xs + SVE_PT_SVE_FPCR_OFFSET(vq), p + 20, 4);
    rs(PTRACE_SETREGSET, NT_ARM_SVE, xs, h->size);
  } else { struct user_fpsimd_struct f = {0}; for (int n = 0; n < 32; n++) memcpy(&f.vregs[n], p + V(n, 0), 16);
    f.fpsr = p[X(31)]; f.fpcr = p[20]; rs(PTRACE_SETREGSET, NT_PRFPREG, &f, sizeof f); } }
static void get(u64 *p) {
  struct user_regs_struct g; rs(PTRACE_GETREGSET, NT_PRSTATUS, &g, sizeof g); u64 x = 0, t = 0; /* bits: 1 other bits of PSTATE, 2 TPIDR, 4 FFR, 16 no SVE state */
  for (int i = 0; i < 31; i++) p[X(i)] = g.regs[i];
  p[V(31, 5)] = g.sp; p[N] = g.pc; p[18] = g.pstate >> 31 & 1; p[17] = g.pstate >> 30 & 1; p[16] = g.pstate >> 29 & 1; p[19] = g.pstate >> 28 & 1; if (dit) p[V(31, 6)] = g.pstate >> 24 & 1;
  if ((g.pstate ^ gi.pstate) & ~0xf1200000ul) x |= 1;      /* bit 21 is the step itself */
  struct user_fpsimd_struct *f = (void *)xo;
  if (vq) { rs(PTRACE_GETREGSET, NT_ARM_SVE, xo, sizeof xo); struct user_sve_header *h = (void *)xo;
    if ((h->flags & SVE_PT_REGS_MASK) == SVE_PT_REGS_SVE) { f = 0;
      for (int n = 0; n < 32; n++) memcpy(p + V(n, 0), xo + SVE_PT_SVE_ZREG_OFFSET(vq, n), 16 * vq);
      for (int n = 0; n < 16; n++) { p[V(n, 4)] = 0; memcpy(p + V(n, 4), xo + SVE_PT_SVE_PREG_OFFSET(vq, n), 2 * vq); }
      memcpy(&t, xo + SVE_PT_SVE_FFR_OFFSET(vq), 2 * vq); if (t != ffr) x |= 4;
      p[X(31)] = *(uint32_t *)(xo + SVE_PT_SVE_FPSR_OFFSET(vq)); p[20] = *(uint32_t *)(xo + SVE_PT_SVE_FPCR_OFFSET(vq));
    } else { f = (void *)(xo + SVE_PT_FPSIMD_OFFSET); x |= 16; for (int n = 0; n < 32; n++) { if (vq > 1) p[V(n, 2)] = p[V(n, 3)] = 0; if (n < 16) p[V(n, 4)] = 0; } }
  } else rs(PTRACE_GETREGSET, NT_PRFPREG, xo, sizeof *f);
  if (f) { for (int n = 0; n < 32; n++) memcpy(p + V(n, 0), &f->vregs[n], 16); p[X(31)] = f->fpsr; p[20] = f->fpcr; }
  rs(PTRACE_GETREGSET, NT_ARM_TLS, &t, 8); if (t != tls0) x |= 2;
  p[N + 2] = x; p[N + 5] = 0; p[N + 6] = g.pstate; }
static void adopt(void) { rs(PTRACE_GETREGSET, NT_PRSTATUS, &gi, sizeof gi); gi.pstate &= ~0xc00ul; /* BTYPE of the call */ rs(PTRACE_GETREGSET, NT_ARM_TLS, &tls0, 8); ffr = 0;
  if (vq) { rs(PTRACE_GETREGSET, NT_ARM_SVE, xo, sizeof xo); if ((((struct user_sve_header *)xo)->flags & SVE_PT_REGS_MASK) == SVE_PT_REGS_SVE) memcpy(&ffr, xo + SVE_PT_SVE_FFR_OFFSET(vq), 2 * vq); } }
static u64 inject(u64 n, u64 a, u64 b, u64 c, u64 d, u64 e, u64 f) { struct user_regs_struct g = g0;
  g.regs[8] = n; g.regs[0] = a; g.regs[1] = b; g.regs[2] = c; g.regs[3] = d; g.regs[4] = e; g.regs[5] = f; g.pc = sysat;
  rs(PTRACE_SETREGSET, NT_PRSTATUS, &g, sizeof g); pt(PTRACE_SINGLESTEP, 0, 0); stop(); rs(PTRACE_GETREGSET, NT_PRSTATUS, &g, sizeof g); return g.regs[0]; }
static const u8 pat[] = {1, 0, 0, 0xd4}, trapb[] = {0, 0, 0x20, 0xd4}; enum { STEP = 4 };
static void shape(u64 *p, int fp) { for (int i = 16; i < 20; i++) p[i] = rnd() & 1;
  p[20] = fp || rnd() & 1 ? 0 : rnd() & fpmask; p[X(31)] = rnd() & srmask; p[V(31, 6)] = dit & rnd();
  if (vq) for (int n = 0; n < 16; n++) p[V(n, 4)] = rnd() & ((1ul << 16 * vq) - 1) & (rnd() & 1 ? ~0ul : 0x0101010101010101); }
static void getg(void) { rs(PTRACE_GETREGSET, NT_PRSTATUS, &g0, sizeof g0); }
#define PC(g) g.pc
#endif
static lean_object *ok(lean_object *o) { return lean_io_result_mk_ok(o); }
static lean_object *bytes(const void *p, size_t n) { lean_object *o = lean_alloc_sarray(1, n, n); if (p) memcpy(lean_sarray_cptr(o), p, n); return o; }
static int step(void) { for (;;) { pt(PTRACE_SINGLESTEP, 0, 0); int g = stop(); if (g != SIGURG && g != SIGCHLD && g != SIGWINCH && g != SIGPROF) return g == SIGTRAP ? 0 : g; } }

LEAN_EXPORT uint64_t hw_base(lean_object *u) { return BASE; }
LEAN_EXPORT uint64_t hw_get(b_lean_obj_arg b, size_t i) { return ((u64 *)lean_sarray_cptr(b))[i]; }
LEAN_EXPORT lean_object *hw_set(lean_object *b, size_t i, uint64_t v) { if (!lean_is_exclusive(b)) b = lean_copy_byte_array(b); ((u64 *)lean_sarray_cptr(b))[i] = v; return b; }
/* slots (16 bits each) at which two arrays differ, in units of w bytes, among the first n */
LEAN_EXPORT lean_object *hw_diff(b_lean_obj_arg a, b_lean_obj_arg b, size_t w, size_t n) { static uint32_t o[1 << 20]; size_t k = 0; const u8 *x = lean_sarray_cptr(a), *y = lean_sarray_cptr(b);
  if (memcmp(x, y, w * n)) for (size_t i = 0; i < n; i++) if (memcmp(x + w * i, y + w * i, w)) o[k++] = i;
  lean_object *r = lean_alloc_array(k, k); for (size_t i = 0; i < k; i++) lean_array_set_core(r, i, lean_box(o[i])); return r; }
LEAN_EXPORT lean_object *hw_start(b_lean_obj_arg argv) {
  fd = syscall(SYS_memfd_create, "arena", 0); if (fd < 0 || ftruncate(fd, SHM)) die("memfd"); shm = mmap(0, SHM, 3, MAP_SHARED, fd, 0);
  char *av[32] = {0}; for (size_t i = 0; i < lean_array_size(argv); i++) av[i] = (char *)lean_string_cstr(lean_array_get_core(argv, i));
  pid = leader = fork(); if (!pid) { if (ptrace(PTRACE_TRACEME, 0, 0, 0)) die("traceme"); execv(av[0], av); die("exec"); }
  stop(); pt(PTRACE_SETOPTIONS, 0, (void *)(PTRACE_O_EXITKILL | PTRACE_O_TRACECLONE)); char n[64]; sprintf(n, "/proc/%d/mem", pid); pm = open(n, O_RDWR); if (pm < 0) die("mem");
  getg(); probe(); u8 b[4]; for (sysat = PC(g0) & ~0xffful; ; sysat += STEP) { if (pread(pm, b, sizeof pat, sysat) != sizeof pat) die("no system call in the text"); if (!memcmp(b, pat, sizeof pat)) break; }
  u64 r[N]; for (int i = 0; i < N; i++) r[i] = seen[i]; return ok(bytes(r, sizeof r)); }
LEAN_EXPORT lean_object *hw_map(uint64_t a, uint64_t n) { if (inject(SYS_mmap, a, n, 3, MAP_SHARED | MAP_FIXED, fd, a - BASE) != a) die("map"); return ok(lean_box(0)); }
LEAN_EXPORT lean_object *hw_unmap(uint64_t a, uint64_t n) { if (inject(SYS_munmap, a, n, 0, 0, 0, 0)) die("unmap"); return ok(lean_box(0)); }
/* an empty array if the bytes are not mapped */
LEAN_EXPORT lean_object *hw_read(uint64_t a, uint64_t n, uint8_t shared) { if (shared) return ok(bytes(shm + a - BASE, n));
  lean_object *o = bytes(0, n); if (pread(pm, lean_sarray_cptr(o), n, a) != n) { lean_dec(o); o = bytes(0, 0); } return ok(o); }
LEAN_EXPORT lean_object *hw_write(uint64_t a, b_lean_obj_arg b) { size_t n = lean_sarray_size(b);
  if (a >= BASE && a < BASE + SHM) memcpy(shm + a - BASE, lean_sarray_cptr(b), n); else if (pwrite(pm, lean_sarray_cptr(b), n, a) != n) die("write"); return ok(lean_box(0)); }
static u64 pool[8];
static u64 edge(void) { u64 r = rnd(), b = 1ull << (r & 63); switch (r >> 6 & 7) {
  case 0: return 0; case 1: return ~0ull; case 2: return b; case 3: return b - 1; case 4: return -b; case 5: return ~b; case 6: return b + 1; default: return 1ull << (r & 32 ? 63 : 31); } }
static u64 dbl(void) { u64 r = rnd(), m = rnd() >> 12; int k = r & 63; if (k < 52) m = m >> k << k; return (r >> 63 << 63) | (u64)(1000 + (r >> 8) % 120) << 52 | m; }
static u64 special(void) { static const u64 t[] = {0, 0x7ff0000000000000, 0x7ff8000000000001, 0x7ff0000000000002, 1, 0x000fffffffffffff, 0x0010000000000000, 0x7fefffffffffffff,
  0x3ff0000000000000, 0x3fe0000000000000, 0x3ff8000000000000, 0x4330000000000000, 0x1ff0000000000001, 0x2000000000000000, 0x5ff0000000000000, 0x3fd0000000000000}; u64 r = rnd(); return t[r & 15] | r >> 63 << 63; }
static u64 octets(void) { static const u8 t[] = {0, 1, 0x7f, 0x80, 0xff, 0xfe, 0x40, 0x0f, 0x10, 0x1f, 0x20, 0x3f, 0x21, 0x30, 0x11, 0x41}; u64 v = 0, r = rnd(); for (int i = 0; i < 8; i++) v = v << 8 | t[r >> 4 * i & 15]; return v; }
enum { MODES = 20 };
static u64 word(int m) { u64 r; switch (m) {
  case 0: return rnd(); case 1: return edge(); case 2: return rnd() & 127; case 3: return dbl(); case 4: return special(); case 5: return octets();
  case 6: return pool[rnd() & 7]; case 7: return rnd() >> (rnd() & 63); case 8: return rnd() & 1 ? dbl() : special();
  case 9: return rnd() & 1 ? (u64)(uint32_t)rnd() : (u64)(int64_t)(int32_t)rnd();
  case 10: r = rnd(); return (1ull << (44 + r % 10)) + (r >> 8) % 5 - 2 + (r & 1ull << 40 ? rnd() << 52 : 0);     /* limbs at the edges of 52 bits */
  case 11: return rnd() & (u64[]){~0ull, ~0ull, 63, 0x1f0000001f, 0xf000f000f000f}[rnd() % 5];
  case 12: return rnd() & 0xffff; case 13: return (rnd() & 0x0000ffff0000ffff) | (rnd() & 7 ? 0 : 1ull << (16 + rnd() % 16) << (rnd() & 32));
  case 14: r = rnd(); return r & 1 ? pool[r >> 1 & 7] : r & 2 ? pool[r >> 2 & 7] ^ rnd() << 32 : pool[r >> 2 & 7] ^ 1ull << (r >> 8 & 63);   /* equal, equal below, or one bit apart */
  case 15: return rnd() & 0x3f3f3f3f3f3f3f3f; case 16: return rnd() & rnd() & rnd() & rnd(); case 17: return rnd() | rnd() | rnd() | rnd();
  case 18: return rnd() & 3; default: return word(rnd() % 19); } }
/* a state, and n words of shared memory from a on; consts: constants of the instruction */
LEAN_EXPORT lean_object *hw_gen(uint64_t seed, uint64_t t, uint8_t fp, b_lean_obj_arg consts, uint64_t a, uint64_t n) {
  s = seed; s = rnd() ^ t; s = rnd(); xseed = rnd(); int m = t % MODES; size_t nc = lean_sarray_size(consts) / 8; u64 *c = (u64 *)lean_sarray_cptr(consts);
  if (fp) m = (int[]){3, 3, 3, 8, 8, 4, 0, 6, 19, 3, 8, 7, 3, 3, 14, 3, 8, 3, 6, 3}[m];
  int pmode = fp ? 8 : t / MODES % 3 ? 19 : (int[]){1, 18, 10, 2}[rnd() & 3];
  for (int i = 0; i < 8; i++) pool[i] = !fp && nc && rnd() & 1 ? (rnd() & 1 ? c[rnd() % nc] : -c[rnd() % nc]) + (u64[]){0, 0, 1ull << 63, 1ull << 63, 1ull << 31, 1ull << 32}[rnd() % 6] + rnd() % 3 - 1 : word(pmode == 6 || pmode == 14 ? 0 : pmode);
  if (!fp && !(rnd() & 3)) pool[1] = (rnd() & 1 ? pool[0] : -pool[0]) + (rnd() << 63) + rnd() % 3 - 1;
  if (rnd() & 1) for (int i = 2; i < 8; i++) pool[i] = pool[i & 1];
  if (fp) pool[3] = pool[2] ^ 1ull << 63;
  lean_object *o = bytes(0, 8 * N); u64 *p = (u64 *)lean_sarray_cptr(o);
  for (int i = 0; i < N; i++) p[i] = word(m);
  for (int i = 24; i < 32; i++) if (rnd() & 1) p[i] = rnd();
  for (u64 i = 0; i < n; i++) ((u64 *)(shm + a - BASE))[i] = word(m);
  shape(p, fp); return ok(o); }
LEAN_EXPORT lean_object *hw_rnd(void) { return ok(lean_box_uint64(rnd())); }
static u64 last[N + 8];
static lean_object *after(uint64_t n) { int g = 0; while (n-- && !g) g = step(); get(last); last[N + 1] = g; last[N + 3] = last[N + 4] = 0;
  if (g) { siginfo_t i; pt(PTRACE_GETSIGINFO, 0, &i); last[N + 3] = (u64)i.si_addr; last[N + 4] = i.si_code; } return ok(bytes(last, sizeof last)); }
/* 288 words, then the address, the signal, changes outside the model, the signal's address and code */
LEAN_EXPORT lean_object *hw_step(b_lean_obj_arg pre, uint64_t pc, uint64_t n, uint8_t df) { memcpy(last, lean_sarray_cptr(pre), 8 * N); put(last, pc, df); return after(n); }
LEAN_EXPORT lean_object *hw_next(uint64_t n) { return after(n); }
/* at full speed, up to the next signal */
LEAN_EXPORT lean_object *hw_run(void) { pt(PTRACE_CONT, 0, 0); int g = stop(); get(last); last[N + 1] = g; return ok(bytes(last, sizeof last)); }
LEAN_EXPORT lean_object *hw_masks(uint64_t fp, uint64_t sr) { fpmask = fp; srmask = sr; return ok(lean_box(0)); }

/* Real runs: the program runs until a thread reaches one of the addresses; the state there comes back (empty at the end).  While that thread is stepped, the others are stopped. */
static u64 bp[64]; static u8 old[64][4]; static int nb; static pid_t th[256]; static int nt, held;
static void marks(int on) { for (int i = 0; i < nb; i++) if (pwrite(pm, on ? trapb : old[i], sizeof trapb, bp[i]) != sizeof trapb) die("mark"); }
static int known(pid_t p) { for (int i = 0; i < nt; i++) if (th[i] == p) return 1; th[nt++] = p; return 0; }
static void gone(pid_t p) { for (int i = 0; i < nt; i++) if (th[i] == p) th[i] = th[--nt]; }
static int pend[256];
LEAN_EXPORT lean_object *hw_until(b_lean_obj_arg at) {
  if (!nb) { nb = lean_sarray_size(at) / 8; for (int i = 0; i < nb; i++) { bp[i] = ((u64 *)lean_sarray_cptr(at))[i]; pread(pm, old[i], sizeof trapb, bp[i]); } known(leader); held = 1; }
  marks(1); for (int i = 0; i < nt; i++) { ptrace(PTRACE_CONT, th[i], 0, (void *)(long)pend[i]); pend[i] = 0; }
  for (;;) { int st; pid_t p = waitpid(-1, &st, __WALL); if (p < 0) return ok(bytes(0, 0));
    if (!WIFSTOPPED(st)) { gone(p); if (p == leader) { fprintf(stderr, "program ended with status %x\n", st); return ok(bytes(0, 0)); } continue; }
    int g = WSTOPSIG(st), was = known(p);
    if (st >> 16 || (g == SIGSTOP)) { (void)was; ptrace(PTRACE_CONT, p, 0, 0); continue; }
    if (g != SIGTRAP) { ptrace(PTRACE_CONT, p, 0, (void *)(long)g); continue; }
    pid = p; break; }
  /* stop the others; one that has reached a mark is set back to it */
  for (int i = 0; i < nt; i++) if (th[i] != pid) { pid_t p = th[i]; syscall(SYS_tgkill, leader, p, SIGSTOP);
    for (;;) { int st; if (waitpid(p, &st, __WALL) < 0 || !WIFSTOPPED(st)) { gone(p); i--; break; } int g = WSTOPSIG(st);
      if (g == SIGSTOP && !(st >> 16)) break;
#ifdef __x86_64__
      if (st >> 16) ; else if (g == SIGTRAP) { struct user_regs_struct r; ptrace(PTRACE_GETREGS, p, 0, &r); r.rip--; ptrace(PTRACE_SETREGS, p, 0, &r); }
#endif
      ptrace(PTRACE_CONT, p, 0, (void *)(long)(st >> 16 || g == SIGTRAP ? 0 : g)); } }
  marks(0);
#ifdef __x86_64__
  struct user_regs_struct r; pt(PTRACE_GETREGS, 0, &r); r.rip--; pt(PTRACE_SETREGS, 0, &r);
#endif
  adopt(); memset(last, 0, sizeof last); get(last); return ok(bytes(last, sizeof last)); }
