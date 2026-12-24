/* Runs the ends of the routines on limbs whose carries no scalar brings about: units are found by their labels (nm) and
 * called, or entered with other limbs on the stack. It also looks at registers that routines clear. x86-64, Linux. */
#define main tests
#include "routine_test.c"
#undef main
#include <cpuid.h>
#include <unistd.h>

static uint8_t *label(const char *name) {
  char command[64], kind, found[200];
  unsigned long at;
  uint8_t *r = 0;
  snprintf(command, sizeof command, "nm /proc/%d/exe", getpid());
  FILE *f = popen(command, "r");
  while (fscanf(f, "%lx %c %199s", &at, &kind, found) == 3 || fscanf(f, "%*[^\n]") != EOF)
    if (!strcmp(found, name)) r = (uint8_t *)at;
  pclose(f);
  return r;
}

/* value is the sum of limbs, each of either sign, at their places, modulo p. */
static number value(const int64_t *limb, int stride, const int *place, int count) {
  number r[2] = {nought, nought};
  for (int i = 0; i < count; i++) {
    number x = nought;
    int64_t l = limb[i * stride];
    uint64_t size = (uint64_t)(l < 0 ? -l : l);
    x.w[place[i] / 64] = size << place[i] % 64;
    if (place[i] % 64) x.w[place[i] / 64 + 1] = size >> (64 - place[i] % 64);
    r[l < 0] = sum(r[l < 0], x);
  }
  r[0] = sum(times(unity, r[0], p), difference(p, times(unity, r[1], p)));
  return times(unity, r[0], p);
}
static number words(const uint64_t *w, int count) {
  number r = nought;
  memcpy(r.w, w, 8 * (size_t)count);
  return times(unity, r, p);
}

/* limb is 0, all ones, just above that, or anything, up to most. */
static int64_t limb(int width, int64_t most) {
  int64_t full = (1ll << width) - 1, kinds[] = {0, full, full, full, full + 1, most, full - below(4), (int64_t)(random_word() % (uint64_t)(most + 1))};
  return kinds[below(8)];
}

static void call(const uint8_t *unit, void *to, const void *from, long count) {
  register void *r12 __asm__("r12") = to;
  register long r9 __asm__("r9") = count;
  __asm__ volatile("lea -128(%%rsp), %%rsp; call *%5; lea 128(%%rsp), %%rsp; vzeroupper"
                   : "+D"(to), "+S"(from), "+c"(count), "+r"(r12), "+r"(r9) : "b"(unit)
                   : "rax", "rdx", "r8", "r10", "r11", "cc", "memory", "xmm0", "xmm1", "xmm2", "xmm3", "xmm4", "xmm5", "xmm6",
                     "xmm7", "xmm8", "xmm9", "xmm10", "xmm11", "xmm12", "xmm13", "xmm14", "xmm15");
}

/* The unit of a comb on P-521 that only carries begins with a load of the vector at lanes words and a shift by 48. */
static void test_carry521(const char *prefix, int lanes) {
  static const int order[11] = {0, 7, 3, 10, 6, 2, 9, 5, 1, 8, 4}, width[11] = {48, 47, 48, 47, 47, 48, 47, 47, 48, 47, 47};
  int seen = 0, place[11] = {0};
  for (int i = 1; i < 11; i++) place[i] = place[i - 1] + width[i - 1];
  for (int k = 0; k < 40; k++) {
    char name[40];
    snprintf(name, sizeof name, "%s%d", prefix, k);
    uint8_t *unit = label(name), *end = unit;
    if (!unit) break;
    while (*end != 0xc3 || end[-1] == 0x62) end++;
    int products = 0, first = lanes == 4 ? !memcmp(unit, "\xc5\xfe\x6f\x46\x20", 5) : !memcmp(unit, "\x62\xf1\xfe\x48\x6f\x46\x01", 7);
    for (uint8_t *a = unit; a < unit + 120; a++) products |= *a == 0x62 && (a[4] == 0xb4 || a[4] == 0xb5);
    if (!first || products || unit[lanes == 4 ? 9 : 13] != 48) continue;
    seen++;
    for (int i = 0; i < 60; i++) {
      static int64_t in[88] __attribute__((aligned(64))), out[88] __attribute__((aligned(64)));
      int64_t a[11], b[11];
      for (int j = 0; j < 11; j++)
        for (int l = 0; l < lanes; l++) in[order[j] * lanes + l] = limb(width[j], (1ll << width[j]) + (1 << 15));
      call(unit, out, in, 0);
      for (int l = 0; l < lanes; l++) {
        for (int j = 0; j < 11; j++) a[j] = in[order[j] * lanes + l], b[j] = out[order[j] * lanes + l];
        for (int j = 0; j < 11; j++)
          if (b[j] < 0 || b[j] > 1ll << width[j]) FAIL("%s leaves a limb too large", name);
        if (!equal(value(a, 1, place, 11), value(b, 1, place, 11))) FAIL("%s changes a number", name);
      }
    }
  }
  if (seen != 1) FAIL("%d units of %s carry", seen, prefix);
}

/* The unit behind a routine of P-521 turns nine limbs of 58 bits into words. */
static void test_coordinate521(const char *name) {
  static const int place[9] = {0, 58, 116, 174, 232, 290, 348, 406, 464};
  uint8_t *unit = label(name);
  for (int i = 0; i < 500; i++) {
    int64_t in[9];
    uint64_t out[10];
    for (int j = 0; j < 9; j++) in[j] = limb(j < 8 ? 58 : 57, (1ll << (j < 8 ? 59 : 58)) - 1);
    call(unit, out, in, 1);
    if (!equal(value(in, 1, place, 9), words(out, 9))) FAIL("%s changes a number", name);
  }
}

/* The end of the routines in floating point turns centred limbs into words. */
static void test_coordinate_open(void) {
  static const int place[8] = {0, 48, 96, 144, 192, 240, 288, 336};
  uint8_t *unit = label("Lopen384chain_coordinate");
  for (int i = 0; i < 2000; i++) {
    int64_t in[32] = {0}, unit_of = (1ll << 47) + (1ll << 41);
    uint64_t out[7];
    for (int j = 0; j < 8; j++) {
      int64_t kinds[] = {0, 0, 0, 1, -1, unit_of, -unit_of, (int64_t)(random_word() % (uint64_t)(2 * unit_of)) - unit_of, 0xffffffff, -0xffffffffll, 1ll << 32};
      in[4 * j] = i % 8 || j < 2 || j > 6 ? kinds[below(11)] : 0;
    }
    call(unit, out, in, 1);
    if (!equal(value(in, 4, place, 8), words(out, 6))) FAIL("the end in floating point changes a number");
  }
}

/* TIMES on P-384 doubles in its last step for one scalar, and for none that differs from it in one word. */
static void test_near(void) {
  for (int i = 0; i < 12; i++) {
    number k = scalar_for(142), j = scalar_for(200 + i);
    k.w[i / 2] ^= 1ull << (i % 2 ? 62 : 5);
    multiply(TIMES, r384_times, k, j, of_g(j), 0);
    if (!is(r384_times, of_g(times(j, k, n)))) FAIL("a scalar near the one that doubles");
  }
}

/* BASE on P-384 meets other limbs where it begins to write its result, up to four times as large, as TIMES has them there. */
static int64_t other[32];
static void other_ends(int i) {
  for (int j = 0; j < 32; j++) other[j] = i % 2 && j >= 12 ? ((1ll + (j >= 28) * below(3)) << 48) - 1 : limb(48, 35ll << 45);
  for (int l = 0; l < 4 && i % 4 == 1; l++) other[l] = (other[28 + l] >> 48 << 32) + below(3), other[4 + l] = below(2);
}
static void swap(int signal, siginfo_t *info, void *context) {
  greg_t *r = ((ucontext_t *)context)->uc_mcontext.gregs;
  uint8_t *at = (uint8_t *)--r[16]; /* rip */
  int32_t offset;
  (void)signal, (void)info;
  *at = 0xc5;
  memcpy(&offset, at + 5, 4);
  memcpy((char *)r[15] + offset, other, sizeof other); /* rsp */
}
static void test_end384(enum code code, int r, const char *name) {
  static const int place[8] = {0, 48, 96, 144, 192, 240, 288, 336};
  static char aside[65536];
  uint8_t *at = label(name), *from = at;
  while (memcmp(at, "\xc5\xfe\x6f\x84\x24", 5) || memcmp(at + 9, "\xc4\xe2\x7d\x59", 4))
    if (++at > from + 4096) FAIL("no end behind %s", name);
  mprotect((void *)((uintptr_t)at & -4096ul), 4096, PROT_READ | PROT_WRITE | PROT_EXEC);
  sigaltstack(&(stack_t){.ss_sp = aside, .ss_size = sizeof aside}, 0);
  sigaction(SIGTRAP, &(struct sigaction){.sa_sigaction = swap, .sa_flags = SA_SIGINFO | SA_ONSTACK}, 0);
  point g = of_g(unity);
  for (int i = 0; i < 400; i++) {
    other_ends(i);
    *at = 0xcc;
    multiply(code, r, unity, unity, g, 0);
    for (int l = 0; l < 3; l++)
      if (!equal(*slot(WORK + l), value(other + l, 4, place, 8))) FAIL("the end behind %s changes a number", name);
  }
}

static void on(int bits, unsigned cpu) {
  fastp_init(&storage, &work, bits, cpu);
  memcpy(m.w, c->constants, sizeof c->constants);
  p = *slot(P), n = *slot(N);
}

/* The tests below stop a routine at places that the listing shows, and change its registers there. */
static struct {
  uint8_t *at, old;
  int reg[8], kind;
} sites[400];
static int found, stops, here, labels;
static char text[40][100]; /* the last lines of the listing, the newest first */
static uint8_t *address[40];

/* each_line calls f for each instruction under a label that begins with prefix. */
static void each_line(const char *prefix, void (*f)(void)) {
  char command[80], line[300], name[200] = "";
  unsigned long at;
  snprintf(command, sizeof command, "objdump -d --no-show-raw-insn /proc/%d/exe", getpid());
  FILE *listing = popen(command, "r");
  found = stops = 0;
  while (fgets(line, sizeof line, listing)) {
    if ((sscanf(line, "%*x <%199[^>]", name) == 1 && ++labels) || strncmp(name, prefix, strlen(prefix))) continue;
    memmove(text + 1, text, 39 * sizeof *text), memmove(address + 1, address, 39 * sizeof *address);
    if (sscanf(line, " %lx: %99[^\n]", &at, *text) == 2) *address = (uint8_t *)at, f();
  }
  pclose(listing);
}
static void stop_at(void (*handler)(int, siginfo_t *, void *)) {
  static char aside[65536];
  sigaltstack(&(stack_t){.ss_sp = aside, .ss_size = sizeof aside}, 0);
  sigaction(SIGTRAP, &(struct sigaction){.sa_sigaction = handler, .sa_flags = SA_SIGINFO | SA_ONSTACK}, 0);
  for (int i = 0; i < found; i++) {
    mprotect((void *)((uintptr_t)sites[i].at & -4096ul), 4096, PROT_READ | PROT_WRITE | PROT_EXEC);
    if (*sites[i].at != 0xcc) sites[i].old = *sites[i].at;
    *sites[i].at = 0xcc;
  }
}
/* stopped takes the trap away and says at which place it stood. */
static int stopped(void *context) {
  uint8_t *at = (uint8_t *)--((ucontext_t *)context)->uc_mcontext.gregs[16]; /* rip */
  int i = 0;
  while (sites[i].at != at) i++;
  *at = sites[i].old, stops++;
  return i;
}
static int64_t *lane(void *context, int reg, int l) {
  char *saved = (char *)((ucontext_t *)context)->uc_mcontext.fpregs;
  unsigned size, at, c_, d;
  __cpuid_count(13, reg > 15 ? 7 : l > 3 ? 6 : 2, size, at, c_, d);
  if (reg < 16 && l > 3) return (int64_t *)(saved + at + 32 * reg + 8 * (l - 4));
  return (int64_t *)(reg > 15 ? saved + at + 64 * (reg - 16) + 8 * l : saved + (l < 2 ? 160 : at) + 16 * reg + 8 * (l % 2));
}

/* TIMES on P-384 has the limbs of its result in registers where it begins to carry them. */
static void find_end(void) {
  int a, b;
  if (!found && !strncmp(text[2], "vpbroadcastq", 12) && sscanf(text[0], "vpsraq $0x30,%%ymm%d", &a) == 1)
    sites[0].at = address[1], sites[0].reg[0] = a, found = here = 1;
  else if (found && here < 8 && sscanf(text[0], "vpaddq %%ymm%d,%%ymm%d", &a, &b) == 2)
    sites[0].reg[here++] = b;
}
static void other_limbs(int signal, siginfo_t *info, void *context) {
  (void)signal, (void)info, stopped(context);
  for (int j = 0; j < 32; j++) *lane(context, sites[0].reg[j / 4], j % 4) = other[j];
}
static void test_end_times384(void) {
  static const int place[8] = {0, 48, 96, 144, 192, 240, 288, 336};
  each_line("Lfastp384_times_column", find_end);
  if (here != 8) FAIL("no end of TIMES on P-384");
  for (int i = 0; i < 400; i++) {
    other_ends(i), stop_at(other_limbs);
    multiply(TIMES, r384_times, unity, unity, of_g(unity), 0);
    for (int l = 0; l < 3; l++)
      if (!equal(*slot(WORK + l), value(other + l, 4, place, 8))) FAIL("the end of TIMES on P-384 changes a number");
  }
}

/* A number of P-521 in three vectors a, b, c is carried from a to b, from b to c and from c to the next lane of a; the
 * last lane of b has the top limb. The same number with a unit moved down from the next limb has to give the same point. */
static void find_carry(void) {
  int a, b, c_, mask;
  if (sscanf(text[2], "valignq $0x3,%%ymm%d,%%ymm%d", &b, &c_) != 2 || sscanf(text[0], "vpsrlq $0x2f,%%ymm%d", &a) != 1) return;
  for (int i = 3, from, masked = 0; i < 9; i++) {
    if (sscanf(text[i], "vpandq %%ymm%d,%%ymm%d", &mask, &from) != 2 || (from != a && from != b && from != c_) || ++masked < 3) continue;
    sites[found].at = address[i], sites[found].reg[0] = a, sites[found].reg[1] = b, sites[found++].reg[2] = c_;
    return;
  }
}
static void move_unit(int signal, siginfo_t *info, void *context) {
  (void)signal, (void)info;
  int *reg = sites[stopped(context)].reg, from = below(3), l = below(from < 2 ? 4 : 3), top = from == 1 && l == 3;
  int64_t *next = top ? lane(context, reg[0], 0) : from < 2 ? lane(context, reg[from + 1], l) : lane(context, reg[0], l + 1);
  if (*next) --*next, *lane(context, reg[from], l) += 1ll << (from < 2 && !top ? 47 : 48);
}
static void test_units521(enum code code, int r, const char *prefix) {
  each_line(prefix, find_carry);
  for (int i = 0; i < 24; i++) {
    number k = scalar_for(200 + i), j = code == BASE ? unity : scalar_for(230 + i);
    stops = 0, stop_at(move_unit);
    multiply(code, r, k, j, of_g(j), 0);
    if (!found || stops != found) FAIL("%d of %d carries behind %s", stops, found, prefix);
    if (!is(r, of_g(times(j, k, n)))) FAIL("a carry behind %s changes a number", prefix);
  }
}

/* In words of P-384, a mask in rdx ends each sum, difference, product and half: under it R8 to R13 gain p, where ANDN
 * makes its words, or else 2^384 - p. Each place is run on words that carry all the way, and then again as it was. */
static void find_mask(void) {
  if (!strcmp(text[0], "sbb    %rdx,%rdx") && !strcmp(text[1], "adc    %rdx,%r13")) /* a half keeps the carry */
    sites[found - 1].reg[0] = (int)(address[0] - sites[found - 1].at), sites[found - 1].reg[1] = 1;
  if (strncmp(text[0], "ad", 2) || !strstr(text[0], ",%r13") || strchr(text[0], '(')) return;
  for (int i = 1, kind = 0; i < 20; i++) {
    int mask = !strcmp(text[i], "sbb    %rdx,%rdx") || !strcmp(text[i], "adc    $0x0,%rdx") || !strcmp(text[i], "neg    %rdx");
    if (!strcmp(text[i], "not    %r13")) mask = kind = 2; /* an opposite gains p + 1 */
    kind |= !strncmp(text[i], "andn", 4);
    if (mask) sites[found].at = address[i - 1], sites[found].kind = kind, sites[found].reg[1] = 0, sites[found++].reg[0] = (int)(address[0] - address[i - 1]);
    if (mask || strstr(text[i], ",%r13")) return;
  }
}
static void run_mask(int signal, siginfo_t *info, void *context) {
  enum { TRIES = 40, RDX = 12, RIP = 16, FLAGS, STEP = 256 };
  static greg_t kept[23];
  static int turn, last;
  static number want;
  greg_t *r = ((ucontext_t *)context)->uc_mcontext.gregs;
  (void)signal, (void)info;
  if (!turn) here = stopped(context), memcpy(kept, r, sizeof kept);
  else if (!last) {
    last = (uint8_t *)r[RIP] == sites[here].at + sites[here].reg[0];
    return;
  } else if (memcmp(r, want.w, 48) || (sites[here].reg[1] && r[RDX] != -(greg_t)want.w[6])) FAIL("the mask at %p gives another number", (void *)sites[here].at);
  memcpy(r, kept, sizeof kept), last = 0;
  if (++turn > TRIES) {
    turn = 0;
    return;
  }
  int mask = turn < 3 || below(2);
  number more = nought, top = nought;
  top.w[6] = 1;
  if (mask) more = sites[here].kind ? p : difference(top, p);
  if (sites[here].kind == 2) more = sum(p, unity);
  want = nought;
  for (int i = 0; i < 6; i++) {
    uint64_t kinds[] = {0, -1ull, -1ull, ~more.w[i], -more.w[i], random_word()};
    want.w[i] = kinds[turn < 3 ? turn - 1 : below(6)], r[i] = (greg_t)want.w[i]; /* r8 to r13 */
  }
  want = sum(want, more);
  r[RDX] = -mask, r[FLAGS] |= STEP;
}
static void test_masks384(void) {
  for (int i = 0; i < 3; i++) {
    each_line((const char *[]){"Lfastp384_base_adx", "Lfastp384_times_adx", "Lfull384"}[i], find_mask);
    stop_at(run_mask);
    multiply(BASE, r384_base_adx, scalar_for(200), unity, of_g(unity), 0);
    multiply(TIMES, r384_times_adx, scalar_for(200), unity, of_g(unity), 0);
    if (!found || stops != found) FAIL("%d of %d masks", stops, found);
  }
}

/* The opposite of an entry is made in memory. The same sum from other words, with a carry out of word 0, has to give the same point. */
static void find_opposite(void) {
  if (!strcmp(text[0], "add    %rax,(%r8)")) sites[found++].at = address[0];
}
static void force_carry(int signal, siginfo_t *info, void *context) {
  enum { RDX = 12, RAX, RCX };
  greg_t *r = ((ucontext_t *)context)->uc_mcontext.gregs;
  uint64_t *word = (uint64_t *)r[0];
  (void)signal, (void)info, stopped(context);
  if (!r[RDX]) return;
  r[RAX] = (greg_t)(*word + (uint64_t)r[RAX] + 1), *word = -1ull, r[RCX]--;
  r[RDX]--, word[3]++, word[4]++, word[5]++;
}
static void test_opposite384(void) {
  each_line("Lfastp384_times_adx_negate", find_opposite);
  for (int i = 0; i < 12; i++) {
    number k = scalar_for(200 + 4 * i), j = scalar_for(300 + 4 * i);
    stop_at(force_carry);
    multiply(TIMES, r384_times_adx, k, j, of_g(j), 0);
    if (found != 1 || !is(r384_times_adx, of_g(times(j, k, n)))) FAIL("the opposite of an entry");
  }
}

/* The reduction of a product in words of P-384 begins where R8 joins R11. It is run on thirteen words that carry all the
 * way: three on the stack, then R11 to R15, RBX, R8 to R10 and RBP. RDI, or else 1, is word 12 and a bias of 2^384.
 * The copies of R8 in RAX and of RBP in RCX may be made before that place. */
static void find_reduction(void) {
  static uint8_t *from;
  static int low, thirteen, copies, used;
  if (!strcmp(text[0], "add    %r8,%r11")) from = address[0], thirteen = copies = used = 0, low = -1;
  if (!from) return;
  thirteen |= !strcmp(text[0], "adc    %rdi,%r10") && low < 0;
  copies |= !strcmp(text[0], "mov    %rbp,%rcx") && !used, used |= !strcmp(text[0], "adc    $0x0,%rcx");
  if (strstr(text[0], "(%rsp),%r8")) low = strstr(text[0], "0x8(") != 0;
  int minus = !strcmp(text[0], "sbb    %r13,%rdx");
  if (!minus && strcmp(text[0], "adc    %rdx,%r13")) return;
  sites[found].at = from, sites[found].kind = minus, sites[found].reg[0] = (int)(address[0] - from);
  sites[found].reg[1] = low, sites[found].reg[3] = copies, sites[found++].reg[2] = thirteen, from = 0;
}
static void run_reduction(int signal, siginfo_t *info, void *context) {
  enum { TRIES = 200, RDI = 8, RBP = 10, RBX, RDX, RAX, RCX, RSP, RIP, FLAGS, STEP = 256 };
  static const int in[10] = {3, 4, 5, 6, 7, RBX, 0, 1, 2, RBP}, out[2][6] = {{0, 1, 2, 3, 4, 5}, {RAX, RCX, RDI, 6, 7, RDX}};
  static greg_t kept[23], low[3];
  static int turn, last;
  static number want;
  greg_t *r = ((ucontext_t *)context)->uc_mcontext.gregs;
  (void)signal, (void)info;
  if (!turn) here = stopped(context), memcpy(kept, r, sizeof kept);
  greg_t *stack = (greg_t *)kept[RSP] + sites[here].reg[1];
  if (!turn) memcpy(low, stack, sizeof low);
  else if (!last) {
    last = (uint8_t *)r[RIP] == sites[here].at + sites[here].reg[0];
    return;
  } else {
    number got = nought;
    for (int i = 0; i < 6; i++) got.w[i] = (uint64_t)r[out[sites[here].kind][i]];
    if (less(p, got) || !equal(times(unity, got, p), want)) FAIL("the reduction at %p gives another number", (void *)sites[here].at);
  }
  memcpy(r, kept, sizeof kept), memcpy(stack, low, sizeof low), last = 0;
  if (++turn > TRIES) {
    turn = 0;
    return;
  }
  int bias = sites[here].reg[1] ? (int)(kept[RDI] - kept[RBP]) : 1, small = below(3);
  uint64_t w[13];
  for (int i = 0; i < 13; i++) {
    uint64_t kinds[] = {0, 1, -1ull, -1ull, -2ull, -1ull << 32, 0xffffffff, random_word()};
    w[i] = i == 12 ? (uint64_t)(sites[here].reg[2] * below(3)) : i > 8 - 2 * (small == 2) && small ? 0 : kinds[below(8)];
  }
  if (turn < 3) memset(w, 255, 48), memset(w + 6, 0, 56); /* at least p without a fold */
  w[6] |= !bias; /* without the bias, the product has it */
  number top = nought, part = nought;
  top.w[6] = 1;
  memcpy(part.w, w + 6, 56), want = times(times(unity, part, p), top = times(unity, top, p), p);
  want = plus(want, words(w, 6), p);
  if (!bias) want = minus(want, top, p);
  if (sites[here].kind) want = times(unity, difference(p, want), p);
  memcpy(stack, w, sizeof low);
  for (int i = 0; i < 10; i++) r[in[i]] = (greg_t)w[i + 3];
  r[RCX] = (greg_t)w[sites[here].reg[3] ? 1 : 12]; /* word 1 may be stored late */
  r[RAX] = (greg_t)w[9], r[RDI] = (greg_t)w[12] + bias, r[FLAGS] |= STEP;
}
static void test_reductions384(void) {
  for (int i = 0; i < 2; i++) {
    each_line(i ? "Lfull384reduce" : "Lfastp384_times_adx", find_reduction);
    stop_at(run_reduction);
    multiply(TIMES, r384_times_adx, scalar_for(200), unity, of_g(unity), 0);
    if (found != (i ? 1 : 6) || stops != found) FAIL("%d of %d reductions", stops, found);
  }
}

/* A square in words of P-384 may add twice a product that waited on the stack. Its words 1 to 5 are in registers where
 * the upper ones are added. The same sum modulo p with these all ones carries into word 12, and has to give the same point. */
static void find_waited(void) {
  unsigned high;
  if (!strcmp(text[0], "adc    %rbp,%rbp") && !strcmp(text[7], "xor    %r10d,%r10d") && sscanf(text[6], "add 0x%x(%%rsp)", &high) == 1)
    sites[found].at = address[7], sites[found++].reg[0] = (int)high / 8 - 6;
}
static void raise_waited(int signal, siginfo_t *info, void *context) {
  static const uint64_t high[6] = {0, 0, -256ull, -1ull, -1ull, -1ull};
  uint64_t *r = (uint64_t *)((ucontext_t *)context)->uc_mcontext.gregs, *w = (uint64_t *)r[15] + sites[stopped(context)].reg[0];
  uint64_t *at[6] = {w, r + 14, r + 8, r + 3, r + 4, r + 5}; /* rcx, rdi, r11 to r13 */
  number low = nought, top = nought;
  (void)signal, (void)info;
  for (int i = 0; i < 6; i++) low.w[i] = *at[i];
  top.w[6] = 1;
  low = plus(words(low.w, 6), times(minus(words(w + 6, 6), words(high, 6), p), times(unity, top, p), p), p);
  for (int i = 0; i < 6; i++) *at[i] = low.w[i];
  memcpy(w + 6, high, 48);
}
static void test_waited384(void) {
  for (int i = 0; i < 8; i++) {
    number k = scalar_for(200 + 4 * i), j = scalar_for(300 + 4 * i);
    each_line(i % 2 ? "Lfull384sqrwide" : "Lfastp384_times_adx", find_waited), stop_at(raise_waited);
    multiply(TIMES, r384_times_adx, k, j, of_g(j), 0);
    if (found != 1 || stops != 1 || !is(r384_times_adx, of_g(times(j, k, n)))) FAIL("a carry into word 12");
  }
}

/* TIMES in words of P-384 treats k apart if k or n - k is even and below 256. Words that cancel are not zero. */
static void test_cancel384(void) {
  for (int i = 1; i < 6; i++)
    for (int j = 0; j < 2 * i; j++) {
      number k = {{0}};
      k.w[i] = 2, k.w[j / 2] = j < 2 ? 512 : 2;
      if (j % 2) k = difference(n, k);
      multiply(TIMES, r384_times_adx, k, unity, of_g(unity), 0);
      if (!is(r384_times_adx, of_g(k))) FAIL("a scalar whose words cancel");
    }
}

/* TIMES with AVX2 halves Z near its end and carries it, the top limb in a general register: from limb 7 into it, and from
 * it into limb 0. A unit moved down across either carry has to give the same point. */
static void find_half(void) {
  int below_top, top, first;
  if (!strncmp(text[4], "shr    $1,", 10) && sscanf(text[2], "vpsrlq $0x3a,%%ymm%d", &below_top) == 1 && sscanf(text[0], "shrx %%r14,%%r%d", &top) == 1)
    sites[found].at = address[2], sites[found].reg[0] = below_top, sites[found].reg[1] = top - 8, sites[found++].reg[2] = -1;
  if (found && sites[0].reg[2] < 0 && sscanf(text[0], "vpand %*[^,],%%ymm%d", &first) == 1) sites[0].reg[2] = first;
}
static void move_top(int signal, siginfo_t *info, void *context) {
  int *reg = sites[stopped(context)].reg;
  greg_t *top = ((ucontext_t *)context)->uc_mcontext.gregs + reg[1];
  (void)signal, (void)info;
  if (here % 2) *top += 1ll << 57, --*lane(context, reg[2], 0);
  else --*top, *lane(context, reg[0], 3) += 1ll << 58;
}
static void test_half521(void) {
  each_line("Lfastp521avx2_times_ends", find_half);
  for (here = 0; here < 16; here++) {
    number k = scalar_for(200 + 4 * here), j = scalar_for(300 + 4 * here);
    stops = 0, stop_at(move_top);
    multiply(TIMES, r521avx2_times, k, j, of_g(j), 0);
    if (found != 1 || stops != 1 || !is(r521avx2_times, of_g(times(j, k, n)))) FAIL("a carry at the top limb");
  }
}

/* TIMES in words of P-521 calls a unit that carries nine limbs of up to 64 bits, three to a vector. The same number with
 * as many times 2p added as the limbs hold has to give the same point. */
static void find_call(void) {
  if (strstr(text[0], "<Lopen521carry>")) sites[found++].at = address[0];
}
static void add_twice_p(int signal, siginfo_t *info, void *context) {
  uint64_t full = (1ull << 58) - 1, room = 63;
  (void)signal, (void)info, stopped(context);
  for (int i = 0; i < 9; i++) {
    uint64_t left = ~(uint64_t)*lane(context, i / 3, i % 3) / full;
    if (left < room) room = left;
  }
  for (int i = 0; i < 9; i++) *(uint64_t *)lane(context, i / 3, i % 3) += room * (full - !i);
}
static void test_calls521(void) {
  each_line("Lfastp521_times_adx", find_call);
  for (int i = 0; i < 12; i++) {
    number k = scalar_for(200 + 4 * i), j = scalar_for(300 + 4 * i);
    stops = 0, stop_at(add_twice_p);
    multiply(TIMES, r521_times_adx, k, j, of_g(j), 0);
    if (!found || stops != found || !is(r521_times_adx, of_g(times(j, k, n)))) FAIL("a carry of limbs of 64 bits");
  }
}

/* It also carries an entry of its table after the sign. A unit moved down from limb 3 or 6 makes the carries differ. */
static void find_signed(void) {
  if (strstr(text[0], "<Ltimes521signed>")) sites[found++].at = address[0];
}
static void move_third(int signal, siginfo_t *info, void *context) {
  int l = below(2);
  (void)signal, (void)info, stopped(context);
  --*lane(context, 0, l + 1), *lane(context, 2, l) += 1ll << 58;
}
static void test_signed521(void) {
  each_line("L", find_signed);
  for (int i = 0; i < 12; i++) {
    number k = scalar_for(200 + 4 * i), j = scalar_for(300 + 4 * i);
    stops = 0, stop_at(move_third);
    multiply(TIMES, r521_times_adx, k, j, of_g(j), 0);
    if (!found || stops != found || !is(r521_times_adx, of_g(times(j, k, n)))) FAIL("a carry after the sign");
  }
}

/* The sums of TIMES with AVX2 end with the carries out of limbs 8 and 17, which go to limb 9 and, doubled, to limb 0. A
 * unit more in a carry and as much less in its limb has to give the same point. */
static void find_wrap(void) {
  static const char *const names[] = {"(%r8)", "(%r9)", "(%r10)", "(%r11)", "(%r12)", "(%r13)", "(%r14)", "(%r15)",
                                      "(%rdi)", "(%rsi)", "(%rbp)", "(%rbx)", "(%rdx)", "(%rax)", "(%rcx)"}; /* as in gregs */
  unsigned at = 0;
  if (sscanf(text[2], "vpshufd $0xb1,%%ymm%d", sites[found].reg) != 1 || strncmp(text[1], "vpsllvd %ymm13", 14)) return;
  sscanf(text[0], "vpaddd 0x%x", &at);
  for (int i = 0; i < 15; i++)
    if (strstr(text[0], names[i])) sites[found].at = address[2], sites[found].reg[1] = i, sites[found++].reg[2] = (int)at;
}
static void move_wrap(int signal, siginfo_t *info, void *context) {
  int *reg = sites[stopped(context)].reg;
  int32_t *first = (int32_t *)(((ucontext_t *)context)->uc_mcontext.gregs[reg[1]] + reg[2]);
  (void)signal, (void)info;
  for (int l = 0; l < 4; l++) {
    int32_t *carry = (int32_t *)lane(context, reg[0], l), to9 = below(3) - 1, to0 = below(3) - 1;
    carry[0] += to9, first[2 * l + 1] -= to9, carry[1] += to0, first[2 * l] -= 2 * to0;
  }
}
static void test_wrap521(void) {
  each_line("Lavx2lanes521loop", find_wrap);
  for (int i = 0; i < 12; i++) {
    number k = scalar_for(200 + 4 * i), j = scalar_for(300 + 4 * i);
    stops = 0, stop_at(move_wrap);
    multiply(TIMES, r521avx2_times, k, j, of_g(j), 0);
    if (!found || stops != found || !is(r521avx2_times, of_g(times(j, k, n)))) FAIL("a carry out of limb 8 or 17");
  }
}

/* Where a routine is called, and where one in words has stored its scalar, registers are cleared that a signal would save
 * for long. There they are the same under other keys and nonces. */
static greg_t held[2][16][16];
static void find_cleared(void) {
  if ((!strcmp(text[1], "xor    %r13d,%r13d") && !strncmp(text[0], "vpbroadcastq", 12)) ||
      (!strcmp(text[2], "xor    %ecx,%ecx") && !strcmp(text[1], "vpxor  %xmm0,%xmm0,%xmm0") && !strcmp(text[3], "xor    %eax,%eax")))
    sites[found].kind = text[1][0] == 'v', sites[found++].at = address[0];
}
static void keep_registers(int signal, siginfo_t *info, void *context) {
  int i = stopped(context);
  (void)signal, (void)info;
  memcpy(held[here][i], ((ucontext_t *)context)->uc_mcontext.gregs, 15 * sizeof(greg_t));
  held[here][i][15] = sites[i].kind ? *lane(context, 0, 0) | *lane(context, 0, 1) : 0;
}
static void test_cleared(void) {
  unsigned cpu[CHOICES];
  int count = choices(cpu), seen = 0;
  each_line("L", find_cleared);
  if (found > 16) FAIL("%d places that clear registers", found);
  for (int i = 0; i < 4 * count; i++) {
    static uint8_t d[66], k[66], q[132], got[132];
    on(i % 2 ? 521 : 384, cpu[i / 4]), to_bytes(d, unity, c->size), fastp_public_key(&storage, &work, q, d);
    memset(held, 0, sizeof held);
    for (here = 0; here < 2; here++) {
      to_bytes(d, scalar_for(200 + 4 * here), c->size), to_bytes(k, scalar_for(300 + 4 * here), c->size);
      d[c->size - 1] |= 1, k[c->size - 1] |= 1, stops = 0, stop_at(keep_registers);
      if (i & 2 ? fastp_ecdh(&storage, &work, got, d, q, q) : fastp_sign(&storage, &work, got, d, k, q, 32)) FAIL("a call fails");
      for (int j = 0; j < found; j++) *sites[j].at = sites[j].old;
    }
    seen += stops;
    if (memcmp(held[0], held[1], sizeof *held)) FAIL("registers keep a secret under cpu %u", cpu[i / 4]);
  }
  if (!seen) FAIL("no place clears registers");
}

/* A carry in vectors shifts and masks a register, and adds the upper part to the next limbs. A unit more before the shift
 * and one less after the sum leave all as it was, so every call has to give what it gives without them. */
enum { LINES = 6000, CHANGES = 30000 };
static struct line {
  uint8_t *at;
  char name[16];
  int count, reg[4], number, lanes, masked; /* reg is −1 where the operand is no vector */
} block[LINES];
static struct change {
  uint8_t *at, old;
  int carry, reg, lanes, width, widths; /* width is 0 after the sum; widths names a register that holds them */
  signed char from[8];
} changes[CHANGES];
static int lines, planned, carries, barred; /* barred lanes go on in general registers */
static uint8_t chosen_lanes[CHANGES];

static int reads(const struct line *l, int reg) {
  int n_ = 0, kept = l->masked || strstr(l->name, "madd") || strstr(l->name, "tern") || strstr(l->name, "permt2") || l->count == 1;
  for (int i = 0; i < l->count - !kept; i++) n_ += l->reg[i] == reg;
  return n_;
}
static int writes(const struct line *l, int reg) { return l->count && l->reg[l->count - 1] == reg; }

/* follow notes the sums that reg reaches after line i, its lanes coming from those of the shift, and says whether it knows all readers. */
static int follow(int i, int reg, const signed char *from) {
  for (i++; i < lines; i++) {
    struct line *l = block + i;
    signed char to[8];
    int to_reg = l->reg[l->count - 1], low = l->reg[1] == reg, high = l->reg[2] == reg;
    if (reads(l, reg)) {
      if (l->masked || reads(l, reg) > 1) return 0;
      memset(to, -1, 8);
      if (!strcmp(l->name, "vmovq") && to_reg < 0) barred |= from[0] < 0 ? 0 : 1 << from[0];
      else if (!strcmp(l->name, "vpaddq")) {
        if (i + 1 == lines || planned == CHANGES) return 0;
        changes[planned] = (struct change){.at = l[1].at, .carry = carries, .reg = to_reg};
        memcpy(changes[planned++].from, from, 8);
      } else {
        for (int j = 0; j < l->lanes; j++) {
          int k = j + l->number;
          if (!strcmp(l->name, "valignq")) to[j] = k < l->lanes ? (low ? from[k] : -1) : high ? from[k - l->lanes] : -1;
          else if (!strcmp(l->name, "vpermq") && l->number >= 0) to[j] = from[j / 4 * 4 + (l->number >> j % 4 * 2 & 3)];
          else if (!strcmp(l->name, "vpblendd")) to[j] = (l->number >> 2 * j & 1) == low ? from[j] : -1;
          else return 0;
        }
        if (!follow(i, to_reg, to)) return 0;
      }
    }
    if (writes(l, reg)) return 1;
  }
  return 1;
}
static void plan_block(void) {
  for (int i = 0; i < lines; i++) {
    struct line *s = block + i;
    int variable = !strcmp(s->name, "vpsrlvq"), x = s->reg[1], first = i, masks = 0, others = 0, was = planned, j = i - 1;
    if (s->masked || x < 0 || (!variable && ((strcmp(s->name, "vpsrlq") && strcmp(s->name, "vpsraq")) || s->number < 47 || s->number > 58))) continue;
    while (j >= 0 && !writes(block + j, x)) j--;
    for (j++; j < lines; j++) {
      int mask = !strncmp(block[j].name, "vpand", 5) && block[j].name[5] != 'n' && block[j].reg[1] == x && !block[j].masked;
      if (j != i && reads(block + j, x)) mask ? masks++ : others++, first = j < first ? j : first;
      if (writes(block + j, x)) break;
    }
    for (j = first; j < i && variable; j++) others += writes(block + j, s->reg[0]);
    signed char same[8] = {0, 1, 2, 3, 4, 5, 6, 7};
    memset(same + s->lanes, -1, (size_t)(8 - s->lanes)), barred = 0;
    if (masks != 1 || others || !follow(i, s->reg[2], same) || planned == was || planned == CHANGES) {
      planned = was;
      continue;
    }
    changes[planned] = (struct change){.at = block[first].at, .carry = carries++, .reg = x, .lanes = ~barred, .width = variable ? -1 : s->number, .widths = s->reg[0]};
    memcpy(changes[planned++].from, same, 8);
  }
  lines = 0;
}
static void read_line(void) {
  static int under;
  if (lines == LINES || under != labels) plan_block();
  under = labels;
  struct line *l = block + lines++;
  char operands[100] = "", width;
  *l = (struct line){.at = *address, .reg = {-1, -1, -1, -1}, .number = -1, .masked = strstr(*text, "{%k") != 0};
  sscanf(*text + (**text == '{' ? 7 : 0), "%15s %99s", l->name, operands);
  int depth = 0;
  for (char *o = operands; *o && l->count < 4; l->count++) {
    if (sscanf(o, "%%%cmm%d", &width, l->reg + l->count) == 2) l->lanes = 2 << (width - 'x');
    else if (*o == '$') l->number = (int)strtol(o + 1, 0, 16);
    while (*o && (*o != ',' || depth)) depth += (*o == '(') - (*o == ')'), o++;
    o += *o == ',';
  }
  if (*l->name == 'j' || !strcmp(l->name, "call") || !strcmp(l->name, "ret")) plan_block();
}
static void change(int signal, siginfo_t *info, void *context) {
  uint8_t *at = (uint8_t *)--((ucontext_t *)context)->uc_mcontext.gregs[16]; /* rip */
  (void)signal, (void)info;
  for (int after = 1; after >= 0; after--)
    for (struct change *h = changes; h < changes + planned; h++) {
      if (h->at != at || after != !h->width) continue;
      *at = h->old, stops += !after;
      for (int l = 0; l < 8; l++)
        if (h->from[l] >= 0 && chosen_lanes[h->carry] >> h->from[l] & 1)
          *lane(context, h->reg, l) += after ? -1 : 1ll << (h->width > 0 ? h->width : *lane(context, h->widths, l));
    }
}
static void arm(int armed) {
  for (struct change *h = changes; h < changes + planned; h++) *h->at = armed ? 0xcc : h->old, chosen_lanes[h->carry] = (uint8_t)(random_word() & (uint64_t)h->lanes); /* the shift comes last */
}
static void test_carries(void) {
  static fastp_key key;
  static fastp_peer peer;
  static fastp_extra extra;
  static fastp_room room;
  unsigned cpu[CHOICES];
  int count = choices(cpu);
  each_line("L", read_line), plan_block(), stop_at(change);
  for (struct change *h = changes; h < changes + planned; h++)
    mprotect((void *)((uintptr_t)h->at & -4096ul), 4096, PROT_READ | PROT_WRITE | PROT_EXEC), h->old = *h->at;
  for (int bits = 384; bits <= 521; bits += 137) {
    static uint8_t d[8 * 66], q[8 * 132], got[8 * 132], x[132], rs[132], claims[16 * 396], random[256] = {1};
    int size = (bits + 7) / 8;
    fastp_init(&portable, &work, bits, 0), on(bits, 0);
    for (int i = 0; i < 8; i++) to_bytes(d + i * size, scalar_for(200 + 4 * i), size), fastp_public_key(&portable, &work, q + 2 * i * size, d + i * size);
    fastp_extend(&portable, &extra), fastp_multiply(&portable, &extra, &work, x, d, q + 2 * size, d), fastp_sign(&portable, &work, rs, d, d + size, x, 32);
    for (int i = 0; i < 16; i++) { /* [a + r]G = [r]G + [1][a]G */
      uint8_t *claim = claims + 6 * size * i;
      memcpy(claim, q + i % 8 * 2 * size, 2 * (size_t)size), memcpy(claim + 2 * size, q + i / 2 * 2 * size, 2 * (size_t)size);
      to_bytes(claim + 4 * size, plus(from_bytes(d + i % 8 * size), from_bytes(d + i / 2 * size), n), size), to_bytes(claim + 5 * size, unity, size);
    }
#define SAME(call, want, length) (arm(1), (call) || memcmp(got, want, (size_t)(length)))
    for (int i = 3; i < 3 * count; i++)
      if (SAME(fastp_init(&storage, &work, bits, cpu[i / 3]), got, 0) || SAME(fastp_public_key(&storage, &work, got, d), q, 2 * size) ||
          SAME(fastp_ecdh(&storage, &work, got, d, q + 2 * size, d), x, size) || SAME(fastp_sign(&storage, &work, got, d, d + size, x, 32), rs, 2 * size) ||
          SAME(fastp_verify(&storage, &work, q, x, 32, rs), got, 0) || SAME(fastp_prepare_key(&storage, &work, &key, q), got, 0) ||
          SAME(fastp_verify_prepared(&storage, &work, &key, x, 32, rs), got, 0) || SAME(fastp_prepare_peer(&storage, &work, &peer, q + 2 * size, d), got, 0) ||
          SAME(fastp_ecdh_prepared(&storage, &work, got, d, &peer), x, size) || fastp_extend(&storage, &extra) ||
          SAME(fastp_multiply(&storage, &extra, &work, got, d, q + 2 * size, d), x, 2 * size) ||
          SAME(fastp_public_keys8(&storage, &extra, &work, got, d), q, 16 * size) ||
          SAME(fastp_check_claims(&storage, &extra, &work, &room, claims, random, 16), got, 0))
        FAIL("a carry in vectors changes a number");
  }
  arm(0);
  if (!stops) FAIL("no carry in vectors");
}

/* A plain sum sets the flag of overflow for one top word in 2^64, which tests do not meet. It is cleared before adox reads it. */
static void find_overflow(void) {
  static int spoilt;
  char op[16] = "", padded[20];
  sscanf(text[0], "%15s", op), snprintf(padded, sizeof padded, " %.4s ", op);
  if (strstr(" add adc sub sbb addq adcq subq sbbq neg inc dec cmp shl shr sar shld shrd imul mul ", padded)) spoilt = 1;
  if (strstr(" xor and test or andn ", padded)) spoilt = 0;
  if (strcmp(op, "adox")) return;
  found++;
  if (spoilt) FAIL("adox after a plain sum");
}
static void test_overflow(void) {
  each_line("L", find_overflow);
  if (!found) FAIL("no adox");
}

int main(void) {
  seed = 1, all = fastp_cpu();
  fastp_init(&portable, &work, 521, 0), on(521, 0);
  if (all & FASTP_MULX) test_coordinate521("Lplain521routine_coordinate");
  if (all & FASTP_IFMA) test_coordinate521("Lifma521routine_coordinate"), test_carry521("Lifma521lanes", 4), test_carry521("Lifma521wide", 8);
  if (all & FASTP_IFMA) {
    on(521, FASTP_TUNED | FASTP_SPACED | FASTP_PACED | FASTP_IFMA | FASTP_MULX);
    test_units521(BASE, r521_comb, "Lfastp521_comb_join"), test_units521(TIMES, r521_windows, "Lfastp521_windows");
  }
  if (all & FASTP_MULX) on(521, FASTP_TUNED | FASTP_AVX2 | FASTP_MULX), test_half521(), test_wrap521(), test_calls521(), test_signed521();
  fastp_init(&portable, &work, 384, 0), on(384, 0);
  if (all & FASTP_MULX) test_coordinate_open();
  if (all & FASTP_IFMA) {
    on(384, FASTP_TUNED | FASTP_SPACED | FASTP_PACED | FASTP_IFMA | FASTP_MULX);
    test_end384(BASE, r384_comb, "Lfastp384_comb_end"), test_near(), test_end_times384();
  }
  if (all & FASTP_MULX) on(384, FASTP_TUNED | FASTP_MULX), test_masks384(), test_opposite384(), test_reductions384();
  if (all & FASTP_MULX) test_waited384(), test_cancel384(), test_carries(), test_cleared(), test_overflow();
  return puts("carries: ok"), 0;
}
