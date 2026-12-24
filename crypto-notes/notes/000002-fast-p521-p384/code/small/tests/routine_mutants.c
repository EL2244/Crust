/* Changes the machine code of the routines one instruction at a time, and their constants one word at a time, and lists
 * what the cases of routine_test do not notice, and what they do not reach (Linux, objdump, nm).
 * Arguments: cpu, bits, and part i of n. With OPEN set, the routines are those in floating point. */
#define main tests
#include "routine_test.c"
#undef main
#include <elf.h>
#include <linux/seccomp.h>
#include <sched.h>
#include <sys/mman.h>
#include <sys/prctl.h>
#include <sys/ptrace.h>
#include <sys/syscall.h>
#include <sys/uio.h>
#include <sys/wait.h>
#include <unistd.h>

extern uint8_t __executable_start[], end[];
enum { CASES = 300, ENTRY = 32 };
#ifdef __x86_64__
enum { PC = 16 };
#else
enum { PC = 32 };
#endif
static struct {
  enum code code;
  int r, fails;
  number k, k2, out[4];
  point q, want;
} cases[5 * CASES];
static int count;
static number secret; /* a key and a point for whole calls */
static point base;
static uint8_t *reached; /* a bit for each of BASE to PAIR, and ENTRY */

/* follow marks the instructions that a case runs. */
static void follow(int i) {
  uint64_t r[40];
  int status;
  pid_t child = fork();
  if (!child) {
    ptrace(PTRACE_TRACEME, 0, 0, 0), raise(SIGSTOP);
    RUN_FOR(cases[i].code, chosen(cases[i].code, cases[i].r));
    _exit(0);
  }
  while (waitpid(child, &status, 0) == child && WIFSTOPPED(status)) {
    ptrace(PTRACE_GETREGSET, child, NT_PRSTATUS, &(struct iovec){r, sizeof r});
    if (r[PC] < (uintptr_t)end) reached[r[PC] - (uintptr_t)__executable_start] |= (uint8_t)(1 << (cases[i].code - BASE));
    ptrace(PTRACE_SINGLESTEP, child, 0, 0);
  }
}

static void collect(enum code code) {
  int r = !public ? routine(c, code) : code <= TIMES && opens(c) ? opens(c) + (code == TIMES) : 0;
  for (int i = 0; (code > TIMES ? divides(c) && !public : r) && i < CASES; i++, count++) {
    int fails = i % 100 == 99 && code <= TIMES && !public;
    number k = scalar_for((i + 136) % CASES), j = code == BASE ? unity : scalar_for(below(CASES)), jk = times(j, k, n);
    number k2 = scalar_for((i + 140) % CASES);
    point q = code > TIMES ? (point){edgy(p), j} : of_g(j);
    if (code > TIMES) k = divisor(p, i), q = dividends(k, i);
    number total = fails ? j : jk;
    cases[count].code = code, cases[count].r = r, cases[count].fails = fails, cases[count].k = k, cases[count].k2 = k2;
    cases[count].q = q, cases[count].want = equal(total, nought) ? (point){nought, nought} : of_g(total);
    multiply(code, r, k, k2, q, fails);
    if (i < 1) follow(count);
    memcpy(cases[count].out, slot(WORK), 72), memcpy(cases[count].out + 1, slot(WORK + 1), 72);
    memcpy(cases[count].out + 2, slot(WORK + 2), 72), memcpy(cases[count].out + 3, slot(WORK + 3), 72);
  }
}

/* noticed runs the first cases of the given kinds in a child: 0 if all pass, 1 if all give the right points in other
 * coordinates, 2 if one fails. */
static int noticed(int kinds, int first) {
  int status;
  pid_t child = fork();
  if (!child) {
    int other = 0;
    close(1), alarm(5);
    prctl(PR_SET_SECCOMP, SECCOMP_MODE_STRICT);
    for (int i = 0; i < count; i++) {
      if (!(kinds >> (cases[i].code - BASE) & 1) || i % CASES >= first) continue;
      int r = cases[i].r, same = 1, results = cases[i].code > TIMES ? cases[i].code - TIMES : 3;
      passes = 0, stop = cases[i].code > TIMES && i % 3 == 0 ? 1 + i / 3 % 19 : 0;
      multiply(cases[i].code, r, cases[i].k, cases[i].k2, cases[i].q, cases[i].fails);
      if (cases[i].code > TIMES && !stepwise(cases[i].code, cases[i].k, cases[i].q)) syscall(SYS_exit, 2);
      if (stop) continue;
      for (int j = 0; j < results; j++) same &= equal(*slot(WORK + j), cases[i].out[j]);
      if (same) continue;
      if (cases[i].code > TIMES ? !quotient(cases[i].code, cases[i].k, cases[i].q) : !is(r, cases[i].want)) syscall(SYS_exit, 2);
      other = 1;
    }
    stop = 0;
    for (int i = 0; i < 4; i++) { /* whole calls, for what the program needs after the routine */
      uint8_t d[66], in[132], out[2][132];
      to_bytes(d, secret, c->size), to_bytes(in, base.x, c->size), to_bytes(in + c->size, base.y, c->size);
      for (int j = 0; j < 2; j++) {
        const fastp_curve *on = j ? &portable : &storage;
        int bad = i == 0   ? fastp_public_key(on, &work, out[j], d)
                  : i == 1 ? fastp_ecdh(on, &work, out[j], d, in, in)
                  : i == 2 ? fastp_sign(on, &work, out[j], d, d, in, 48)
                           : fastp_public_key(on, &work, in, d) | fastp_sign(on, &work, out[j], d, d, in, 48) |
                                 fastp_verify(on, &work, in, in, 48, out[j]);
        if (bad) syscall(SYS_exit, 2);
      }
      if (memcmp(out[0], out[1], (size_t)c->size)) syscall(SYS_exit, 2);
    }
    syscall(SYS_exit, 70 + other); /* numbers that stray code is unlikely to give */
  }
  waitpid(child, &status, 0);
  return WIFEXITED(status) && WEXITSTATUS(status) / 2 == 35 ? WEXITSTATUS(status) - 70 : 2;
}

static long tried, left;
static void try(uint8_t *at, const uint8_t *with, int length, int kinds, const char *what, const char *where, const char *text) {
  uint8_t old[16];
  memcpy(old, at, (size_t)length), memcpy(at, with, (size_t)length);
  __builtin___clear_cache((char *)at, (char *)at + length);
  int seen = noticed(kinds, CASES);
  memcpy(at, old, (size_t)length);
  __builtin___clear_cache((char *)at, (char *)at + length);
  tried++, left += seen < 2;
  if (seen == 2) return;
  printf("%s: %s: %s: %s: %p", seen ? "scaled" : "survives", what, where, text, (void *)at);
  for (int i = 0; i < length; i++) printf(" %02x", with[i]);
  puts("");
}

static void flip(uint8_t *at, int length, int byte, int bit, int kinds, const char *what, const char *where, const char *text) {
  uint8_t changed[16];
  memcpy(changed, at, (size_t)length);
  changed[byte] ^= (uint8_t)bit;
  try(at, changed, length, kinds, what, where, text);
}

static int ours(const char *name) {
  for (int i = 0; i < 4; i++) {
    static const char *kinds[] = {"Lcomb", "Ltimes", "Lleaf", "fastp_text"};
    if (!strncmp(name, kinds[i], strlen(kinds[i])) && atoi(name + strlen(kinds[i])) == c->bits) return 1;
  }
  return *name == 'L' && (strstr(name, c->bits == 384 ? "p384" : "p521") || strstr(name, c->bits == 384 ? "part384" : "part521") ||
                          strstr(name, "chain521") || strstr(name, "lanes") || strstr(name, "521wide") || strstr(name, "times521") ||
                          strstr(name, "open384") || strstr(name, "doubles") || strstr(name, "full384"));
}

#ifdef __x86_64__
static void mutate(uint8_t *at, int length, const char *where, const char *text) {
  static const uint8_t nops[16] = {0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90};
  int kinds = reached[at - __executable_start] & 31, prefix = *at == 0x62 ? 4 : *at == 0xc4 ? 3 : *at == 0xc5 ? 2 : 0;
  if (!strncmp(text, "prefetch", 8) || strstr(text, "nop") || !strncmp(text, "endbr", 5) || !strncmp(text, "xchg", 4) || !strncmp(text, "int3", 4)) return;
  if (getenv("ONLY") && !strstr(where, getenv("ONLY"))) return;
  if (!kinds) {
    printf("not reached: %s: %s\n", where, text);
    return;
  }
  try(at, nops, length, kinds, "dropped", where, text);
  if (length > prefix + 2)
    flip(at, length, length - 1 - 3 * (!prefix && length > 5), prefix && strchr(text, '$') ? 1 : 8, kinds, "last number", where, text);
  if (!prefix || length < prefix + 2) return;
  flip(at, length, prefix + 1, 8, kinds, "register", where, text);
  if (at[prefix + 1] >= 0xc0) flip(at, length, prefix + 1, 1, kinds, "second register", where, text);
  if (at[prefix + 1] >> 6 == 2) flip(at, length, prefix + 2 + ((at[prefix + 1] & 7) == 4), 32, kinds, "address", where, text);
  if (strchr(text, ',') != strrchr(text, ',')) flip(at, length, prefix == 4 ? 2 : prefix - 1, 8, kinds, "third register", where, text);
  if (strstr(text, "{%k")) flip(at, length, 3, at[3] & 31, kinds, "mask", where, text);
  if (strstr(text, "vpmadd52")) flip(at, length, prefix, 1, kinds, "other half", where, text);
  if (strstr(text, "vpaddq") || strstr(text, "vpsubq")) flip(at, length, prefix, 0xd4 ^ 0xfb, kinds, "other sign", where, text);
}

#else
static void mutate(uint8_t *at, int length, const char *where, const char *text) {
  static const struct { int bit; const char *what; } fields[] = {
      {0, "register"}, {5, "second register"}, {10, "bit 10"}, {15, "bit 15"}, {16, "third register"}, {29, "bit 29"}, {30, "bit 30"}};
  int kinds = reached[at - __executable_start] & 31;
  if (!strncmp(text, "prf", 3) || !strncmp(text, "nop", 3) || !strncmp(text, "bti", 3) || !strncmp(text, "udf", 3)) return;
  if (getenv("ONLY") && !strstr(where, getenv("ONLY"))) return;
  if (!kinds) {
    printf("not reached: %s: %s\n", where, text);
    return;
  }
  try(at, (const uint8_t *)"\x1f\x20\x03\xd5", length, kinds, "dropped", where, text);
  for (int i = 0; i < 7; i++) flip(at, length, fields[i].bit / 8, 1 << fields[i].bit % 8, kinds, fields[i].what, where, text);
}
#endif

int main(int argc, char **argv) {
  if (argc != 5) return puts("arguments: cpu bits i n"), 2;
  int part = atoi(argv[3]), parts = atoi(argv[4]), n_th = 0, used = 0;
  char line[400], name[200] = "", text[300] = "", command[100];
  seed = 1, all = fastp_cpu();
  setvbuf(stdout, 0, _IOLBF, 0);
  cpu_set_t cores, one; /* steps are quicker with the child on the same core */
  sched_getaffinity(0, sizeof cores, &cores);
  CPU_ZERO(&one);
  CPU_SET(sched_getcpu(), &one);
  sched_setaffinity(0, sizeof one, &one);
  fastp_init(&storage, &work, atoi(argv[2]), (unsigned)atoi(argv[1]));
  fastp_init(&portable, &work, c->bits, 0);
  memcpy(m.w, c->constants, sizeof c->constants);
  p = *slot(P), n = *slot(N);
  public = !!getenv("OPEN");
  secret = scalar_for(CASES - 1), base = of_g(scalar_for(CASES - 2));
  reached = calloc((size_t)(end - __executable_start), 1);
  for (enum code code = BASE; code <= PAIR; code++) collect(code);
  for (enum code code = DIVIDE; code <= PAIR; code++)
    if (divides(c) && !public) watch(code, 0);
  sched_setaffinity(0, sizeof cores, &cores);
  mprotect(__executable_start, (size_t)(end - __executable_start), PROT_READ | PROT_WRITE | PROT_EXEC);
  if (noticed(31, CASES)) return puts("the code fails as it is"), 1;

  snprintf(command, sizeof command, "objdump -d --no-show-raw-insn /proc/%d/exe", getpid());
  FILE *f = popen(command, "r");
  unsigned long at, last = 0;
  while (fgets(line, sizeof line, f))
    if (sscanf(line, " %*x:	call %lx", &at) == 1 || (strstr(line, "endbr64") && sscanf(line, " %lx", &at) == 1))
      reached[(uint8_t *)at - __executable_start] |= ENTRY;
  pclose(f), f = popen(command, "r");
  while (fgets(line, sizeof line, f)) { /* functions that no call enters belong to other cores */
    int skip = 0;
    char next[200];
    line[strcspn(line, "\n")] = 0;
    int head = sscanf(line, "%lx <%199[^>]", &at, next) == 2;
    if (!head && !(sscanf(line, " %lx:\t%n", &at, &skip) == 1 && skip)) continue;
    if (last && used && n_th++ % parts == part) mutate((uint8_t *)last, (int)(at - last), name, text);
    last = head ? 0 : at;
    int seen = reached[(uint8_t *)at - __executable_start];
    if (head && strncmp(next, "Lcalls", 6) && (seen & ENTRY || strstr(next, "fastp") || !ours(next))) used = ours(next) && seen & 31;
    if (head && (strstr(next, "routine") || strstr(next, "4rows") || strstr(next, "divide"))) used = next[1] == 'r' || (atoi(next + 5) == c->bits && !strstr(next, "below"));
    if (head) strcpy(name, next);
    strcpy(text, line + skip);
  }
  pclose(f);

  snprintf(command, sizeof command, "nm -n /proc/%d/exe", getpid());
  f = popen(command, "r"), last = 0;
  char kind, next[200];
  while (fscanf(f, "%lx %c %199s", &at, &kind, next) == 3 || fscanf(f, "%*[^\n]") != EOF) {
    if (last && at > last) { /* constants that no call reads belong to other cores */
      size_t size = at - last;
      uint8_t *old = memcpy(malloc(size), (void *)last, size);
      for (size_t i = 0; i < size; i++) ((uint8_t *)last)[i] ^= 0x55;
      int read = noticed(31, 20);
      memcpy((void *)last, old, size), free(old);
      for (unsigned long a = last; read && a + 8 <= at; a += 8)
        if (n_th++ % parts == part) snprintf(text, sizeof text, "%lu", a - last), flip((uint8_t *)a, 8, (int)(a / 8 % 6), 4, 31, "constant", name, text);
    }
    last = strchr("rR", kind) && ours(next) && (!getenv("ONLY") || strstr(next, getenv("ONLY"))) ? at : 0;
    strcpy(name, next);
  }
  printf("%ld tried, %ld left\n", tried, left);
  return 0;
}
