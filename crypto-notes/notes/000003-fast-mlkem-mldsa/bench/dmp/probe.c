/* probe [SECONDS]: does the data-dependent prefetcher of an Apple core act on the message that ML-KEM-768 decrypts?
 * One process, and only its own memory.
 * Class 1: a ciphertext whose message holds the address of a marked line. Class 0: the same with bit 46 of that word
 * flipped. The prefetcher reads a line as it comes into the cache, so other threads evict the stack lines that
 * hold the word during the call. A trial hits if the marked line is in the cache afterwards.
 * The control stores the word (or a word that is not an address), waits and loads it, with DIT on and off. */
#include <pthread.h>
#include <pthread/qos.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/sysctl.h>
#include <unistd.h>
typedef uint64_t u64;
void seal(const uint8_t *seed, const uint8_t *m, uint8_t *ct), open_with(int prepared, const uint8_t *ct, uint8_t *out);

#define INL static inline __attribute__((always_inline))
INL void flush(const volatile void *p) { __asm__ volatile("dc civac, %0" ::"r"(p) : "memory"); }
INL void fence(void) { __asm__ volatile("dsb sy\n\tisb" ::: "memory"); }
INL u64 now(void) {
  u64 t;
  __asm__ volatile("isb\n\tmrs %0, cntvct_el0\n\tisb" : "=r"(t)::"memory");
  return t;
}
INL void touch(const volatile void *p) {
  u64 x;
  __asm__ volatile("ldrb %w0, [%1]" : "=r"(x) : "r"(p) : "memory");
}
INL void spin(u64 n) { __asm__ volatile("1: subs %0, %0, #1\n\tb.hi 1b" : "+r"(n)::"cc", "memory"); }
INL void dit(int on) {
  if (on)
    __asm__ volatile(".inst 0xd503415f\n\tdsb nsh\n\tisb" ::: "memory");
  else
    __asm__ volatile(".inst 0xd503405f\n\tdsb nsh\n\tisb" ::: "memory");
}
/* The time of a load of p, after one of q on the same page. */
INL u64 reload(const volatile char *p, const volatile char *q) {
  touch(q);
  fence();
  u64 t = now();
  touch(p);
  fence();
  return now() - t;
}
static u64 rnd(void) {
  static u64 s;
  if (!s)
    s = now() * 0x9e3779b97f4a7c15 | 1;
  s ^= s << 13, s ^= s >> 7, s ^= s << 17; /* Marsaglia's xorshift */
  return s;
}
static char *map(size_t n) {
  char *p = mmap(0, n, PROT_READ | PROT_WRITE, MAP_ANON | MAP_PRIVATE, -1, 0);
  memset(p, 0, n);
  return p;
}

enum { PAGE = 16384, ITEMS = 16, LINES = 12, STACK = 8 * PAGE, DEEP = 48 << 10, PAGES = 14336, MOVERS = 6 };
#define NO_ADDRESS 0x0055aa0000000000
typedef struct {
  u64 word, seen;
  char *mark, *top, *line[LINES];
  int lines;
  uint8_t ct[2][1088];
} item;
static item items[ITEMS];

/* On M2 "dc civac" leaves a line in L2. So each trial marks a line that was written once, long before: a page of a
 * file is mapped over the page of t. Returns another line of that page. */
static int fd;
static char *fresh(char *t) {
  static unsigned __int128 used[PAGES];
  static int next;
  unsigned __int128 m = (unsigned __int128)15 << ((u64)t >> 7 & 127) >> 1;
  for (int i = 0; used[next = (next + 1237) % PAGES] & m; i++)
    if (i > PAGES)
      exit(4);
  used[next] |= m;
  char *page = (char *)((u64)t & -PAGE);
  mmap(page, PAGE, PROT_READ, MAP_SHARED | MAP_FIXED, fd, (off_t)next * PAGE);
  touch(page + PAGE - 128);
  fence();
  return page + PAGE - 128;
}

/* LOOK finds the lines of the stack that hold the word; FLUSH flushes them, which suffices on cores later than M2. */
enum { REST, LOOK, FLUSH };
static volatile struct {
  int job, ack;
  item *e;
} __attribute__((aligned(128))) H;
static void *helper(void *a) {
  pthread_set_qos_class_self_np(QOS_CLASS_USER_INTERACTIVE, 0);
  dit(1);
  for (;;) {
    int job = H.job;
    __sync_synchronize();
    item *e = H.e;
    H.ack = job;
    while (job == LOOK && H.job == LOOK)
      for (volatile u64 *p = (u64 *)(e->top - DEEP); p < (u64 *)e->top; p++)
        if (*p == e->word) {
          char *l = (char *)((u64)p & -128);
          int i = 0;
          while (i < e->lines && e->line[i] != l)
            i++;
          if (i == e->lines && i < LINES)
            e->line[e->lines++] = l;
        }
    while (job == FLUSH && H.job == FLUSH) {
      for (int i = 0; i < e->lines; i++)
        flush(e->line[i]);
      fence();
    }
  }
  return a;
}
static void job(int j, item *e) {
  H.e = e;
  __sync_synchronize();
  H.job = j;
  while (H.ack != j) {
  }
}

/* On M2 a thread on an efficiency core, which has a separate L2, takes ownership of the lines by adding zero to them. */
static volatile struct {
  u64 turn;
  item *e;
} __attribute__((aligned(128))) G;
static volatile struct {
  u64 ack, slow;
} __attribute__((aligned(128))) A[MOVERS];
static u64 quick = -1;
static int movers;
static int slow(void) {
  u64 t = now();
  spin(6000);
  return (now() - t) * 4 > quick * 5;
}
static void *mover(void *x) {
  long me = (long)x;
  dit(1);
  for (u64 turn = 0;;) {
    while (G.turn == turn) {
    }
    turn = G.turn;
    __sync_synchronize();
    item *e = G.e;
    int s = turn & 1 && slow();
    A[me].slow = s;
    __sync_synchronize();
    A[me].ack = turn;
    while (s && G.turn == turn)
      for (int i = 0; i < e->lines; i++) {
        u64 old;
        __asm__ volatile("ldaddal xzr, %0, [%1]" : "=r"(old) : "r"(e->line[i]) : "memory");
        spin(200);
      }
  }
}
/* Starts these threads, or stops them; returns how many are active. */
static int move(item *e) {
  int n = 0;
  G.e = e;
  __sync_synchronize();
  G.turn++;
  for (int i = 0; i < movers; i++) {
    while (A[i].ack != G.turn) {
    }
    n += A[i].slow;
  }
  return n;
}

/* Shows the prefetcher many other addresses, so that the marked one leaves its history. */
static char *pool, *table;
static void scrub(void) {
  u64 *a = (u64 *)(table + rnd() % 63 * PAGE);
  for (int i = 0; i < 160; i++)
    a[16 * i] = (u64)(pool + rnd() % 256 * PAGE + rnd() % 120 * 128);
  fence();
  for (int i = 0; i < 160; i++)
    flush(a + 16 * i);
  fence();
  for (int i = 0; i < 160; i++)
    touch(a + 16 * (i * 37 % 160)), spin(60);
  fence();
  for (int i = 0; i < 160; i++)
    a[16 * i] = 0;
}

enum { PREPARED, ENCODED, CONTROL_DIT, CONTROL };
static struct {
  int kind, class;
  item *e;
} call;
static void run(void) {
  static uint8_t out[32];
  if (call.kind <= ENCODED)
    return open_with(call.kind == PREPARED, call.e->ct[call.class], out);
  volatile u64 *p = (u64 *)call.e->line[0];
  dit(call.kind == CONTROL_DIT);
  p[1] = call.e->word ^ (call.class ? 0 : NO_ADDRESS);
  spin(20000);
  touch(p);
  fence();
  spin(3000);
  p[1] = 0;
  fence();
  dit(0);
}
/* Calls f on the stack that ends at top, in the same 4 GB region as the marked line, as the prefetcher requires. */
void aside(void *top, void (*f)(void));
__asm__(".text\n.p2align 2\n_aside: stp x29, x30, [sp, #-32]!\n str x19, [sp, #16]\n mov x19, sp\n mov sp, x0\n blr x1\n"
        " mov sp, x19\n ldr x19, [sp, #16]\n ldp x29, x30, [sp], #32\n ret");
static void go(int kind, item *e, int class) {
  call.kind = kind, call.e = e, call.class = class;
  aside(e->top, run);
}
static void look(int kind, item *e, int class, int n) {
  e->lines = 0;
  job(LOOK, e);
  while (n--)
    go(kind, e, class), spin(3000);
  job(REST, e);
}
static int order(const void *a, const void *b) { return (*(u64 *)a > *(u64 *)b) - (*(u64 *)a < *(u64 *)b); }

int main(int argc, char **argv) {
  char cpu[128], name[] = "/tmp/probe.XXXXXX";
  size_t n = sizeof cpu;
  int cpus;
  u64 hz;
  sysctlbyname("machdep.cpu.brand_string", cpu, &n, 0, 0);
  n = sizeof cpus;
  sysctlbyname("hw.ncpu", &cpus, &n, 0, 0);
  __asm__("mrs %0, cntfrq_el0" : "=r"(hz));
  pthread_set_qos_class_self_np(QOS_CLASS_USER_INTERACTIVE, 0);
  static char fill[PAGE];
  memset(fill, 0x5a, PAGE);
  fd = mkstemp(name);
  unlink(name);
  for (int i = 0; i < PAGES + 2048; i++)
    write(fd, fill, PAGE);
  fsync(fd);
  pool = map(256 * PAGE), table = map(66 * PAGE);
  spin(300000000);

  static u64 in[300], out[300];
  char *slot = map(PAGE);
  for (int i = 0; i < 300; i++) {
    char *t = slot + 1024 + rnd() % 104 * 128, *q = fresh(t);
    flush(t), fence(), spin(3000);
    out[i] = reload(t, q);
    in[i] = reload(t, q);
  }
  qsort(in, 300, 8, order), qsort(out, 300, 8, order);
  double cut = (in[150] + out[150]) / 2.0;
  for (int i = 0; i < 200; i++) {
    u64 t = now();
    spin(6000);
    t = now() - t;
    quick = t < quick ? t : quick;
  }
  pthread_t thread;
  pthread_create(&thread, 0, helper, 0);
  if (strstr(cpu, "M1") || strstr(cpu, "M2"))
    movers = cpus - 2 < MOVERS ? cpus - 2 : MOVERS;
  for (long i = 0; i < movers; i++)
    pthread_create(&thread, 0, mover, (void *)i);

  uint8_t seed[64], m[32];
  for (int i = 0; i < 64; i++)
    seed[i] = rnd() >> 24;
  for (int i = 0; i < ITEMS; i++) {
    item *e = &items[i];
    e->top = map(STACK) + STACK - 256, e->mark = map(PAGE) + 1024 + rnd() % 100 * 128, e->word = (u64)e->mark + 8;
    for (int j = 0; j < 32; j++)
      m[j] = rnd() >> 24 | 1;
    memcpy(m + 8 * (i % 4), &e->word, 8);
    seal(seed, m, e->ct[1]);
    memset(m, 0, 32);
    memcpy(e->ct[0], e->ct[1], 1088);
    e->ct[0][960 + (64 * (i % 4) + 46) / 2] ^= 8; /* adds q/2 to that coefficient of v */
  }

  const char *names[] = {"decaps, precomputed key", "decaps, encoded key", "control, DIT on", "control, DIT off"};
  for (int kind = PREPARED; kind <= CONTROL; kind++) {
    for (item *e = items; kind <= ENCODED && e < items + ITEMS; e++) {
      look(kind, e, 0, 600);
      if (e->lines)
        return puts("class 0 holds the word");
      look(kind, e, 1, 150);
    }
    int hits[2] = {0}, trials[2] = {0};
    for (u64 end = now() + (argc > 1 ? atoi(argv[1]) : 10) * hz; now() < end && trials[0] + trials[1] < 2000;) {
      item *e = &items[rnd() % ITEMS];
      int class = rnd() >> 20 & 1, acting = 1, moved = 0;
      if (!e->lines)
        continue;
      if (movers) {
        if (slow()) {
          usleep(300);
          continue;
        }
        int any = move(e);
        move(0);
        if (!any) {
          spin(30000);
          continue;
        }
      }
      char *q = fresh(e->mark);
      scrub();
      if (movers)
        acting = move(e), moved = slow();
      else
        job(FLUSH, e);
      fence(), spin(2000);
      flush(e->mark), flush(e->mark + 128), fence(), spin(300);
      go(kind, e, class);
      fence(), spin(2000);
      u64 t = reload(e->mark, q);
      if (movers)
        moved |= slow(), move(0);
      else
        job(REST, e);
      if (acting && !moved)
        hits[class] += t < cut, trials[class]++;
    }
    printf("%s\t%s\t%d\t%d\t%d\t%d\n", cpu, names[kind], hits[1], trials[1], hits[0], trials[0]);
  }
}
