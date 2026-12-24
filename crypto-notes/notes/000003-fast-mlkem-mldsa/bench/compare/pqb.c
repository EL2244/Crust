/* pqb REPS NMSG MODES ALGS NAME=lib.so.. : times every operation of each library, one call per sample.
 * MODES: w warm; c out of L2; f from memory (code, tables, heap and stack flushed, then a wait to 1.5 ms); 3 after an
 * L3 walk; h g G after 0.1, 1, 3 ms of scalar work; s after a 1 ms sleep; t TK steps (1200000, of 4 cycles) of scalar work,
 *   plus the time that the same work loses afterwards; S M L alternating with a workload of 32, 512, 896 KB (pollute.h).
 * ALGS: a comma list of dsa44 dsa65 dsa87 kem512 kem768 kem1024, or all.
 * Libraries alternate sample by sample on the same inputs (SOLO=1: a library's samples in a row, after SOLOMS ms of
 * other work). For each input: quantile MB_Q (0.25) of REPS samples; printed: the mean over inputs, in microseconds.
 * Modes h g G s t take the median of the samples, but t with SOLO the first quintile; t prints the median loss over inputs.
 * ML-DSA signs the same NMSG messages with rnd = 0, so that every library makes the same attempts.
 * IDLE=r repeats a library's samples (without SOLO, a round of all libraries) unless a probe before and after them
 * reaches r scalar additions for each step of a dependent chain, as it does while no other thread shares the core.
 * IDLE=1 shows the rates that occur.
 * REF=lib.so makes the keys, signatures and ciphertexts. ORD=n shuffles the order, STK=n sets the stack pointer modulo
 * 4096, NIN the number of inputs, ONLY the operations. An operation that fails or raises SIGILL at first call is
 * skipped. A library that stores ML-DSA private keys only as seeds signs from the key it holds. */
#define _GNU_SOURCE
#include <signal.h>
#include <setjmp.h>
#include <unistd.h>
#include "pollute.h"
#include "pq.h"
typedef struct {
  Lib l;
  DSA d;
  KEM k;
  void *a, *b, *c, *xa;
  uint8_t seed[64];
  uint8_t pk[4000], sk[5000], *sig, *ct;
  int sl;
  unsigned off;
} X;
static sigjmp_buf esc;
static void ill(int s) { siglongjmp(esc, 1); }
static uint8_t z[32], out[5000], o2[5000], o3[64], (*msg)[64];
static const char *DSO[] = {"keygen",     "import",       "sign_ready", "sign_once",   "verify",
                            "verify_pre", "keygen+ready", "prepare_vk", "import+sign", 0},
                  *KEO[] = {"keygen",     "encaps",     "parse+encaps",  "decaps", "parse+decaps",
                            "encaps_pre", "prepare_ek", "keygen+decaps", 0};
static int probing;
#define CK(x)                                                                                                          \
  do {                                                                                                                 \
    if ((x) < 1) {                                                                                                     \
      printf("FAIL %s %s\n", x_->l.name, #x);                                                                          \
      if (probing)                                                                                                     \
        siglongjmp(esc, 1);                                                                                            \
      exit(3);                                                                                                         \
    }                                                                                                                  \
  } while (0)
static int has(int f, X *x, int o) {
  if (x->off >> o & 1)
    return 0;
  if (f == 1) {
    DSA *d = &x->d;
    if (!d->verify)
      return 0;
    return o == 5 || o == 7 ? !!x->b : o == 1 ? !!d->import : o == 2 || o == 6 ? !d->oneoff : 1;
  }
  return x->k.keygen && (o == 4 ? x->k.idk || x->k.dec1 : o == 5 || o == 6 ? !!x->c : 1);
}
static void op(int f, X *x_, int o, int i) {
  X *x = x_;
  if (f == 1) {
    DSA *d = &x->d;
    switch (o) {
    case 0: {
      void *k = d->fromseed(msg[i]);
      CK(!!k);
      d->fr(k);
    } break;
    case 1: {
      void *k = d->import(x->sk, d->sk);
      CK(!!k);
      d->fr(k);
    } break;
    case 2:
      if (x->xa)
        CK(d->signx(x->xa, msg[i], 32, z, 0, z, out));
      else
        CK(d->sign(x->a, msg[i], 32, z, 0, z, out));
      break;
    case 3:
      if (d->expand || d->oneoff)
        CK(d->sign(x->a, msg[i], 32, z, 0, z, out));
      else if (d->sign1)
        CK(d->sign1(x->sk, d->sk, msg[i], 32, z, 0, z, out));
      else if (!d->import)
        CK(d->sign(x->a, msg[i], 32, z, 0, z, out));
      else {
        void *k = d->import(x->sk, d->sk);
        CK(d->sign(k, msg[i], 32, z, 0, z, out));
        d->fr(k);
      }
      break;
    case 6:
      if (d->fromseedx) {
        d->xfree(d->fromseedx(msg[i]));
      } else {
        void *k = d->fromseed(msg[i]);
        if (d->expand)
          d->xfree(d->expand(k));
        else
          d->fr(k);
      }
      break;
    case 8:
      if (d->sign1)
        CK(d->sign1(x->sk, d->sk, msg[i], 32, z, 0, z, out));
      else if (!d->import)
        CK(d->sign(x->a, msg[i], 32, z, 0, z, out));
      else {
        void *k = d->import(x->sk, d->sk);
        CK(d->sign(k, msg[i], 32, z, 0, z, out));
        d->fr(k);
      }
      break;
    case 7: {
      void *k = d->prep(x->pk, d->pk);
      CK(!!k);
      d->pfree(k);
    } break;
    case 4:
      CK(d->verify(x->pk, d->pk, msg[i], 32, z, 0, x->sig + i * d->sg, d->sg));
      break;
    case 5:
      CK(d->pverify(x->b, msg[i], 32, z, 0, x->sig + i * d->sg, d->sg));
      break;
    }
  } else {
    KEM *k = &x->k;
    switch (o) {
    case 0:
      CK(k->keygen(msg[i], out, o2));
      break;
    case 1:
      CK(k->enc(x->a, msg[i], out, o3));
      break;
    case 2:
      if (k->enc1)
        CK(k->enc1(x->pk, k->ek, msg[i], out, o3));
      else {
        void *h = k->iek(x->pk, k->ek);
        CK(k->enc(h, msg[i], out, o3));
        k->ekfree(h);
      }
      break;
    case 3:
      CK(k->dec(x->b, x->ct + i * k->ct, k->ct, o3));
      break;
    case 4:
      if (k->dec1)
        CK(k->dec1(x->sk, k->dk, x->ct + i * k->ct, k->ct, o3));
      else {
        void *h = k->idk(x->sk, k->dk);
        CK(k->dec(h, x->ct + i * k->ct, k->ct, o3));
        k->dkfree(h);
      }
      break;
    case 5:
      CK(k->penc(x->c, msg[i], out, o3));
      break;
    case 6: {
      void *h = k->prep(x->pk, k->ek);
      CK(!!h);
      k->pfree(h);
    } break;
    case 7:
      if (k->kgdec)
        CK(k->kgdec(msg[i], out, x->ct + i * k->ct, k->ct, o3));
      else {
        void *h;
        if (k->dkseed)
          h = k->dkseed(msg[i]);
        else {
          CK(k->keygen(msg[i], out, o2));
          h = k->idk(o2, k->dk);
        } /* without dkseed this includes the import's checks */
        CK(k->dec(h, x->ct + i * k->ct, k->ct, o3));
        k->dkfree(h);
      }
      break;
    }
  }
}
/* mode f: the library's mapped code and data flushed to memory, a scalar wait to 1.5 ms (FPAD us), then the L2 eviction
 */
#ifdef __APPLE__ /* no mode f there */
#include <alloca.h>
#define dl_iterate_phdr(f, h) 0
#define sched_getcpu() pthread_set_qos_class_self_np(QOS_CLASS_USER_INTERACTIVE, 0)
#else
#include <link.h>
#include <sched.h>
#endif
static struct {
  char *a, *b;
  void *h;
} seg[2048];
static int nseg;
#ifndef __APPLE__
static int segcb(struct dl_phdr_info *i, size_t n, void *h) {
  struct link_map *m;
  dlinfo(h, RTLD_DI_LINKMAP, &m);
  if (i->dlpi_addr != m->l_addr)
    return 0;
  for (int k = 0; k < i->dlpi_phnum; k++)
    if (i->dlpi_phdr[k].p_type == PT_LOAD) {
      char *a = (char *)i->dlpi_addr + i->dlpi_phdr[k].p_vaddr;
      seg[nseg].a = (char *)((uintptr_t)a & ~63ul);
      seg[nseg].b = a + i->dlpi_phdr[k].p_memsz;
      seg[nseg++].h = h;
    }
  return 0;
}
#endif
static char *heap0;
static void fl(char *a, char *b) {
  for (char *p = (char *)((uintptr_t)a & ~63ul); p < b; p += 64)
#ifdef __x86_64__
    __asm__ volatile("clflushopt (%0)" ::"r"(p) : "memory");
#else
    __asm__ volatile("dc civac, %0" ::"r"(p) : "memory");
#endif
}
static struct {
  char *a, *b;
} an[4096];
static int nan_;
static char *hs[64], *he[64];
static int nh;
static void anscan(void) {
  nan_ = 0;
  FILE *f = fopen("/proc/self/maps", "r");
  char l[600], pm[8], nm[400];
  unsigned long a, b, o, in;
  static unsigned char v[1 << 18];
  if (!f)
    perror("/proc/self/maps"), exit(2);
  while (fgets(l, 600, f)) {
    nm[0] = 0;
    sscanf(l, "%lx-%lx %7s %lx %*s %lu %399s", &a, &b, pm, &o, &in, nm);
    if (in || pm[0] != 'r' || pm[1] != 'w' || (nm[0] == '[' && strncmp(nm, "[anon", 5)))
      continue;
    for (unsigned long p = a; p < b; p += 4096ul << 18) {
      unsigned long n = b - p > 4096ul << 18 ? 4096ul << 18 : b - p;
      if (mincore((void *)p, n, v))
        continue;
      for (unsigned long k = 0; k < n / 4096; k++)
        if (v[k] & 1) {
          char *q = (char *)(p + k * 4096);
          int h = 0;
          for (int t = 0; t < nh; t++)
            h |= q >= hs[t] && q < he[t];
          if (h)
            continue;
          if (nan_ && an[nan_ - 1].b == q)
            an[nan_ - 1].b += 4096;
          else if (nan_ < 4096) {
            an[nan_].a = q;
            an[nan_++].b = q + 4096;
          }
        }
    }
  }
  fclose(f);
}
static void flushlib(Lib *l) {
  static double pad;
  if (!pad)
    pad = getenv("FPAD") ? atof(getenv("FPAD")) : 1500;
  uint64_t e = pb_t() + (uint64_t)(pad * 1e3 * pb_ghz), x = 1;
  for (int i = 0; i < nseg; i++)
    for (int k = 0; k < l->n; k++)
      if (seg[i].h == l->h[k])
        fl(seg[i].a, seg[i].b);
  for (int i = 0; i < nan_; i++)
    fl(an[i].a, an[i].b);
  fl(heap0, sbrk(0));
  {
    char *sp = __builtin_frame_address(0);
    fl(sp - 131072, sp - 256);
  } /* keys, precomputed tables and the stack below */
#ifdef __x86_64__
  _mm_mfence();
#else
  __asm__ volatile("dsb ish" ::: "memory");
#endif
  while (pb_t() < e)
    for (int k = 0; k < 50; k++)
      x = x * 6364136223846793005u + 1; /* the multiplier of Knuth's MMIX generator */
  pb_sink += x;
  pb_evict_l2();
}
static double solo_ms = 3;
static int isgap(char m) { return m == 'g' || m == 'h' || m == 'G' || m == 's'; }
static void gap(char m) {
  if (m == 's') {
    struct timespec q = {0, 1000000};
    nanosleep(&q, 0);
    return;
  }
  uint64_t e = pb_t() + (uint64_t)((m == 'h' ? 1e5 : m == 'G' ? 3e6 : 1e6) * pb_ghz), x = 1;
  while (pb_t() < e)
    for (int k = 0; k < 50; k++)
      x = x * 6364136223846793005u + 1;
  pb_sink += x;
}
static long tk = 1200000;
static double solo_alone[64];
static int cmp_double(const void *a, const void *b) {
  return (*(const double *)a > *(const double *)b) - (*(const double *)a < *(const double *)b);
}
/* mode t: TK steps of scalar work, the operation, the same work again; extra = the time of the second
 * run minus that of the work alone (wide vector instructions lower the clock) */
static void chain(void) {
  uint64_t x = 1;
  for (long k = 0; k < tk; k++) {
    x = x * 6364136223846793005u + 1;
    __asm__ volatile("" : "+r"(x));
  }
  pb_sink += x;
}
static double idle;
static long turns, repeated, rates[64];
static uint64_t steps(void) {
  uint64_t t = pb_t(), x = 1;
  for (int k = 0; k < 1000; k++) {
    x = x * 6364136223846793005u + 1;
    __asm__ volatile("" : "+r"(x));
  }
  pb_sink += x;
  return pb_t() - t;
}
static int unshared(void) {
  uint64_t u = steps(), t = pb_t(), y = t, x0 = 0, x1 = 0, x2 = 0, x3 = 0, x4 = 0, x5 = 0, x6 = 0, x7 = 0;
  for (int k = 0; k < 250; k++)
#pragma GCC unroll 8
    for (int n = 0; n < 8; n++) {
      x0 += y, x1 += y, x2 += y, x3 += y, x4 += y, x5 += y, x6 += y, x7 += y;
      __asm__ volatile("" : "+r"(x0), "+r"(x1), "+r"(x2), "+r"(x3), "+r"(x4), "+r"(x5), "+r"(x6), "+r"(x7));
    }
  t = pb_t() - t;
  uint64_t v = steps();
  double rate = 16.0 * (u < v ? u : v) / t;
  rates[rate < 63 ? (int)rate : 63]++;
  return rate >= idle;
}
/* The next sample, or the first of the turn again. */
static int next(int z, int turn, int good) {
  if (!idle || (z + 1) % turn)
    return z + 1;
  turns++;
  for (int k = 0; k < 20; k++)
    steps(); /* wide instructions can slow all issue for some microseconds */
  return good && unshared() ? z + 1 : (repeated++, z + 1 - turn);
}
static int main2(int c, char **v);
/* STK=n: the stack pointer is set to n modulo 4096 */
__attribute__((noinline)) static void grow(void) {
  volatile char *g = alloca(400000);
  for (int i = 0; i < 400000; i += 4096)
    g[i] = 0;
}
int main(int c, char **v) {
  heap0 = sbrk(0);
  grow();
  char *a = alloca(16);
  if (getenv("STK")) {
    size_t w = ((uintptr_t)a - atoi(getenv("STK"))) & 4095;
    a = alloca(w + 16);
  }
  *(volatile char *)a = 0;
  printf("# stack %lx\n", (uintptr_t)a);
  return main2(c, v) + *(volatile char *)a;
}
__attribute__((noinline)) static int main2(int c, char **v) {
  if (c < 6 || c > 69 || atoi(v[1]) < 1 || atoi(v[2]) < 1)
    return puts("pqb REPS NMSG MODES ALGS NAME=lib.so.., with up to 64 libraries"), 2;
  int R = atoi(v[1]), M = atoi(v[2]), ran = 0;
  char *modes = v[3], *flt = v[4];
  int nl = c - 5;
  double Q = getenv("MB_Q") ? atof(getenv("MB_Q")) : 0.25;
  if (!(Q >= 0 && Q < 1) || (getenv("ONLY") && strlen(getenv("ONLY")) > 397))
    return puts("MB_Q or ONLY out of range"), 2;
  Lib *L = calloc(nl + 1, sizeof *L);
  for (int j = 0; j < nl; j++) {
    L[j] = lib_open(v[5 + j]);
    for (int k = 0; k < L[j].n; k++)
      dl_iterate_phdr(segcb, L[j].h[k]);
  }
  msg = malloc(64 * M);
  for (int i = 0; i < M; i++)
    for (int j = 0; j < 64; j++)
      msg[i][j] = pb_rnd() >> 24;
  Lib RL = {0};
  if (getenv("REF"))
    RL = lib_open(getenv("REF"));
  {
    struct sigaction sa = {.sa_handler = ill, .sa_flags = SA_NODEFER};
    sigaction(SIGILL, &sa, 0);
  }
  if (getenv("TK"))
    tk = atol(getenv("TK"));
  if (getenv("SOLOMS"))
    solo_ms = atof(getenv("SOLOMS"));
  if (getenv("IDLE"))
    idle = atof(getenv("IDLE"));
  int P[64];
  for (int j = 0; j < nl; j++)
    P[j] = j;
  if (getenv("ORD")) {
    srand(atoi(getenv("ORD")));
    for (int j = nl - 1; j > 0; j--) {
      int k = rand() % (j + 1), t = P[j];
      P[j] = P[k];
      P[k] = t;
    }
  }
  {
    printf("# cpu %d", sched_getcpu());
    for (int i = 0; i < nseg; i++)
      if (i % 4 == 1)
        printf(" %lx", (long)seg[i].a);
    puts("");
  }
  printf("# order");
  for (int j = 0; j < nl; j++)
    printf(" %s", L[P[j]].name);
  puts("");
  pb_init();
  {
    void *q[] = {pb_d2, pb_d3, pb_code_big, pb_code_small, 0, 0, 0};
    size_t n[] = {PB_D2, PB_D3, 512 << 10, 24 << 10};
    for (int i = 0; i < 7; i++) {
      if (i > 3) {
        q[i] = pb_ws[i - 4];
      }
      hs[nh] = q[i];
      he[nh++] = (char *)q[i] + (((i > 3 ? pb_ws_bytes[i - 4] : n[i]) + 64 + 0x1fffff) & ~0x1ffffful);
    }
  }
  {
    uint64_t t = pb_t();
    for (int i = 0; i < 20; i++)
      pb_evict_l2();
    printf("# evict %.0f us\n", (pb_t() - t) / pb_ghz / 20000);
  }
  printf("# timer %.3f GHz, %d samples an input, up to %d inputs, quantile %.2f; microseconds\n", pb_ghz, R, M, Q);
  static const struct {
    const char *n;
    int f, p;
  } A[] = {{"dsa44", 1, 44},   {"dsa65", 1, 65},   {"dsa87", 1, 87},
           {"kem512", 2, 512}, {"kem768", 2, 768}, {"kem1024", 2, 1024}};
  uint64_t *s = malloc(8 * R * nl), *e = malloc(8 * R * nl), *a = malloc(8 * R);
  double *per = malloc(8 * M * nl), *pex = malloc(8 * M * nl);
  for (int q = 0; q < 6; q++) {
    if (strcmp(flt, "all") && !strstr(flt, A[q].n))
      continue;
    int f = A[q].f, p = A[q].p;
    X *x = calloc(nl + 1, sizeof *x);
    L[nl] = RL;
    uint8_t seed[64];
    for (int j = 0; j < 64; j++)
      seed[j] = j * 7 + 1;
    /* keys, signatures and ciphertexts come from the first library that can make them, so that all read the same bytes
     */
    X ref = {0};
    int MM0 = getenv("NIN") ? atoi(getenv("NIN")) : 32; /* NIN: that many inputs in every mode; ONLY: the ops named */
    if (MM0 > M)
      MM0 = M;
    for (int j = 0; j <= nl; j++) {
      X *y = x + j;
      y->l = L[j];
      if (f == 1)
        y->d = dsa_of(&L[j], p);
      else
        y->k = kem_of(&L[j], p);
    }
    for (int j_ = 0; j_ <= nl; j_++) {
      X *y = x + (j_ ? j_ - 1 : nl);
      if (f == 1 && y->d.keygen && y->d.import && !ref.sig) {
        DSA *D = &y->d;
        D->keygen(seed, ref.pk, ref.sk);
        void *k = D->import(ref.sk, D->sk);
        ref.sig = malloc(M * D->sg);
        for (int i = 0; i < MM0; i++)
          if (!k || D->sign(k, msg[i], 32, z, 0, z, ref.sig + i * D->sg) < 1)
            return printf("FAIL %s gives no signature\n", y->l.name), 3;
      }
      if (f == 2 && y->k.idk && !ref.ct) {
        KEM *D = &y->k;
        D->keygen(seed, ref.pk, ref.sk);
        void *h = D->iek(ref.pk, D->ek);
        ref.ct = malloc(M * D->ct);
        for (int i = 0; i < MM0; i++)
          if (!h || D->enc(h, msg[i], ref.ct + i * D->ct, o3) < 1)
            return printf("FAIL %s gives no ciphertext\n", y->l.name), 3;
      }
    }
    for (int j = 0; j < nl; j++) {
      X *y = x + j;
      memcpy(y->pk, ref.pk, 4000);
      memcpy(y->sk, ref.sk, 5000);
      y->sig = ref.sig;
      y->ct = ref.ct;
      memcpy(y->seed, seed, 64);
      if (sigsetjmp(esc, 1)) {
        y->off = ~0u;
        continue;
      }
      if (f == 1) {
        DSA *D = &y->d;
        if (D->import)
          y->a = D->import(y->sk, D->sk);
        else if (D->fromseed)
          y->a = D->fromseed(seed);
        if (D->expand)
          y->xa = D->expand(D->fromseed(seed));
        if (D->prep)
          y->b = D->prep(y->pk, D->pk);
      }
      if (f == 2 && y->k.keygen) {
        y->a = y->k.iek(y->pk, y->k.ek);
        y->b = y->k.idk ? y->k.idk(y->sk, y->k.dk) : y->k.dkseed(seed);
        if (y->k.prep)
          y->c = y->k.prep(y->pk, y->k.ek);
      }
    }
    const char **on = f == 1 ? DSO : KEO;
    probing = 1;
    for (volatile int o = 0; on[o]; o++)
      for (volatile int j = 0; j < nl; j++)
        if (has(f, x + j, o)) {
          if (sigsetjmp(esc, 1)) {
            x[j].off |= 1u << o;
            printf("# skipped %s %s %s\n", A[q].n, on[o], x[j].l.name);
          } else {
            op(f, x + j, o, 0);
          }
        }
    probing = 0;
    for (char *m = modes; *m; m++) {
      const char *mn = *m == 'w'   ? "warm"
                       : *m == 'c' ? "coldL2"
                       : *m == '3' ? "coldL3"
                       : *m == 'f' ? "memory"
                       : *m == 'S' ? "mixS"
                       : *m == 'M' ? "mixM"
                       : *m == 'g' ? "gap1ms"
                       : *m == 'h' ? "gap100us"
                       : *m == 'G' ? "gap3ms"
                       : *m == 's' ? "sleep1ms"
                       : *m == 't' ? "gap+after"
                                   : "mixL";
      int w = *m == 'S' ? 0 : *m == 'M' ? 1 : *m == 'L' ? 2 : -1;
      for (int o = 0; on[o]; o++) {
        int sg = f == 1 && (o == 2 || o == 3 || o == 8);
        int MM = sg ? M : MM0;
        int RR = sg && *m != 't' ? (R < 5 ? R : 5) : R;
        if (*m != 'w') {
          if (sg && MM > 200)
            MM = 200;
          if (!sg && MM > 8)
            MM = 8;
        }
        if (*m == '3') {
          RR = R < 3 ? R : 3;
          if (MM > (sg ? 48 : 6))
            MM = sg ? 48 : 6;
        }
        if (getenv("NIN"))
          MM = MM0;
        if (getenv("ONLY")) {
          char q1[400], q2[40];
          sprintf(q1, ",%s,", getenv("ONLY"));
          sprintf(q2, ",%s,", on[o]);
          if (!strstr(q1, q2))
            continue;
        }
        for (int i = 0; i < MM; i++) {
          double alone = 0;
          if (*m == 'f') {
            for (int j = 0; j < nl; j++)
              if (has(f, x + j, o))
                op(f, x + j, o, i);
            anscan();
            if (!i) {
              size_t u = 0;
              for (int k = 0; k < nan_; k++)
                u += an[k].b - an[k].a;
              printf("# anon %zu KB\n", u >> 10);
            }
          }
          if (*m == 't') {
            chain();
            for (int r = 0; r < RR; r++) {
              uint64_t t = pb_t();
              chain();
              a[r] = pb_t() - t;
            }
            alone = pb_med(a, RR);
          }
          if (w >= 0) {
            if (getenv("SOLO")) {
              uint64_t t0 = pb_t();
              while (pb_t() - t0 < 2e6 * pb_ghz)
                pb_work(w);
            }
            for (int r = -2; r < RR; r++) {
              uint64_t t = pb_t();
              pb_work(w);
              if (r >= 0)
                a[r] = pb_t() - t;
            }
            alone = pb_med(a, RR);
          }
          for (int z_ = 0, so = !!getenv("SOLO"), W = so ? 6 : 1, turn = so ? RR + W : nl, good = 1;
               z_ < (RR + W) * nl; z_ = next(z_, turn, good)) {
            int r = (so ? z_ % (RR + W) : z_ / nl) - W,
                j = P[so ? z_ / (RR + W)
                         : z_ % nl]; /* SOLO: a library's samples in a row, most after 3 ms of the same pattern */
            if (idle && z_ % turn == 0)
              while (!(good = unshared()))
                ;
            if (!has(f, x + j, o))
              continue;
            if (idle && so && r == -1)
              good = unshared();
            uint64_t t;
#ifdef __x86_64__
            __asm__ volatile("vzeroupper" ::
                                 : "memory"); /* upper halves that another library left dirty slow SSE code */
#endif

            if (so && r == -W && solo_ms > 3) {
              t = pb_t();
              while (pb_t() - t < (solo_ms - 3) * 1e6 * pb_ghz)
                gap('h');
            } /* SOLOMS: scalar work first, until the clock has recovered from the previous library */
            if (so && r == -W && *m == 't') {
              for (int u = 0; u < RR; u++) {
                t = pb_t();
                chain();
                a[u] = pb_t() - t;
              }
              pb_med(a, RR);
              solo_alone[j] = a[RR / 5] / pb_ghz / 1000.0;
            } /* the work alone, just before the library's turn */
            if (so && r == -W && !isgap(*m) && *m != 't') {
              t = pb_t();
              while (pb_t() - t < 3e6 * pb_ghz) {
                op(f, x + j, o, i);
                if (w >= 0)
                  pb_work(w);
                else if (*m == 'c')
                  pb_evict_l2();
              }
            }
            if (*m == 'w')
              op(f, x + j, o, i);
            else if (*m == 'c') {
              op(f, x + j, o, i);
              pb_evict_l2();
            } else if (*m == '3')
              pb_evict_l3();
            else if (*m == 'f') {
              op(f, x + j, o, i);
              flushlib(&x[j].l);
            } else if (*m == 't') {
              op(f, x + j, o, i);
              chain();
            } else if (isgap(*m)) {
              op(f, x + j, o, i);
              gap(*m);
            } else {
              op(f, x + j, o, i);
              pb_work(w);
            }
            t = pb_t();
            op(f, x + j, o, i);
            t = pb_t() - t;
            if (r >= 0)
              s[j * R + r] = t;
            if (*m == 't') {
              t = pb_t();
              chain();
              t = pb_t() - t;
              if (r >= 0)
                e[j * R + r] = t;
            }
            if (w >= 0) {
              t = pb_t();
              pb_work(w);
              t = pb_t() - t;
              if (r >= 0)
                e[j * R + r] = t;
            }
          }
          for (int j = 0; j < nl; j++) {
            if (!has(f, x + j, o))
              continue;
            pb_med(s + j * R, RR);
            per[j * M + i] = s[j * R + (int)(RR * (isgap(*m) || *m == 't' ? 0.5 : Q))] / pb_ghz / 1000.0;
            if (sg && x[j].d.srand) {
              double u = 0;
              for (int r = 0; r < RR; r++)
                u += s[j * R + r];
              per[j * M + i] = u / RR / pb_ghz / 1000.0;
            } /* a random number of attempts: the mean */
            pex[j * M + i] = w >= 0 || *m == 't' ? pb_med(e + j * R, RR) - alone : 0;
            if (*m == 't' && getenv("SOLO")) {
              if (!(sg && x[j].d.srand))
                per[j * M + i] = s[j * R + RR / 5] / pb_ghz / 1000.0;
              pex[j * M + i] = e[j * R + RR / 5] / pb_ghz / 1000.0 - solo_alone[j];
            } /* the first quintile of each: the periods when the host is quiet */
          }
        }
        for (int j = 0; j < nl; j++) {
          if (!has(f, x + j, o))
            continue;
          double mean = 0, ex = 0;
          for (int i = 0; i < MM; i++) {
            mean += per[j * M + i];
            ex += pex[j * M + i];
          }
          if (*m == 't') {
            qsort(pex + j * M, MM, sizeof *pex, cmp_double);
            ex = MM * pex[j * M + MM / 2];
          }
          ran++;
          printf("T %-7s %-8s %-13s %-18s %9.3f %7.3f\n", mn, A[q].n, on[o], x[j].l.name, mean / MM, ex / MM);
        }
        fflush(stdout);
      }
    }
  }
  if (idle) {
    printf("# idle %.1f repeated %ld of %ld; probes by rate:", idle, repeated, turns);
    for (int k = 0; k < 64; k++)
      if (rates[k])
        printf(" %d:%ld", k, rates[k]);
    puts("");
  }
  return ran ? 0 : (puts("nothing was timed"), 2);
}
