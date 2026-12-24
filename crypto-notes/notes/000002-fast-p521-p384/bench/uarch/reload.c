/* reload.c: does the time of "store a word, read it back" depend on the word?
 *
 * A loop stores 12 words at [frame + constant], runs D other instructions, and reads the
 * words back, 40 times over; a call runs the loop 4 times.  There is no branch, address or
 * variable-time instruction that depends on the words.  The code is written as bytes at run
 * time, because the ENCODING of the load is the variable under test and assemblers may
 * change it.
 *
 *   cc -O2 reload.c -o reload
 *   taskset -c 3 ./reload SEED CALLS FORMS DISTANCES [ssbd]
 *   e.g.         ./reload 1 20000 plain,index 80:260:6
 *                ./reload 1 0 all 0:0:1     latency of store, load, add in a chain, by form
 * Output, one CSV line per (form, distance, history, core state, class): calls, and against a
 * class of random words: difference of medians, of means (calls within 6% + 120 of the median),
 * and of the share of late calls (over median + 40 cycles).  Unit: core cycles a call. */
#include "uarch.h"

enum { SLOTS = 12, WORDS = 40 + SLOTS + 1 };
static int passes = 40, runs = 4; /* environment PASSES (at most 40), RUNS */

/* Registers of the generated code: rdi words, rcx pass, rsp and its copy rsi the frame, rbp = 0,
 * r8 the word read back, rax/xmm0 sums.  d is the slot's displacement (8 bits). */
static const struct form { const char *name, *load, *store, *first; } forms[] = {
  {"plain",     "4c 8b 44 24 D  4c 01 c0"},             /* mov r8,[rsp+d]        ; add rax,r8 */
  {"plain_rsi", "4c 8b 46 D     4c 01 c0"},             /* mov r8,[rsi+d]                     */
  {"plain32",   "44 8b 44 24 D  4c 01 c0"},             /* mov r8d,[rsp+d]                    */
  {"movzbl",    "44 0f b6 44 24 D  4c 01 c0"},          /* movzx r8d,byte [rsp+d]             */
  {"movzwl",    "44 0f b7 44 24 D  4c 01 c0"},          /* movzx r8d,word [rsp+d]             */
  {"movsbq",    "4c 0f be 44 24 D  4c 01 c0"},          /* movsx r8,byte [rsp+d]              */
  {"movslq",    "4c 63 44 24 D  4c 01 c0"},             /* movsxd r8,dword [rsp+d]            */
  {"movsbq_st8","4c 0f be 44 24 D  4c 01 c0", "44 88 4c 24 D"}, /* ... after mov [rsp+d],r9b  */
  {"movslq_st32","4c 63 44 24 D  4c 01 c0", "44 89 4c 24 D"},   /* ... after mov [rsp+d],r9d  */
  {"movsbq_vst","4c 0f be 44 24 D  4c 01 c0", "c4 c1 f9 6e d1  c5 f9 d6 54 24 D", "4c 89 4c 24 D"}, /* ... after vmovq, first store plain */
  {"movslq_vst","4c 63 44 24 D  4c 01 c0", "c4 c1 f9 6e d1  c5 f9 d6 54 24 D", "4c 89 4c 24 D"},    /* movsxd, the same stores */
  {"movb",      "44 8a 44 24 D  4c 01 c0"},             /* mov r8b,[rsp+d]                    */
  {"movw",      "66 44 8b 44 24 D  4c 01 c0"},          /* mov r8w,[rsp+d]                    */
  {"movbe",     "4c 0f 38 f0 44 24 D  4c 01 c0"},       /* movbe r8,[rsp+d]                   */
  {"movbe_rsi", "4c 0f 38 f0 46 D  4c 01 c0"},          /* movbe r8,[rsi+d]                   */
  {"movbe_vst", "4c 0f 38 f0 44 24 D  4c 01 c0", "c4 c1 f9 6e d1  c5 f9 d6 54 24 D", "4c 89 4c 24 D"}, /* ... after vmovq */
  {"kmovb",     "c5 f9 90 4c 24 D  c5 78 93 c1  4c 01 c0"},       /* kmovb k1,[rsp+d]; kmovw r8d,k1; add (AVX-512) */
  {"kmovb_kst", "c5 f9 90 4c 24 D  c5 78 93 c1  4c 01 c0", "c4 c1 78 92 d1  c5 f9 91 54 24 D"}, /* ... after kmovw k2,r9d; kmovb [rsp+d],k2 */
  {"kmovw",     "c5 f8 90 4c 24 D  c5 78 93 c1  4c 01 c0"},       /* kmovw k1,[rsp+d]                   */
  {"kmovq",     "c4 e1 f8 90 4c 24 D  c4 61 fb 93 c1  4c 01 c0"}, /* kmovq k1,[rsp+d]; kmovq r8,k1; add */
  {"index",     "4c 8b 44 2c D  4c 01 c0"},             /* mov r8,[rsp+rbp*1+d], rbp = 0      */
  {"index_only","4c 8b 04 35 D 00 00 00  4c 01 c0"},    /* mov r8,[rsi*1+d32], no base        */
  {"index_self","41 b8 00 00 00 00  4e 8b 44 04 D  4c 01 c0"}, /* mov r8d,0; mov r8,[rsp+r8*1+d] */
  {"seg_ds",    "3e 4c 8b 44 24 D  4c 01 c0"},          /* mov r8,ds:[rsp+d] (prefix without meaning) */
  {"seg_cs",    "2e 4c 8b 44 24 D  4c 01 c0"},
  {"seg_es",    "26 4c 8b 44 24 D  4c 01 c0"},
  {"seg_ss",    "36 4c 8b 44 24 D  4c 01 c0"},
  {"seg_gs",    "65 4c 8b 44 24 D  4c 01 c0"},          /* mov r8,gs:[rsp+d], gs base 0       */
  {"seg_ds_rsi","3e 4c 8b 46 D  4c 01 c0"},
  {"pop",       "48 8d 64 24 D  41 58  48 89 f4  4c 01 c0"}, /* lea rsp,[rsp+d]; pop r8; mov rsp,rsi */
  {"index_rsi", "4c 8b 44 2e D  4c 01 c0"},             /* mov r8,[rsi+rbp*1+d]               */
  {"xor_or",    "45 31 c0  4c 0b 44 24 D  4c 01 c0"},   /* xor r8d,r8d; or r8,[rsp+d]         */
  {"rorx0",     "c4 63 fb f0 44 24 D 00  4c 01 c0"},    /* rorx r8,[rsp+d],0                  */
  {"add",       "48 03 44 24 D  90"},                   /* add rax,[rsp+d]       ; nop        */
  {"adcx",      "66 48 0f 38 f6 44 24 D  90"},          /* adcx rax,[rsp+d]                   */
  {"mulx",      "c4 62 ab f6 44 24 D  4c 01 d0"},       /* mulx r8,r10,[rsp+d]   ; add rax,r10 */
  {"cmov",      "4c 0f 41 44 24 D  4c 01 c0"},          /* cmovno r8,[rsp+d]                  */
  {"vmovq",     "c5 fa 7e 4c 24 D  c5 f9 d4 c1"},       /* vmovq xmm1,[rsp+d]    ; vpaddq     */
  {"vmovq_gpr", "c5 fa 7e 4c 24 D  c4 c1 f9 7e c8  4c 01 c0"}, /* ... ; vmovq r8,xmm1 ; add   */
  {"broadcast", "c4 e2 79 59 4c 24 D  c5 f9 d4 c1"},    /* vpbroadcastq xmm1,[rsp+d]          */
  /* Plain loads of PUBLIC words beside the stored ones: the secret is read by index. */
  {"public",    "4c 8b 44 2c D  4c 01 c0  4c 8b 54 24 E  4c 01 d3"}, /* + mov r10,[rsp+d-128]; add rbx,r10: constants */
  {"public_st", "4c 8b 44 2c D  4c 01 c0  4c 8b 54 24 E  4c 01 d3  48 89 6c 24 E"}, /* ... stored again each pass (0) */
  /* ... through the register and displacement by which the secret was stored elsewhere:
   * lea rsi,[rsp-128]; mov r10,[rsi+d]; add; mov rsi,rsp; the store is mov [rsi+d],r9 */
  {"public_reg", "4c 8b 44 2c D  4c 01 c0  48 8d 74 24 80  4c 8b 56 D  4c 01 d3  48 89 e6", "4c 89 4e D"},
  /* ... from a place that held the secret before: store it, read it by index, store 0 over it */
  {"public_over", "4c 8b 54 24 D  4c 01 d3", "4c 89 4c 24 D  4c 8b 44 2c D  4c 01 c0  48 89 6c 24 D"},
  /* Stores by another instruction form, read back plainly; a plain load of words stored long ago. */
  {"store_rsi", "4c 8b 44 24 D  4c 01 c0", "4c 89 4e D"},                 /* mov [rsi+d],r9          */
  {"store_index","4c 8b 44 24 D  4c 01 c0", "4c 89 4c 2c D"},             /* mov [rsp+rbp*1+d],r9    */
  {"store_vmovq","4c 8b 44 24 D  4c 01 c0", "c4 c1 f9 6e d1  c5 f9 d6 54 24 D"}, /* vmovq xmm2,r9; vmovq [rsp+d],xmm2 */
  {"store_index_1", "4c 8b 44 24 D  4c 01 c0", "4c 89 4c 2c D", "4c 89 4c 24 D"}, /* ... but the store before the loop is plain */
  {"old_words", "4c 8b 47 D  4c 01 c0"},                                  /* mov r8,[rdi+d]          */
  /* Positive control: an indexed load, and a real branch on the word's lowest bit. */
  {"branch",    "4c 8b 44 2c D  41 f6 c0 01  74 01  90  4c 01 c0"},
};
enum { NFORMS = sizeof forms / sizeof *forms };

typedef void kernel(const uint64_t *words);
static kernel *generate(const struct form *f, int distance) {
  uint8_t *start = code_begin();
  const char *next = "4c 8b 4c cf D", *store = f->store ? f->store : "4c 89 4c 24 D"; /* mov r9,[rdi+rcx*8+d]; mov [rsp+d],r9 */
  emit("53 55 41 56 41 57  49 89 e7", 0);                 /* push rbx,rbp,r14,r15; mov r15,rsp */
  emit("48 81 ec 00 04 00 00  48 83 e4 c0  48 89 e6", 0); /* sub rsp,1024; and rsp,-64; mov rsi,rsp */
  emit("31 ed  31 c0  31 db  ba 03 00 00 00  41 be D 00 00 00", runs); /* rbp=rax=rbx=0, rdx=3, r14=runs */
  for (int k = 0; k < SLOTS; k++) emit("48 89 6c 24 E", 8 * k); /* public words: mov [rsp+d-128],rbp */
  uint8_t *run = code_here();
  emit("31 c9", 0);                                       /* xor ecx,ecx */
  for (int k = 0; k < SLOTS; k++) emit(next, 8 * k), emit(f->first ? f->first : store, 8 * k);
  emit("ff c1", 0);
  uint8_t *pass = code_here();
  for (int i = 0; i < distance - 4 * SLOTS; i++)          /* filler: nop; add r11d,1; add ebx,1 */
    emit(i % 3 == 0 ? "90" : i % 3 == 1 ? "41 83 c3 01" : "83 c3 01", 0);
  for (int k = 0; k < SLOTS; k++) {
    emit(f->load, 8 * k);
    emit(next, 8 * k), emit(store, 8 * k);                /* the slot's next word */
  }
  emit("ff c1  83 f9 D  0f 85", passes + 1); emit_rel32(pass); /* inc ecx; cmp ecx,41; jne pass */
  emit("41 ff ce  0f 85", 0); emit_rel32(run);            /* dec r14d; jne run */
  emit("c5 f8 77  4c 89 fc  41 5f 41 5e 5d 5b c3", 0);    /* vzeroupper; mov rsp,r15; pops; ret */
  return (kernel *)start;
}

/* Latency of a dependent chain: mov [rsp],rax; then the form's load and its use, ending in rax;
 * two more one-cycle steps (taken off the result) keep the word changing, or make it 0. */
static double chain_latency(const struct form *f, int changing, int unroll) {
  kernel *k = (kernel *)code_begin();
  emit("53 55  48 81 ec 00 01 00 00  48 89 e6  31 ed  ba 03 00 00 00  b9 D 00 00 00  c1 e1 05  31 c0", 100 / unroll); /* frame; rbp=0; ecx=3200/unroll */
  uint8_t *loop = code_here();
  for (int i = 0; i < unroll; i++) {
    emit("48 89 44 24 D", 8), emit(f->load, 8);
    emit("48 8d 40 D  48 c1 c0 07", 53 * changing);       /* lea rax,[rax+53 or 0]; rol rax,7 */
  }
  emit("ff c9  0f 85", 0); emit_rel32(loop);
  emit("c5 f8 77  48 81 c4 00 01 00 00  5d 5b c3", 0);
  static uint64_t words[8];
  double best = 1e9, cycles_per_tick = calibrate();
  for (int i = 0; i < 2000; i++) { uint64_t t = ticks(); k(words); t = ticks() - t; if (t < best) best = t; }
  return best * cycles_per_tick / 3200 - 2;
}

/* Slot k holds word[pass + k] in a pass, so a class is a sequence of words. */
static const char *classes[] = {"random", "random2", "constant", "zero", "mask", "digit4", "runs4", "bit1"};
/* With PARTIAL in the environment: words that agree in some bits only (the others random). */
static const char *partial[] = {"random", "random2", "constant", "low8", "low16", "low32", "high32", "high56"};
static const uint64_t agree[] = {0, 0, ~0ull, 0xff, 0xffff, 0xffffffff, ~0ull << 32, ~0ull << 8};
enum { NCLASS = sizeof classes / sizeof *classes, SETS = 8 };
static uint64_t table[NCLASS][SETS][64] __attribute__((aligned(64))), input[2][64] __attribute__((aligned(64)));
static void make_tables(void) {
  for (int s = 0; s < SETS; s++) {
    uint64_t a = rnd(), run = 0;
    for (int i = 0; i < WORDS; i++) {
      if (i % 4 == 0) run = rnd();
      uint64_t w[NCLASS] = {rnd(), rnd(), a, 0, -(rnd() >> 40 & 1), rnd() >> 40 & 15, run, i == (passes > 36 ? 8 + 4 * s : s)};
      for (int c = 0; c < NCLASS; c++) table[c][s][i] = getenv("PARTIAL") ? (a & agree[c]) | (rnd() & ~agree[c]) : w[c];
    }
  }
}

int main(int argc, char **argv) {
  if (argc < 5) return fprintf(stderr, "usage: reload SEED CALLS FORMS|all FROM:TO:STEP [ssbd]\n"), 2;
  int calls = atoi(argv[2]), from, to, step, ssbd = argc > 5 && !strcmp(argv[5], "ssbd");
  seed(atoi(argv[1]));
  if (sscanf(argv[4], "%d:%d:%d", &from, &to, &step) != 3 || step < 1) return 2;
  if (getenv("PASSES")) passes = atoi(getenv("PASSES"));
  if (getenv("RUNS")) runs = atoi(getenv("RUNS"));
  if (passes < 1 || passes > 40 || runs < 1 || runs > 127) return 2;
  if (ssbd) disable_store_bypass();
  make_tables();
  struct sample *v = malloc(4 * calls * sizeof *v);
  for (const struct form *f = forms; f < forms + NFORMS; f++) {
    if (!listed(argv[3], f->name)) continue;
    if (f->name[0] == 'k' && !(__builtin_cpu_supports("avx512bw") && __builtin_cpu_supports("avx512dq"))) continue;
    if (!to) {
      if (f->store || strstr("vmovq broadcast old_words", f->name)) continue; /* no chain through these */ 
      printf("latency,%s,%d,%.2f,%.2f,%.2f,%.2f\n", f->name, ssbd, chain_latency(f, 1, 1), chain_latency(f, 1, 50),
             chain_latency(f, 0, 1), chain_latency(f, 0, 50)); /* changing word: rolled, unrolled; 0: the same */
      continue;
    }
    for (int d = from; d <= to; d += step) {
      kernel *k = generate(f, d);
      for (int same = 0; same < 2; same++) {  /* the call before has another input, or the same */
        double cycles_per_tick = calibrate();
        int n = 0;
        for (int wanted = 0; wanted < calls && n < 4 * calls; n++) {
          int c = rnd() % NCLASS, s = rnd() % SETS, c0 = same ? c : rnd() % NCLASS, s0 = same ? s : rnd() % SETS;
          memcpy(input[0], table[c0][s0], sizeof input[0]);  /* one address for all classes */
          memcpy(input[1], table[c][s], sizeof input[1]);
          int state = core_state(cycles_per_tick);
          k(input[0]);
          uint64_t t = ticks();
          k(input[1]);
          t = ticks() - t;
          v[n] = (struct sample){t * cycles_per_tick, c, state == core_state(cycles_per_tick) ? state : MIXED};
          wanted += seek_core(v[n].state);
        }
        char label[80];
        snprintf(label, sizeof label, "%s,%d,%d,%s", f->name, ssbd, d, same ? "same" : "other");
        report(label, v, n, getenv("PARTIAL") ? partial : classes, NCLASS, 40);
      }
    }
  }
}
