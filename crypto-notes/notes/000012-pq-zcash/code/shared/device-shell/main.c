// One request from reset to wipe: press, tests, checks, screen, press, reply.
// Marks: 0 start, 70 tests done, 73 account opened, 71 checks done, 72 screen drawn, 74 signers start, 98 signers done, 99 memory wiped.
#include "shell.h"
struct cell cell;
extern u32 _ram[], _bss_end[], _slo[], etx[], image_digest[];   // shell.ld
#define PAINT 0xa5a5a5a5
static inline u32 *sp(void) { u32 *p; __asm__ volatile("mov %0, sp" : "=r"(p)); return p; }
static inline __attribute__((always_inline)) void fill(u32 *p, u32 *e, u32 x) { for (volatile u32 *q = p; q < e; q++) *q = x; }
#ifdef MEASURE   // reports the depth of the stack and the bytes read from the host
u32 fetched;
static void depth(void) { u32 *p = _slo; while (*p == PAINT) p++; COUNT(0x20040000 - (u32)p); }
#define CLEAR PAINT
#else
#define depth()
#define CLEAR 0
#endif
#ifdef STACK_IN_WORK   // the checks run on a stack at the top of signer_work, for a signer whose signer_key uses only its first sizeof(kem_work) bytes
static __attribute__((naked, noinline)) void on_stack(void (*f)(void), u32 *top) { __asm__("push {r4,lr}\nmov r4,sp\nmov sp,r1\nblx r0\nmov sp,r4\npop {r4,pc}"); }
#define away(f) on_stack(f, signer_work + signer_work_len / 8 * 2)
#else
#define away(f) f()
#endif
// Every run that gets the first press and meets no trap ends here, abandoning the stack and clearing the registers (core, FPU and flags) and memory.
__attribute__((naked)) void refuse(u32 code) { __asm__("ldr r1,=0x20040000\nmov sp,r1\nldr r1,=ZERO\nldm r1,{r4-r11}\nmov r12,r4\n.fpu fpv4-sp-d16\nvldm r1,{s0-s7}\nvldm r1,{s8-s15}\nvldm r1,{s16-s23}\nvldm r1,{s24-s31}\nvmsr fpscr,r4\nmsr apsr_nzcvqg,r4\nb stop"); }
__attribute__((used)) _Noreturn void stop(u32 code) { depth(); fill(_ram, _bss_end, 0); fill(_slo, sp(), 0); board_off(code); }
static __attribute__((noinline)) u32 ram_bad(u32 *p, u32 *e, u32 last) { u32 bad = 0; volatile u32 *q;   // each word holds its address, the complement, and the final value
  for (q = p; q < e; q++) *q = (u32)q;
  for (q = p; q < e; q++) bad |= *q ^ (u32)q, *q = ~(u32)q;
  for (q = e; q-- > p;) bad |= *q ^ ~(u32)q, *q = last;
  for (q = p; q < e; q++) bad |= *q ^ last;
  return bad; }
static __attribute__((noinline)) void self_tests(void) { word w;
#ifndef SIGNER_TESTS
  b3_state h; b3_init(&h, 0, 0); b3_update(&h, (void *)0x08000000, (u32)etx - 0x08000000); b3_final(&h, cell.image, 32); need(same(cell.image, image_digest), SELF_TEST);
#endif
  H(w, 0, 1, ZERO); L(w, 0, 1, w); shake256(w, 32, w, 32); need(same(w, (const word){KAT_WORDS}), SELF_TEST); }
#ifdef TWICE
static u32 *start;   // attempt(s) runs serve(s) up to the point where it would draw
static __attribute__((naked, noinline)) void attempt(session *s, u32 **save) { __asm__("push {r3-r11,lr}\nmov r2,sp\nstr r2,[r1]\nbl serve\npop {r3-r11,pc}"); }
static __attribute__((naked, noinline)) void back(u32 *to) { __asm__("mov sp,r0\npop {r3-r11,pc}"); }
void again(void) { static volatile u32 runs; static word first; if (!runs++) { copy(first, cell.msg[0], 32); back(start); } need(same(first, cell.msg[0]), SELF_TEST); }
#endif
static __attribute__((noinline)) void checks(void) { pager p; session s; pager_open(&p);
  board_secrets(s.seed, cell.noise); L(s.core, 87, 1, s.seed); L(s.eo, 91, 1, s.seed);
  s.kem = signer_work_len >= sizeof(kem_work) ? (void *)signer_work : __builtin_alloca(sizeof(kem_work));   // used only while no signer runs
#ifdef TWICE   // all checks run twice before anything is drawn
  attempt(&s, &start);
#endif
  serve(&s); }
static __attribute__((noinline)) void reply(void) { board_held(cell.msg[0], cell.lane_msg); MARK(74);
  const u32 *seed = cell.seed[0];
  struct sign_in in = {seed, cell.msg[0], cell.noise, cell.image, HOST + cell.aux, cell.aux_len};
  if (cell.pool) need(!signer_sign(&in), SIGNER);
  if (cell.lane) { port_send(cell.lane_key + 8, 32); port_send(cell.lane_leaf, 32);
    need(!lane_sign((u8 *)cell.lane_key, (const u8 *)(const u32[]){0x656e616c, NETWORK}, (u8 *)cell.lane_msg, (u8 *)cell.lane_rnd), SIGNER); }
  MARK(98); }
void _start(void) { MARK(0);
  if (!board_press()) board_off(DECLINED);
  if (ram_bad(_ram, _bss_end, 0) | ram_bad(_slo, sp() - 16, PAINT)) refuse(SELF_TEST);
  away(self_tests); away(checks); depth();
#ifdef MEASURE
  COUNT(fetched);
#endif
  wipe(signer_work, signer_work_len); fill(_slo, sp(), CLEAR); reply(); refuse(0); }
