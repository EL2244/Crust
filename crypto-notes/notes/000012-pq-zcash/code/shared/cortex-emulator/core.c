// The executor of core.h.
#include "core.h"
#include "decode.h"
#include <stdlib.h>
#include <string.h>
#define DIGEST(c, x) ((c)->trace = (c)->trace * 0x100000001b3 + (x))

struct m4 *m4_new(void) {
  struct m4 *c = calloc(1, sizeof *c);
  c->model = (struct m4_model){.load = 2, .load_paired = 1, .store = 2, .store_paired = 1, .dual = 3, .fp_memory = 2, .fp_pair = 2, .divide = 8, .taken = 2};
  c->z = 1; c->exclusive = -1; c->lowest_sp = ~0u;
  return c;
}
void m4_free(struct m4 *c) { for (int i = 0; i < 256; i++) free(c->map[i].decoded), free(c->map[i].counts); free(c); }
void m4_map(struct m4 *c, u32 base, u32 size, int allowed, u8 *data) {
  struct m4_region *g = c->map + (base >> 24);
  g->base = base; g->size = size; g->data = data; g->allowed = g->direct = allowed;
  if (allowed & M4_EXECUTE && !(allowed & M4_WRITE)) g->decoded = calloc(size / 2 + 2, sizeof(insn));   // code that can change is decoded at each fetch
}
void m4_port(struct m4 *c, u32 base, u32 size, u32 (*port)(struct m4 *, u32, int, u32)) {
  m4_map(c, base, size, M4_READ | M4_WRITE, 0); c->map[base >> 24].port = port; c->map[base >> 24].direct = 0;
}
void m4_watch(struct m4 *c, u32 base) { c->map[base >> 24].watched = 1; c->map[base >> 24].direct = 0; }
void m4_count(struct m4 *c, u32 base) { struct m4_region *g = c->map + (base >> 24); g->counts = calloc(g->size / 2, sizeof *g->counts); }
void m4_hook(struct m4 *c, u32 pc, int on) { struct m4_region *g = c->map + (pc >> 24); if (g->decoded && pc - g->base < g->size) g->decoded[(pc - g->base) / 2] = (insn){.hooked = on}; }
void m4_recode(struct m4 *c, u32 address, u32 size) {
  struct m4_region *g = c->map + (address >> 24);
  for (u32 k = 0, a = (address & ~1) - 2; g->decoded && k < size + 4; k += 2, a += 2) if (a - g->base < g->size) g->decoded[(a - g->base) / 2].op = UNDECODED, g->decoded[(a - g->base) / 2].plain = 0;
}
u32 m4_xpsr(struct m4 *c) { return (c->n & 1u << 31) | !c->z << 30 | c->c << 29 | c->v << 28 | c->q << 27 | (c->it & 3) << 25 | 1 << 24 | c->ge << 16 | c->it >> 2 << 10; }
static void set_flags(struct m4 *c, u32 x) { c->n = x; c->z = !(x >> 30 & 1); c->c = x >> 29 & 1; c->v = x >> 28 & 1; }
void m4_set_xpsr(struct m4 *c, u32 x) { set_flags(c, x); c->q = x >> 27 & 1; c->ge = x >> 16 & 15; c->it = (x >> 25 & 3) | (x >> 10 & 63) << 2; }
const char *m4_why(enum m4_end e) {
  return (const char *[]){"reached", "stopped", "limit", "undefined instruction", "unpredictable instruction", "floating-point arithmetic",
                          "memory fault", "unaligned access", "branch to an even address", "supervisor call", "breakpoint", "sleep"}[e];
}

// Memory. An access may be unaligned, except at a port. indirect returns 0 on a fault, and the direct forms if they leave the access to it.
static int indirect(struct m4 *c, u32 a, u32 n, int write, u32 *x) {   // the general case
  struct m4_region *g = c->map + (a >> 24); u32 o = a - g->base;
  if (o >= g->size || g->size - o < n || !(g->allowed & (write ? M4_WRITE : M4_READ)) || (g->port && a & (n - 1))) return c->fault = a, 0;
  if (g->watched) { DIGEST(c, a + write); if (c->access) c->access(c, a, n, write); }
  u32 bits = ~0u >> (32 - 8 * n);
  if (g->port) *x = g->port(c, a, write, write ? *x & bits : 0) & bits;
  else if (write) memcpy(g->data + o, x, n);
  else *x = 0, memcpy(x, g->data + o, n);
  return 1;
}
static inline int direct_load(struct m4 *c, u32 a, u32 n, u32 *x) {
  struct m4_region *g = c->map + (a >> 24); u32 o = a - g->base;
  if (!(g->direct & M4_READ) || o > g->size - 4) return 0;
  u32 y = 0; memcpy(&y, g->data + o, n); *x = y; return 1;
}
static inline int direct_store(struct m4 *c, u32 a, u32 n, u32 x) {
  struct m4_region *g = c->map + (a >> 24); u32 o = a - g->base;
  if (!(g->direct & M4_WRITE) || o > g->size - 4) return 0;
  memcpy(g->data + o, &x, n); return 1;
}
static inline insn *fetch(struct m4 *c, u32 pc, insn *scratch) {
  struct m4_region *g = c->map + (pc >> 24); u32 o = pc - g->base; u16 h[2] = {0};
  if (!(g->allowed & M4_EXECUTE) || o >= g->size) return 0;
  insn *i = g->decoded ? g->decoded + o / 2 : scratch;
  if (g->decoded && i->op != UNDECODED) return i;
  memcpy(h, g->data + o, 2);
  if (h[0] >= 0xe800) { if (o + 2 >= g->size) return 0; memcpy(h + 1, g->data + o + 2, 2); }
  decode(i, &c->model, pc, h[0], h[1]);
  if (g->counts) i->plain = 0;
  return i;
}

static inline int holds(struct m4 *c, u32 condition) {
  int n = c->n >> 31, x;
  switch (condition >> 1) {
  case 0: x = !c->z; break;
  case 1: x = c->c; break;
  case 2: x = n; break;
  case 3: x = c->v; break;
  case 4: x = c->c && c->z; break;
  case 5: x = n == c->v; break;
  case 6: x = n == c->v && c->z; break;
  default: return 1;
  }
  return x ^ (condition & 1);
}
static inline u32 operand(struct m4 *c, insn *i) {
  u32 x = c->r[i->rm];
  if (i->spare) return (i->spare == ASR ? (u32)((s64)(s32)x >> i->shift) : c->c << 31 | x >> 1) ^ i->imm;
  return (ror(x, i->shift) & i->mask) ^ i->imm;
}
static inline void logical(struct m4 *c, insn *i, u32 x, int flags) {
  if (flags) { c->n = c->z = x; if (i->carry != KEEP) c->c = i->carry < KEEP ? c->r[i->rm] >> i->carry & 1 : i->carry - CLEARED; }
  c->r[i->rd] = x;
}
static inline void sum(struct m4 *c, insn *i, u32 a, u32 b, u32 carry, int flags) {
  u64 wide = (u64)a + b + carry; u32 x = wide;
  if (flags) c->n = c->z = x, c->c = wide >> 32, c->v = ((a ^ x) & (b ^ x)) >> 31;
  c->r[i->rd] = x;
}
static u32 shifted(struct m4 *c, u32 x, int type, u32 n, int flags) {   // n is 0 to 255
  u32 y = x, carry = c->c;
  if (n && type == LSL) y = n < 32 ? x << n : 0, carry = n <= 32 && x >> (32 - n) & 1;
  if (n && type == LSR) y = n < 32 ? x >> n : 0, carry = n <= 32 && x >> (n - 1) & 1;
  if (n && type == ASR) y = (s32)x >> (n < 32 ? n : 31), carry = x >> (n < 32 ? n - 1 : 31) & 1;
  if (n && type == ROR) y = ror(x, n), carry = y >> 31;
  if (flags) c->n = c->z = y, c->c = carry;
  return y;
}
static s64 clamp(s64 x, int bits, int is_unsigned, u32 *q) {
  s64 high = ((s64)1 << (bits - !is_unsigned)) - 1, low = is_unsigned ? 0 : -high - 1;
  if (x > high || x < low) *q = 1;
  return x > high ? high : x < low ? low : x;
}
static inline s32 half(u32 x, int top) { return (int16_t)(x >> 16 * top); }
static s64 dual(insn *i, u32 x, u32 y) {   // the sum or difference of two products of halves
  s64 low = half(x, 0) * half(y, i->kind), high = half(x, 1) * half(y, !i->kind);
  return i->spare ? low - high : low + high;
}
// kind: 0 ADD8, 1 ADD16, 2 ASX, 4 SUB8, 5 SUB16, 6 SAX. shift: 0 modular, 1 saturating, 2 halving, plus 4 if unsigned.
static u32 parallel(struct m4 *c, insn *i, u32 x, u32 y) {
  int w = i->kind & 3 ? 16 : 8, crossed = (i->kind & 3) == 2, u = i->shift >> 2, mode = i->shift & 3; u32 result = 0, ge = 0, ignored;
  if (crossed) y = ror(y, 16);
  for (int k = 0; k < 32; k += w) {
    int minus = i->kind >> 2 ^ (crossed && !k);
    s32 a = u ? (s32)BITS(x, k, w) : signed_bits(x >> k, w), b = u ? (s32)BITS(y, k, w) : signed_bits(y >> k, w), t = minus ? a - b : a + b;
    if (u && !minus ? t >> w : t >= 0) ge |= (w / 4 - 1) << k / 8;
    if (mode == 1) t = clamp(t, w, u, &ignored);
    result |= BITS((u32)(t >> (mode == 2)), 0, w) << k;
  }
  if (mode == 0) c->ge = ge;
  return result;
}
static u32 reversed_bits(u32 x) { u32 y = 0; for (int k = 0; k < 32; k++) y |= (x >> k & 1) << (31 - k); return y; }

// The special registers. CONTROL: 1 unprivileged, 2 process stack, 4 FPU in use.
static u32 *stack(struct m4 *c, int process) { return process == (c->control >> 1 & 1) ? c->r + SP : &c->other_sp; }
static u32 special(struct m4 *c, u32 which) {
  if (which < 8) return which & 4 ? 0 : m4_xpsr(c) & 0xf80f0000;
  if (which == 20) return c->control;
  if (c->control & 1) return 0;
  return which < 10 ? *stack(c, which & 1) : which == 16 ? c->primask : which == 19 ? c->faultmask : c->basepri;
}
static void set_special(struct m4 *c, u32 which, int parts, u32 x) {
  if (which < 4 && parts & 2) set_flags(c, x), c->q = x >> 27 & 1;
  if (which < 4 && parts & 1) c->ge = x >> 16 & 15;
  if (which < 8 || c->control & 1) return;
  if (which < 10) *stack(c, which & 1) = x & ~3;
  if (which == 16) c->primask = x & 1;
  if (which == 17 || (which == 18 && x & 255 && (!c->basepri || (x & 255) < c->basepri))) c->basepri = x & 255;
  if (which == 19) c->faultmask = x & 1;
  if (which == 20) { u32 now = *stack(c, x >> 1 & 1), other = *stack(c, !(x & 2)); c->control = x & 7; c->r[SP] = now; c->other_sp = other; }
}

static void end_block(struct m4 *c, u32 end) {
  u32 start = c->block, cycles = c->cycles - c->block_cycles;
  DIGEST(c, c->pc); c->block = c->pc; c->block_cycles = c->cycles;
  if (c->after_block) c->after_block(c, start, end, cycles);
}

#define SAVE (c->pc = pc, c->cycles = cycles, c->steps = steps)
#define END(why) return SAVE, c->delay = 0, why
#define load(c, a, n, x) (direct_load(c, a, n, x) || (SAVE, indirect(c, a, n, 0, x)))
#define store(c, a, n, value) (direct_store(c, a, n, value) || (SAVE, x = value, indirect(c, a, n, 1, &x)))
#define TRY(access) do { if (!(access)) END(M4_MEMORY); } while (0)
#define ADDRESS u32 offset = i->imm + (r[i->rm] << i->shift), base = r[i->rn], a = base + (offset & i->mask)
#define LOAD(bytes, type) { ADDRESS; TRY(load(c, a, bytes, &x)); r[i->ra] = base + offset; r[i->rd] = (type)x; break; }
#define STORE(bytes) { ADDRESS; TRY(store(c, a, bytes, r[i->rd])); r[i->ra] = base + offset; break; }
#define LIST u32 a = r[i->rn] + i->mask, back = r[i->rn] + (i->kind ? -4 : 4) * i->shift; if (a & 3) END(M4_ALIGNMENT)
#define EXCHANGE(target) next = (target) & ~1, even = !((target) & 1)
#define PAIR ((u64)r[i->rd] << 32 | r[i->ra])
#define SET_PAIR(value) { u64 y = value; r[i->ra] = y; r[i->rd] = y >> 32; break; }

enum m4_end m4_run(struct m4 *c, u32 entry, u32 until, u64 most) {
  static const insn skipped[2] = {{.op = NOP, .len = 2, .cost = {1, 1}}, {.op = NOP, .len = 4, .cost = {1, 1}}};
  insn scratch[3] = {0}, *place = scratch;   // place: the decoded form of pc, or an undecoded entry
  u32 *r = c->r, pc = entry & ~1, even = 0, paired = 0, x; u64 cycles = c->cycles, steps = c->steps, last = most < ~steps ? steps + most : ~0ull;
  c->stop = 0; c->block = pc; c->block_cycles = cycles; cycles += c->delay; DIGEST(c, pc);
  for (;;) {
    insn *i = place; u32 op = i->op, flags = i->flags;
    if (!i->plain || c->it) {
      if (op == UNDECODED) { i = place = fetch(c, pc, scratch); if (!i) END(M4_MEMORY); }
      if (i->hooked) {
        SAVE;
        int skip = c->before(c, pc);
        i = fetch(c, pc, scratch);   // the callback may have changed the code
        if (skip) i = (insn *)skipped + i->len / 4;
        r[SP] &= ~3;
        if (c->stop) END(M4_STOPPED);
      }
      struct m4_region *g = c->map + (pc >> 24);
      if (g->counts) {
        struct m4_count *n = g->counts + (pc - g->base) / 2; n->runs++; n->cycles += c->delay + i->cost[paired]; c->delay = 0;
        if (r[SP] < c->lowest_sp) c->lowest_sp = r[SP];
      }
      op = i->op; flags = i->flags;
      if (i->odd && !c->lenient) END(M4_UNPREDICTABLE);
      if (c->it) {
        if ((op == IT || op == B_COND || op == CBZ || op == CPS || (i->ends && c->it & 7)) && !c->lenient) END(M4_UNPREDICTABLE);
        if (!holds(c, c->it >> 4) && op != BKPT) op = NOP;
        c->it = c->it & 7 ? (c->it & 0xe0) | (c->it << 1 & 0x1f) : 0;
        flags &= ALWAYS;
      }
      if (op >= VLDM || op == FLOAT) {
        if (!c->fpu) END(M4_UNDEFINED);
        if (!(c->control & 4)) c->control |= 4, c->fpscr &= ~0x07c00000;   // first use: the modes take their defaults
      }
    }
    u32 next = pc + i->len;
    cycles += i->cost[paired]; paired = i->pairs; steps++; r[PC] = pc + 4;
    switch (op) {
    case UNDEFINED: END(M4_UNDEFINED);
    case FLOAT: if (!c->lenient) END(M4_FLOAT); c->s[i->rd] = (c->s[i->rd] ^ c->s[i->rm]) * 0x9e3779b1 + 1; break;
    case SVC: END(M4_CALL);
    case BKPT: END(M4_BREAK);
    case WFI: END(M4_SLEEP);
    case NOP: break;

    case AND: logical(c, i, r[i->rn] & operand(c, i), flags); break;
    case ORR: logical(c, i, r[i->rn] | operand(c, i), flags); break;
    case EOR: logical(c, i, r[i->rn] ^ operand(c, i), flags); break;
    case ADD: sum(c, i, r[i->rn], operand(c, i), i->kind, flags); break;
    case ADC: sum(c, i, r[i->rn], operand(c, i), c->c, flags); break;
    case RSB: sum(c, i, ~r[i->rn], operand(c, i), 1, flags); break;
    case SHIFT: r[i->rd] = shifted(c, r[i->rn], i->kind, r[i->rm] & 255, flags); break;
    case MOVT: r[i->rd] = (r[i->rd] & 0xffff) | i->imm; break;
    case BFI: r[i->rd] = (r[i->rd] & ~i->mask) | (r[i->rn] << i->shift & i->mask); break;
    case BFX: x = r[i->rn] >> i->shift << i->imm; r[i->rd] = i->kind ? (u32)((s32)x >> i->imm) : x >> i->imm; break;
    case SAT: x = r[i->rn]; r[i->rd] = clamp(i->kind & 2 ? (s32)x >> i->shift : (s32)(x << i->shift), i->imm, i->kind & 1, &c->q); break;
    case SAT16: x = r[i->rn]; r[i->rd] = (u16)clamp(half(x, 0), i->imm, i->kind & 1, &c->q) | (u32)clamp(half(x, 1), i->imm, i->kind & 1, &c->q) << 16; break;
    case EXTEND: x = ror(r[i->rm], i->shift);
      r[i->rd] = r[i->rn] + (i->kind == 0 ? (int16_t)x : i->kind == 1 ? (int8_t)x : i->kind == 2 ? (u16)x : (u8)x); break;
    case EXTEND16: { x = ror(r[i->rm], i->shift);
      u32 low = i->kind ? (u8)x : (int8_t)x, high = i->kind ? (u8)(x >> 16) : (int8_t)(x >> 16);
      r[i->rd] = (u16)(r[i->rn] + low) | ((r[i->rn] >> 16) + high) << 16; break; }
    case PKH: x = r[i->rm];
      r[i->rd] = i->kind ? (r[i->rn] & 0xffff0000) | (u16)((s32)x >> (i->shift ? i->shift : 31)) : (u16)r[i->rn] | (x << i->shift & 0xffff0000); break;
    case REV: r[i->rd] = __builtin_bswap32(r[i->rm]); break;
    case REV16: x = r[i->rm]; r[i->rd] = (x >> 8 & 0x00ff00ff) | (x << 8 & 0xff00ff00); break;
    case REVSH: r[i->rd] = (int16_t)__builtin_bswap16(r[i->rm]); break;
    case RBIT: r[i->rd] = reversed_bits(r[i->rm]); break;
    case CLZ: r[i->rd] = r[i->rm] ? __builtin_clz(r[i->rm]) : 32; break;
    case QADD: { s64 y = i->kind & 1 ? clamp(2 * (s64)(s32)r[i->rn], 32, 0, &c->q) : (s32)r[i->rn];   // kind: 1 doubles, 2 subtracts
      r[i->rd] = clamp((s32)r[i->rm] + (i->kind & 2 ? -y : y), 32, 0, &c->q); break; }
    case PARALLEL: r[i->rd] = parallel(c, i, r[i->rn], r[i->rm]); break;
    case SEL: x = (c->ge * 0x204081 & 0x01010101) * 255; r[i->rd] = (r[i->rn] & x) | (r[i->rm] & ~x); break;
    case USAD8: x = r[i->ra]; for (int k = 0; k < 32; k += 8) x += abs((int)BITS(r[i->rn], k, 8) - (int)BITS(r[i->rm], k, 8)); r[i->rd] = x; break;

    case MUL: x = r[i->rn] * r[i->rm]; if (flags) c->n = c->z = x; r[i->rd] = x; break;
    case MLA: r[i->rd] = r[i->ra] + r[i->rn] * r[i->rm]; break;
    case MLS: r[i->rd] = r[i->ra] - r[i->rn] * r[i->rm]; break;
    case MUL_LONG: SET_PAIR((i->kind & 2 ? PAIR : 0) + (i->kind & 1 ? (u64)r[i->rn] * r[i->rm] : (u64)((s64)(s32)r[i->rn] * (s32)r[i->rm])))
    case UMAAL: SET_PAIR((u64)r[i->rn] * r[i->rm] + r[i->rd] + r[i->ra])
    case MUL_HALF_LONG: SET_PAIR(PAIR + (s64)half(r[i->rn], i->kind >> 1) * half(r[i->rm], i->kind & 1))
    case MUL_DUAL_LONG: SET_PAIR(PAIR + dual(i, r[i->rn], r[i->rm]))
    case MUL_HALF: case MUL_WORD_HALF: case MUL_DUAL: {   // Q records an overflow of the sum
      s64 y = op == MUL_DUAL ? dual(i, r[i->rn], r[i->rm]) : op == MUL_HALF ? half(r[i->rn], i->kind >> 1) * half(r[i->rm], i->kind & 1)
            : (s64)(s32)r[i->rn] * half(r[i->rm], i->kind) >> 16;
      y += (s32)r[i->ra]; c->q |= y != (s32)y; r[i->rd] = y; break; }
    case MUL_TOP: { u64 y = (s64)(s32)r[i->rn] * (s32)r[i->rm];
      r[i->rd] = (((u64)r[i->ra] << 32) + (i->spare ? -y : y) + ((u64)i->kind << 31)) >> 32; break; }
    case SDIV: x = r[i->rm]; r[i->rd] = x ? (s64)(s32)r[i->rn] / (s32)x : 0; break;
    case UDIV: x = r[i->rm]; r[i->rd] = x ? r[i->rn] / x : 0; break;

    case LDR: LOAD(4, u32)
    case LDRH: LOAD(2, u16)
    case LDRB: LOAD(1, u8)
    case LDRSH: LOAD(2, int16_t)
    case LDRSB: LOAD(1, int8_t)
    case STR: STORE(4)
    case STRH: STORE(2)
    case STRB: STORE(1)
    case LDR_PC: { ADDRESS; if (a & 3 && !c->lenient) END(M4_UNPREDICTABLE); TRY(load(c, a, 4, &x)); r[i->ra] = base + offset; EXCHANGE(x); break; }
    case LDRD: case STRD: { u32 base = r[i->rn], a = base + (i->imm & i->mask), y; if (a & 3) END(M4_ALIGNMENT);
      if (op == STRD) TRY(store(c, a, 4, r[i->rd]) && store(c, a + 4, 4, r[i->rm]));
      else { TRY(load(c, a, 4, &x) && load(c, a + 4, 4, &y)); r[i->rd] = x; r[i->rm] = y; }
      r[i->ra] = base + i->imm; break; }
    case LDM: { LIST; for (u32 m = i->imm; m; m &= m - 1, a += 4) TRY(load(c, a, 4, r + __builtin_ctz(m)));
      r[i->ra] = back; if (i->imm >> PC) EXCHANGE(r[PC]); break; }
    case STM: { LIST; for (u32 m = i->imm; m; m &= m - 1, a += 4) TRY(store(c, a, 4, r[__builtin_ctz(m)])); r[i->ra] = back; break; }
    case LDREX: { u32 a = r[i->rn] + i->imm; if (a & (i->kind - 1)) END(M4_ALIGNMENT);
      TRY(load(c, a, i->kind, &x)); r[i->rd] = x; c->exclusive = a; break; }
    case STREX: { u32 a = r[i->rn] + i->imm;
      if (a == c->exclusive) { if (a & (i->kind - 1)) END(M4_ALIGNMENT); TRY(store(c, a, i->kind, r[i->rd])); }
      r[i->ra] = a != c->exclusive; c->exclusive = -1; break; }
    case CLREX: c->exclusive = -1; break;

    case B: next = i->imm; break;
    case B_COND: if (holds(c, i->kind)) next = i->imm; break;
    case CBZ: if ((r[i->rn] == 0) != i->kind) next = i->imm; break;
    case BL: r[LR] = next | 1; next = i->imm; break;
    case BX: x = r[i->rm]; r[i->rd] = next | 1; EXCHANGE(x); break;
    case JUMP_ADD: next = (r[i->rn] + r[i->rm]) & ~1; break;
    case TABLE: TRY(load(c, r[i->rn] + (r[i->rm] << i->kind), 1 + i->kind, &x)); next = pc + 4 + 2 * x; break;
    case IT: c->it = i->imm; break;
    case MRS: r[i->rd] = special(c, i->imm); break;
    case MSR: set_special(c, i->imm, i->kind, r[i->rn]); break;
    case CPS: if (i->imm & 2) set_special(c, 16, 0, i->imm >> 4); if (i->imm & 1) set_special(c, 19, 0, i->imm >> 4); break;

    case VLDM: { LIST; for (int k = 0; k < i->shift; k++) TRY(load(c, a + 4 * k, 4, c->s + i->imm + k)); r[i->ra] = back; break; }
    case VSTM: { LIST; for (int k = 0; k < i->shift; k++) TRY(store(c, a + 4 * k, 4, c->s[i->imm + k])); r[i->ra] = back; break; }
    case VMOV_TO: c->s[i->rm] = r[i->rd]; break;
    case VMOV_FROM: r[i->rd] = c->s[i->rm]; break;
    case VMOV2_TO: c->s[i->rm] = r[i->rd]; c->s[i->rm + 1] = r[i->rn]; break;
    case VMOV2_FROM: r[i->rd] = c->s[i->rm]; r[i->rn] = c->s[i->rm + 1]; break;
    case VMOV_SIGN: c->s[i->rd] = (c->s[i->rm] & i->mask) ^ i->imm; break;
    case VMRS: if (i->rd == PC) set_flags(c, c->fpscr); else r[i->rd] = c->fpscr; break;
    case VMSR: c->fpscr = r[i->rd] & 0xf7c0009f; break;
    }
    place += i->len / 2;
    if (i->more) {
      r[SP] &= ~3;
      if (i->ends) {
        if (i->odd && r[PC] != pc + 4 && next == pc + i->len) next = r[PC] & ~1;   // a result written to r15
        u32 end = pc + i->len; pc = next; SAVE; end_block(c, end);
        if (c->stop) END(M4_STOPPED);
        if (pc == until) END(M4_REACHED);
        if (steps >= last) END(M4_LIMIT);
        c->delay = pc != end ? c->model.taken : 0; cycles += c->delay;
        if (pc != end && !(place = fetch(c, pc, scratch))) END(M4_MEMORY);
        if (even) END(M4_STATE);
      }
    }
    pc = next;
    if (c->stop) END(M4_STOPPED);
  }
}
