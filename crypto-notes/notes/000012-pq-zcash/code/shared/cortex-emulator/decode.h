// The decoder: from one or two halfwords to struct m4_insn. An encoding that the architecture leaves unpredictable is marked odd, and decoded by its fields.
enum op { UNDECODED, UNDEFINED, FLOAT, NOP,
  AND, ORR, EOR, ADD, ADC, RSB, JUMP_ADD, SHIFT, MOVT, BFI, BFX, SAT, SAT16, EXTEND, EXTEND16, PKH, REV, REV16, REVSH, RBIT, CLZ,
  QADD, PARALLEL, SEL, USAD8, MUL, MLA, MLS, MUL_LONG, UMAAL, MUL_HALF, MUL_WORD_HALF, MUL_DUAL, MUL_TOP, MUL_HALF_LONG, MUL_DUAL_LONG, SDIV, UDIV,
  LDR, LDRH, LDRB, LDRSH, LDRSB, LDR_PC, STR, STRH, STRB, LDRD, STRD, LDM, STM, LDREX, STREX, CLREX,
  B, B_COND, BL, BX, CBZ, TABLE, IT, MRS, MSR, CPS, SVC, BKPT, WFI,
  VLDM, VSTM, VMOV_TO, VMOV_FROM, VMOV2_TO, VMOV2_FROM, VMOV_SIGN, VMRS, VMSR };
enum { LSL, LSR, ASR, ROR, RRX };
enum { KEEP = 32, CLEARED, SET };       // carry: a bit of r[rm], or one of these
enum { NEVER, ALWAYS, OUTSIDE_IT };     // flags
typedef struct m4_insn insn;

static inline u32 ror(u32 x, u32 n) { return x >> (n & 31) | x << (-n & 31); }
static inline s32 signed_bits(u32 x, int bits) { return (s32)(x << (32 - bits)) >> (32 - bits); }
#define BITS(x, low, n) ((x) >> (low) & ((1u << (n)) - 1))

// The second operand of AND to RSB is (ror(r[rm], shift) & mask) ^ imm, except that ASR and RRX are computed apart (spare).
// So BIC, ORN, SUB and SBC invert it through imm, and MOV and MVN take ZERO as the first operand. kind is the carry into ADD.
enum alu { A_AND, A_BIC, A_ORR, A_ORN, A_EOR, A_ADD = 8, A_ADC = 10, A_SBC, A_SUB = 13, A_RSB };   // the opcodes of the 32-bit forms
static void alu(insn *d, enum alu f, int rd, int rn, int flags) {
  static const u8 op[16] = {AND, AND, ORR, ORR, EOR, [8] = ADD, [10] = ADC, ADC, [13] = ADD, RSB};
  d->op = op[f]; d->rd = rd; d->rn = rn; d->flags = flags; d->kind = f == A_SUB;
  if (f == A_BIC || f == A_ORN || f == A_SBC || f == A_SUB) d->imm = ~d->imm;
}
static void alu_imm(insn *d, enum alu f, int rd, int rn, u32 imm, int flags) { d->imm = imm; d->rm = ZERO; d->mask = 0; alu(d, f, rd, rn, flags); }
static void alu_reg(insn *d, enum alu f, int rd, int rn, int rm, int type, int n, int flags) {
  if (n == 0 && type == ROR) type = RRX, n = 1;
  if (n == 0 && type != LSL) n = 32;
  d->rm = rm; d->imm = 0; d->shift = type == LSL ? -n & 31 : n; d->spare = type == ASR || type == RRX ? type : 0;
  d->mask = type == LSL ? ~0u << n : type == LSR ? (u32)(0xffffffffull >> n) : ~0u;
  d->carry = n == 0 ? KEEP : type == LSL ? 32 - n : n - 1;
  alu(d, f, rd, rn, flags);
}
// One register: the address is r[rn] + (offset & mask), and r[ra] takes r[rn] + offset, where offset = imm + (r[rm] << shift).
static void single(insn *d, const struct m4_model *m, int load, int size, int sign, int rt, int rn, u32 imm) {
  static const u8 op[3][3] = {{STRB, STRH, STR}, {LDRB, LDRH, LDR}, {LDRSB, LDRSH}};
  d->op = op[load + sign][size]; d->rd = rt; d->rn = rn; d->rm = ZERO; d->ra = SINK; d->imm = imm; d->mask = ~0u; d->pairs = 1;
  d->cost[0] = load ? m->load : m->store; d->cost[1] = load ? m->load_paired : m->store_paired;
}
static void cost(insn *d, int cycles) { d->cost[0] = d->cost[1] = cycles; }
// A list: shift words from r[rn] + mask upwards, and r[ra] takes r[rn] + or - 4 * shift (kind = 1: minus).
static void list(insn *d, int op, int rn, u32 registers, int words, int down, int back) {
  d->op = op; d->odd = !words; d->rn = rn; d->ra = back ? rn : SINK; d->imm = registers; d->shift = words; d->kind = down;
  d->mask = down ? -4 * words : 0; cost(d, 1 + words);
}
static void core_list(insn *d, int load, int rn, u32 registers, int down, int back) {
  list(d, load ? LDM : STM, rn, registers, __builtin_popcount(registers), down, back); d->ends = load && registers >> PC;
}
static void branch(insn *d, int op, u32 target) { d->op = op; d->imm = target; d->ends = 1; }
static void hint(insn *d, int h) { d->op = h == 3 ? WFI : NOP; }
static void operands(insn *d, int op, int rd, int rn, int rm, int kind) { d->op = op; d->rd = rd; d->rn = rn; d->rm = rm; d->kind = kind; }

static void decode16(insn *d, const struct m4_model *m, u32 pc, u32 a) {
  int r0 = a & 7, r3 = a >> 3 & 7, r6 = a >> 6 & 7, r8 = a >> 8 & 7, i5 = a >> 6 & 31, i8 = a & 255, load = a >> 11 & 1;
  u32 aligned = (pc + 4) & ~3;
  if (a < 0x1800) alu_reg(d, A_ORR, r0, ZERO, r3, a >> 11, i5, OUTSIDE_IT);
  else if (a < 0x1c00) alu_reg(d, a & 0x200 ? A_SUB : A_ADD, r0, r3, r6, LSL, 0, OUTSIDE_IT);
  else if (a < 0x2000) alu_imm(d, a & 0x200 ? A_SUB : A_ADD, r0, r3, r6, OUTSIDE_IT);
  else if (a < 0x2800) alu_imm(d, A_ORR, r8, ZERO, i8, OUTSIDE_IT);
  else if (a < 0x3000) alu_imm(d, A_SUB, SINK, r8, i8, ALWAYS);
  else if (a < 0x4000) alu_imm(d, load ? A_SUB : A_ADD, r8, r8, i8, OUTSIDE_IT);
  else if (a < 0x4400) {
    int o = a >> 6 & 15;
    static const u8 f[16] = {A_AND, A_EOR, [5] = A_ADC, A_SBC, [8] = A_AND, [10] = A_SUB, A_ADD, A_ORR, [14] = A_BIC, A_ORN};
    if (o == 2 || o == 3 || o == 4 || o == 7) operands(d, SHIFT, r0, r0, r3, o == 7 ? ROR : o - 2), d->flags = OUTSIDE_IT;
    else if (o == 9) alu_imm(d, A_RSB, r0, r3, 0, OUTSIDE_IT);
    else if (o == 13) operands(d, MUL, r0, r3, r0, 0), d->flags = OUTSIDE_IT;
    else if (o == 8 || o == 10 || o == 11) alu_reg(d, f[o], SINK, r0, r3, LSL, 0, ALWAYS);
    else alu_reg(d, f[o], r0, o == 15 ? ZERO : r0, r3, LSL, 0, OUTSIDE_IT);
  } else if (a < 0x4800) {
    int o = a >> 8 & 3, rd = r0 | (a >> 4 & 8), rm = a >> 3 & 15;
    if (o == 3) { operands(d, BX, a & 0x80 ? LR : SINK, 0, rm, 0); d->ends = 1; d->odd = r0 || (rm == PC && a & 0x80); }
    else if (o == 1) { alu_reg(d, A_SUB, SINK, rd, rm, LSL, 0, ALWAYS); d->odd = rd == PC || rm == PC || (rd < 8 && rm < 8); }
    else if (rd == PC) operands(d, JUMP_ADD, 0, o ? ZERO : PC, rm, 0), d->ends = 1, d->odd = o == 0 && rm == PC;
    else alu_reg(d, A_ADD, rd, o ? ZERO : rd, rm, LSL, 0, NEVER);
  } else if (a < 0x5000) single(d, m, 1, 2, 0, r8, ZERO, aligned + 4 * i8);
  else if (a < 0x6000) {
    int o = a >> 9 & 7; static const u8 size[8] = {2, 1, 0, 0, 2, 1, 0, 1};
    single(d, m, o > 2, size[o], o == 3 || o == 7, r0, r3, 0); d->rm = r6;
  } else if (a < 0x9000) { int size = a < 0x7000 ? 2 : a >= 0x8000; single(d, m, load, size, 0, r0, r3, i5 << size); }
  else if (a < 0xa000) single(d, m, load, 2, 0, r8, SP, 4 * i8);
  else if (a < 0xa800) alu_imm(d, A_ADD, r8, ZERO, aligned + 4 * i8, NEVER);
  else if (a < 0xb000) alu_imm(d, A_ADD, r8, SP, 4 * i8, NEVER);
  else if (a < 0xc000) {
    int o = a >> 8 & 15;
    if (o == 0) alu_imm(d, a & 0x80 ? A_SUB : A_ADD, SP, SP, 4 * (a & 127), NEVER);
    else if ((o & 5) == 1) branch(d, CBZ, pc + 4 + (a >> 2 & 0x3e) + (a >> 3 & 0x40)), d->rn = r0, d->kind = load;
    else if (o == 2) operands(d, EXTEND, r0, ZERO, r3, a >> 6 & 3);
    else if ((o & 6) == 4) core_list(d, load, SP, i8 | (o & 1) << (load ? PC : LR), !load, 1);
    else if (o == 6) { if ((i8 & 0xe0) == 0x60) d->op = CPS, d->imm = i8, d->odd = i8 & 12 || !(i8 & 3); }
    else if (o == 10) operands(d, (const u8[]){REV, REV16, UNDEFINED, REVSH}[a >> 6 & 3], r0, 0, r3, 0);
    else if (o == 14) d->op = BKPT;
    else if (o == 15 && !(a & 15)) hint(d, i8 >> 4);
    else if (o == 15) d->op = IT, d->imm = i8, d->odd = i8 >> 4 == 15 || (i8 >> 4 == 14 && (a & 15 & ((a & 15) - 1)));
  } else if (a < 0xd000) core_list(d, load, r8, i8, 0, !(load && i8 >> r8 & 1));
  else if (a < 0xde00) branch(d, B_COND, pc + 4 + 2 * signed_bits(a, 8)), d->kind = a >> 8 & 15;
  else if (a < 0xdf00) d->op = UNDEFINED;
  else if (a < 0xe000) d->op = SVC;
  else branch(d, B, pc + 4 + 2 * signed_bits(a, 11));
}

// The rules on rd = 15 and rn = 15 that the 32-bit forms with an immediate and with a shifted register share. rn is -1 if there is no such instruction.
static void alu_registers(int f, int s, int *rd, int *rn) {
  if (!(0x6d1f >> f & 1)) { *rn = -1; return; }
  if (*rd == PC && s && (f == A_AND || f == A_EOR || f == A_ADD || f == A_SUB)) *rd = SINK;
  if (*rn == PC && (f == A_ORR || f == A_ORN)) *rn = ZERO;
}

static void decode_fp(insn *d, const struct m4_model *m, u32 pc, u32 a, u32 b) {
  int rn = a & 15, rt = b >> 12, load = a >> 4 & 1, wide = b >> 8 & 1, D = a >> 6 & 1;
  int sd = wide ? 2 * (rt | D << 4) : 2 * rt + D, sn = 2 * rn + (b >> 7 & 1), sm = 2 * (b & 15) + (b >> 5 & 1);
  if (a >= 0xf000 || (b >> 9 & 7) != 5) return;   // there is no other coprocessor
  if (a < 0xee00) {
    int p = a >> 8 & 1, u = a >> 7 & 1, w = a >> 5 & 1, words = b & 255;
    if ((a & 0x1e0) == 0x40) {   // two core registers and two words
      if (b & 0xc0 || !(b & 16)) return;
      int first = wide ? 2 * (b & 15) + (b & 32) : sm;
      operands(d, load ? VMOV2_FROM : VMOV2_TO, rt, rn, first, 0); cost(d, m->fp_pair);
      d->odd = rt == PC || rn == PC || (load && rt == rn) || (first > 30 && !wide);
      if (first > 30) d->op = UNDEFINED;
    } else if (p && !w) {        // VLDR and VSTR are lists at an offset
      list(d, load ? VLDM : VSTM, rn == PC ? ZERO : rn, sd, 1 + wide, 0, 0); cost(d, m->fp_memory + wide);
      d->mask = (u ? 4 * words : -4 * words) + (rn == PC ? (pc + 4) & ~3 : 0);
      if (sd > 31) d->op = UNDEFINED; else d->odd = rn == PC && !load;
    } else if (p != u) {
      list(d, load ? VLDM : VSTM, rn, sd, words, p, w);
      d->odd |= rn == PC || sd + words > 32 || (wide && words & 1);
      if (sd + words > 32) d->op = UNDEFINED;
    }
  } else if (a < 0xef00 && b & 16) {
    int o = a >> 5 & 7;
    if (!wide && o == 0) operands(d, load ? VMOV_FROM : VMOV_TO, rt, 0, sn, 0);
    else if (!wide && o == 7) operands(d, rn != 1 ? UNDEFINED : load ? VMRS : VMSR, rt, 0, 0, 0);
    else if (wide && o < 2 && !(b & 0xe0)) operands(d, load ? VMOV_FROM : VMOV_TO, rt, 0, 2 * rn + o, 0);
    else return;
    d->odd = d->op != UNDEFINED && ((rt == PC && d->op != VMRS) || b & (o == 7 ? 0xef : 0x6f));
  } else if (a < 0xef00 && !wide) {   // s[rd] = (s[rm] & mask) ^ imm for the moves, VABS and VNEG
    int o = (a >> 4 & 3) | (a >> 5 & 4), second = b >> 6 & 3;
    d->rd = sd; d->rm = sm; d->mask = ~0u;
    if (o != 7) d->op = o == 4 && second & 1 ? UNDEFINED : FLOAT;
    else if (!(second & 1)) {
      u32 i = rn << 4 | (b & 15);
      d->op = VMOV_SIGN; d->odd = (b & 0xa0) != 0; d->mask = 0; d->imm = (i & 128) << 24 | (i & 64 ? 0x3e000000 : 0x40000000) | (i & 63) << 19;
    } else if (rn == 0) d->op = VMOV_SIGN, d->mask = second == 3 ? 0x7fffffff : ~0u;
    else if (rn == 1 && second == 1) d->op = VMOV_SIGN, d->imm = 1u << 31;
    else d->op = 0xfd3e >> rn & 1 ? FLOAT : UNDEFINED, d->odd = rn == 5 && b & 0x2f;
  }
}

static void decode32(insn *d, const struct m4_model *m, u32 pc, u32 a, u32 b) {
  int rn = a & 15, rt = b >> 12, rd = b >> 8 & 15, rm = b & 15, s = a >> 4 & 1, f = a >> 5 & 15;
  int shift = (b >> 10 & 28) | (b >> 6 & 3), odd = 0;
  u32 aligned = (pc + 4) & ~3, i12 = (a & 0x400) << 1 | (b >> 4 & 0x700) | (b & 255);
  if (a < 0xea00 && !(a & 0x40)) {          // LDM, STM
    int mode = a >> 7 & 3, w = a >> 5 & 1;
    if (mode == 0 || mode == 3) return;
    core_list(d, s, rn, b, mode == 2, w);
    odd = rn == PC || d->shift < 2 || b >> SP & 1 || (s ? b >> LR == 3 : b >> PC) || (w && b >> rn & 1);
  } else if (a < 0xea00 && a & 0x120) {     // LDRD, STRD
    int w = a >> 5 & 1;
    operands(d, s ? LDRD : STRD, rt, rn, rd, 0); d->ra = w ? rn : SINK; d->mask = a & 0x100 ? ~0u : 0; cost(d, m->dual);
    d->imm = a & 0x80 ? 4 * (b & 255) : -4 * (b & 255);
    odd = rt == PC || rd == PC || (s && rt == rd) || (w && (rn == rt || rn == rd)) || (rn == PC && (w || !s));
    if (rn == PC) d->rn = ZERO, d->imm += aligned;
  } else if (a < 0xea00) {                  // exclusive accesses (kind: bytes, ra: status), table branches
    int word = !(a & 0x80), o = b >> 4 & 15;
    if (!word && s && o < 2) { operands(d, TABLE, 0, rn, rm, o); d->ends = 1; odd = rm == PC || b >> 8 != 0xf0; }
    else if (word || o == 4 || o == 5) {
      single(d, m, s, 2, 0, rt, rn, word ? 4 * (b & 255) : 0);
      d->op = s ? LDREX : STREX; d->kind = word ? 4 : o - 3; d->ra = word ? rd : rm;
      odd = rt == PC || rt == SP || rn == PC || (s ? d->ra != PC : d->ra == PC || d->ra == SP || d->ra == rn || d->ra == rt) || (!word && rd != PC);
    }
  } else if (a < 0xec00) {                  // shifted register
    if (f == 6) { if (s || b & 16) return; operands(d, PKH, rd, rn, rm, b >> 5 & 1); d->shift = shift; }
    else { alu_registers(f, s, &rd, &rn); if (rn < 0) return; alu_reg(d, f, rd, rn, rm, b >> 4 & 3, shift, s); }
    odd = rd == PC || rn == PC || rm == PC || b >> 15;
  } else if (a < 0xf000 || a >= 0xfc00) decode_fp(d, m, pc, a, b);
  else if (a < 0xf800 && b >> 15) {         // branches and control
    u32 S = a >> 10 & 1, j1 = b >> 13 & 1, j2 = b >> 11 & 1, o = a >> 4 & 127;
    if (b & 0x1000) branch(d, b & 0x4000 ? BL : B, pc + 4 + signed_bits(S << 24 | (j1 == S) << 23 | (j2 == S) << 22 | (a & 1023) << 12 | (b & 2047) << 1, 25));
    else if (b & 0x4000) return;
    else if ((o & 0x38) != 0x38) branch(d, B_COND, pc + 4 + signed_bits(S << 20 | j2 << 19 | j1 << 18 | (a & 63) << 12 | (b & 2047) << 1, 21)), d->kind = a >> 6 & 15;
    else if (o > 0x3f) return;
    else {
      int known = 0x1f03ef >> (b & 31) & 1 && !(b & 0xe0), barrier = b >> 4 & 15;   // the special registers
      odd = b & 0x2000;
      if (o < 0x3a) operands(d, MSR, 0, rn, 0, b >> 10 & 3), d->imm = b & 255, odd |= !known || rn == PC || s || b & 0x300 || !d->kind || (d->kind != 2 && d->imm > 3);
      else if (o == 0x3a) { if (b & 0x700) return; hint(d, b & 255); odd |= rn != 15 || b & 0x800; }
      else if (o == 0x3b) { if (!(0x74 >> barrier & 1)) return; d->op = barrier == 2 ? CLREX : NOP; odd |= rn != 15 || rd != 15 || (barrier == 2 && rm != 15); }
      else if (o >= 0x3e) operands(d, MRS, rd, 0, 0, 0), d->imm = b & 255, odd |= !known || rd == PC || s || rn != 15;
    }
  } else if (a < 0xf800 && !(a & 0x200)) {  // modified immediate
    u32 v = i12 & 255;
    alu_registers(f, s, &rd, &rn); if (rn < 0) return;
    odd = rd == PC || rn == PC || (i12 >> 8 && i12 < 0x400 && !v);
    if (i12 >> 10) v = ror(128 | (i12 & 127), i12 >> 7), d->carry = CLEARED + (v >> 31);
    else v *= (const u32[]){1, 0x10001, 0x1000100, 0x1010101}[i12 >> 8];
    alu_imm(d, f, rd, rn, v, s);
  } else if (a < 0xf800) {                  // plain immediate
    int o = a >> 4 & 31, low = b & 31, spare = a & 0x400 || b & 32;
    odd = rd == PC;
    if (o == 0 || o == 10) rn == PC ? alu_imm(d, A_ADD, rd, ZERO, o ? aligned - i12 : aligned + i12, NEVER) : alu_imm(d, o ? A_SUB : A_ADD, rd, rn, i12, NEVER);
    else if (o == 4) alu_imm(d, A_ADD, rd, ZERO, rn << 12 | i12, NEVER);
    else if (o == 12) operands(d, MOVT, rd, 0, 0, 0), d->imm = (rn << 12 | i12) << 16;
    else if (o == 20 || o == 28) operands(d, BFX, rd, rn, 0, o == 20), d->shift = shift, d->imm = 31 - low, odd |= spare || rn == PC || shift + low > 31;
    else if (o == 22) operands(d, BFI, rd, rn == PC ? ZERO : rn, 0, 0), d->shift = shift, d->mask = ~0u >> (31 - low) & ~0u << shift, odd |= spare || low < shift;
    else if ((o & 21) == 16) {              // imm: the width; kind: 1 unsigned, 2 shift right
      int halves = o & 2 && !shift, u = o >> 3 & 1;
      operands(d, halves ? SAT16 : SAT, rd, rn, 0, u | (o & 2)); d->shift = shift; d->imm = low + !u; odd |= spare || rn == PC || (halves && b & 16);
    }
  } else if (a < 0xfa00) {                  // one register
    int size = a >> 5 & 3, sign = a >> 8 & 1, puw = b >> 8 & 7, preload = rt == PC && size < 2 && s;
    if (size == 3 || (sign && (!s || size == 2)) || (!s && rn == PC)) return;
    if (rn == PC) single(d, m, 1, size, sign, rt, ZERO, a & 0x80 ? aligned + (b & 4095) : aligned - (b & 4095));
    else if (a & 0x80) single(d, m, s, size, sign, rt, rn, b & 4095);
    else if (b & 0x800) {
      if (!(puw & 5)) return;
      single(d, m, s, size, sign, rt, rn, puw & 2 ? b & 255 : -(b & 255));
      if (puw & 1) d->ra = rn, d->mask = puw & 4 ? ~0u : 0;
      odd = (puw & 1 && rn == rt) || (rt == PC && (puw == 6 || (preload && puw != 4)));
      if (size == 2 && rn == SP && (b & 0xfff) == (s ? 0xb04 : 0xd04)) cost(d, 2), d->pairs = 0;   // POP and PUSH of one register
    } else if (!(b & 0x7c0)) single(d, m, s, size, sign, rt, rn, 0), d->rm = rm, d->shift = b >> 4 & 3, odd = rm == PC;
    else return;
    if (preload) d->op = NOP, d->pairs = 0, cost(d, 1);
    else if (rt == PC && s) d->op = LDR_PC, d->ends = 1;
    else odd |= rt == PC;
  } else if (a < 0xfb00) {                  // registers
    int o = a >> 4 & 15, p = b >> 4 & 15;
    if (rt != 15) return;
    if (o < 8 && p == 0) operands(d, SHIFT, rd, rn, rm, o >> 1), d->flags = s;
    else if (o < 6 && p & 8) {              // EXTEND's kind: 1 byte, 2 unsigned
      if (rn == PC) rn = ZERO;
      operands(d, (o & 6) == 2 ? EXTEND16 : EXTEND, rd, rn, rm, o >> 2 | (o & 1) << 1); d->shift = 8 * (p & 3); odd = p & 4;
    } else if (o > 7 && p < 8) { if ((o & 3) == 3 || (p & 3) == 3) return; operands(d, PARALLEL, rd, rn, rm, o & 7); d->shift = p; }
    else if (o == 8 && p < 12) operands(d, QADD, rd, rn, rm, p & 3);
    else if (o == 9 && p < 12) operands(d, (const u8[]){REV, REV16, RBIT, REVSH}[p & 3], rd, rn, rm, 0), odd = rn != rm;
    else if (o == 10 && p == 8) operands(d, SEL, rd, rn, rm, 0);
    else if (o == 11 && p == 8) operands(d, CLZ, rd, rn, rm, 0), odd = rn != rm;
    else return;
    odd |= rd == PC || rn == PC || rm == PC;
  } else if (a < 0xfb80) {                  // multiplications with a 32-bit result
    int o = a >> 4 & 7, p = b >> 4 & 15;
    static const u8 op[8] = {MLA, MUL_HALF, MUL_DUAL, MUL_WORD_HALF, MUL_DUAL, MUL_TOP, MUL_TOP, USAD8}, most[8] = {1, 3, 1, 1, 1, 1, 1, 0};
    if (p > most[o]) return;
    operands(d, o == 0 && p ? MLS : op[o], rd, rn, rm, p); d->ra = rt == PC ? ZERO : rt; d->spare = o == 4 || o == 6;   // spare: subtracts
    if (d->op == MLA && rt == PC) d->op = MUL;
    odd = rd == PC || rn == PC || rm == PC || (rt == PC && (d->op == MLS || o == 6));
  } else {                                  // 64-bit results in (rd, ra), and divisions
    int o = a >> 4 & 7, p = b >> 4 & 15;
    if ((o == 1 || o == 3) && p == 15) operands(d, o == 1 ? SDIV : UDIV, rd, rn, rm, 0), cost(d, m->divide), odd = rt != 15;
    else {
      if (!(o & 1) && p == 0) operands(d, MUL_LONG, rd, rn, rm, o >> 1);   // kind: 1 unsigned, 2 accumulates
      else if (o == 6 && p == 6) operands(d, UMAAL, rd, rn, rm, 0);
      else if (o == 4 && p >> 2 == 2) operands(d, MUL_HALF_LONG, rd, rn, rm, p & 3);
      else if ((o == 4 || o == 5) && p >> 1 == 6) operands(d, MUL_DUAL_LONG, rd, rn, rm, p & 1), d->spare = o & 1;
      else return;
      d->ra = rt; odd = rt == PC || rt == rd;
    }
    odd |= rd == PC || rn == PC || rm == PC;
  }
  if (odd && d->op != UNDEFINED) d->odd = 1;
}

static void decode(insn *d, const struct m4_model *m, u32 pc, u32 a, u32 b) {
  *d = (insn){.op = UNDEFINED, .len = a < 0xe800 ? 2 : 4, .carry = KEEP, .cost = {1, 1}, .hooked = d->hooked};
  if (d->len == 2) decode16(d, m, pc, a); else decode32(d, m, pc, a, b);
  if (d->odd && d->op != IT) d->ends = 1;   // it may write r15
  if (d->ends) d->cost[0] += m->branch, d->cost[1] += m->branch, d->pairs = 0;
  d->plain = !d->hooked && !d->odd && d->op != FLOAT && d->op < VLDM;
  d->more = d->ends || d->rd == SP || d->ra == SP || d->rm == SP || d->op == VMOV2_FROM;
}
