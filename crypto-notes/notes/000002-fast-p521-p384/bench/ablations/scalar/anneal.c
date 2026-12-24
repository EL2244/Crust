/* anneal PROGRAM [options]: orders, allocates and encodes the blocks that gen.py describes, and improves them by timing.  See README.md.
 * run.py uses -f and -t (seconds on the model and timed), -S (seed), -l, -s and -o (choices to load and to save, text to write), -K (blocks that the
 * model leaves), -z (1 or 2: no plain loads) and -r (addresses for a reading); main has the rest.  With STAT set it prints the gain of each kind of move. */
#define _GNU_SOURCE
#include <linux/perf_event.h>
#include <math.h>
#include <setjmp.h>
#include <signal.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/syscall.h>
#include <time.h>
#include <unistd.h>
#include <x86intrin.h>
typedef uint64_t u64; typedef int64_t i64; typedef uint8_t u8; typedef uint16_t u16;
enum { RAX, RCX, RDX, RBX, RSP, RBP, RSI, RDI, MAXN = 6000, MAXV = 9000, MAXB = 64, MAXT = 400, MAXS = 14, MAXM = 3 * MAXN, INF = 1 << 28, MAXSYM = 900, SLOTS = 160 };
static const char *R64[] = {"rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi", "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"};
static const char *R32[] = {"eax", "ecx", "edx", "ebx", "esp", "ebp", "esi", "edi", "r8d", "r9d", "r10d", "r11d", "r12d", "r13d", "r14d", "r15d"};

/* ---- the program: blocks of nodes in single-assignment form ---- */
enum { MUL, SMUL, IMUL, ADD, SUB, MASK, SHL, SHR, SAR, RORX, LO32, HI32, SHLD, SHRD, AND, ANDN, XOR, OR, NOT, NEG, LEA, BZHI, PEXT, PDEP, SHLX, SHRX, SARX, CMOVC, CMOVNC, BT, STORE, COPY, ACC, CALL, CMC, FIXUP, NOPS };
static const char *opname[] = {"mul", "smul", "imul", "add", "sub", "mask", "shl", "shr", "sar", "rorx", "lo32", "hi32", "shld", "shrd", "and", "andn", "xor", "or", "not", "neg", "lea",
                               "bzhi", "pext", "pdep", "shlx", "shrx", "sarx", "cmovc", "cmovnc", "bt", "store", "copy", "acc", "call", "cmc", "fixup"};
typedef struct { char kind, public; int base, disp, reg, sym; u64 c; } Value;         /* t: made by a node; m: memory at base (-1: rsp) + disp; c: constant; r: a register at the entry */
typedef struct { int op, nd, d[10], ns, s[MAXS], cin, cout, zout, chain, group, imm, scale, base, disp, sym, nafter, *after, reg[MAXS], off[MAXS], dreg[10]; } Node;
typedef struct { int p, q, in[3], mid, out; } Wire;                                   /* two additions of three terms, in any association */
typedef struct { int n, nv, nf, nchain, nwire, ngroup, nout, out[16], outreg[16], spill, spillmax, avail; Node *N; Value *V; Wire *W; int *prod, *fprod, *fuses, (*group)[2]; u8 *flex; int *role[2]; double weight; char name[40]; } Block;
typedef struct { char kind; int a, sym, len; u8 code[64]; char *text; } Item;
typedef struct { u16 order[MAXN]; u8 alt[MAXN], nop[MAXN], flag[MAXN], wire[MAXN], bias[MAXV], pref[MAXV]; } Genes;
typedef struct { u8 op, r, r2, k; signed char base, index; short sym; int disp; } Step;       /* what the model needs of an instruction */
typedef struct { int at, end, sym; } Fix;
typedef struct { int len, nfix, count, cls[6], slots, narrow, nlab, coldlen, ncoldfix, ncoldlab; Fix lab[64], coldfix[192], coldlab[64]; u8 coldcode[3072]; Fix fix[1500]; u16 start[MAXM]; Step step[MAXM]; u8 code[65000]; } Code;
static Block B[MAXB]; static Item T[MAXT]; static int nb, nt, nsym, nconst, strict; static char *sym[MAXSYM]; static u64 konst[500]; static int konstsym[500];
static int symbol(const char *s) { for (int i = 0; i < nsym; i++) if (!strcmp(sym[i], s)) return i; sym[nsym] = strdup(s); return nsym++; }
static char prefix[64] = "k";
static int constant(u64 c) { for (int i = 0; i < nconst; i++) if (konst[i] == c) return konstsym[i]; char s[100]; sprintf(s, "L%s_c%d", prefix, nconst); konst[nconst] = c; return konstsym[nconst++] = symbol(s); }

/* ---- machine instructions ---- */
enum { mMOV, mMOV32, mMOVI, mSTORE, mMULX, mIMUL1, mIMUL, mADD, mOR, mADC, mSBB, mAND, mSUB, mXOR, mCMP, mADCX, mADOX, mLEA, mSHL, mSHR, mSAR, mRORX, mSHLD, mSHRD, mANDN, mNOT, mNEG, mBZHI,
       mPEXT, mPDEP, mSHLX, mSHRX, mSARX, mCMOVC, mCMOVNC, mBT, mZERO, mTEST, mCLC, mSTC, mCMC, mJC, mCALL, mXCHG, mNOP };
static const char *mname[] = {"movq", "movl", "mov", "movq", "mulxq", "imulq", "imulq", "addq", "orq", "adcq", "sbbq", "andq", "subq", "xorq", "cmpq", "adcxq", "adoxq", "leaq", "shlq", "shrq", "sarq", "rorxq",
    "shldq", "shrdq", "andnq", "notq", "negq", "bzhiq", "pextq", "pdepq", "shlxq", "shrxq", "sarxq", "cmovcq", "cmovncq", "btq", "xorl", "testq", "clc", "stc", "cmc", "jc", "callq", "xchgq", "nop"};
typedef struct { short k, r, base, index, scale, sym; int disp; i64 imm; } Place;      /* k: 'r' register, 'm' memory, 'i' immediate, 'c' constant in memory */
typedef struct { u8 op, r, r2, mark; int imm, link; Place m; } Mach;                   /* r: destination; link: next instruction inserted behind this one */
static Place preg(int r) { return (Place){'r', r, -1, -1, 1, -1, 0, 0}; }
static Place pmem(int base, int disp) { return (Place){'m', -1, base, -1, 1, -1, disp, 0}; }
static Place pimm(i64 v) { return (Place){'i', -1, -1, -1, 1, -1, 0, v}; }
static int small(i64 v) { return v >= -128 && v < 128; }
static int fits(u64 c) { return (i64)c == (int32_t)c; }
static u8 *o; static Code *oc; static FILE *cold_text;
typedef struct { int n, reg[10], sym[10]; } Stub;      /* code out of line, behind the block: a correction that public values almost never need */
static Stub stub[64]; static int nstub, block_no, cold_sym[64][128]; static const char *block_name;
static void put32(int32_t v) { memcpy(o, &v, 4); o += 4; }
static void fixup(int s, int tail) { oc->fix[oc->nfix].at = o - oc->code; oc->fix[oc->nfix].end = o - oc->code + 4 + tail; oc->fix[oc->nfix++].sym = s; put32(s); }
static void modrm(int reg, const Place *m, int tail) {
    reg = (reg & 7) << 3;
    if (m->k == 'r') { *o++ = 0xc0 | reg | (m->r & 7); return; }
    if (m->k == 'c') { *o++ = reg | 5; fixup(m->sym, tail); return; }
    int mod = m->base < 0 || (!m->disp && (m->base & 7) != 5) ? 0 : small(m->disp) ? 1 : 2, sib = m->index >= 0 || (m->base & 7) == 4;
    *o++ = mod << 6 | reg | (sib ? 4 : m->base & 7);
    if (sib) *o++ = __builtin_ctz(m->scale) << 6 | (m->index < 0 ? 4 : m->index & 7) << 3 | (m->base < 0 ? 5 : m->base & 7);
    if (mod == 1) *o++ = m->disp; else if (mod == 2 || m->base < 0) put32(m->disp);
}
static int extB(const Place *m) { return (m->k == 'r' ? m->r : m->k == 'm' && m->base >= 0 ? m->base : 0) >> 3; }
static int extX(const Place *m) { return m->k == 'm' && m->index >= 8; }
static void legacy(int pre, int w, unsigned opcode, int reg, const Place *m, int tail) {
    int rex = 0x40 | w << 3 | (reg >> 3) << 2 | extX(m) << 1 | extB(m);
    if (pre) *o++ = pre;
    if (rex != 0x40) *o++ = rex;
    if (opcode > 0xffff) *o++ = opcode >> 16;
    if (opcode > 0xff) *o++ = opcode >> 8;
    *o++ = opcode; modrm(reg, m, tail);
}
static void vex(int map, int pp, int opcode, int reg, int v, const Place *m, int tail) {
    *o++ = 0xc4; *o++ = (reg < 8) << 7 | !extX(m) << 6 | !extB(m) << 5 | map; *o++ = 0x80 | (~v & 15) << 3 | pp; *o++ = opcode; modrm(reg, m, tail);
}
static void show(FILE *f, const Place *m, int low) {
    if (m->k == 'r') fprintf(f, "%%%s", (low ? R32 : R64)[m->r]);
    else if (m->k == 'i') fprintf(f, "$%ld", (long)m->imm);
    else if (m->k == 'c') fprintf(f, "%s(%%rip)", sym[m->sym]);
    else { if (m->disp || m->base < 0) fprintf(f, "%d", m->disp); fprintf(f, "(%s%s", m->base < 0 ? "" : "%", m->base < 0 ? "" : R64[m->base]); if (m->index >= 0) fprintf(f, ",%%%s,%d", R64[m->index], m->scale); fputc(')', f); }
}
static void encode(const Mach *x, FILE *f) {
    const Place *m = &x->m; Place d = preg(x->r); int r = x->r, op = x->op;
    switch (op) {
    case mMOV: if (m->k == 'r') legacy(0, 1, 0x89, m->r, &d, 0); else legacy(0, 1, 0x8b, r, m, 0); break;
    case mMOV32: if (m->k == 'r') legacy(0, 0, 0x89, m->r, &d, 0); else legacy(0, 0, 0x8b, r, m, 0); break;
    case mMOVI: if ((u64)m->imm >> 32 == 0) { if (r > 7) *o++ = 0x41; *o++ = 0xb8 | (r & 7); put32(m->imm); } else if (fits(m->imm)) { legacy(0, 1, 0xc7, 0, &d, 4); put32(m->imm); }
        else { *o++ = 0x48 | r >> 3; *o++ = 0xb8 | (r & 7); put32(m->imm); put32(m->imm >> 32); } break;
    case mSTORE: legacy(0, 1, 0x89, r, m, 0); break;
    case mMULX: vex(2, 3, 0xf6, r, x->r2, m, 0); break;
    case mIMUL1: legacy(0, 1, 0xf7, 5, m, 0); break;
    case mIMUL: legacy(0, 1, 0x0faf, r, m, 0); break;
    case mADD: case mOR: case mADC: case mSBB: case mAND: case mSUB: case mXOR: case mCMP: { int a = op - mADD;
        if (m->k == 'i' && small(m->imm)) { legacy(0, 1, 0x83, a, &d, 1); *o++ = m->imm; }
        else if (m->k == 'i' && r == RAX) { *o++ = 0x48; *o++ = a << 3 | 5; put32(m->imm); }
        else if (m->k == 'i') { legacy(0, 1, 0x81, a, &d, 4); put32(m->imm); }
        else if (m->k == 'r') legacy(0, 1, a << 3 | 1, m->r, &d, 0);
        else legacy(0, 1, a << 3 | 3, r, m, 0);
        break; }
    case mADCX: case mADOX: legacy(op == mADCX ? 0x66 : 0xf3, 1, 0x0f38f6, r, m, 0); break;
    case mLEA: legacy(0, 1, 0x8d, r, m, 0); break;
    case mSHL: case mSHR: case mSAR: legacy(0, 1, x->imm == 1 ? 0xd1 : 0xc1, op == mSHL ? 4 : op == mSHR ? 5 : 7, &d, 0); if (x->imm != 1) *o++ = x->imm; break;
    case mRORX: vex(3, 3, 0xf0, r, 0, m, 1); *o++ = x->imm; break;
    case mSHLD: case mSHRD: legacy(0, 1, op == mSHLD ? 0x0fa4 : 0x0fac, m->r, &d, 1); *o++ = x->imm; break;
    case mANDN: vex(2, 0, 0xf2, r, x->r2, m, 0); break;
    case mNOT: case mNEG: legacy(0, 1, 0xf7, op == mNEG ? 3 : 2, &d, 0); break;
    case mBZHI: case mPEXT: case mPDEP: vex(2, op == mBZHI ? 0 : op == mPEXT ? 2 : 3, 0xf5, r, x->r2, m, 0); break;
    case mSHLX: case mSHRX: case mSARX: vex(2, op == mSHLX ? 1 : op == mSHRX ? 3 : 2, 0xf7, r, x->r2, m, 0); break;
    case mCMOVC: case mCMOVNC: legacy(0, 1, op == mCMOVC ? 0x0f42 : 0x0f43, r, m, 0); break;
    case mBT: legacy(0, 1, 0x0fba, 4, &d, 1); *o++ = x->imm; break;
    case mZERO: legacy(0, 0, 0x31, r, &d, 0); break;
    case mTEST: legacy(0, 1, 0x85, r, &d, 0); break;
    case mCLC: *o++ = 0xf8; break;
    case mSTC: *o++ = 0xf9; break;
    case mCMC: *o++ = 0xf5; break;
    case mCALL: *o++ = 0xe8; fixup(x->imm, 0); break;
    case mJC: *o++ = 0x0f; *o++ = 0x82; fixup(cold_sym[block_no][2 * x->imm], 0); oc->lab[oc->nlab].at = o - oc->code; oc->lab[oc->nlab++].sym = cold_sym[block_no][2 * x->imm + 1]; break;
    case mXCHG: if (r == RAX || m->r == RAX) { int z = r == RAX ? m->r : r; *o++ = 0x48 | z >> 3; *o++ = 0x90 | (z & 7); } else legacy(0, 1, 0x87, m->r, &d, 0); break;
    case mNOP: if (x->imm == 1) *o++ = 0x90; else if (x->imm == 2) *o++ = 0x66, *o++ = 0x90; else { Place q = pmem(RAX, x->imm == 4 ? 8 : 0); legacy(0, 0, 0x0f1f, 0, &q, 0); } break;
    }
    if (!f) return;
    const char *D = R64[r];
    if (op == mNOP) { fputs(x->imm == 1 ? "  nop\n" : x->imm == 2 ? "  xchg %ax, %ax\n" : x->imm == 3 ? "  nopl (%rax)\n" : "  nopl 8(%rax)\n", f); return; }
    if (op == mMOVI) { if ((u64)m->imm >> 32 == 0) fprintf(f, "  movl $%lu, %%%s\n", (unsigned long)m->imm, R32[r]); else fprintf(f, "  %s $%ld, %%%s\n", fits(m->imm) ? "movq" : "movabsq", (long)m->imm, D); return; }
    fprintf(f, "  %s", mname[op]);
    switch (op) {
    case mCLC: case mSTC: case mCMC: break;
    case mCALL: fprintf(f, " %s", sym[x->imm]); break;
    case mJC: fprintf(f, " L%s_fix%d  # as .byte 0x0f, 0x82; .long L%s_fix%d - . - 4\nL%s_back%d:", block_name, x->imm, block_name, x->imm, block_name, x->imm); break;
    case mZERO: fprintf(f, " %%%s, %%%s", R32[r], R32[r]); break;
    case mTEST: fprintf(f, " %%%s, %%%s", D, D); break;
    case mNOT: case mNEG: fprintf(f, " %%%s", D); break;
    case mIMUL1: fputc(' ', f); show(f, m, 0); break;
    case mSTORE: fprintf(f, " %%%s, ", D); show(f, m, 0); break;
    case mSHL: case mSHR: case mSAR: case mBT: fprintf(f, " $%d, %%%s", x->imm, D); break;
    case mRORX: case mSHLD: case mSHRD: fprintf(f, " $%d, ", x->imm); show(f, m, 0); fprintf(f, ", %%%s", D); break;
    case mMULX: case mANDN: case mPEXT: case mPDEP: fputc(' ', f); show(f, m, 0); fprintf(f, ", %%%s, %%%s", R64[x->r2], D); break;
    case mBZHI: case mSHLX: case mSHRX: case mSARX: fprintf(f, " %%%s, ", R64[x->r2]); show(f, m, 0); fprintf(f, ", %%%s", D); break;
    case mMOV32: fputc(' ', f); show(f, m, 1); fprintf(f, ", %%%s", R32[r]); break;
    default: fputc(' ', f); show(f, m, 0); fprintf(f, ", %%%s", D);
    }
    fputs(x->mark == 1 ? " # running\n" : x->mark == 2 ? " # public\n" : "\n", f);
}

/* ---- order -> registers, flags, spills ---- */
static Block *b; static const Genes *g; static Mach M[MAXM]; static int nm, bad, at, pin;
static int reg[MAXV], slot[MAXV], born[MAXV], next[MAXV], nextr[MAXV], made[MAXV], hbase[MAXV], hdisp[MAXV], want[MAXV], first_taken[MAXV], stamp;
static u8 home[MAXV];                                  /* 0 none, 1 memory at hbase + hdisp, 2 a constant */
static int owner[16], rdxcopy, zeros, slotfree[SLOTS], nslots, nextmul[MAXN + 1], nx[MAXN][MAXS + 4], nr[MAXN][MAXS + 4], uv[MAXN][MAXS + 4], nu[MAXN];
static u8 heir[MAXN][MAXS + 4];
static int holder[2], left[MAXV], fmade[MAXV], fclass[MAXV], firstacc[MAXN], pos[MAXN];   /* holder[f]: the value in flag f (CF, OF), or JUNK or CLEAR */
enum { JUNK = -1, CLEAR = -2, CF = 0, OF = 1, ONE = -2 };
static int spare, spare_at;                            /* a free register that points into the frame, for shorter addresses */
static Place in_frame(int disp) { if (spare >= 0 && disp >= 128 && small(disp - spare_at)) { pin |= 1 << spare; return pmem(spare, disp - spare_at); } return pmem(RSP, disp); }
static Mach *emit(int op, int r, Place m) { Mach *x = &M[nm++]; x->op = op; x->r = r; x->r2 = 0; x->mark = 0; x->imm = 0; x->link = -1; x->m = m; if (op != mSTORE && op != mCMP && op != mTEST && op != mBT && op < mCLC) { zeros &= ~(1 << r); if (r == spare) spare = -1; } return x; }
static int live(int f) { return holder[f] >= 0 && left[holder[f]] > 0; }
static int dies(int v) { return next[v] == INF; }
static int inreg(int v) { return reg[v] >= 0 ? reg[v] : rdxcopy == v ? RDX : -1; }
static void release(int v) { if (reg[v] >= 0) owner[reg[v]] = -1, reg[v] = -1; if (slot[v] >= 0) slotfree[slot[v]] = nm + 8, slot[v] = -1; if (rdxcopy == v) rdxcopy = -1; }
static void spill(int v) {                             /* gives v a place in memory: at its birth, or now */
    if (home[v]) return;
    int early = !(g->bias[v] & 4), from = early ? born[v] : nm, s = 0;
    while (s < nslots && slotfree[s] > from) s++;
    if (s == nslots) { if (nslots == b->spillmax) { bad = 1; return; } nslots++; }
    slotfree[s] = INF; slot[v] = s; home[v] = 1; hbase[v] = -1; hdisp[v] = b->spill + 8 * s;
    int keep = zeros; Mach *x = emit(mSTORE, reg[v], pmem(RSP, hdisp[v])); zeros = keep;
    if (early) { x->mark = 9; x->link = M[born[v]].link; M[born[v]].link = nm - 1; }
}
static int fit_rdx(int v) {                            /* may v be put into rdx? */
    int m = nextmul[at + 1];
    if (m == INF) return 1;
    const Node *n = &b->N[g->order[m]];
    if (v >= 0 && n->op == MUL && next[v] == m && n->s[g->alt[g->order[m]] & 1] == v) return 2;
    if (rdxcopy >= 0 && n->op == MUL && (n->s[0] == rdxcopy || n->s[1] == rdxcopy)) return 0;
    if (v < 0) return 1;
    for (int last = next[v];;) {                        /* it and the values that inherit its register have to end before that product */
        if (last >= m) return last == INF;
        int k = 0; while (uv[last][k] != v) k++;
        if (nx[last][k] != INF) { last = nx[last][k]; continue; }
        if (!heir[last][k]) return 1;
        const Node *z = &b->N[g->order[last]];
        v = z->op != ACC ? z->d[0] : b->group[z->group][z->s[0] != v]; last = next[v];
    }
}
static int victim(int mask) {
    int best = -1; double top = -1;
    for (int r = 0; r < 16; r++) if (mask >> r & 1 && owner[r] >= 0) {
        int v = owner[r], cost = !home[v] + (nextr[v] != INF); double d = nextr[v] != INF ? nextr[v] - at : 400 + (next[v] - at);
        if (!home[v] && next[v] - at < 4) d *= 0.25;
        d *= cost == 0 ? 64 : cost == 1 ? 1 : 0.5; d *= (g->bias[v] & 3) == 1 ? 0.125 : (g->bias[v] & 3) == 2 ? 8 : 1;
        if (d > top) top = d, best = r;
    }
    return best;
}
static void evict(int r) { int v = owner[r]; if (v < 0) return; spill(v); owner[r] = -1; reg[v] = -1; }
static int take(int v) {                               /* a register for v (-1: for a moment) */
    int mask = b->avail & ~pin, free = 0, rdx = mask >> RDX & 1 ? fit_rdx(v) : 0, r;
    for (r = 0; r < 16; r++) if (mask >> r & 1 && owner[r] < 0) free |= 1 << r;
    if (!rdx) free &= ~(1 << RDX), mask &= ~(1 << RDX);
    if (rdx == 2 && free >> RDX & 1) r = RDX;
    else if (v >= 0 && want[v] >= 0 && free >> want[v] & 1) r = want[v];
    else if (v >= 0 && g->pref[v] < 16 && free >> g->pref[v] & 1) r = g->pref[v];
    else if (free) { int soon = 0;                     /* not one that a value close ahead had before */
        if (v >= 0 && g->pref[v] < 16) for (int p = at; p < at + 12 && p < b->n; p++) { const Node *z = &b->N[g->order[p]]; for (int k = 0; k < z->nd; k++) if (z->d[k] != v && made[z->d[k]] != stamp && g->pref[z->d[k]] < 16) soon |= 1 << g->pref[z->d[k]]; }
        if (spare >= 0 && free & ~(1 << spare) & ~(1 << RDX)) free &= ~(1 << spare);
        if (free & ~soon & ~(1 << RDX)) free &= ~soon;
        int f = free & ~zeros & ~(1 << RDX); if (!f) f = free & ~zeros; if (!f) f = free; r = __builtin_ctz(f); }
    else { r = victim(mask); if (r < 0) { bad = 1; return RAX; } evict(r); }
    if (r == RDX) rdxcopy = -1;
    if (v >= 0 && first_taken[v] < 0) first_taken[v] = r;
    pin |= 1 << r; return r;
}
static void give(int v, int r) { reg[v] = r; owner[r] = v; }
static int zero_register(void) { int z = zeros & b->avail; for (int r = 0; r < 16; r++) if (z >> r & 1 && owner[r] >= 0 && b->V[owner[r]].kind != 'c') z &= ~(1 << r); return strict == 2 ? RBP : z ? __builtin_ctz(z) : -1; }
static int load(int v);
static Place where(int v, int imm) {                   /* v as a source operand; imm: an immediate is allowed */
    int r = inreg(v);
    if (r >= 0) { pin |= 1 << r; return preg(r); }
    if (home[v] == 2) { u64 c = b->V[v].c;
        if (!c && (r = zero_register()) >= 0 && imm != 2) { pin |= 1 << r; return preg(r); }
        if (imm && fits(c)) return pimm(c);
        Place p = pmem(-1, 0); p.k = 'c'; p.sym = b->V[v].sym; return p; }
    if (!home[v]) { bad = 1; return preg(RAX); }
    return hbase[v] < 0 ? in_frame(hdisp[v]) : pmem(load(hbase[v]), hdisp[v]);
}
static void move(int r, int v, int op, int shift) {    /* register r = v (op: all of it, or 32 bits at byte shift) */
    if (home[v] == 2 && inreg(v) < 0) { u64 c = b->V[v].c;
        if (!c && zeros >> r & 1) return;
        if (!c && !live(CF) && !live(OF)) { emit(mZERO, r, preg(r)); holder[CF] = holder[OF] = CLEAR; }
        else if (c >> 32 == 0 || fits(c) || strict) emit(mMOVI, r, pimm(c)); else emit(mMOV, r, where(v, 0));
        return; }
    Place p = where(v, 0); int mark = 0;
    if (p.k == 'm') { p.disp += shift; mark = b->V[v].public ? 2 : 1;
        if (strict) { int z = zero_register(); mark = 0;      /* no plain load: an index, or a sum with zero */
            if (op == mMOV && g->bias[v] & 16 && p.base != r && !live(CF) && !live(OF) && (strict != 2 || r != RBP)) { if (!(zeros >> r & 1)) emit(mZERO, r, preg(r)); emit(mOR, r, p); holder[CF] = holder[OF] = CLEAR; return; }
            if (z >= 0 && z != r && (p.base == RSP || !(g->bias[v] & 32))) p.index = z; else if (p.base != RSP) p.index = p.base, p.base = -1; else { if (z != r && (live(CF) || live(OF))) emit(mMOVI, r, pimm(0)); else if (z != r) emit(mZERO, r, preg(r)), holder[CF] = holder[OF] = CLEAR; p.index = r; } } }
    if (p.k == 'r' && p.r == r && op == mMOV) return;
    emit(op, r, p)->mark = mark;
}
static int load(int v) { int r = inreg(v); if (r >= 0) { pin |= 1 << r; return r; }
    if (home[v] == 1 && hbase[v] >= 0) load(hbase[v]);
    r = take(v); move(r, v, mMOV, 0); give(v, r); if (home[v] == 2 && !b->V[v].c) zeros |= 1 << r; return r; }
static int destroy(int a, int d) {                     /* a register that holds a and may be changed; it will be d's */
    int r = inreg(a);
    if (r >= 0 && dies(a) && (r != RDX || reg[a] == RDX || fit_rdx(d))) { pin |= 1 << r; if (reg[a] == r) owner[r] = -1, reg[a] = -1; if (r == RDX) rdxcopy = -1; return r; }
    if (r >= 0) pin |= 1 << r; else if (home[a] == 1 && hbase[a] >= 0) load(hbase[a]);
    if (home[a] == 2 && !b->V[a].c && r < 0 && strict != 2 && (r = zero_register()) >= 0 && owner[r] < 0 && !(pin >> r & 1) && (r != RDX || fit_rdx(d))) { pin |= 1 << r; if (r == RDX) rdxcopy = -1; return r; }
    r = take(d); move(r, a, mMOV, 0); return r;
}
static void define(int d, int r) { made[d] = stamp; home[d] = 0; slot[d] = -1; born[d] = nm - 1; if (first_taken[d] < 0) first_taken[d] = r; if (dies(d)) { reg[d] = -1; return; } give(d, r); }
static int clobber(int state) { if (live(CF) || live(OF)) return bad = 1; holder[CF] = holder[OF] = state; return 0; }
static void fresh(void) {                              /* clears both flags */
    int mask = b->avail & ~pin, r = -1;
    for (int k = 0; k < 16; k++) if (mask >> k & 1 && owner[k] < 0 && (k != RDX || rdxcopy < 0) && (r < 0 || zeros >> k & 1 || r == RDX)) r = k;
    if (strict == 2) r = RBP;
    if (r >= 0) { emit(mZERO, r, preg(r)); zeros |= 1 << r; } else emit(mTEST, RSP, preg(RSP));
    holder[CF] = holder[OF] = CLEAR;
}
static void room(int r) {                              /* empties the register r, whose value lives on elsewhere */
    int v = owner[r]; pin |= 1 << r;
    if (v < 0) return;
    int free = 0; for (int k = 0; k < 16; k++) if ((b->avail & ~pin) >> k & 1 && owner[k] < 0 && k != RDX) free |= 1 << k;
    if (home[v] && (nextr[v] == INF || !free || g->bias[v] & 8)) { owner[r] = -1; reg[v] = -1; return; }
    if (!free) { int w = victim((b->avail & ~pin & ~(1 << RDX)) | 1 << r); if (w == r || w < 0) { evict(r); return; } evict(w); free = 1 << w; }
    int k = want[v] >= 0 && free >> want[v] & 1 ? want[v] : free & ~zeros ? __builtin_ctz(free & ~zeros) : __builtin_ctz(free);
    emit(mMOV, k, preg(r)); owner[r] = -1; reg[v] = k; owner[k] = v; born[v] = nm - 1;
}
static int pick(const Node *n, int id) {               /* which operand of a commutative operation is overwritten */
    int x = n->s[0], y = n->s[1], d = n->d[0];
    if (home[y] == 2 && inreg(y) < 0) return home[x] == 2 ? b->V[x].c && !b->V[y].c : inreg(x) < 0 && (g->alt[id] >> 2 & 1) != (strict == 1);      /* a constant, plus the word in memory */
    if (home[x] == 2 && inreg(x) < 0) return 1;
    int sx = (dies(x) && inreg(x) >= 0) * 2 + (inreg(x) < 0), sy = (dies(y) && inreg(y) >= 0) * 2 + (inreg(y) < 0);
    if (sx != sy) return sy > sx;
    if (want[d] >= 0 && inreg(y) == want[d]) return 1;
    if (want[d] >= 0 && inreg(x) == want[d]) return 0;
    if (inreg(x) == RDX) return 1;
    if (inreg(y) == RDX) return 0;
    if (sx == 2 && inreg(y) == g->pref[d]) return 1;
    if (sx == 2 && inreg(x) == g->pref[d]) return 0;
    return g->alt[id] >> 2 & 1;
}
static void add_or_sub(const Node *n, int id) {
    int alt = g->alt[id] & 3, sub = n->op == SUB, c = n->chain >= 0 ? g->flag[n->chain] : CF, d = n->d[0], op;
    int k = sub ? 0 : pick(n, id), x = n->s[k], y = n->s[!k], carry = n->cin != -1 || n->cout >= 0;
    if (n->cin >= 0) { if (holder[c] != n->cin) { bad = 1; return; } left[n->cin]--; if (left[n->cin]) { bad = 1; return; } }
    if (!carry && !sub && (alt & 1 || live(CF) || live(OF))) {       /* by lea */
        Place p;
        if (home[y] == 2 && inreg(y) < 0 && fits(b->V[y].c)) p = pmem(load(x), b->V[y].c);
        else { int rx = load(x), ry = load(y); p = pmem(rx, 0); p.index = ry; if ((rx & 7) == 5 && (ry & 7) != 5) p.base = ry, p.index = rx; }
        int r; if (dies(x)) r = destroy(x, d); else if (dies(y) && inreg(y) >= 0) r = destroy(y, d); else r = take(d);
        emit(mLEA, r, p); define(d, r); return;
    }
    if (live(c) && n->cin < 0) { bad = 1; return; }
    int other = live(!c), plain = n->cin == -1 && c == CF && !other && (alt == 0 || !carry);
    if (sub && other) { bad = 1; return; }
    if (c == OF && (sub || n->cin == ONE)) { bad = 1; return; }
    op = plain ? (sub ? mSUB : mADD) : sub ? mSBB : c == OF ? mADOX : other || (n->cin == -1 ? alt != 3 : alt & 1) ? mADCX : mADC;
    int keep = n->cin >= 0 ? holder[c] : 0; if (n->cin >= 0) left[keep] = 1;      /* the carry stays alive while operands are fetched */
    Place p = x == y ? preg(0) : where(y, op == mADCX || op == mADOX ? 0 : alt & 2 && n->cin >= 0 ? 1 : 2);
    if ((op == mADCX || op == mADOX) && p.k == 'c' && !b->V[y].c) {               /* a zero in a free register is better than one in memory */
        int mask = b->avail & ~pin & ~(1 << RDX); if (inreg(x) >= 0) mask &= ~(1 << inreg(x));
        for (int r = 0; r < 16; r++) if (mask >> r & 1 && owner[r] < 0) { emit(mMOVI, r, pimm(0)); zeros |= 1 << r; pin |= 1 << r; p = preg(r); break; }
    }
    int r;
    if (op == mSUB && dies(d)) { r = load(x); op = mCMP; }
    else if (x == y && !dies(x) && inreg(x) >= 0) { p = preg(load(x)); r = destroy(x, d); }
    else { r = destroy(x, d); if (x == y) p = preg(r); }
    if (n->cin >= 0) left[keep] = 0;
    if (n->cin == ONE) { if (alt & 2 && !other) fresh(); emit(mSTC, 0, preg(0)); }
    else if (n->cin == -1 && !plain) {
        if (c == OF) { if (holder[OF] != CLEAR || (alt & 1 && !other)) { if (other) { bad = 1; return; } fresh(); } }
        else if (alt == 2 && !other) fresh();
        else if (alt == 3 || holder[CF] != CLEAR) emit(mCLC, 0, preg(0));
    }
    emit(op, r, p);
    if (op != mADCX && op != mADOX) holder[OF] = JUNK;
    holder[c] = n->cout >= 0 ? n->cout : n->zout ? CLEAR : JUNK;
    if (n->cout >= 0) fmade[n->cout] = stamp, left[n->cout] = b->fuses[n->cout];
    define(d, r);
}
static void settle(int n, const int *v, const int *to) {      /* each value into its register */
    for (int done = 0, stuck = 0; done != (1 << n) - 1 && !bad;) {
        int was = done;
        for (int k = 0; k < n; k++) if (!(done >> k & 1)) {
            int r = to[k], w = owner[r], needed = 0, from = inreg(v[k]);
            if (from == r) { done |= 1 << k; if (reg[v[k]] != r) { if (reg[v[k]] >= 0) owner[reg[v[k]]] = -1; rdxcopy = -1; reg[v[k]] = r; owner[r] = v[k]; } continue; }
            for (int j = 0; j < n; j++) needed |= !(done >> j & 1) && v[j] == w;
            if (needed && !(stuck && from >= 0)) continue;
            if (needed) { emit(mXCHG, r, preg(from)); zeros &= ~(1 << from); if (from == spare) spare = -1; owner[from] = w; reg[w] = from; born[w] = nm - 1; if (from == RDX) rdxcopy = -1; stuck = 0; }
            else { if (w >= 0) evict(r); if (r == RDX) rdxcopy = -1; move(r, v[k], mMOV, 0); if (reg[v[k]] >= 0) owner[reg[v[k]]] = -1; }
            reg[v[k]] = r; owner[r] = v[k]; born[v[k]] = nm - 1; done |= 1 << k;
        }
        if (done == was) { if (stuck) bad = 1; stuck = 1; }
    }
}
static void half_word(int op, int x, int d) {          /* a shift by 32 bits on the multiplier's port */
    int r2 = load(x), r; Place p = pmem(-1, 0); p.k = 'c'; p.sym = constant(0xffffffff00000000);
    if (dies(x)) pin &= ~(1 << r2), release(x);
    r = take(d); emit(op, r, p)->r2 = r2; define(d, r);
}
static void node(int id) {
    const Node *n = &b->N[id]; int d = n->d[0], x = n->s[0], y = n->s[1], r, alt = g->alt[id]; Place p; Mach *m;
    switch (n->op) {
    case MUL: {
        int k = inreg(x) == RDX || rdxcopy == x ? 0 : inreg(y) == RDX || rdxcopy == y ? 1 : alt & 1, u = n->s[k], v = n->s[!k];
        if (alt & 8 && inreg(v) < 0 && home[v] == 1 && hbase[v] < 0 && hdisp[v] >= 128 && (spare < 0 || !small(hdisp[v] - spare_at))) for (r = 15; r >= 0; r--)
            if (b->avail >> r & 1 && owner[r] < 0 && r != RDX && (!(zeros >> r & 1) || (zeros & (zeros - 1)))) { emit(mLEA, r, pmem(RSP, spare_at = hdisp[v] + 64 * (alt >> 4 & 3) - 96)); spare = r; break; }
        if (owner[RDX] != u && rdxcopy != u) {
            if (inreg(u) >= 0) pin |= 1 << inreg(u);
            if (inreg(v) >= 0) pin |= 1 << inreg(v);
            room(RDX); rdxcopy = -1; move(RDX, u, mMOV, 0);
            if (reg[u] >= 0) {                          /* rdx alone can hold u if only the next multiplications want it */
                int q = next[u], only = 1, last = at;
                while (q != INF && only) { const Node *z = &b->N[g->order[q]]; only = z->op == MUL && q == nextmul[last + 1]; last = q; int j = 0; while (uv[q][j] != u) j++; q = nx[q][j]; }
                if (only) { owner[reg[u]] = -1; if (u != v) pin &= ~(1 << reg[u]); reg[u] = RDX; owner[RDX] = u; born[u] = nm - 1; } else rdxcopy = u;
            } else rdxcopy = u;
        }
        pin |= 1 << RDX; p = u == v ? preg(RDX) : where(v, 0);
        for (int j = 0; j < nu[at]; j++) if (dies(uv[at][j])) release(uv[at][j]);
        pin = owner[RDX] >= 0 ? 1 << RDX : 0;
        int lo = d, hi = n->d[1], rl, rh;
        if (dies(lo)) rl = rh = take(hi); else { rl = take(lo); rh = take(dies(hi) ? -1 : hi); }
        m = emit(mMULX, rh, p); m->r2 = rl; zeros &= ~(1 << rl); if (rl == spare) spare = -1; define(lo, rl); define(hi, rh); return; }
    case SMUL: {
        if (clobber(JUNK)) return;
        int k = inreg(y) == RAX || (inreg(x) != RAX && alt & 1), u = n->s[k], v = n->s[!k];
        if (inreg(v) == RAX && u != v) { pin |= 1 << RAX; room(RAX); pin &= ~(1 << RAX); }
        if (inreg(v) >= 0) pin |= 1 << inreg(v);
        if (owner[RAX] == u) { pin |= 1 << RAX; if (!dies(u)) room(RAX); }
        else { if (inreg(u) >= 0) pin |= 1 << inreg(u); room(RAX); move(RAX, u, mMOV, 0); }
        p = u == v ? preg(RAX) : where(v, 0);
        if (owner[RDX] >= 0 && !dies(owner[RDX])) room(RDX);
        for (int j = 0; j < nu[at]; j++) if (dies(uv[at][j])) release(uv[at][j]);
        if (owner[RAX] >= 0 || owner[RDX] >= 0) { bad = 1; return; }
        rdxcopy = -1; emit(mIMUL1, RAX, p); zeros &= ~(1 << RDX); holder[CF] = holder[OF] = JUNK; define(d, RAX); define(n->d[1], RDX); return; }
    case ADD: case SUB: add_or_sub(n, id); break;
    case MASK: if (holder[CF] != n->cin || --left[n->cin] || live(OF)) { bad = 1; return; }
        r = take(d); emit(mSBB, r, preg(r)); holder[CF] = holder[OF] = JUNK;
        if (n->cout >= 0) holder[CF] = n->cout, fmade[n->cout] = stamp, left[n->cout] = b->fuses[n->cout];
        define(d, r); break;
    case IMUL: case AND: case XOR: case OR: { int k = pick(n, id); x = n->s[k]; y = n->s[!k];
        if (live(CF) || live(OF)) { bad = 1; return; }
        p = where(y, n->op == IMUL ? 0 : 2); r = destroy(x, d); if (x == y) p = preg(r);
        emit(n->op == IMUL ? mIMUL : n->op == AND ? mAND : n->op == XOR ? mXOR : mOR, r, p); clobber(n->op == IMUL ? JUNK : CLEAR); define(d, r); break; }
    case SHL: if (n->imm == 32 && (alt & 1 || live(CF) || live(OF))) { half_word(mPDEP, x, d); break; }
        if (n->imm <= 3 && (alt & 1 || live(CF) || live(OF))) {
            int rx = load(x); p = pmem(n->imm == 1 ? rx : -1, 0); p.index = rx; p.scale = n->imm == 1 ? 1 : 1 << n->imm;
            r = dies(x) ? destroy(x, d) : take(d); emit(mLEA, r, p); define(d, r); break; }
        /* fall through */
    case SHR: case SAR: case NEG: case NOT:
        if (n->op != NOT && (live(CF) || live(OF))) { bad = 1; return; }
        r = destroy(x, d);
        if (n->op == SHL && n->imm == 1 && alt & 2) emit(mADD, r, preg(r));
        else emit(n->op == SHL ? mSHL : n->op == SHR ? mSHR : n->op == SAR ? mSAR : n->op == NEG ? mNEG : mNOT, r, preg(r))->imm = n->imm;
        if (n->op != NOT) clobber(JUNK);
        if (n->cout >= 0) holder[CF] = n->cout, fmade[n->cout] = stamp, left[n->cout] = b->fuses[n->cout];
        define(d, r); break;
    case SHLD: case SHRD: if (live(CF) || live(OF)) { bad = 1; return; }
        p = preg(load(y)); r = destroy(x, d); emit(n->op == SHLD ? mSHLD : mSHRD, r, p)->imm = n->imm; clobber(JUNK); define(d, r); break;
    case HI32: if ((alt & 3) == 3) { half_word(mPEXT, x, d); break; }
        if (inreg(x) < 0 || (home[x] == 1 && alt & 2)) {                    /* four bytes of its place in memory */
            int was = reg[x], copy = rdxcopy; if (inreg(x) >= 0) pin |= 1 << inreg(x); if (home[x] == 1 && hbase[x] >= 0) load(hbase[x]);
            r = take(d); reg[x] = -1; if (rdxcopy == x) rdxcopy = -1; move(r, x, mMOV32, 4); if (owner[was < 0 ? 0 : was] == x) reg[x] = was; if (copy == x && r != RDX) rdxcopy = copy;
        } else if (alt & 1 || live(CF) || live(OF)) { p = where(x, 0); if (dies(x)) r = destroy(x, d); else r = take(d); emit(mRORX, r, p)->imm = 32; emit(mMOV32, r, preg(r)); }
        else { r = destroy(x, d); emit(mSHR, r, preg(r))->imm = 32; clobber(JUNK); }
        define(d, r); break;
    case LO32: case COPY: if (inreg(x) >= 0) pin |= 1 << inreg(x); else if (home[x] == 1 && hbase[x] >= 0) load(hbase[x]);
        if (n->op == COPY) r = destroy(x, d);
        else { if (inreg(x) >= 0 && dies(x) && alt & 1) { r = destroy(x, d); emit(mMOV32, r, preg(r)); } else { r = take(d); move(r, x, mMOV32, 0); } }
        if (n->op == COPY && home[x] == 2 && !b->V[x].c) { define(d, r); born[d] = nm - 1; break; }
        define(d, r); break;
    case RORX: case ANDN: case BZHI: case PEXT: case PDEP: case SHLX: case SHRX: case SARX: {      /* three operands: s[0] may be in memory (andn, pext, pdep: s[1]) */
        int first = n->op == ANDN || n->op == PEXT || n->op == PDEP, r2 = 0, flags = n->op == ANDN || n->op == BZHI;
        if (flags && (live(CF) || live(OF))) { bad = 1; return; }
        if (n->op != RORX) r2 = load(n->s[!first]);
        p = where(n->s[first], 0);
        for (int j = 0; j < nu[at]; j++) if (dies(uv[at][j])) { int z = uv[at][j]; if (inreg(z) >= 0) pin &= ~(1 << inreg(z)); release(z); }
        r = take(d); m = emit(n->op == RORX ? mRORX : n->op == ANDN ? mANDN : mBZHI + (n->op - BZHI), r, p); m->r2 = r2; m->imm = n->imm;
        if (flags) clobber(CLEAR);
        define(d, r); break; }
    case LEA: { int rx = x >= 0 ? load(x) : n->base == -2 ? RSP : -1, ry = n->ns > 1 ? load(y) : -1; p = pmem(rx, n->imm); p.index = ry; p.scale = n->scale;
        for (int j = 0; j < nu[at]; j++) if (dies(uv[at][j])) { int z = uv[at][j]; if (inreg(z) >= 0) pin &= ~(1 << inreg(z)); release(z); }
        r = take(d); emit(mLEA, r, p); define(d, r); break; }
    case CMOVC: case CMOVNC: if (holder[CF] != n->cin) { bad = 1; return; }
        p = where(y, 0); r = destroy(x, d); emit(n->op == CMOVC ? mCMOVC : mCMOVNC, r, p); left[n->cin]--; define(d, r); break;
    case BT: if (clobber(JUNK)) return;
        r = load(x); emit(mBT, r, preg(r))->imm = n->imm; holder[OF] = JUNK; holder[CF] = n->cout; fmade[n->cout] = stamp; left[n->cout] = b->fuses[n->cout]; break;
    case FIXUP: { if (holder[CF] != n->cin || --left[n->cin]) { bad = 1; return; }
        Stub *t = &stub[nstub]; t->n = n->nd;
        for (int k = 0; k < n->nd; k++) { int v = n->s[k]; if (!dies(v)) { bad = 1; return; } r = load(v); t->reg[k] = r; t->sym[k] = b->V[n->s[n->nd + k]].sym; }
        for (int k = 0; k < n->nd; k++) { int v = n->s[k], rr = t->reg[k]; owner[rr] = -1; reg[v] = -1; if (rdxcopy == v) rdxcopy = -1; }
        emit(mJC, 0, preg(0))->imm = nstub++; holder[CF] = holder[OF] = JUNK;
        for (int k = 0; k < n->nd; k++) { zeros &= ~(1 << t->reg[k]); if (t->reg[k] == spare) spare = -1; define(n->d[k], t->reg[k]); }
        break; }
    case CMC: if (holder[CF] != n->cin || --left[n->cin]) { bad = 1; return; }
        emit(mCMC, 0, preg(0)); holder[CF] = n->cout; left[n->cout] = b->fuses[n->cout]; break;
    case STORE: r = load(x); emit(mSTORE, r, n->base < 0 ? pmem(RSP, n->disp) : pmem(load(n->base), n->disp));
        if (n->base < 0 && !home[x]) home[x] = 1, hbase[x] = -1, hdisp[x] = n->disp;
        break;
    case ACC: { int lo = b->group[n->group][0], hi = b->group[n->group][1];
        if (firstacc[n->group] == at) {
            if (n->imm < 0) { bad = 1; return; }
            int rl, rh; if (inreg(y) >= 0) pin |= 1 << inreg(y);
            rl = destroy(x, lo); define(lo, rl); born[lo] = nm - 1; rh = destroy(y, hi); define(hi, rh);
        } else {
            if (live(CF) || live(OF)) { bad = 1; return; }
            if (inreg(x) >= 0) pin |= 1 << inreg(x);
            if (inreg(y) >= 0) pin |= 1 << inreg(y);
            int rl = load(lo), rh = load(hi); Place q; p = where(x, 2); q = where(y, alt & 2 ? 1 : 2);
            if (slot[lo] >= 0) slotfree[slot[lo]] = nm + 8;
            if (slot[hi] >= 0) slotfree[slot[hi]] = nm + 8;
            if (rdxcopy == lo) { rdxcopy = -1; if (rl == RDX) give(lo, RDX); }
            if (rdxcopy == hi) { rdxcopy = -1; if (rh == RDX) give(hi, RDX); }
            if (alt & 1) { if (holder[CF] != CLEAR || alt & 4) emit(mCLC, 0, preg(0));
                if (n->imm > 0 && p.k != 'i' && alt & 8) emit(mADCX, rl, p); else emit(n->imm > 0 ? mADC : mSBB, rl, p); }
            else emit(n->imm > 0 ? mADD : mSUB, rl, p);
            home[lo] = 0; slot[lo] = -1; born[lo] = nm - 1;
            if (n->imm > 0 && q.k != 'i' && alt & 8) emit(mADCX, rh, q); else emit(n->imm > 0 ? mADC : mSBB, rh, q);
            home[hi] = 0; slot[hi] = -1; born[hi] = nm - 1; holder[OF] = JUNK; holder[CF] = n->zout ? CLEAR : JUNK;
        }
        break; }
    case CALL: if (clobber(JUNK)) return;
        { int v[MAXS], to[MAXS], k = 0;
          for (r = 0; r < 16; r++) if (owner[r] >= 0 && !dies(owner[r])) spill(owner[r]);
          for (int j = 0; j < n->ns; j++) if (n->off[j] == INF) v[k] = n->s[j], to[k++] = n->reg[j];
          settle(k, v, to); }
        for (int k = 0; k < n->ns; k++) if (n->off[k] != INF) {      /* addresses */
            int a = n->reg[k], v = n->s[k];
            if (owner[a] >= 0 && owner[a] != v) evict(a);
            if (a == RDX) rdxcopy = -1;
            if (v < 0) emit(mLEA, a, pmem(RSP, n->off[k]));
            else if (inreg(v) >= 0) { r = inreg(v); if (r == a) evict(a); if (n->off[k]) emit(mLEA, a, pmem(r, n->off[k])); else if (r != a) emit(mMOV, a, preg(r)); }
            else { move(a, v, mMOV, 0); if (n->off[k]) emit(mADD, a, pimm(n->off[k])); }
        }
        for (r = 0; r < 16; r++) if (owner[r] >= 0) reg[owner[r]] = -1, owner[r] = -1;
        rdxcopy = spare = -1; emit(mCALL, 0, preg(0))->imm = n->sym; zeros = 0; holder[CF] = holder[OF] = JUNK;
        for (int k = 0; k < n->nd; k++) define(n->d[k], n->dreg[k]);
        break;
    }
    for (int j = 0; j < nu[at]; j++) if (dies(uv[at][j])) release(uv[at][j]);
}

static int narrow[64];                                 /* what an instruction costs beyond its place, in tenths of one */
static void wire(Block *b, const Genes *g) {
    for (int i = 0; i < b->nwire; i++) {
        const Wire *w = &b->W[i]; int k = g->wire[i], f = k & 1 ? w->q : w->p, s = k & 1 ? w->p : w->q, l = k >> 1;
        b->N[f].s[0] = w->in[l == 0]; b->N[f].s[1] = w->in[l == 2 ? 1 : 2]; b->N[f].d[0] = w->mid; b->prod[w->mid] = f;
        b->N[s].s[0] = w->mid; b->N[s].s[1] = w->in[l]; b->N[s].d[0] = w->out; b->prod[w->out] = s;
    }
}
static void use(int p, int v, int need, int inherits) {
    if (v < 0) return;
    for (int j = 0; j < nu[p]; j++) if (uv[p][j] == v) { if (need) nextr[v] = p; return; }
    int j = nu[p]++; uv[p][j] = v; nx[p][j] = next[v]; nr[p][j] = nextr[v]; heir[p][j] = inherits; next[v] = p; if (need) nextr[v] = p;
}
/* 0 if the order is not possible */
static int build(int k, const Genes *genes, Code *out, FILE *text) {
    b = &B[k]; g = genes; stamp++; bad = 0; int n = b->n; wire(b, g);
    for (int v = 0; v < b->nv; v++) { const Value *V = &b->V[v]; next[v] = nextr[v] = INF; reg[v] = slot[v] = want[v] = first_taken[v] = -1; born[v] = 0;
        home[v] = V->kind == 'm' ? 1 : V->kind == 'c' ? 2 : 0; hbase[v] = V->base; hdisp[v] = V->disp; if (V->kind != 't') made[v] = stamp; }
    for (int i = 0; i < b->ngroup; i++) firstacc[i] = -1;
    for (int p = 0; p < n; p++) { const Node *z = &b->N[g->order[p]]; pos[g->order[p]] = p; if (z->op == ACC && firstacc[z->group] < 0) firstacc[z->group] = p; }
    nu[n] = 0; nextmul[n] = nextmul[n + 1] = INF;
    for (int i = 0; i < b->nout; i++) use(n, b->out[i], 1, 0), want[b->out[i]] = b->outreg[i];
    for (int p = n - 1; p >= 0; p--) {
        const Node *z = &b->N[g->order[p]]; int x = z->s[0], y = z->s[1], lx = x >= 0 && dies(x), ly = y >= 0 && dies(y), a = 0, c = 0, w = z->nd ? want[z->d[0]] : -1;
        for (int i = 0; i < z->nafter; i++) if (pos[z->after[i]] > p) return 0;
        nu[p] = 0; nextmul[p] = z->op == MUL || z->op == SMUL ? p : nextmul[p + 1];
        switch (z->op) {
        case ADD: case AND: case XOR: case OR: case IMUL:
            if (lx && ly && x != y) { int px = b->prod[x] < 0 ? -1 : pos[b->prod[x]], py = b->prod[y] < 0 ? -1 : pos[b->prod[y]]; a = px > py; c = !a; use(p, x, a, 0); use(p, y, c, 0); }
            else a = lx, c = ly, use(p, x, a, a), use(p, y, c, c);
            if (w >= 0) { if (lx && want[x] < 0) want[x] = w; else if (ly && want[y] < 0) want[y] = w; }
            break;
        case SUB: case SHL: case SHR: case SAR: case NEG: case NOT: case COPY: case CMOVC: case CMOVNC: case SHLD: case SHRD:
            use(p, x, lx, lx); if (z->ns > 1) use(p, y, z->op == SHLD || z->op == SHRD, 0);
            if (w >= 0 && lx && want[x] < 0) want[x] = w;
            break;
        case ACC: if (firstacc[z->group] == p) { use(p, x, lx, lx); use(p, y, ly, ly);
                if (lx && want[x] < 0) want[x] = want[b->group[z->group][0]];
                if (ly && want[y] < 0) want[y] = want[b->group[z->group][1]]; }
            else use(p, x, 0, 0), use(p, y, 0, 0), use(p, b->group[z->group][0], 1, 0), use(p, b->group[z->group][1], 1, 0);
            break;
        case ANDN: case PEXT: case PDEP: use(p, x, 1, 0); use(p, y, 0, 0); break;
        case BZHI: case SHLX: case SHRX: case SARX: use(p, x, 0, 0); use(p, y, 1, 0); break;
        case LEA: case BT: use(p, x, 1, 0); if (z->ns > 1) use(p, y, 1, 0); break;
        case STORE: use(p, x, 1, 0); use(p, z->base, 1, 0); break;
        case CALL: for (int i = 0; i < z->ns; i++) { use(p, z->s[i], z->off[i] == INF, 0); if (z->off[i] == INF && want[z->s[i]] < 0) want[z->s[i]] = z->reg[i]; } break;
        default: for (int i = 0; i < z->ns; i++) use(p, z->s[i], 0, z->op == HI32 && lx);
        }
        for (int j = 0, m = nu[p]; j < m; j++) if (b->V[uv[p][j]].kind == 'm') use(p, b->V[uv[p][j]].base, 1, 0);
    }
    for (int r = 0; r < 16; r++) owner[r] = -1;
    rdxcopy = spare = -1; zeros = 0; nslots = 0; nstub = 0; nm = 0; holder[CF] = holder[OF] = JUNK; emit(mNOP, 0, preg(0));
    for (int v = 0; v < b->nv; v++) if (b->V[v].kind == 'r' && !dies(v)) give(v, b->V[v].reg);
    for (at = 0; at < n; at++) {
        int id = g->order[at]; pin = 0;
        for (int j = 0; j < nu[at]; j++) { int v = uv[at][j]; if (made[v] != stamp) return 0; next[v] = nx[at][j]; nextr[v] = nr[at][j]; }
        for (int q = g->nop[id]; q & 7; q >>= 3) emit(mNOP, 0, preg(0))->imm = q & 7;
        node(id);
        if (bad || nm > MAXM - 64) return 0;
    }
    pin = 0; settle(b->nout, b->out, b->outreg);
    if (bad || live(CF) || live(OF)) return 0;
    oc = out; o = out->code; out->nfix = out->count = out->narrow = out->nlab = 0; block_name = b->name; block_no = k; memset(out->cls, 0, sizeof out->cls); out->slots = nslots;
    for (int i = 0; i < nm; i++) if (M[i].mark != 9) for (int j = i; j >= 0; j = M[j].link) {
        Mach *x = &M[j]; if (x->op == mNOP && !x->imm) continue;
        int op = x->op; if (text && x->mark == 9) x->mark = 10;
        out->start[out->count] = o - out->code; out->step[out->count] = (Step){op, x->r, x->r2, x->m.k, x->m.k == 'r' ? x->m.r : x->m.base, x->m.index, op == mCALL ? x->imm : x->m.scale, x->m.k == 'i' ? x->m.imm : x->m.disp};
        encode(x, text); if (x->mark == 10) x->mark = 9;
        out->narrow += narrow[op];
        out->count++; out->cls[0] += op == mMULX || op == mIMUL1 || op == mIMUL; out->cls[1] += op == mADC || op == mSBB || op == mADCX || op == mADOX || op == mCMOVC || op == mCMOVNC;
        out->cls[2] += op == mSTORE; out->cls[3] += (op == mMOV || op == mMOV32) && x->m.k != 'r'; out->cls[4] += op != mSTORE && op != mLEA && op != mMOV && op != mMOV32 && (x->m.k == 'm' || x->m.k == 'c');
        out->cls[5] += op == mNOP || op == mCLC || op == mZERO || (op == mMOV && x->m.k == 'r');
    }
    out->len = o - out->code; out->start[out->count] = out->len;
    int hotfix = out->nfix; ptrdiff_t shift = out->coldcode - out->code; o = out->coldcode; out->ncoldlab = 0;      /* the corrections go to a cold part behind all code; link_image places it */
    for (int i = 0; i < nstub; i++) { Stub *t = &stub[i]; out->coldlab[out->ncoldlab].at = o - out->coldcode; out->coldlab[out->ncoldlab++].sym = cold_sym[k][2 * i];
        if (cold_text) fprintf(cold_text, "L%s_fix%d:\n", b->name, i);
        for (int j = 0; j < t->n; j++) { Mach x = {j ? mADC : mADD, t->reg[j], 0, 0, 0, -1, {'c', -1, -1, -1, 1, t->sym[j], 0, 0}}; encode(&x, cold_text); }
        *o++ = 0xe9; fixup(cold_sym[k][2 * i + 1], 0); if (cold_text) fprintf(cold_text, "  jmp L%s_back%d\n", b->name, i); }
    out->coldlen = o - out->coldcode; out->ncoldfix = out->nfix - hotfix;
    for (int i = 0; i < out->ncoldfix; i++) { out->coldfix[i] = out->fix[hotfix + i]; out->coldfix[i].at -= shift; out->coldfix[i].end -= shift; }
    out->nfix = hotfix; return 1;
}

/* ---- reading, linking ---- */
typedef struct { Genes *g[MAXB]; Code *c[MAXB]; u16 pad[MAXT]; } Plan;
static int words, nrows, nvec, ncheck, rounds, entry; static u64 *vin, *vrows, *vout;
typedef struct { double weight, time; int skip, n, block[8]; char *name[8]; u64 touches; } Region;      /* blocks that the model runs in a row; the first 'skip' only lead in */
static Region RG[8]; static int nr_;
static char line[1 << 18];
#define WORD strtok(0, " \n")
#define INT atoi(WORD)
static void parse(const char *path, Plan *s) {
    FILE *f = fopen(path, "r"); if (!f) { perror(path); exit(1); }
    while (fgets(line, sizeof line, f)) {
        char *raw = strdup(line), *t = strtok(line, " \n"); Item *x = &T[nt]; x->kind = *t;
        if (*t == 'P') { strcpy(prefix, WORD); words = INT; ncheck = INT; nrows = INT; rounds = INT; nvec = INT; vin = malloc(8 * words * nvec); vout = malloc(8 * words * nvec); vrows = malloc(8 * nrows * nvec + 8); nvec = 0; continue; }
        if (*t == 'X') { for (int i = 0; i < words; i++) vin[nvec * words + i] = strtoull(WORD, 0, 16);
            for (int i = 0; i < nrows; i++) vrows[nvec * nrows + i] = strtoull(WORD, 0, 16);
            for (int i = 0; i < ncheck; i++) vout[nvec * words + i] = strtoull(WORD, 0, 16);
            nvec++; continue; }
        if (*t == 'R') { Region *r = &RG[nr_++]; r->weight = atof(WORD); r->skip = INT; r->n = INT; for (int i = 0; i < r->n; i++) r->name[i] = strdup(WORD); continue; }
        if (*t == 'A') { x->a = INT; s->pad[nt] = INT; x->len = INT; }
        if (*t == 'L') x->sym = symbol(WORD), x->a = INT;
        if (*t == 'J') { t = WORD; x->a = !strcmp(t, "jmp") ? -1 : !strcmp(t, "jz") ? 4 : 5; x->sym = symbol(WORD); }
        if (*t == 'F') { for (t = WORD; *t && *t != '-'; t += 2) { unsigned v; sscanf(t, "%2x", &v); x->code[x->len++] = v; } x->text = strchr(strchr(raw, ' ') + 1, ' ') + 1; }
        if (*t == 'B') {
            Block *b = &B[nb]; Genes *g = s->g[nb] = calloc(1, sizeof(Genes)); s->c[nb] = calloc(1, sizeof(Code)); x->a = nb++;
            strcpy(b->name, WORD); b->n = INT; b->nv = INT; b->nf = INT; b->nchain = INT; b->nwire = INT; b->ngroup = INT; b->spill = INT; b->spillmax = INT; b->avail = INT; b->weight = atof(WORD);
            b->nout = INT; for (int i = 0; i < b->nout; i++) b->out[i] = INT, b->outreg[i] = INT;
            if (b->n + 2 > MAXN || b->nv > MAXV || b->nf > MAXV || b->spillmax > SLOTS) { puts("too large"); exit(1); }
            if (strict == 2) b->avail &= ~(1 << RBP);
            b->N = calloc(b->n, sizeof(Node)); b->V = calloc(b->nv, sizeof(Value)); b->W = calloc(b->nwire + 1, sizeof(Wire)); b->prod = malloc(4 * b->nv); b->fprod = calloc(b->nf + 1, 4); b->fuses = calloc(b->nf + 1, 4);
            b->group = calloc(b->ngroup + 1, 8); b->flex = calloc(b->nchain + 1, 1); memset(g->pref, 255, sizeof g->pref);
#define NEXT (fgets(line + 2, sizeof line - 2, f) ? (line[0] = '.', line[1] = ' ', strtok(line, " \n")) : (abort(), line))
            for (int v = 0; v < b->nv; v++) { Value *V = &b->V[v]; NEXT; V->kind = *WORD; V->base = -1; b->prod[v] = -1;
                if (V->kind == 'm') V->base = INT, V->disp = INT, V->public = INT;
                if (V->kind == 'r') V->reg = INT, V->public = INT;
                if (V->kind == 'c') V->c = strtoull(WORD, 0, 16), V->sym = constant(V->c); }
            for (int i = 0; i < b->n; i++) { Node *z = &b->N[i]; NEXT; t = WORD; g->order[i] = i; z->s[0] = z->s[1] = z->d[0] = -1;
                for (z->op = 0; strcmp(opname[z->op], t); z->op++) if (z->op == NOPS - 1) { printf("unknown %s\n", t); exit(1); }
                z->nd = INT; for (int k = 0; k < z->nd; k++) { b->prod[z->d[k] = INT] = i; if (z->op == CALL) z->dreg[k] = INT; }
                z->ns = INT; for (int k = 0; k < z->ns; k++) { z->s[k] = INT; if (z->op == CALL) { z->reg[k] = INT; t = WORD; z->off[k] = *t == 'v' ? INF : atoi(t); } }
                z->cin = INT; z->cout = INT; z->zout = INT; z->chain = INT; z->group = INT; z->imm = INT; z->scale = INT; z->base = INT; z->disp = INT; g->alt[i] = INT;
                t = WORD; if (*t != '-') z->sym = symbol(t);
                z->nafter = INT; z->after = malloc(4 * z->nafter + 4); for (int k = 0; k < z->nafter; k++) z->after[k] = INT;
                if (z->cin >= 0) b->fuses[z->cin]++;
                if (z->cout >= 0) b->fprod[z->cout] = i; }
            NEXT; for (int i = 0; i < b->nchain; i++) b->flex[i] = INT, g->flag[i] = INT;
            NEXT; for (int i = 0; i < b->nwire; i++) { Wire *w = &b->W[i]; w->p = INT; w->q = INT; for (int k = 0; k < 3; k++) w->in[k] = INT; w->mid = INT; w->out = INT; g->wire[i] = INT; }
            NEXT; for (int i = 0; i < b->ngroup; i++) b->group[i][0] = INT, b->group[i][1] = INT;
            for (int i = 0, m = 0; i < b->n; i++) if (b->N[i].op == FIXUP) { char s[120]; sprintf(s, "L%s_fix%d", b->name, m); cold_sym[nb - 1][2 * m] = symbol(s); sprintf(s, "L%s_back%d", b->name, m); cold_sym[nb - 1][2 * m + 1] = symbol(s); m++; }
            for (int l = 0; l < 2; l++) { NEXT; b->role[l] = malloc(4 * b->n + 4); for (int i = 0; i < b->n; i++) b->role[l][i] = INT; }
        }
        nt++;
    }
    fclose(f); entry = symbol(prefix);
}
typedef struct { u8 code[1 << 17]; int len, start; } Image;      /* constants lie in the first 4096 bytes */
static void link_image(const Plan *s, Image *im, FILE *f) {
    static int where[MAXSYM], end[MAXT], place[MAXT], place_of[MAXB], cold_at[MAXB]; static u8 far[MAXT]; memset(far, 0, nt);
    for (int i = 0; i < nconst; i++) where[konstsym[i]] = 8 * i, memcpy(im->code + 8 * i, &konst[i], 8);
    for (int again = 1; again;) {                      /* jumps begin short and grow, as in an assembler */
        int p = 4096; again = 0;
        for (int k = 0; k < nt; k++) { const Item *x = &T[k]; place[k] = p; if (x->kind == 'B') place_of[x->a] = p;
            if (x->kind == 'A') p = ((p + x->a - 1) & -x->a) + s->pad[k]; else if (x->kind == 'L') where[x->sym] = p; else if (x->kind == 'F') p += x->len;
            else if (x->kind == 'J') end[k] = p += !far[k] ? 2 : x->a < 0 ? 5 : 6; else p += s->c[x->a]->len; }
        for (int k = 0; k < nt; k++) if (T[k].kind == 'J' && !far[k] && !small(where[T[k].sym] - end[k])) far[k] = again = 1;
        place[nt] = p;
        for (int k = 0; k < nb; k++) { const Code *c = s->c[k]; for (int i = 0; i < c->nlab; i++) where[c->lab[i].sym] = place_of[k] + c->lab[i].at; }
        p = (p + 63) & -64;
        for (int k = 0; k < nb; k++) { const Code *c = s->c[k]; cold_at[k] = p; for (int i = 0; i < c->ncoldlab; i++) where[c->coldlab[i].sym] = p + c->coldlab[i].at; p += c->coldlen; }
        im->len = p;
    }
    for (int k = 0; k < nt; k++) { const Item *x = &T[k]; u8 *p = im->code + place[k];
        if (x->kind == 'A') { memset(p, 0x90, place[k + 1] - place[k]); if (f) { fprintf(f, "  .p2align %d,0x90\n", __builtin_ctz(x->a)); if (s->pad[k]) fprintf(f, "  .skip %d,0x90\n", s->pad[k]); } }
        else if (x->kind == 'L') { if (f) fprintf(f, "%s:\n", sym[x->sym]); }
        else if (x->kind == 'F') { memcpy(p, x->code, x->len); if (f) fprintf(f, "  %s", x->text); }
        else if (x->kind == 'J') { int32_t d = where[x->sym] - end[k];
            if (!far[k]) *p++ = x->a < 0 ? 0xeb : 0x70 | x->a, *p = d; else { if (x->a < 0) *p++ = 0xe9; else *p++ = 0x0f, *p++ = 0x80 | x->a; memcpy(p, &d, 4); }
            if (f) fprintf(f, "  %s %s\n", x->a < 0 ? "jmp" : x->a == 4 ? "jz" : "jnz", sym[x->sym]); }
        else { const Code *c = s->c[x->a]; memcpy(p, c->code, c->len);
            for (int i = 0; i < c->nfix; i++) { int32_t d = where[c->fix[i].sym] - (place[k] + c->fix[i].end); memcpy(p + c->fix[i].at, &d, 4); }
            if (f) { static Code scrap; build(x->a, s->g[x->a], &scrap, f); } }
    }
    for (int k = 0; k < nb; k++) { const Code *c = s->c[k]; u8 *p = im->code + cold_at[k]; memcpy(p, c->coldcode, c->coldlen);
        for (int i = 0; i < c->ncoldfix; i++) { int32_t d = where[c->coldfix[i].sym] - (cold_at[k] + c->coldfix[i].end); memcpy(p + c->coldfix[i].at, &d, 4); } }
    if (f) { int any = 0; for (int k = 0; k < nb; k++) any |= s->c[k]->coldlen > 0;
        if (any) { static Code scrap; fprintf(f, "  .p2align 6,0x90\n"); for (int k = 0; k < nb; k++) if (s->c[k]->coldlen) { cold_text = f; build(k, s->g[k], &scrap, 0); cold_text = 0; } } }
    im->start = where[entry];
}

/* ---- a model of the core: ports bound at issue, oldest first ---- */
typedef struct { const char *name; int width, rob, rs, each, alu, carry, carryx, mul, mul2, shift, shld, shldn, shldlat, lea, logic3, loads, stores, load, fwd, fwdalu, movfree; } Core;
static const Core cores[] = {   /* ports as bits 0..5; each: the size of a queue for each port (0: one queue) */
    {"icx", 5, 352, 97, 0, 0x0f, 0x09, 0x09, 0x02, 0x04, 0x09, 0x02, 1, 3, 0x0f, 0x06, 2, 2, 5, 5, 5, 0},        /* bits: p0 p1 p5 p6 */
    {"glc", 6, 512, 97, 0, 0x1f, 0x09, 0x09, 0x02, 0x04, 0x09, 0x02, 1, 3, 0x1f, 0x16, 3, 2, 5, 1, 5, 1},        /* and p10 */
    {"skx", 4, 224, 60, 0, 0x0f, 0x09, 0x09, 0x02, 0x04, 0x09, 0x02, 1, 3, 0x06, 0x06, 2, 1, 5, 5, 5, 1},
    {"zen3", 6, 256, 96, 24, 0x0f, 0x0f, 0x07, 0x02, 0x08, 0x06, 0x0f, 4, 2, 0x0f, 0x0f, 3, 2, 4, 6, 7, 1},
    {"zen4", 6, 320, 96, 24, 0x0f, 0x0f, 0x07, 0x02, 0x08, 0x06, 0x0f, 4, 2, 0x0f, 0x0f, 3, 2, 4, 1, 7, 1},
    {"zen5", 8, 448, 88, 0, 0x3f, 0x3f, 0x3f, 0x07, 0x07, 0x38, 0x38, 4, 2, 0x3f, 0x3f, 4, 2, 4, 1, 1, 1}};
static const Core *core; static int blocks_of[MAXSYM][3];
enum { HORIZON = 1 << 14 };
static struct { int t, slots, n, pend, on[8], ready[18], ptr[16], mem[1024], mptr[1024], done[1024], last; u8 busy[HORIZON], nload[HORIZON], nstore[HORIZON], leave[HORIZON][8]; } S;
static inline void next_cycle(void) { S.t++; S.slots = 0; for (int p = 0; p < 6; p++) { int k = S.leave[S.t][p]; S.on[p] -= k; S.pend -= k; } }
static inline void slot_for(int ports) { for (;;) { if (S.slots < core->width && S.pend < core->rs && S.done[(S.n - core->rob) & 1023] <= S.t) { if (!core->each || !ports) break; int ok = 0; for (int p = 0; p < 6; p++) ok |= ports >> p & 1 && S.on[p] < core->each; if (ok) break; } next_cycle(); } S.slots++; }
static inline void retire(int t) { if (t > S.last) S.last = t; S.done[S.n++ & 1023] = S.last; }
static inline int issue(int ports, int ready) { int best = -1; for (int p = 0; p < 6; p++) if (ports >> p & 1 && (best < 0 || S.on[p] < S.on[best])) best = p;
    int t = ready > S.t + 1 ? ready : S.t + 1; while (S.busy[t] >> best & 1) t++; S.busy[t] |= 1 << best; S.leave[t][best]++; S.on[best]++; S.pend++; return t; }
#define UP(a, b) do { int z_ = (b); if (z_ > a) a = z_; } while (0)
static void simulate(Code *const *c, int k, int sp) {
    const Step *s = c[k]->step;
    for (int i = c[k]->count; i--; s++) {
        int op = s->op, r = s->r, in = 0, addr = -1, *R = S.ready;
        if (op == mCALL) { slot_for(0); retire(S.t); S.slots = 99; for (int j = 0; j < 3 && blocks_of[s->sym][j] >= 0; j++) simulate(c, blocks_of[s->sym][j], sp - 8); slot_for(0); retire(S.t); S.slots = 99; continue; }
        if (op == mNOP || op == mCLC || op == mZERO || (core->movfree && s->k == 'r' && (op == mMOV || (op == mMOV32 && s->base != r)))) { slot_for(0); retire(S.t);
            if (op == mCLC) R[16] = 0; else if (op == mZERO) R[r] = R[16] = R[17] = 0; else if (op != mNOP) R[r] = R[s->base], S.ptr[r] = S.ptr[s->base];
            continue; }
        if (s->k == 'm') { int b = s->base >= 0 ? s->base : s->index; addr = b == RSP ? sp + s->disp : S.ptr[b] >= 0 ? S.ptr[b] + s->disp : -1; if (s->base >= 0) in = R[s->base]; if (s->index >= 0) UP(in, R[s->index]); }
        else if (s->k == 'r') in = R[s->base];
        if (op == mSTORE) { slot_for(0); int t = R[r]; UP(t, S.t + 1); while (S.nstore[t] >= core->stores) t++; S.nstore[t]++; if (addr >= 0) S.mem[addr >> 3 & 1023] = t, S.mptr[addr >> 3 & 1023] = S.ptr[r]; retire(t + 1); continue; }
        int ports = core->alu, lat = 1, rd = 1, fr = 0, fw = 3;
        if (op != mLEA && (s->k == 'm' || s->k == 'c')) { int t = in; UP(t, S.t + 1); while (S.nload[t] >= core->loads) t++; S.nload[t]++; in = t + core->load;
            int plain = s->index < 0 && (op == mMOV || op == mADD || op == mSUB || op == mAND || op == mXOR || op == mOR);
            if (addr >= 0 && S.mem[addr >> 3 & 1023] >= 0) { int f = S.mem[addr >> 3 & 1023]; if (plain && core->fwd < 3 && f + 40 > S.t) in = f + core->fwd - 1; else UP(in, f + core->fwdalu); }
            if (op == mMOV || op == mMOV32) { slot_for(0); R[r] = in; S.ptr[r] = addr >= 0 ? S.mptr[addr >> 3 & 1023] : -1; retire(in); continue; } }
        switch (op) {
        case mMULX: case mIMUL1: { slot_for(core->mul); UP(in, R[op == mMULX ? RDX : RAX]); int t = issue(core->mul, in); retire(t + 3); slot_for(core->mul2); int u = issue(core->mul2, core->each || core->width == 8 ? t + 1 : t + 3);
            int lo = op == mMULX ? s->r2 : RAX, hi = op == mMULX ? r : RDX; R[lo] = t + 3; R[hi] = t + 4 > u + 1 ? t + 4 : u + 1; S.ptr[lo] = S.ptr[hi] = -1; if (op != mMULX) R[16] = R[17] = t + 4; retire(R[hi]); continue; }
        case mIMUL: ports = core->mul; lat = 3; break;
        case mADC: case mSBB: ports = core->carry; fr = 1; if (op == mSBB && s->k == 'r' && s->base == r && core->each) rd = 0, in = 0; break;
        case mADCX: ports = core->carryx; fr = fw = 1; break;
        case mADOX: ports = core->carryx; fr = fw = 2; break;
        case mCMOVC: case mCMOVNC: ports = core->carry; fr = 1; fw = 0; break;
        case mSHL: case mSHR: case mSAR: case mBT: ports = core->shift; break;
        case mRORX: ports = core->shift; rd = fw = 0; break;
        case mSHLX: case mSHRX: case mSARX: ports = core->shift; rd = fw = 0; UP(in, R[s->r2]); break;
        case mSHLD: case mSHRD: ports = core->shld; lat = core->shldlat; for (int j = 1; j < core->shldn; j++) slot_for(ports), retire(issue(ports, in)); break;
        case mANDN: case mBZHI: ports = core->logic3; rd = 0; UP(in, R[s->r2]); break;
        case mPEXT: case mPDEP: ports = core->mul; lat = 3; rd = fw = 0; UP(in, R[s->r2]); break;
        case mLEA: ports = core->lea; rd = fw = 0; if (s->index >= 0 && s->sym > 1 && core->width == 6 && !core->each) lat = 2; break;
        case mMOV: case mMOV32: case mMOVI: rd = fw = 0; break;
        case mNOT: case mXCHG: fw = 0; break;
        case mSTC: rd = 0; fw = 1; break;
        case mCMC: rd = 0; fr = fw = 1; break;
        }
        if (core->each && (s->k == 'm' || s->k == 'c') && op != mLEA) ports &= core->carryx;
        if (rd) UP(in, R[r]);
        if (fr & 1) UP(in, R[16]);
        if (fr & 2) UP(in, R[17]);
        slot_for(ports); int t = issue(ports, in) + lat;
        if (op != mCMP && op != mTEST && op != mBT && op < mCLC) { R[r] = t; S.ptr[r] = op == mLEA && s->index < 0 ? addr : op == mADD && s->k == 'i' && S.ptr[r] >= 0 ? S.ptr[r] + s->disp : -1; }
        if (fw & 1) R[16] = t;
        if (fw & 2) R[17] = t;
        retire(t);
    }
}
static double modelled(Code *const *c, Region *r) { int top = S.last + 64, from = 0; if (top > HORIZON) top = HORIZON;
    memset(S.busy, 0, top); memset(S.nload, 0, top); memset(S.nstore, 0, top); memset(S.leave, 0, 8 * top); S.t = S.slots = S.n = S.pend = S.last = 0;
    memset(S.on, 0, sizeof S.on); memset(S.ready, 0, sizeof S.ready); memset(S.ptr, 255, sizeof S.ptr); memset(S.mem, 255, sizeof S.mem); memset(S.mptr, 255, sizeof S.mptr); memset(S.done, 0, sizeof S.done);
    for (int i = 0; i < r->n; i++) { if (i == r->skip) from = S.last; simulate(c, r->block[i], 64); slot_for(0); retire(S.t); S.slots = 99; }
    return S.last - from;
}
static void regions(void) { memset(blocks_of, 255, sizeof blocks_of);
    for (int k = 0; k < nt; k++) if (T[k].kind == 'L') for (int j = k + 1, n = 0; j < nt && n < 3; j++) {
        if (T[j].kind == 'B') blocks_of[T[k].sym][n++] = T[j].a; else if (T[j].kind == 'J' && T[j].a < 0) { int q = 0; while (T[q].kind != 'L' || T[q].sym != T[j].sym) q++; j = q; } else if (T[j].kind != 'L') break; }
    for (Region *r = RG; r < RG + nr_; r++) for (int i = 0; i < r->n; i++) { int k = 0; while (strcmp(B[k].name, r->name[i])) k++; r->block[i] = k; r->touches |= 1ull << k;
        for (int j = 0; j < B[k].n; j++) if (B[k].N[j].op == CALL) for (int q = 0; q < 3 && blocks_of[B[k].N[j].sym][q] >= 0; q++) r->touches |= 1ull << blocks_of[B[k].N[j].sym][q]; }
}

/* ---- timing ---- */
#include <cpuid.h>
static struct perf_event_mmap_page *pg; static int aperf, aperf_there; static u64 seed;
static u64 rnd(void) { seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17; return seed * 0x2545F4914F6CDD1Dull >> 8; }
static double uniform(void) { return (rnd() & 0xffffffffff) * 0x1p-40 + 1e-13; }
static void open_counter(void) {
    struct perf_event_attr a = {0}; a.size = sizeof a; a.type = PERF_TYPE_HARDWARE; a.config = PERF_COUNT_HW_CPU_CYCLES; a.exclude_kernel = a.exclude_hv = a.pinned = 1;
    int fd = syscall(SYS_perf_event_open, &a, 0, -1, -1, 0);
    if (fd >= 0) { pg = mmap(0, 4096, PROT_READ, MAP_SHARED, fd, 0); if (pg == MAP_FAILED || !pg->cap_user_rdpmc || !pg->index) pg = 0; }
    unsigned x, y, z, w; aperf_there = !pg && __get_cpuid(0x80000008, &x, &y, &z, &w) && y >> 4 & 1;
}
static inline u64 tick(void) { u64 v; _mm_lfence();
    if (pg) v = __rdpmc(pg->index - 1); else if (aperf) { uint32_t lo, hi; __asm__ volatile(".byte 0x0f, 0x01, 0xfd" : "=a"(lo), "=d"(hi) : "c"(1) : "cc", "memory"); v = (u64)hi << 32 | lo; } else v = __rdtsc();
    _mm_lfence(); return v; }
static int less(const void *a, const void *b) { return *(double *)a < *(double *)b ? -1 : *(double *)a > *(double *)b; }
static double scale = 1;                               /* cycles a tick, by a chain of additions: the sixth smallest of the last nine readings */
static void follow_clock(void) { static double last[9]; static int n; if (pg || aperf) { scale = 1; return; }
    do { u64 x = 1, y = 3, t = tick(); for (int k = 0; k < 1000; k++) __asm__ volatile("add %1,%0; add %0,%1; add %1,%0; add %0,%1; add %1,%0; add %0,%1; add %1,%0; add %0,%1" : "+r"(x), "+r"(y)); last[n++ % 9] = 8000. / (tick() - t - 30); } while (n < 9);
    double v[9]; memcpy(v, last, sizeof v); qsort(v, 9, 8, less); scale = v[5]; }
/* Is the core's other thread awake?  A long chain of square roots with no-ops behind it: the reorder buffer, when it is shared, holds fewer of them (as in bench.c). */
static const double half_x = 1.7; static double alone; static int intel;
static void window_(long n) { double t; __asm__ volatile(".p2align 6; 1: movsd %2, %1; .rept 8; sqrtsd %1, %1; .endr; .rept 150; nop; .endr; dec %0; jnz 1b" : "+r"(n), "=&x"(t) : "m"(half_x)); }
static void chain_(long n) { u64 x = 1, y = 3; for (long k = 0; k < n / 8; k++) __asm__ volatile("add %1,%0; add %0,%1; add %1,%0; add %0,%1; add %1,%0; add %0,%1; add %1,%0; add %0,%1" : "+r"(x), "+r"(y)); }
static double probe(void) { window_(1); chain_(800); u64 a = __rdtsc(); chain_(4000); u64 b = __rdtsc(); window_(16); u64 c = __rdtsc(); return (c - b - 30) * 4000. / (b - a - 30); }      /* in core cycles */
static int busy(void) { return alone && probe() > 1.25 * alone; }
static void learn_alone(void) { static double v[301]; unsigned a, b, c, d; __cpuid(1, a, b, c, d); int m = (a >> 4 & 15) | (a >> 12 & 0xf0), family = (a >> 8 & 15) + (a >> 20 & 255);
    alone = family == 6 ? m == 106 ? 1125 : m == 85 ? 1553 : m == 143 || m == 173 ? 915 : 0 : family == 26 ? 1290 : family == 25 ? m >= 16 ? 1210 : 1630 : 0;      /* known readings of the probe alone; elsewhere the lowest tenth */
    if (alone) return;
    for (int i = 0; i < 301; i++) v[i] = probe();
    qsort(v, 301, 8, less); alone = v[30]; }
static u8 *area, *X, *stack_area, *stack; static u64 *state, *rows;
static void place(void) { stack = stack_area + (1 << 16) + 64 * (rnd() % 64); state = (u64 *)(stack_area + (1 << 17) + 64 * (rnd() % 64)); rows = (u64 *)(stack_area + (3 << 16) + 64 * (rnd() % 64));
    memcpy(state, vin, 8 * words); memcpy(rows, vrows, 8 * nrows); }
static inline void run(const Image *im, u64 n) { void *f = X + im->start, *a = state, *r = rows, *s = stack;
    static u64 ours[2];                                /* a wrong mixture of changes may write over what it saved */
    __asm__ volatile("mov %%rsp, %5; mov %%rbp, %6; mov %4, %%rsp; call *%0; mov %5, %%rsp; mov %6, %%rbp" : "+a"(f), "+D"(a), "+S"(r), "+d"(n), "+c"(s), "=m"(ours[0]), "=m"(ours[1])
                     :: "rbx", "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15", "xmm0", "memory", "cc"); }
static void fresh_pages(void) { munmap(area, 2 << 20); area = mmap(0, 2 << 20, PROT_READ | PROT_WRITE | PROT_EXEC, MAP_PRIVATE | MAP_ANONYMOUS | MAP_POPULATE, -1, 0); }      /* code pages can collide by their physical addresses: change them now and then */
static void put(const Image *im) { static int turn; if (turn % 8 == 0) follow_clock(); if (turn % 4096 == 4095) fresh_pages(); X = area + (++turn % 12 << 17) + 64 * (rnd() % 64); memcpy(X, im->code, 8 * nconst); 
    for (int i = 4096; i < im->len; i += 8) *(volatile u64 *)(X + i) = *(const u64 *)(im->code + i);      /* by plain stores: Zen 5 ran old bytes behind a string move */
    if (pg) { unsigned a, b, c, d; __cpuid(0, a, b, c, d); } }
static int right(const Image *im, int i) { memcpy(state, vin + i * words, 8 * words); memcpy(rows, vrows + i * nrows, 8 * nrows); run(im, rounds); return !memcmp(state, vout + i * words, 8 * ncheck); }
static int low = 2;                                    /* the reading taken: the median (2), or one from the lower third (3) */
static double measure(const Image *im, int n, int rewrite) { double t[256];
    for (int i = 0; i < 200 && busy(); i++) usleep(1000);
    if (rewrite) { put(im); run(im, rounds); }
    run(im, rounds);
    for (int i = 0; i < n; i++) { u64 a = tick(); run(im, rounds); t[i] = (tick() - a) & 0xffffffffffff; }
    qsort(t, n, 8, less); return t[(n - 1) / low] * scale;
}
static double executed(const Plan *s) { double c = 0; for (int k = 0; k < nb; k++) c += B[k].weight * s->c[k]->count; return c; }
static void report(const Plan *s, const Image *im) { double c[6] = {0}; for (int k = 0; k < nb; k++) for (int i = 0; i < 6; i++) c[i] += B[k].weight * s->c[k]->cls[i];
    printf("instructions %.0f mul %.0f carry %.0f store %.0f load %.0f folded %.0f free %.0f bytes %d", executed(s), c[0], c[1], c[2], c[3], c[4], c[5], im->len - 4096); }
/* cycles a round, from the difference between long and short runs at many alignments */
static void reading(const Plan *s, const Image *im, int places) { aperf = aperf_there; double *t = malloc(8 * places); int keep = rounds, most = 4 * keep;
    int waits = 0; for (int i = 0; i < places; i++) { fresh_pages(); place(); put(im); for (int w = 0; w < 400 && busy(); w++) usleep(2000), waits++; rounds = keep; double a = measure(im, 15, 1); rounds = most; double b = measure(im, 15, 1); t[i] = (b - a) / (most - keep); }
    rounds = keep; qsort(t, places, 8, less);
    printf("READING %s %.1f %.1f %.1f ", prefix, t[places / 10], t[places / 2], t[places * 9 / 10]); report(s, im); printf(" %s%s\n", pg ? "counter" : aperf ? "aperf" : "tsc", waits > 100 ? " busy" : ""); }

/* ---- moves ---- */
static u8 calm[MAXB][MAXN]; static int mark[MAXN], need[MAXN], turn;
static int after_marked(const Block *b, int j) { const Node *z = &b->N[j];
    for (int k = 0; k < z->ns; k++) { int v = z->s[k]; if (v < 0) continue; if (b->V[v].kind == 'm') v = b->V[v].base; if (v >= 0 && b->prod[v] >= 0 && mark[b->prod[v]] == turn) return 1; }
    if (z->op == STORE && z->base >= 0 && b->prod[z->base] >= 0 && mark[b->prod[z->base]] == turn) return 1;
    if (z->cin >= 0 && mark[b->fprod[z->cin]] == turn) return 1;
    for (int k = 0; k < z->nafter; k++) if (mark[z->after[k]] == turn) return 1;
    return 0; }
static void mark_before(const Block *b, int j) { const Node *z = &b->N[j];
    for (int k = 0; k < z->ns; k++) { int v = z->s[k]; if (v < 0) continue; if (b->V[v].kind == 'm') v = b->V[v].base; if (v >= 0 && b->prod[v] >= 0) mark[b->prod[v]] = turn; }
    if (z->op == STORE && z->base >= 0 && b->prod[z->base] >= 0) mark[b->prod[z->base]] = turn;
    if (z->cin >= 0) mark[b->fprod[z->cin]] = turn;
    for (int k = 0; k < z->nafter; k++) mark[z->after[k]] = turn; }
/* the marked nodes, which lie in lo..hi, go up to q or down to q, with all that has to stay on their side */
static int shift(const Block *b, Genes *g, int lo, int hi, int q) { static u16 a[MAXN], c[MAXN]; int na = 0, nc = 0;
    if (q < lo) { for (int p = hi; p >= q; p--) { int j = g->order[p]; if (mark[j] == turn) mark_before(b, j), a[na++] = j; else c[nc++] = j; }
        for (int p = q; na;) { g->order[p++] = a[--na]; if (!na) for (int k = nc; k;) g->order[p++] = c[--k]; } }
    else { for (int p = lo; p <= q; p++) { int j = g->order[p]; if (mark[j] == turn || after_marked(b, j)) mark[j] = turn, a[na++] = j; else c[nc++] = j; }
        memcpy(g->order + lo, c, 2 * nc); memcpy(g->order + lo + nc, a, 2 * na); }
    return nc > 0; }
static int nops_allowed = 1;
static int last_kind, last_far; static double stat[16][4][5];
static int tidy;                                       /* the last stage: only changes that take something away */
static int mutate(int k, Genes *g, int at) { Block *b = &B[k]; int n = b->n, kind = tidy ? 200 : rnd() % 100, id = g->order[at]; const Node *z = &b->N[id];
    if (tidy) { int id = g->order[at], v; const Node *y = &b->N[id]; last_kind = 12; last_far = 0;
        for (int p = at; p < n && p < at + 40; p++) { id = g->order[p]; y = &b->N[id];
            if (g->nop[id]) { g->nop[id] >>= 3; return 1; }
            if (y->op == MUL && g->alt[id] & 8) { g->alt[id] &= ~8; return 1; }
            if (y->nd && (v = y->d[0]) >= 0 && g->bias[v]) { g->bias[v] = 0; return 1; }
            if (y->ns && (v = y->s[0]) >= 0 && g->bias[v] & 48) { g->bias[v] &= ~48; return 1; } }
        return 0; }
    wire(b, g); turn++; last_far = 0; last_kind = kind < 34 ? 0 : kind < 44 ? 1 : kind < 52 ? 2 : kind < 62 ? 3 : kind < 66 ? 4 : kind < 76 ? 5 : kind < 79 ? 6 : kind < 84 ? 7 : kind < 91 ? 8 : kind < 96 ? 9 : 10;
    if (kind < 62) { int lo = at, hi = at, r = rnd() % 20, far = r < 9 ? 3 : r < 15 ? 12 : r < 19 ? 80 : 500, d = 1 + rnd() % far, up = rnd() & 1, snap = 0; last_far = far == 3 ? 0 : far == 12 ? 1 : far == 80 ? 2 : 3;
        if (kind < 34) mark[id] = turn;
        else if (kind < 44) { if (z->chain < 0) return 0;                            /* a carry chain, perhaps with the multiplications that feed it */
            int feed = rnd() & 1; snap = 1;
            for (int p = 0; p < n; p++) if (b->N[g->order[p]].chain == z->chain) { const Node *y = &b->N[g->order[p]]; mark[g->order[p]] = turn;
                for (int i = 0; i < y->ns && feed; i++) if (y->s[i] >= 0 && b->prod[y->s[i]] >= 0 && b->N[b->prod[y->s[i]]].op <= SMUL) mark[b->prod[y->s[i]]] = turn; }
            for (int p = 0; p < n; p++) if (mark[g->order[p]] == turn) { if (p < lo) lo = p; if (p > hi) hi = p; } }
        else if (kind < 52) { hi = at + rnd() % 6; if (hi >= n) hi = n - 1; for (int p = lo; p <= hi; p++) mark[g->order[p]] = turn; }
        else { int m = 1 + rnd() % (rnd() & 1 ? 2 : 12); snap = 1;                    /* a stretch between places where no carry is alive */
            while (lo > 0 && !calm[k][lo - 1]) lo--;
            for (hi = lo; hi < n - 1 && !(calm[k][hi] && --m == 0); hi++);
            for (int p = lo; p <= hi; p++) mark[g->order[p]] = turn; }
        int q = up ? lo - d : hi + d;
        if (q < 0) q = 0; if (q >= n) q = n - 1;
        if (snap && rnd() % 4) { if (up) while (q > 0 && !calm[k][q - 1]) q--; else while (q < n - 1 && !calm[k][q]) q++; }
        if (q >= lo && q <= hi) return 0;
        return shift(b, g, lo, hi, q);
    }
    if (kind < 66) { int a = rnd() % 4, what = rnd() % 3, end = at + 20 + rnd() % 200;      /* one choice for a whole stretch: how chains open, how they go on, how words are loaded */
        for (int p = at; p < end && p < n; p++) { int j = g->order[p]; const Node *y = &b->N[j];
            if (what == 0 && y->chain >= 0 && y->cin == -1 && (y->op == SUB || !g->flag[y->chain]) && g->alt[j] % 4 != 2) g->alt[j] = (g->alt[j] & ~3) | (a == 2 ? 0 : a);
            if (what == 1 && y->cin >= 0) g->alt[j] = (g->alt[j] & ~3) | a;
            if (what == 0 && y->op == ACC) g->alt[j] = (g->alt[j] & 2) | (a & 1) | (a & 2) << 2;
            if (what == 2) for (int i = 0; i < y->ns; i++) if (y->s[i] >= 0) g->bias[y->s[i]] = (g->bias[y->s[i]] & ~48) | a << 4; }
        return 1; }
    if (kind < 76 && z->op == ACC && rnd() & 1) { int a = (int[]){0, 9, 13, 8}[rnd() % 4], m = rnd() % 4 ? 1 : 12; for (int p = at; p < n && m; p++) if (b->N[g->order[p]].op == ACC) g->alt[g->order[p]] = a, m--; return 1; }
    if (kind < 76) { g->alt[id] ^= z->op == MUL ? "\1\1\10\10\20\40"[rnd() % 6] : 1 << rnd() % (z->op == ACC ? 4 : z->op == SMUL ? 1 : 3); if (z->op == STORE || z->op == CALL || z->op >= RORX + 100) return 0;
        if (z->chain >= 0 && rnd() % 4 == 0) for (int i = 0; i < n; i++) if (b->N[i].chain == z->chain && b->N[i].cin >= 0) g->alt[i] = (g->alt[i] & ~1) | (g->alt[id] & 1);
        return 1; }
    if (kind < 79) { if (z->chain < 0 || !b->flex[z->chain]) return 0; g->flag[z->chain] ^= 1; return 1; }
    if (kind < 84) { for (int i = 0; i < b->nwire; i++) if (b->W[i].p == id || b->W[i].q == id) { int old = g->wire[i], w = rnd() % 6; if (w == old) return 0; g->wire[i] = w;
            if ((w ^ old) & 1) { int x = -1, y = -1; for (int p = 0; p < n; p++) { if (g->order[p] == b->W[i].p) x = p; if (g->order[p] == b->W[i].q) y = p; }      /* the other chain goes first */
                wire(b, g); if ((x < y) == (w & 1)) { int lo = x < y ? x : y, hi = x < y ? y : x; if (rnd() & 1) mark[g->order[hi]] = turn, shift(b, g, hi, hi, lo); else mark[g->order[lo]] = turn, shift(b, g, lo, lo, hi); } }
            return 1; }
        return 0; }
    if (kind < 96) { int v = z->nd && rnd() % 3 ? z->d[rnd() % z->nd] : z->ns ? z->s[rnd() % z->ns] : -1; if (z->op == ACC && rnd() & 1) v = b->group[z->group][rnd() & 1];
        if (v < 0) return 0;
        if (kind < 91) g->bias[v] = rnd() % 3 | (rnd() % 4 == 0) << 2 | (rnd() % 4 == 0) << 3 | (rnd() % 4 == 0) << 4 | (rnd() & 32); else if (z->ns == 2 && z->nd == 1 && z->s[0] >= 0 && rnd() & 1) g->pref[z->d[0]] = g->pref[z->s[g->pref[z->s[0]] == g->pref[z->d[0]]]]; else g->pref[v] = rnd() % 16;
        return 1; }
    if (!nops_allowed) return 0;
    if (g->nop[id] && rnd() % 4) g->nop[id] >>= 3; else if (g->nop[id] < 8 && rnd() % 3 == 0) g->nop[id] = g->nop[id] << 3 | (1 + rnd() % 4); else return 0;
    return 1;
}
static void take_genes(Genes *d, const Genes *s, int k) { int n = B[k].n, v = B[k].nv; memcpy(d->order, s->order, 2 * n); memcpy(d->alt, s->alt, n); memcpy(d->nop, s->nop, n); memcpy(d->flag, s->flag, B[k].nchain); memcpy(d->wire, s->wire, B[k].nwire); memcpy(d->bias, s->bias, v); memcpy(d->pref, s->pref, v); }
static void take_code(Code *d, const Code *s) { memcpy(d, s, offsetof(Code, fix) + s->nfix * sizeof(Fix)); memcpy(d->start, s->start, 2 * s->count + 2); memcpy(d->step, s->step, s->count * sizeof(Step)); memcpy(d->code, s->code, s->len); }
static void survey(int k, Plan *s) {                   /* after a change was taken: where carries are alive, and which registers values had */
    static Genes t; static Code c; Block *b = &B[k]; int alive = 0; build(k, s->g[k], &c, 0);
    for (int p = 0; p < b->n; p++) { const Node *z = &b->N[s->g[k]->order[p]]; static int rest[MAXV]; if (z->cin >= 0 && !--rest[z->cin]) alive--; if (z->cout >= 0 && (rest[z->cout] = b->fuses[z->cout])) alive++; calm[k][p] = !alive; }
    take_genes(&t, s->g[k], k); for (int v = 0; v < b->nv; v++) if (first_taken[v] >= 0) t.pref[v] = first_taken[v];
    if (build(k, &t, &c, 0) && c.len == s->c[k]->len && !memcmp(c.code, s->c[k]->code, c.len)) take_genes(s->g[k], &t, k);
}
static void copy(Plan *d, const Plan *s) { for (int k = 0; k < nb; k++) { if (!d->g[k]) d->g[k] = malloc(sizeof(Genes)), d->c[k] = malloc(sizeof(Code)); *d->g[k] = *s->g[k]; take_code(d->c[k], s->c[k]); } memcpy(d->pad, s->pad, sizeof d->pad); }
static void save(const Plan *s, const char *genes, const char *text) { static Image im; char t[300];
    if (genes) { sprintf(t, "%s.new", genes); FILE *f = fopen(t, "w"); for (int k = 0; k < nb; k++) fwrite(s->g[k], sizeof(Genes), 1, f); fwrite(s->pad, sizeof s->pad, 1, f); fclose(f); rename(t, genes); }
    if (text) { FILE *f = fopen(text, "w"); link_image(s, &im, f); fprintf(f, "#@ data\n"); for (int i = 0; i < nconst; i++) fprintf(f, "%s:\n  .quad 0x%lx\n", sym[konstsym[i]], (unsigned long)konst[i]); fclose(f);
        sprintf(t, "%s.bin", text); f = fopen(t, "w"); fwrite(im.code, 1, im.len, f); fclose(f); } }
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + 1e-9 * t.tv_nsec; }
/* time of b over that of a, by turns at several alignments */
static double race(const Image *a, const Image *b, int n) { double r[400]; for (int i = 0; i < n; i++) { if (i % 4 == 0) place(); double x, y; if (i & 1) x = measure(a, 5, 1), y = measure(b, 5, 1); else y = measure(b, 5, 1), x = measure(a, 5, 1); r[i] = y / x; } qsort(r, n, 8, less); return r[n / 2]; }

static double total, price = 0.2, price0; static int npad, pads[MAXT]; static double lost;
static int one_move;
static u64 settled;                                     /* blocks that the first stage leaves as they are */
static int propose(const Plan *s, Genes *trial, Code *code) {         /* one to three moves near one place; the block, or -1 */
    double x = uniform() * total; int k = 0; while (k < nb - 1 && (x -= B[k].weight * B[k].n) > 0) k++;
    if (settled >> k & 1) return -1;
    int p = rnd() % B[k].n, moves = 1 + (rnd() % 3 == 0) + (rnd() % 9 == 0), ok = 1; take_genes(trial, s->g[k], k); one_move = moves == 1;
    while (moves-- && ok) { ok = mutate(k, trial, p); p += rnd() % 9 - 4; p = p < 0 ? 0 : p >= B[k].n ? B[k].n - 1 : p; }
    return ok && build(k, trial, code, 0) ? k : -1;
}
/* ---- first stage: annealing on the model ---- */
static double share = 0.25;
static void on_model(Plan *s, double seconds, double hot, double cold, double each) {
    static Genes trial; static Code code; static Plan kept; double start = now() - lost, heat = hot, cost = 0, best, old[8]; long tried = 0, taken = 0; int nops = nops_allowed; nops_allowed = 0;
    for (long i = 0; i & 255 || now() - lost - start < seconds * share; i++) { int k = propose(s, &trial, &code);      /* by count alone */
        if (k >= 0 && code.count - s->c[k]->count + 0.1 * (code.narrow - s->c[k]->narrow) < -0.01) { take_genes(s->g[k], &trial, k); take_code(s->c[k], &code); survey(k, s); } }
    start += seconds * share; seconds *= 1 - share; printf("by count: %.0f instructions\n", executed(s));
    for (int i = 0; i < nr_; i++) cost += RG[i].weight * (RG[i].time = modelled(s->c, &RG[i]));
    double scale = cost; best = cost += each * executed(s); copy(&kept, s); printf("model %s: %.0f cycles at the start\n", core->name, scale);
    for (;; tried++) {
        if (tried % 1024 == 0) { double t = now() - lost - start; if (t >= seconds) break; heat = hot * pow(cold / hot, t / seconds); if (cost < best) best = cost, copy(&kept, s); }
        int k = propose(s, &trial, &code); if (k < 0) continue;
        double d = each * B[k].weight * (code.count - s->c[k]->count), allow = -heat * scale * log(uniform()); Code *keep = s->c[k];
        if (d > allow + 0.01 * scale) continue;
        s->c[k] = &code; for (int i = 0; i < nr_; i++) { old[i] = RG[i].time; if (RG[i].touches >> k & 1) d += RG[i].weight * ((RG[i].time = modelled(s->c, &RG[i])) - old[i]); } s->c[k] = keep;
        if (d < allow) { cost += d; taken++; take_genes(s->g[k], &trial, k); take_code(keep, &code); survey(k, s); } else for (int i = 0; i < nr_; i++) RG[i].time = old[i];
    }
    if (cost > best) copy(s, &kept);
    for (int k = 0; k < nb; k++) survey(k, s);
    cost = 0; for (int i = 0; i < nr_; i++) cost += RG[i].weight * modelled(s->c, &RG[i]);
    printf("model: tried %ld taken %ld, %.0f cycles\n", tried, taken, cost); nops_allowed = nops;
}
/* ---- second stage: many changes timed at once.  A change replaces a stretch of bytes; changes of separate stretches are switched on and off at random,
 * and the effect of each is estimated by least squares. ---- */
enum { K = 320, SAMPLES = 6000, WIDE = 2400 };
typedef struct { int kind, far, block, lo, hi, from, to, len, nfix, more, on, pad; double effect, error, bar, sum, weight, heat; int nlab; Fix lab[16]; Fix fix[96]; u8 code[WIDE]; Genes *g; } Change;
static Change C[K]; static sigjmp_buf escape; static void fault(int s) { (void)s; siglongjmp(escape, 1); }
static int describe(Change *c, int k, const Plan *s, const Genes *g, const Code *y) { const Code *x = s->c[k]; const Genes *h = s->g[k]; int a = 0, i = 0, e = 0, j = x->count, q = y->count, least = x->len < y->len ? x->len : y->len;
    while (a < least && x->code[a] == y->code[a]) a++;
    if (a == least && x->len == y->len) return 0;
    while (x->start[i + 1] <= a && i < x->count) i++;
    a = x->start[i]; while (e < least - a && x->code[x->len - 1 - e] == y->code[y->len - 1 - e]) e++;
    while (j > i && q > i && x->len - x->start[j - 1] <= e && x->len - x->start[j - 1] == y->len - y->start[q - 1]) j--, q--;
    c->block = k; c->from = a; c->to = x->start[j]; c->len = y->start[q] - a; c->more = y->count - x->count; c->nfix = 0; c->on = 1; c->lo = B[k].n; c->hi = -1;
    if (c->len > WIDE || c->to - c->from > WIDE) return 0;
    memcpy(c->code, y->code + a, c->len);
    for (int f = 0; f < y->nfix; f++) if (y->fix[f].at >= a && y->fix[f].at < a + c->len) { if (c->nfix == 96) return 0; c->fix[c->nfix++] = (Fix){y->fix[f].at - a, y->fix[f].end - a, y->fix[f].sym}; }
    c->nlab = 0; for (int f = 0; f < y->nlab; f++) if (y->lab[f].at >= a && y->lab[f].at <= a + c->len) { if (c->nlab == 16) return 0; c->lab[c->nlab++] = (Fix){y->lab[f].at - a, 0, y->lab[f].sym}; }
    for (int f = 0; f < x->nlab; f++) if (x->lab[f].at >= a && x->lab[f].at <= c->to) { int seen = 0; for (int q = 0; q < c->nlab; q++) seen |= c->lab[q].sym == x->lab[f].sym; if (!seen) return 0; }      /* a label that the new stretch lacks: not a change of this kind */
    for (int p = 0; p < B[k].n; p++) if (g->order[p] != h->order[p]) { if (p < c->lo) c->lo = p; c->hi = p; }
    if (!c->g) c->g = malloc(sizeof(Genes));
    take_genes(c->g, g, k); return 1; }
static int overlap(const Change *a, const Change *b) { return a->block != b->block ? 0 : a->block < 0 ? a->pad == b->pad : !(a->to + 8 < b->from || b->to + 8 < a->from) || (a->lo <= b->hi && b->lo <= a->hi); }
static int by_place(const void *a, const void *b) { const Change *x = *(Change **)a, *y = *(Change **)b; return x->block != y->block ? x->block - y->block : x->from - y->from; }
static void compose(const Plan *s, Change **set, int n, Plan *out) { static Code *room_[MAXB]; *out = *s; qsort(set, n, sizeof *set, by_place);
    for (int i = 0; i < n;) { int k = set[i]->block;
        if (k < 0) { out->pad[set[i]->pad] = set[i]->len; i++; continue; }
        if (!room_[k]) room_[k] = malloc(sizeof(Code));
        const Code *x = s->c[k]; Code *y = out->c[k] = room_[k]; int at = 0, to = 0, f = 0, l = 0; y->nfix = y->nlab = 0; y->count = x->count;
        y->coldlen = x->coldlen; y->ncoldfix = x->ncoldfix; y->ncoldlab = x->ncoldlab; memcpy(y->coldcode, x->coldcode, x->coldlen); memcpy(y->coldfix, x->coldfix, sizeof x->coldfix); memcpy(y->coldlab, x->coldlab, sizeof x->coldlab);
        for (;; i++) { int end = i < n && set[i]->block == k ? set[i]->from : x->len;
            memcpy(y->code + to, x->code + at, end - at); for (; f < x->nfix && x->fix[f].at < end; f++) if (x->fix[f].at >= at) y->fix[y->nfix++] = (Fix){x->fix[f].at - at + to, x->fix[f].end - at + to, x->fix[f].sym};
            for (; l < x->nlab && x->lab[l].at < end; l++) if (x->lab[l].at > at || (at == 0 && x->lab[l].at == 0)) y->lab[y->nlab++] = (Fix){x->lab[l].at - at + to, 0, x->lab[l].sym};
            to += end - at; if (i == n || set[i]->block != k) break;
            const Change *c = set[i]; memcpy(y->code + to, c->code, c->len); for (int q = 0; q < c->nfix; q++) y->fix[y->nfix++] = (Fix){c->fix[q].at + to, c->fix[q].end + to, c->fix[q].sym};
            for (int q = 0; q < c->nlab; q++) y->lab[y->nlab++] = (Fix){c->lab[q].at + to, 0, c->lab[q].sym};
            while (l < x->nlab && x->lab[l].at <= c->to) l++;
            to += c->len; at = c->to; y->count += c->more; }
        y->len = to; } }
static double noise;
static void estimate(int n, u8 (*on)[K], const double *y, int m) { static double rest[SAMPLES]; double mean = 0, var = 0; int ones[K] = {0}, used = 0; static u16 list[K][SAMPLES];
    for (int s = 0; s < m; s++) { mean += y[s] / m; for (int i = 0; i < n; i++) if (on[s][i]) list[i][ones[i]++] = s; }
    for (int s = 0; s < m; s++) rest[s] = y[s] - mean;
    for (int i = 0; i < n; i++) C[i].effect = 0, used += ones[i] > 6;
    for (int sweep = 0; sweep < 25; sweep++) { double sum = 0;
        for (int i = 0; i < n; i++) if (ones[i] > 6) { double d = 0; for (int j = 0; j < ones[i]; j++) d += rest[list[i][j]]; d /= ones[i]; C[i].effect += d; for (int j = 0; j < ones[i]; j++) rest[list[i][j]] -= d; }
        for (int s = 0; s < m; s++) sum += rest[s] / m;
        for (int s = 0; s < m; s++) rest[s] -= sum; }
    for (int s = 0; s < m; s++) var += rest[s] * rest[s] / (m - used - 1);
    noise = sqrt(var);
    for (int i = 0; i < n; i++) C[i].error = ones[i] > 6 && ones[i] < m ? 1.2 * sqrt(var * m / ones[i] / (m - ones[i])) : 1e9; }
static int better(const void *a, const void *b) { return (*(Change **)a)->effect < (*(Change **)b)->effect ? -1 : 1; }
static long tried, taken, samples; static double sieve;
static int reps = 3;
static double sample(const Image *im) { double t[16], sum = 0; int keep = reps - reps / 3; run(im, rounds); for (int i = 0; i < reps; i++) { u64 a = tick(); run(im, rounds); t[i] = (tick() - a) & 0xffffffffffff; } qsort(t, reps, 8, less); for (int i = 0; i < keep; i++) sum += t[i]; return sum / keep * scale; }
static void phase(Plan *s, double level, double heat) {      /* level: ticks of the present text; heat: the temperature, as a part of what one instruction of the block costs */
    static Genes trial; static Code code; static Image im; static u8 on[SAMPLES][K]; static double y[SAMPLES], r[SAMPLES], sorted[SAMPLES]; static Plan mix; int n = 0; double each = price * level / executed(s);
    for (int i = 0; i < nr_; i++) RG[i].time = modelled(s->c, &RG[i]);
    for (int tries = 0; tries < 12000 && n < K; tries++) {
        if (npad && rnd() % 60 == 0) { int p = pads[rnd() % npad]; Change *c = &C[n]; c->block = -1; c->pad = p; c->len = T[p].len == 1 ? rnd() % 32 : rnd() % T[p].len; c->more = 0; c->on = 1; n += c->len != s->pad[p]; continue; }
        int k = propose(s, &trial, &code); if (k < 0 || code.count - s->c[k]->count >= 5 || !describe(&C[n], k, s, &trial, &code)) continue;
        if (sieve && rnd() % 4) { double d = 0, all = 0; Code *keep = s->c[k]; s->c[k] = &code;      /* what the model finds much slower is mostly not timed */
            for (int i = 0; i < nr_; i++) { all += RG[i].weight * RG[i].time; if (RG[i].touches >> k & 1) d += RG[i].weight * (modelled(s->c, &RG[i]) - RG[i].time); }
            s->c[k] = keep; if (d > sieve * all) continue; }
        C[n].kind = one_move ? last_kind : 11; C[n].far = one_move ? last_far : 0; stat[C[n].kind][C[n].far][0]++; stat[C[n].kind][C[n].far][1] += C[n].to - C[n].from; n++; }
    tried += n; heat *= level / executed(s); double most = 0;
    for (int i = 0; i < n; i++) { C[i].heat = heat * (C[i].block < 0 ? 1 : B[C[i].block].weight); if (C[i].heat > most) most = C[i].heat; C[i].bar = -C[i].heat * log(uniform()); C[i].sum = C[i].weight = 0; }
    for (int round = 0; round < 5; round++) { int alive = 0, list[K], m = 0, want, wrong = 0; double until = now() + 4;
        for (int i = 0; i < n; i++) if (C[i].on) list[alive++] = i;
        if (!alive) return;
        want = !round ? 2400 : alive > 100 ? 1600 : 500 + 10 * alive; place();
        if (round > 2) { double m = 6 * noise * noise / (most * most); want = m > 3000 ? 3000 : m > want ? m : want; }      /* the last readings aim at an error near the temperature */
        for (long q = 0; m < want && (q & 63 || now() < until); q++) { Change *set[64]; int k = 0; memset(on[m], 0, n);
            for (int j = rnd() % ((alive < 30 ? alive * 3 / 2 : 44) + 2); j > 0 && k < 40; j--) { int i = list[rnd() % alive], free = C[i].on; for (int z = 0; z < k && free; z++) free = !overlap(&C[i], set[z]); if (free) set[k++] = &C[i], on[m][i] = 1; }
            compose(s, set, k, &mix); link_image(&mix, &im, 0); put(&im);
            if (!(q & 63)) alarm(3);
            if (sigsetjmp(escape, 1) || !right(&im, q % nvec)) { if (++wrong > want) { alarm(0); return; } alarm(3); continue; }      /* two changes may not fit together */
            double t = sample(&im); samples++; if (busy()) continue; if (t < level * 1.12) y[m++] = t; }
        alarm(0);
        if (m < 3 * alive + 150) return;
        estimate(n, on, y, m); int k = 0;               /* once more without the slowest and the fastest */
        for (int z = 0; z < m; z++) { r[z] = y[z]; for (int i = 0; i < alive; i++) r[z] -= on[z][list[i]] * C[list[i]].effect; sorted[z] = r[z]; }
        qsort(sorted, m, 8, less);
        for (int z = 0; z < m; z++) if (r[z] <= sorted[m * 9 / 10] && r[z] >= sorted[m / 100]) { y[k] = y[z]; memmove(on[k++], on[z], n); }
        estimate(n, on, y, k);
        for (int i = 0; i < n; i++) { Change *c = &C[i]; if (c->block >= 0) c->effect += each * B[c->block].weight * c->more; if (!c->on) continue;
            if (round > 2) { c->sum += c->effect / (c->error * c->error); c->weight += 1 / (c->error * c->error); c->effect = c->sum / c->weight; c->error = 1 / sqrt(c->weight); }
            c->on = c->error < 1e8 && c->effect < c->bar + (round < 4 ? (double[]){0.8, 0.4, 0, 0}[round] * c->error : -fmin(c->error * c->error / (2 * c->heat), 2.5 * c->error)); }      /* a noisy reading has to pass a lower bar */
    }
    Change *good[K], *set[K]; int ng = 0, ns = 0; static Plan base; copy(&base, s);
    for (int i = 0; i < n; i++) if (C[i].on) good[ng++] = &C[i];
    qsort(good, ng, sizeof *good, better);
    for (int i = 0; i < ng; i++) { Change *c = good[i]; int clash = 0, k = c->block; for (int z = 0; z < ns; z++) clash |= overlap(c, set[z]);
        if (clash) continue;
        if (k < 0) { s->pad[c->pad] = c->len; set[ns++] = c; taken++; continue; }
        const Genes *h = base.g[k], *d = c->g; take_genes(&trial, s->g[k], k);
#define OVER(f, count) for (int z = 0; z < count; z++) if (d->f[z] != h->f[z]) trial.f[z] = d->f[z]
        OVER(order, B[k].n); OVER(alt, B[k].n); OVER(nop, B[k].n); OVER(flag, B[k].nchain); OVER(wire, B[k].nwire); OVER(bias, B[k].nv); OVER(pref, B[k].nv);
        static Change *tmp[K]; set[ns] = c; memcpy(tmp, set, (ns + 1) * sizeof *set); compose(&base, tmp, ns + 1, &mix);
        if (build(k, &trial, &code, 0) && code.len == mix.c[k]->len && !memcmp(code.code, mix.c[k]->code, code.len)) { take_genes(s->g[k], &trial, k); take_code(s->c[k], &code); ns++; taken++; stat[c->kind][c->far][2]++; stat[c->kind][c->far][3] += c->effect / level; } else stat[c->kind][c->far][4]++; }
    for (int k = 0; k < nb; k++) survey(k, s);
}

/* one choice for all instructions of a kind, wherever it is possible; kept if it is faster */
static void policies(Plan *s) { static Plan t; static Image a, z; static Genes trial; static Code code;
    for (int pass = 0; pass < 2; pass++) for (int what = 0; what < 8; what++) for (int v = 0; v < 4; v++) { int changed = 0; copy(&t, s);
        for (int k = 0; k < nb; k++) if (B[k].weight > 0.01) for (int whole = 1, i = 0; i < B[k].n; i++) { if (!whole || !i) take_genes(&trial, t.g[k], k);
            const Node *y = &B[k].N[i]; u8 *alt = &trial.alt[i], was = *alt; int moved = 0;
            if (what == 0 && y->op == ADD && y->chain >= 0 && y->cin == -1) *alt = (was & ~3) | v;
            if (what == 1 && y->op == SUB && y->chain >= 0 && y->cin == -1) *alt = (was & ~3) | v;
            if (what == 2 && y->cin >= 0) *alt = (was & ~3) | v;
            if (what == 3 && (y->op == HI32 || (y->op == SHL && y->imm == 32))) *alt = (was & ~3) | (y->op == SHL ? v & 1 : v);
            if (what == 4 && ((y->op == ADD && y->chain < 0) || (y->op == SHL && y->imm < 4))) *alt = (was & ~3) | v;
            if (what == 5 && y->op == ACC) *alt = (was & 2) | (v & 1) | (v & 2) << 2;
            if (what == 7 && y->op == MUL) *alt = (was & 1) | (v ? 8 | v << 4 : 0);
            if (what == 6) for (int j = 0; j < y->ns; j++) if (y->s[j] >= 0 && (trial.bias[y->s[j]] & 48) != v << 4) trial.bias[y->s[j]] = (trial.bias[y->s[j]] & ~48) | v << 4, moved = 1;
            if (whole && i < B[k].n - 1) continue;
            if (!whole && *alt == was && !moved) continue;
            if (build(k, &trial, &code, 0) && code.count <= t.c[k]->count + (whole ? B[k].n / 8 : 2)) { changed |= code.len != t.c[k]->len || memcmp(code.code, t.c[k]->code, code.len); take_genes(t.g[k], &trial, k); take_code(t.c[k], &code); }
            else if (whole) whole = 0, i = -1; }
        if (!changed) continue;
        link_image(s, &a, 0); link_image(&t, &z, 0); put(&z);
        if (sigsetjmp(escape, 1) || !right(&z, 0) || !right(&z, nvec - 1)) { printf("kind %d, choice %d: wrong result\n", what, v); continue; }
        double r = race(&a, &z, 120);
        if (r < 0.999) { printf("kind %d, choice %d: %.4f\n", what, v, r); copy(s, &t); } }
    for (int k = 0; k < nb; k++) survey(k, s);
}

/* ---- one move made in all pieces of one shape: its effect adds up, so that few readings tell ---- */
static double median_of(const Image *im, int n) { double v[64]; for (int i = 0; i < n; i++) v[i] = measure(im, 3, 1); qsort(v, n, 8, less); return v[(n - 1) / 2]; }
static void together(Plan *s, double seconds) { static Plan t; static Image a, z; static Genes one; static Code code; double start = now() - lost, level = 0; long tried = 0, taken = 0; copy(&t, s); link_image(s, &a, 0);
    for (long i = 0;; i++) {
        if (i % 256 == 0) { if (now() - lost - start > seconds) break; place(); level = median_of(&a, 15); }
        double x = uniform() * total; int k = 0; while (k < nb - 1 && (x -= B[k].weight * B[k].n) > 0) k++;
        int l = rnd() % 3 == 0, role = B[k].role[l][rnd() % B[k].n], changed = 0, moves = 1 + (rnd() % 4 == 0), step = rnd() % 7 - 3; u64 touched = 0, keep = rnd() | 1, after = seed; double more = 0;
        if (role < 0) continue;
        for (k = 0; k < nb; k++) if (B[k].weight > 0.01) { int n = B[k].n, any = 0; take_genes(&one, s->g[k], k);
            for (int id = 0; id < n; id++) if (B[k].role[l][id] == role) { int p = 0; while (one.order[p] != id) p++;
                seed = keep; any |= mutate(k, &one, p); if (moves > 1 && p + step >= 0 && p + step < n) mutate(k, &one, p + step); }
            if (!any) continue;
            if (!build(k, &one, &code, 0)) { changed = -1; break; }
            if (code.len == s->c[k]->len && !memcmp(code.code, s->c[k]->code, code.len)) continue;
            take_genes(t.g[k], &one, k); take_code(t.c[k], &code); touched |= 1ull << k; changed = 1; more += B[k].weight * (code.count - s->c[k]->count); }
        seed = after; int good = 0;
        if (changed > 0 && more < 0.01 * executed(s)) { double bar = 1 - 3 * price * more / executed(s); tried++; link_image(&t, &z, 0); put(&z);
            good = !sigsetjmp(escape, 1) && right(&z, i % nvec) && median_of(&z, 3) < level * (bar + 0.004) && median_of(&z, 9) < level * (bar + 0.001) && race(&a, &z, 24) < bar - 0.0005 && race(&a, &z, 100) < bar - 0.001 && race(&a, &z, 200) < bar - 0.001; }
        for (k = 0; k < nb; k++) if (touched >> k & 1) { if (good) take_genes(s->g[k], t.g[k], k), take_code(s->c[k], t.c[k]), survey(k, s); take_genes(t.g[k], s->g[k], k); take_code(t.c[k], s->c[k]); }
        if (good) taken++, a = z, level = median_of(&a, 15);
    }
    printf("together: tried %ld taken %ld, %.0f ticks, %.0f instructions\n", tried, taken, level, executed(s));
}

int main(int argc, char **argv) {
    static Plan cur, best; static Image ic, ib, i0; static Genes trial; static Code code; const char *load = 0, *genes = 0, *text = 0, *which = 0;
    double seconds = 0, first = 0, hot = 1e-4, cold = 1e-5, each = 0.3, warm = 0.35, cool = 0.07, tied = 0.2; int shake = 0, places = 0, o_; seed = time(0) * 2654435761u + getpid();
    while ((o_ = getopt(argc, argv, "t:f:l:s:o:h:c:p:e:k:r:z:M:b:S:v:g:T:B:R:K:mn")) != -1) switch (o_) { case 't': seconds = atof(optarg); break; case 'f': first = atof(optarg); break; case 'l': load = optarg; break; case 's': genes = optarg; break;
        case 'o': text = optarg; break; case 'h': hot = atof(optarg); break; case 'c': cold = atof(optarg); break; case 'p': price = atof(optarg); break; case 'e': each = atof(optarg); break; case 'k': shake = atoi(optarg); break;
        case 'r': places = atoi(optarg); break; case 'z': strict = atoi(optarg); break; case 'M': which = optarg; break; case 'b': warm = atof(optarg); break; case 'B': cool = atof(optarg); break; case 'R': reps = atoi(optarg); break; case 'S': seed = atol(optarg) * 2654435761u + 1; break;
        case 'T': tied = atof(optarg); break; case 'g': share = atof(optarg); break; case 'v': sieve = atof(optarg); break; case 'K': settled = strtoull(optarg, 0, 16); break; case 'm': low = 3; break; case 'n': nops_allowed = 0; break; default: return 1; }
    if (!which) { unsigned a, b, c, d; __cpuid(1, a, b, c, d); int m = (a >> 4 & 15) | (a >> 12 & 0xf0), f = (a >> 8 & 15) + (a >> 20 & 255); which = f == 26 ? "zen5" : f == 25 ? (m & 0xf0) == 0x10 || m >= 0x60 ? "zen4" : "zen3" : m == 85 ? "skx" : m == 106 ? "icx" : "glc"; }
    for (core = cores; strcmp(core->name, which); core++);
    intel = which[0] != 'z'; learn_alone();
    if (reps == 3 && core->shldn == 1) reps = 6;
    if (!strcmp(core->name, "icx") && price == 0.2) price = 0.4;
    if (core->shldn > 1) narrow[mSHLD] = narrow[mSHRD] = 25, narrow[mPEXT] = narrow[mPDEP] = 5;
    else narrow[mADC] = narrow[mSBB] = narrow[mADCX] = narrow[mADOX] = narrow[mCMOVC] = narrow[mCMOVNC] = narrow[mSHL] = narrow[mSHR] = narrow[mSAR] = narrow[mRORX] = narrow[mSHLX] = narrow[mSHRX] = narrow[mSARX] = 12, narrow[mPEXT] = narrow[mPDEP] = narrow[mSHLD] = narrow[mSHRD] = 8;
    narrow[mSTORE] = 3; narrow[mXCHG] = 20;
    parse(argv[optind], &cur); constant(0); constant(0xffffffff00000000); open_counter(); regions(); 
    { static u8 other[1 << 16]; stack_t st = {other, 0, sizeof other}; sigaltstack(&st, 0); struct sigaction a = {0}; a.sa_handler = fault; a.sa_flags = SA_ONSTACK; sigaction(SIGSEGV, &a, 0); sigaction(SIGILL, &a, 0); sigaction(SIGBUS, &a, 0); sigaction(SIGALRM, &a, 0); }
    area = mmap(0, 2 << 20, PROT_READ | PROT_WRITE | PROT_EXEC, MAP_PRIVATE | MAP_ANONYMOUS | MAP_POPULATE, -1, 0); stack_area = mmap(0, 1 << 19, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_POPULATE, -1, 0);
    if (load) { FILE *f = fopen(load, "r"); if (!f) return puts("no genes"), 1; for (int k = 0; k < nb; k++) if (!fread(cur.g[k], sizeof(Genes), 1, f)) return 1; if (!fread(cur.pad, sizeof cur.pad, 1, f)) return 1; fclose(f); }
    for (int k = 0; k < nb; k++) { if (!build(k, cur.g[k], cur.c[k], 0)) { printf("block %s: the first order is not possible at node %d (%s)\n", B[k].name, at, at < B[k].n ? opname[B[k].N[cur.g[k]->order[at]].op] : "end"); return 1; } survey(k, &cur); total += B[k].weight * B[k].n; }
    for (int k = 0; k < nt; k++) if (T[k].kind == 'A' && T[k].len) pads[npad++] = k;
    if (first) on_model(&cur, first, hot, cold, each);
    settled = 0;
    for (long i = 0, got = 0; got < shake && i < 200L * shake; i++) { int k = propose(&cur, &trial, &code);      /* random legal moves that add no instruction */
        if (k >= 0 && code.count <= cur.c[k]->count) { take_genes(cur.g[k], &trial, k); take_code(cur.c[k], &code); survey(k, &cur); got++; } }
    link_image(&cur, &ic, 0); place(); put(&ic);
    if (sigsetjmp(escape, 1)) return puts("fault"), 2;
    for (int i = 0; i < nvec; i++) if (!right(&ic, i)) { printf("wrong result for input %d\n", i); save(&cur, 0, text); return 2; }
    price0 = price;
    if (seconds && !load) { policies(&cur); together(&cur, tied * seconds); seconds *= 1 - tied; policies(&cur); link_image(&cur, &ic, 0); }
    copy(&best, &cur); ib = i0 = ic; save(&best, genes, 0);
    double start = now() - lost, check = 0;
    for (int last = !seconds; seconds && !last;) {
        double spent = now() - lost - start, v[9]; last = spent >= seconds; link_image(&cur, &ic, 0);
        for (int i = 0; i < 9; i++) v[i] = measure(&ic, 5, 1);
        qsort(v, 9, 8, less);
        static double least = 1e18, waited; if (v[2] < least) least = v[2];      /* a busy neighbour on the core: wait, but not longer than the search itself */
        if (v[2] > 1.06 * least && waited < seconds / 2 && !last) { double w = now(); least *= 1.0005; usleep(20000); w = now() - w; waited += w; lost += w; continue; }
        if (spent >= check || last) {                   /* is the present text better than the one kept? */
            double r = race(&ib, &ic, 200) * exp(price * (executed(&cur) / executed(&best) - 1));
            if (r < 1) { put(&ic); for (int z = 0; z < nvec; z++) if (!right(&ic, z)) { printf("wrong result for input %d\n", z); return 2; } copy(&best, &cur); ib = ic; save(&best, genes, 0); }
            else if (r > (spent < 0.7 * seconds ? 1.008 : 1.002)) { copy(&cur, &best); for (int k = 0; k < nb; k++) survey(k, &cur); }
            printf("%.0f s: tried %ld taken %ld samples %ld; %.4f of the kept, %.4f of the start; %.0f cycles, ", spent, tried, taken, samples, r, race(&i0, &ic, 40), v[2]); report(&cur, &ic); printf(" waited %.0f\n", waited); fflush(stdout);
            check = spent + (seconds > 600 ? 60 : 20);
        }
        tidy = spent > 0.9 * seconds; if (tidy) price = 3 * price0;
        if (!last) phase(&cur, v[2], warm * pow(cool / warm, spent / seconds));
    }
    if (getenv("STAT")) for (int i = 0; i < 12; i++) for (int f = 0; f < 4; f++) if (stat[i][f][0]) printf("kind %d far %d: timed %.0f span %.0f taken %.0f (lost in the merge %.0f) gain %.2f%% per 1000 timed %.3f%%\n", i, f, stat[i][f][0], stat[i][f][1] / stat[i][f][0], stat[i][f][2], stat[i][f][4], -100 * stat[i][f][3], -1e5 * stat[i][f][3] / stat[i][f][0]);
    save(&best, genes, text);
    if (places) reading(&best, &ib, places);
    return 0;
}
