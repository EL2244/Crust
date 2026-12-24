// An executor for Cortex-M4 code: the Thumb instructions of ARMv7E-M in thread mode, with a cycle model.
// The FPU is a register file: its moves, loads and stores run, and its arithmetic stops the run.
// There are no interrupts or handlers: an exception stops the run, and m4_run says why.
#include <stdint.h>
typedef uint8_t u8; typedef uint16_t u16; typedef uint32_t u32; typedef uint64_t u64;
typedef int32_t s32; typedef int64_t s64;
struct m4;

enum m4_end { M4_REACHED, M4_STOPPED, M4_LIMIT,   // at the address asked for, by a callback, after the steps allowed
              M4_UNDEFINED, M4_UNPREDICTABLE, M4_FLOAT, M4_MEMORY, M4_ALIGNMENT, M4_STATE, M4_CALL, M4_BREAK, M4_SLEEP };
enum { M4_READ = 1, M4_WRITE = 2, M4_EXECUTE = 4 };
enum { SP = 13, LR = 14, PC = 15, SINK = 16, ZERO = 17 };   // SINK takes discarded results, ZERO reads as 0

// Cycles. A load or store of one register is paired if it directly follows another one.
// Lists cost 1 + the words moved, and every instruction that is not named here costs 1.
struct m4_model { u8 load, load_paired, store, store_paired, dual, fp_memory, fp_pair, divide;
                  u8 taken, branch; };   // added to a taken branch, and to every instruction that can branch

struct m4_insn { u8 op, len, rd, rn, rm, ra, shift, kind, flags, carry, cost[2], pairs, ends, hooked, spare;
                 u8 odd, plain, more; u32 imm, mask; };   // plain: needs no care before it runs; more: needs some after
struct m4_count { u64 runs, cycles; };
struct m4_region { u8 *data; u32 base, size; u8 allowed, direct, watched;
                   u32 (*port)(struct m4 *, u32 address, int write, u32 value);   // in place of data
                   struct m4_insn *decoded; struct m4_count *counts; };

struct m4 {
  u32 r[18], pc, s[32], fpscr;
  u32 n, z, c, v, q, ge, it;   // N is the sign of n, Z is set if z = 0
  u32 control, other_sp, primask, basepri, faultmask, fpu;
  u32 lenient;   // unpredictable encodings run as their fields read, and floating-point arithmetic scrambles its destination
  u32 stop, delay, block, lowest_sp, fault;   // delay: cycles of the branch into this block; fault: the last address refused
  u64 cycles, steps, trace, block_cycles;   // trace: a digest of the blocks run and of the watched addresses
  u64 exclusive;   // the address of the last LDREX, or -1
  struct m4_model model;
  int (*before)(struct m4 *, u32 pc);                                     // at hooked addresses; 1 skips the instruction
  void (*access)(struct m4 *, u32 address, u32 size, int write);          // before an access to a watched region
  void (*after_block)(struct m4 *, u32 start, u32 end, u32 cycles);       // a block ends with an instruction that can branch
  struct m4_region map[256];   // by the top byte of the address
};

struct m4 *m4_new(void);
void m4_free(struct m4 *);
void m4_map(struct m4 *, u32 base, u32 size, int allowed, u8 *data);   // one region in each 16 MB
void m4_port(struct m4 *, u32 base, u32 size, u32 (*port)(struct m4 *, u32, int, u32));
void m4_watch(struct m4 *, u32 base);
void m4_count(struct m4 *, u32 base);             // before the first run: counts runs and cycles by address, and keeps the lowest stack pointer
void m4_hook(struct m4 *, u32 pc, int on);        // in code that is not writable
void m4_recode(struct m4 *, u32 address, u32 size);   // after a change of code from outside
u32 m4_xpsr(struct m4 *);
void m4_set_xpsr(struct m4 *, u32);
enum m4_end m4_run(struct m4 *, u32 entry, u32 until, u64 steps);   // until and steps are tested between blocks
const char *m4_why(enum m4_end);
