/*
 * The tracer of check.py, on the steppers of the repository's tools/ct. The program calls ct_begin
 * and ct_end around one operation, once for each secret. The first run is ignored, since it does
 * first-use work. The second is kept as the reference, and each later run is compared with it.
 *
 * What is compared: each branch with its target, and the address, size, direction and mask of
 * every load and store, in order, by a hash of 64 bits for each instruction.
 *
 * With values=1 the tracer also watches each instruction outside the routines and the C library
 * for values that differ between runs: those it writes to a register, a flag or memory, those it
 * loads, and those in the registers when it starts. With brief=1 too, branches and accesses are
 * compared for the watched instructions alone.
 *
 * Options: out=FILE, begin=0xADDR and end=0xADDR (the two markers), routines=FILE and library=FILE
 * (pairs of 64-bit words, start and end), runs=N (how many the program makes), values=1, brief=1.
 *
 * Lines written to out:
 *   registers NAME...                 the registers that are watched
 *   run N same EVENTS                 run N is as the reference
 *   run N differs ADDR                the first instruction whose branch or access differs
 *   executed ADDR                     an instruction outside the library, in a compared run
 *   called ADDR                       an instruction of the library that follows one outside it
 *   value ADDR                        an instruction that wrote or loaded a differing value
 *   before ADDR NAME=BITS...          the bits of each register that differed when it started
 *   plain ADDR                        a watched instruction executed, or a routine entered,
 *                                     with the aarch64 DIT bit clear, or on x86-64 with
 *                                     another MXCSR than 0x1FBF
 *   followed N M K                    steps of the first two runs, those compared with the
 *                                     kernel's, and accesses tried
 *   end                               the last line
 */
#ifdef __x86_64__
#include "x86step/step.h"
typedef const Row *Instruction;
enum { SPACING = 1, INTEGERS = 16, VECTORS = 16, LANES = 4, WORDS = INTEGERS + 2 + VECTORS * LANES };
static const char *const names[] = {"rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi", "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15", "eflags", "mxcsr"};
#define VECTOR_NAME "xmm"
static int branches(u64 pc, Instruction w) { return (void)pc, w->class != PLAIN; }
static int plain_mode(void) { return mxcsr() != 0x1fbf; }
static u64 mask_of(const Access *a) { return a->mask; }
static void read_registers(u64 *to) {
    for (int i = 0; i < INTEGERS; i++) to[i] = C.x[i];
    to[INTEGERS] = eflags(), to[INTEGERS + 1] = mxcsr(), read_ymm(to + INTEGERS + 2);
}
#else
#include "armstep/step.h"
typedef u32 Instruction;
enum { ACCESSES = 1, SPACING = 4, INTEGERS = 32, VECTORS = 32, LANES = 2, WORDS = INTEGERS + 1 + VECTORS * LANES };
static const char *const names[] = {"x0", "x1", "x2", "x3", "x4", "x5", "x6", "x7", "x8", "x9", "x10", "x11", "x12", "x13", "x14", "x15", "x16", "x17", "x18", "x19",
                                      "x20", "x21", "x22", "x23", "x24", "x25", "x26", "x27", "x28", "x29", "x30", "sp", "cpsr"};
#define VECTOR_NAME "v"
void read_vectors(u64 *);
__asm__("read_vectors: .irp i," EACH_32 "\n str q\\i, [x0, #16 * \\i]\n .endr\n ret\n");
static int branches(u64 pc, Instruction w) { return (void)w, classes[(pc - text) / 4] & BRANCH; }
static int plain_mode(void) {
    u64 bit = 0;
    if (hwcap[0] >> 24 & 1) __asm__ volatile("mrs %0, s3_3_c4_c2_5" : "=r"(bit));
    return !(bit >> 24 & 1);
}
static u64 mask_of(const Access *a) { return (void)a, 0; }
static void read_registers(u64 *to) {
    for (int i = 0; i < INTEGERS; i++) to[i] = C.x[i];
    to[INTEGERS] = C.nzcv | (u64)!plain_mode() << 24, read_vectors(to + INTEGERS + 1);
}
static int calls(void) { return 0; }
static u64 tried;
#endif
enum { FIRST_VECTOR = WORDS - VECTORS * LANES, END_OF_STEP = WORDS, ROOM = 1 << 30 };
enum { ROUTINE = 1, LIBRARY = 2, EXECUTED = 4, CALLED = 8, VALUE = 16, WITHOUT_MODE = 32 };

typedef struct { u64 *at, len, next; } Words;
static Out out;
static u64 begin_pc, end_pc, runs, run_number, first_steps, differs_at, *ranges[2], n_ranges[2];
static int values, brief, differs, outside; /* outside: the instruction before was not the library's */
static Words events, steps;                 /* of the reference run: branches and accesses; register changes and accessed values */
static u8 *marks;                           /* for each instruction */
static u64 **differed;                      /* for each instruction WORDS masks, or none */
static u64 *pool;
static u64 now[WORDS], earlier[WORDS], ref_now[WORDS], ref_earlier[WORDS];
static u8 *previous; /* the marks of the watched instruction executed just before, or none */

static u64 mix(u64 h, u64 v) { return h = (h ^ v) * 0x9e3779b97f4a7c15, h ^ h >> 29; }
static void push(Words *w, u64 x) {
    if (w->len == ROOM) stop("no room for the reference run", w->len);
    w->at[w->len++] = x;
}
static u64 pull(Words *w, u64 pc) {
    if (w->next < w->len) return w->at[w->next++];
    if (!differs) differs = 1, differs_at = pc;
    return END_OF_STEP;
}
static void event(u64 pc, u64 h) {
    if (run_number == 1) push(&events, h);
    else if (!differs && pull(&events, pc) != h) differs = 1, differs_at = pc;
}
static int watching(u8 m) { return values && !differs && !(m & (ROUTINE | LIBRARY)); }

/* The registers before one watched instruction, which are those after the one before it. */
static void watch(u64 pc) {
    u64 i = (pc - text) / SPACING;
    for (int k = 0; k < WORDS; k++) earlier[k] = now[k];
    read_registers(now);
    if (run_number == 1) {
        for (int k = 0; k < WORDS; k++)
            if (now[k] != earlier[k]) push(&steps, k), push(&steps, now[k]);
        push(&steps, END_OF_STEP);
    } else {
        for (int k = 0; k < WORDS; k++) ref_earlier[k] = ref_now[k];
        for (u64 k; (k = pull(&steps, pc)) < END_OF_STEP;) ref_now[k] = pull(&steps, pc);
        for (int k = 0; k < WORDS; k++) {
            u64 differing = now[k] ^ ref_now[k];
            if (!differing) continue;
            if (previous && differing & ((now[k] ^ earlier[k]) | (ref_now[k] ^ ref_earlier[k]))) *previous |= VALUE;
            if (!differed[i]) differed[i] = pool, pool += WORDS;
            differed[i][k] |= differing;
        }
    }
    if (plain_mode()) marks[i] |= WITHOUT_MODE;
    previous = &marks[i];
}
static void accessed(u64 pc, const Access *a, int not) {
    for (int k = 0; k < ACCESSES; k++) {
        if (a[k].kind == NONE || a[k].kind == PREFETCH || a[k].kind == not) continue;
        u64 h = 0;
        for (u64 b = 0; b < (u64)a[k].n; b++) h = mix(h, ((u8 *)a[k].at)[b]);
        if (run_number == 1) push(&steps, h);
        else if (pull(&steps, pc) != h) marks[(pc - text) / SPACING] |= VALUE;
    }
}

static void begun(void) {
    if (run_number == runs) stop("more runs than", runs);
    differs = 0, events.next = steps.next = 0, previous = NULL, outside = 1;
    memset(now, 0, sizeof now), memset(ref_now, 0, sizeof ref_now);
}
static void write_all(void) {
    for (u64 i = 0; i < (text_end - text) / SPACING; i++) {
        u64 pc = text + SPACING * i;
        if ((marks[i] & (EXECUTED | LIBRARY)) == EXECUTED) print(&out, "executed %x\n", pc);
        if (marks[i] & CALLED) print(&out, "called %x\n", pc);
        if (marks[i] & VALUE) print(&out, "value %x\n", pc);
        if (marks[i] & WITHOUT_MODE) print(&out, "plain %x\n", pc);
        if (!differed[i]) continue;
        print(&out, "before %x", pc);
        for (int k = 0; k < FIRST_VECTOR; k++)
            if (differed[i][k]) print(&out, " %s=%x", names[k], differed[i][k]);
        for (int k = FIRST_VECTOR; k < WORDS; k++) /* NAME.LANE */
            if (differed[i][k]) print(&out, " " VECTOR_NAME "%u.%u=%x", (u64)(k - FIRST_VECTOR) / LANES, (u64)(k - FIRST_VECTOR) % LANES, differed[i][k]);
        print(&out, "\n");
    }
    print(&out, "followed %u %u %u\nend\n", first_steps, followed, tried), flush(&out);
}
static int before(u64 pc, Instruction w, const Access *a) {
    (void)w;
    if (run_number == 0) return pc - begin_pc >= 16 && ++run_number;
    if (pc == end_pc) {
        if (run_number >= 2 && !differs && events.next != events.len) differs = 1, differs_at = pc;
        if (run_number >= 2) print(&out, differs ? "run %u differs %x\n" : "run %u same %u\n", run_number, differs ? differs_at : events.len);
        if (++run_number == runs) write_all();
        with_kernel = 0; /* later runs are not compared with the kernel's */
        return 1;
    }
    u8 *m = &marks[(pc - text) / SPACING];
    if ((i64)a->n < 0) stop("an access that is not decoded at", pc);
    *m |= EXECUTED | (*m & LIBRARY && outside ? CALLED : 0), outside = !(*m & LIBRARY);
    if (watching(*m)) {
        watch(pc), accessed(pc, a, WRITES);
    } else {
        if (previous && plain_mode()) *m |= WITHOUT_MODE;
        previous = NULL;
    }
    return 0;
}
static void after(u64 pc, Instruction w, const Access *a) {
    u8 m = marks[(pc - text) / SPACING];
#ifndef __x86_64__
    if (fault) stop("a signal at", pc);
#endif
    first_steps += run_number <= 1;
    if (run_number == 0 || (brief && m & (ROUTINE | LIBRARY))) return;
    if (watching(m)) accessed(pc, a, READS);
    if (!a->kind && !branches(pc, w)) return;
    u64 h = mix(mix(0, pc), C.pc);
    for (int k = 0; k < ACCESSES; k++) h = mix(mix(mix(h, a[k].at), (u64)a[k].n << 3 | a[k].kind), mask_of(&a[k]));
    event(pc, h);
}
static void ends(void) { stop("the program ended between the markers", C.pc); }

static void option(const char *name, const char *value) {
    int library = same(name, "library");
    if (same(name, "out")) out.fd = open_file(value, 0x241);
    else if (same(name, "begin")) begin_pc = number(value);
    else if (same(name, "end")) end_pc = number(value);
    else if (same(name, "runs")) runs = number(value);
    else if (same(name, "values")) values = number(value);
    else if (same(name, "brief")) brief = number(value);
    else if (library || same(name, "routines")) ranges[library] = (u64 *)read_file(value, &n_ranges[library]), n_ranges[library] /= 16;
    else stop("unknown option", 0);
}
static u64 loaded(void) {
    u64 n = (text_end - text) / SPACING;
    if (out.fd <= 0 || !begin_pc || !end_pc || !runs || !ranges[0] || !ranges[1] || (brief && !values)) stop("options are missing", 0);
    marks = take(n), differed = take(8 * n), pool = take(8 * WORDS * n), events.at = take(8ull * ROOM), steps.at = take(8ull * ROOM);
    for (int library = 0; library < 2; library++)
        for (u64 *r = ranges[library]; r < ranges[library] + 2 * n_ranges[library]; r += 2)
            for (u64 pc = r[0]; pc < r[1]; pc += SPACING)
                if (pc - text < text_end - text) marks[(pc - text) / SPACING] |= library ? LIBRARY : ROUTINE;
    print(&out, "registers");
    for (int k = 0; k < FIRST_VECTOR; k++) print(&out, " %s", names[k]);
    for (u64 k = 0; k < VECTORS; k++) print(&out, " " VECTOR_NAME "%u", k);
    print(&out, "\n");
    return begin_pc;
}
