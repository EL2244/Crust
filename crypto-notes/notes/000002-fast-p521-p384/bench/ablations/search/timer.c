#include <cpuid.h>
/* The code laid out in the loaded library, and the time of calls that start from stored registers and memory.  Included by climb.c. */
enum { BYTES, LABEL, ALIGN, JUMP, BLOCK, PRO, EPI, PAD, SHOTS = 4, STACK = 1 << 20 };
typedef struct { int kind, a, b, c, len, fix; long target; u8 *bytes; } Piece;
typedef struct { Piece *p; Block *b; Ins *i; long at; int len; } Atom;
typedef struct { int out, len; long count; u8 *state, *want; } Call;
typedef struct { u64 reg[16], flags; u8 *xsave, *stack, *copy; int ndirty, dirty[4096]; } Shot;
static u8 *lib, *fill[129], image[1 << 18]; static Piece *piece; static int npiece, nlabel, entry, ncall, natom;
static long *label, stub, begin, room; static Atom atom[1 << 16]; static Call *call; static Shot shot[SHOTS]; static double noise = 0.006;
static long (*ks_call)(void *, void *, long, void *);
u64 ks_reg[17], ks_entry, ks_t0, ks_t1, ks_rsp, ks_clock, ks_counter; void *ks_xsave; void ks_run(void), ks_exit(void);
__asm__(".macro ks_read to\n lfence\n mov ks_clock(%rip), %rax\n mov ks_counter(%rip), %rcx\n cmp $1, %rax\n jb 1f\n je 2f\n .byte 0x0f, 0x01, 0xfd\n jmp 3f\n2: rdpmc\n jmp 3f\n1: rdtsc\n3: shl $32, %rdx\n or %rdx, %rax\n"
        " mov %rax, \\to(%rip)\n lfence\n.endm\n.text\nks_run: push %rbx\n push %rbp\n push %r12\n push %r13\n push %r14\n push %r15\n mov %rsp, ks_rsp(%rip)\n"
        " mov ks_xsave(%rip), %rbx\n mov $0xe7, %eax\n xor %edx, %edx\n xrstor64 (%rbx)\n mfence\n ks_read ks_t0\n push ks_reg+128(%rip)\n popfq\n"
        " mov ks_reg(%rip), %rax\n mov ks_reg+8(%rip), %rcx\n mov ks_reg+16(%rip), %rdx\n mov ks_reg+24(%rip), %rbx\n mov ks_reg+32(%rip), %rsp\n mov ks_reg+40(%rip), %rbp\n"
        " mov ks_reg+48(%rip), %rsi\n mov ks_reg+56(%rip), %rdi\n mov ks_reg+64(%rip), %r8\n mov ks_reg+72(%rip), %r9\n mov ks_reg+80(%rip), %r10\n mov ks_reg+88(%rip), %r11\n"
        " mov ks_reg+96(%rip), %r12\n mov ks_reg+104(%rip), %r13\n mov ks_reg+112(%rip), %r14\n mov ks_reg+120(%rip), %r15\n jmp *ks_entry(%rip)\n"
        "ks_exit: ks_read ks_t1\n mov ks_rsp(%rip), %rsp\n pop %r15\n pop %r14\n pop %r13\n pop %r12\n pop %rbp\n pop %rbx\n vzeroupper\n cld\n ret\n");
static void pieces(Piece *p, int n) { for (; n--; p++) { p->kind = num(); p->a = num(); p->b = num(); p->c = num();
    if (p->kind == BYTES) { static u8 t[1 << 15]; p->len = hex(t); p->bytes = memcpy(malloc(p->len + 1), t, p->len); p->fix = num(); p->target = num(); } } }
static void load_layout(void) {
    char path[600]; if (fscanf(job, "%s", path) != 1 || *path == '-') return;
    void *h = dlopen(path, RTLD_NOW); struct link_map *m; if (!h || dlinfo(h, RTLD_DI_LINKMAP, &m)) die(dlerror());
    lib = (u8 *)m->l_addr; ks_call = dlsym(h, "ks_call"); stub = num();
    for (int n = 1; n <= 128; n++) hex(fill[n] = malloc(130));
    label = calloc(nlabel = num(), sizeof *label); begin = num(); room = num(); npiece = num(); pieces(piece = calloc(npiece, sizeof *piece), npiece);
    entry = num(); call = calloc(ncall = num(), sizeof *call);
    for (Call *c = call; c < call + ncall; c++) c->out = num(), c->len = hex(c->state = malloc(1 << 15)), c->count = num();
    long lo = begin < stub ? begin : stub, hi = begin + room > stub + 8192 ? begin + room : stub + 8192;
    lo &= ~4095L; hi = (hi + 4095) & ~4095L; u8 *t = memcpy(malloc(hi - lo), lib + lo, hi - lo);
    if (mmap(lib + lo, hi - lo, 7, MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED, -1, 0) == MAP_FAILED) die("mmap"); memcpy(lib + lo, t, hi - lo); free(t);
}
static int put(Atom *x, u8 *o, long at) { Piece *p = x->p;
    if (x->i) { memcpy(o, x->i->code, 16); if (x->len > 16) memcpy(o, x->i->code, x->len); if (x->i->fix) { int32_t d; memcpy(&d, o + x->i->fix, 4); d -= at; memcpy(o + x->i->fix, &d, 4); } return x->len; }
    if (p->kind == BYTES) { memcpy(o, p->bytes, p->len); if (p->fix >= 0) { int32_t d = p->target + (p->a >= 0 ? label[p->a] : 0) - at; memcpy(o + p->fix, &d, 4); } }
    else if (p->kind == JUMP) { int32_t d = label[p->b] - at - x->len;
        if (x->len == 2) o[0] = p->a < 0 ? 0xeb : 0x70 + p->a, o[1] = d; else { if (p->a < 0) o[0] = 0xe9; else o[0] = 0x0f, o[1] = 0x80 + p->a; memcpy(o + x->len - 4, &d, 4); } }
    else if (p->kind == ALIGN) { if (p->b < 0 && x->len <= 128) memcpy(o, fill[x->len], x->len); else memset(o, p->b < 0 ? 0x90 : p->b, x->len); }
    else if (p->kind == PAD) for (int n = x->len, k; n; n -= k, o += k) k = n > 10 ? 10 : n, memcpy(o, nopb[k].b, k);
    return x->len; }
static void jump(u8 *o, long at, long to) { int32_t d = to - at - 5; o[0] = 0xe9; memcpy(o + 1, &d, 4); }
/* which: -2 the text as it was, -1 the current code, -3 the other code, k the other code in block k.  hook: with the stub through which timed calls enter */
void ks_serialize(void);                                       /* after code is written: else the core may run what it fetched before */
__asm__(".text\nks_serialize: movq %rsp, %rax; movl %ss, %ecx; pushq %rcx; pushq %rax; pushfq; movl %cs, %ecx; pushq %rcx; leaq 1f(%rip), %rcx; pushq %rcx; iretq; 1: ret");
static int place(int which, int hook) {
    natom = 0;
    for (Piece *p = piece; p < piece + npiece; p++) { Block *b = p->kind >= BLOCK ? &blocks[p->a] : 0; int other = which == -3 || which == p->a; Code *c = b ? &b->c[other] : 0;
        if (p->kind < BLOCK) atom[natom++] = (Atom){p, 0, 0, 0, p->kind == BYTES ? p->len : p->kind == JUMP ? (p->c ? 5 + (p->a >= 0) : 2) : 0};
        else if (which == -2) continue;
        else if (p->kind == PAD) atom[natom++] = (Atom){p, 0, 0, 0, b->g[which == -3 ? 2 : other ? 1 : 0].pad};
        else { Ins *x = p->kind == BLOCK ? c->i : p->kind == PRO ? c->p : c->e; for (int n = p->kind == BLOCK ? c->n : p->kind == PRO ? c->pro : c->epi; n--; x++) atom[natom++] = (Atom){p, b, x, 0, x->len};
            if (p->kind == BLOCK) p += p->b; } }
    for (int again = 1; again;) { long at = begin; again = 0;
        for (Atom *x = atom; x < atom + natom; x++) { x->at = at;
            if (!x->i && x->p->kind == ALIGN) x->len = -at & ((1 << x->p->a) - 1);
            if (!x->i && x->p->kind == LABEL) label[x->p->a] = at;
            at += x->len; }
        if (at > begin + room) return 0;
        for (Atom *x = atom; x < atom + natom; x++) if (!x->i && x->p->kind == JUMP && x->len == 2) { long d = label[x->p->b] - x->at - 2; if (d < -128 || d > 127) x->len = 5 + (x->p->a >= 0), again = 1; } }
    u8 *o = image; for (Atom *x = atom; x < atom + natom; x++) o += put(x, o, x->at);
    memcpy(lib + begin, image, o - image);
    if (hook) memset(lib + stub, 0x90, 32), jump(lib + stub + 32, stub + 32, label[entry]);      /* no-ops, of which a call runs the last 0 to 23, and a jump to the kernel */
    ks_serialize(); return 1; }
static u8 *top_of(u8 *stack, long shift) { return stack + STACK - (1 << 17) - shift; }      /* the state lies a page above it */
static void run_call(Call *c, u8 *stack, long shift) { u8 *top = top_of(stack, shift); ks_call(lib + label[entry], memcpy(top + 4096, c->state, c->len), c->count, top); }
static u8 *area_of(int k) { static u8 *s[SHOTS + 1]; if (!s[k]) s[k] = mmap(0, STACK, 3, MAP_PRIVATE | MAP_ANONYMOUS | MAP_POPULATE, -1, 0); return s[k]; }
static int right(int n, int which) { u8 *s = area_of(SHOTS), *out = top_of(s, 0) + 4096;
    if (!call->want) { place(-2, 0); for (Call *c = call; c < call + ncall; c++) run_call(c, s, 0), c->want = memcpy(malloc(c->out + 1), out, c->out); }
    if (!place(which, 0)) die("no room");
    for (Call *c = call; c < call + n && c < call + ncall; c++) if (run_call(c, s, 0), memcmp(out, c->want, c->out)) { puts("WRONG RESULT"); return 0; }
    return 1; }
static void verify(int n) { if (!right(n, -1)) exit(2); }
static int scaled; static u64 aperf(void) { u32 a, d; __asm__ volatile("lfence; .byte 0x0f, 0x01, 0xfd" : "=a"(a), "=d"(d) : "c"(1) : "cc"); return (u64)d << 32 | a; }
static sigjmp_buf back; static void trap(int sig) { siglongjmp(back, 1); }
static double once(Shot *s, int phase) {
    for (int i = 0; i < s->ndirty; i++) memcpy(s->stack + s->dirty[i], s->copy + s->dirty[i], 64);
    memcpy(ks_reg, s->reg, 17 * 8); ks_xsave = s->xsave; ks_entry = (u64)lib + stub + 32 - phase; ks_run();
    return (ks_t1 - ks_t0) & 0xffffffffffff; }
static void capture(void) {
    signal(SIGILL, trap);
    struct perf_event_attr a = {0}; a.size = sizeof a; a.config = PERF_COUNT_HW_CPU_CYCLES; a.exclude_kernel = a.exclude_hv = a.pinned = 1;
    int fd = syscall(SYS_perf_event_open, &a, 0, -1, -1, 0); struct perf_event_mmap_page *pg = fd < 0 ? MAP_FAILED : mmap(0, 4096, PROT_READ, MAP_SHARED, fd, 0);
    if (pg != MAP_FAILED && pg->cap_user_rdpmc && pg->index) ks_clock = 1, ks_counter = pg->index - 1;
    else if (!sigsetjmp(back, 1)) { __asm__ volatile(".byte 0x0f, 0x01, 0xfd" :: "c"(1) : "rax", "rdx", "cc"); u64 t = __rdtsc();
        for (int i = 0; i < 100; i++) __asm__ volatile(".byte 0x0f, 0x01, 0xfd" :: "c"(1) : "rax", "rdx", "cc");
        if (__rdtsc() - t < 20000) ks_clock = 2, ks_counter = 1; else scaled = 1; }      /* where a hypervisor steps in, it only gives the ratio of the clocks */
    signal(SIGILL, SIG_DFL); printf("clock: %s\n", (char *[]){"time-stamp counter", "counted cycles", "APERF", "time-stamp counter, scaled by APERF"}[scaled ? 3 : ks_clock]);
    for (int k = 0; k < SHOTS; k++) { Shot *s = &shot[k]; Call *c = &call[k & 1]; long shift = 64 * (rnd() % 64);
        s->stack = area_of(k); s->copy = malloc(STACK); s->xsave = memset(aligned_alloc(64, 1 << 14), 0, 1 << 14);
        place(-2, 0); run_call(c, s->stack, shift); u8 *top = top_of(s->stack, shift); __asm__ volatile("xsave64 (%0)" :: "r"(s->xsave), "a"(0xe7), "d"(0) : "memory");
        s->reg[7] = (u64)memcpy(top + 4096, c->state, c->len); s->reg[6] = c->count; s->reg[4] = (u64)top - 8; *(u64 *)(top - 8) = (u64)ks_exit; s->flags = 0x202; memcpy(s->copy, s->stack, STACK);
        place(-2, 1); once(s, 0);
        for (int o = 0; o < STACK; o += 64) if (memcmp(s->stack + o, s->copy + o, 64)) { if (s->ndirty == 4096) die("the call writes too much"); s->dirty[s->ndirty++] = o; } } }
static int less(const void *a, const void *b) { return *(double *)a < *(double *)b ? -1 : *(double *)a > *(double *)b; }
static int phase[64]; static int phases(void) { for (int i = 0; i < 64; i++) phase[i] = rnd() % 24; return 0; }
/* A chain of roots and 150 no-ops a turn: two turns overlap in a whole reorder buffer and not in half of one, so the time tells whether the core's other thread is awake. */
static __attribute__((noinline)) void window(u64 n) { double x = 1.2345e200, t; __asm__ volatile(".p2align 6; 1: movsd %2, %1; .rept 8; sqrtsd %1, %1; .endr; .rept 150; nop; .endr; dec %0; jnz 1b" : "+r"(n), "=&x"(t) : "m"(x)); }
static double alone, readings, dropped, waited;
static double rate = 1;                                      /* cycles a tick */
static double probe(void) { static int n; unsigned c; u64 a;      /* in cycles */
    if (!(n++ & 1023)) { rate = 0; for (int i = 0; i < 3; i++) { u64 k = 200, x = 0; a = __rdtscp(&c); __asm__ volatile("1: .rept 100; add %0, %1; .endr; dec %0; jnz 1b" : "+r"(k), "+r"(x)); rate = fmax(rate, 20000. / (__rdtscp(&c) - a - 30)); } }
    window(1); a = __rdtscp(&c); window(16); return (__rdtscp(&c) - a - 30) * rate; }
static double hot(int which) { double s = 0;                 /* heat of a call, in the unit of measure */
    for (Block *b = blocks; b < blocks + nb; b++) s += b->weight * heat(b, &b->c[which == -3 || which == b - blocks]);
    return ks_clock || scaled ? s : s / rate; }
static int shared(void) {
    if (!alone) { unsigned a, b, c, d; __cpuid(1, a, b, c, d); int family = (a >> 8 & 15) + (a >> 20 & 255), m = (a >> 4 & 15) | (a >> 12 & 0xf0); static double w[999];      /* known readings of a core alone */
        alone = getenv("KS_SHARED") ? 1e9 : getenv("KS_ALONE") ? atof(getenv("KS_ALONE")) : family == 6 ? m == 106 ? 1125 : m == 85 ? 1553 : m == 143 || m == 173 ? 915 : 0 : family == 26 ? 1290 : family == 25 ? m >= 16 ? 1210 : 1630 : 0;
        if (!alone) { for (int i = 0; i < 999; i++) { for (int k = 0; k < 99; k++) window(9); w[i] = probe(); } qsort(w, 999, sizeof *w, less); alone = w[99]; } }
    return probe() > 1.25 * alone; }
static double runs_of(int which, int runs); static int common = -1;      /* both sides of a duel run in the same phases */
static double measure(int which, int runs) { double t, begun;
    for (readings++;; dropped++) { if (shared()) { for (begun = now(); shared();) {} waited += now() - begun; } if ((t = runs_of(which, runs)) < 0 || !shared()) return t; } }
static double runs_of(int which, int runs) {                 /* the mean of the runs that were not disturbed; noise: their scatter */
    static double t[4096], s[4096]; if (!place(which, 1)) return -1;
    for (int i = 0; i < (O.runs > 8 ? 5 : 2); i++) once(&shot[i % SHOTS], i);
    int turn = common < 0 ? rnd() % 64 : common, n = 0; for (int i = 0; i < runs; i++) s[i] = t[i] = once(&shot[i % SHOTS], phase[(i + turn) % 64]);
    static double scale = 1; static u64 at[64][2]; static int m;      /* the ratio of the clocks over the last half millisecond: the median of three spans */
    if (scaled) { u64 *x = at[++m & 63]; x[0] = aperf(); x[1] = __rdtsc(); double r[3]; int k = m;
        for (int j = 0; j < 3; j++) { u64 *y = at[k & 63]; while (k > m - 63 && k > 1 && y[1] - at[k & 63][1] < 400000) k--; r[j] = y[1] == at[k & 63][1] ? scale : (y[0] - at[k & 63][0]) / (double)(y[1] - at[k & 63][1]); }
        scale = fmax(fmin(r[0], r[1]), fmin(fmax(r[0], r[1]), r[2])); if (m < 40) return runs_of(which, runs); }
    qsort(s, runs, sizeof *s, less); double sum = 0, squares = 0, limit = s[runs / 2] * (1 + 5 * noise);
    for (int i = 0; i < runs; i++) if (t[i] <= limit) sum += t[i], squares += t[i] * t[i], n++;
    sum /= n; noise += 0.002 * (sqrt(fmax(squares / n - sum * sum, 0) * n / (n - 1)) / sum - noise);
    return sum * scale; }
static double duel(int a, int b, int runs, int rounds) { double x = 0, y = 0; for (int r = 0; r < rounds; r++) { common = rnd() % 64; if (r & 1) x += measure(b, runs), y += measure(a, runs); else y += measure(a, runs), x += measure(b, runs); } common = -1; return x / y; }
static double race(int a, int b, int pairs) {      /* b over a, the median of pairs by turns */
    static double r[4096];
    for (int i = 0; i < pairs; i++) { double t[2]; phases(); for (int s = 0; s < 2; s++) { int v = s ^ (i & 1); t[v] = measure(v ? b : a, O.runs); } r[i] = t[1] / t[0]; }
    qsort(r, pairs, sizeof *r, less); return r[pairs / 2]; }
static double versus(int a, int b, int pairs) { for (Block *x = blocks; x < blocks + nb; x++) build(x, &x->g[a], &x->c[1]), build(x, &x->g[b], &x->c[0]), copy(x, 0, b); return race(-3, -1, pairs); }
