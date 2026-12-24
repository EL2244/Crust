/* The proved binaries under tools/ct. The argument is a folder whose files are operations: X.call (record.py) a call of an entry,
 * X.part (capture.c) a call of a procedure inside one. A call gets the public inputs of the first life and secrets by class. Its
 * reveals are overwritten by those of the first life, so that it follows the same path regardless of its secrets, unless something else
 * leaks. An operation named control_X must differ: it is the call X with no overwriting, or the procedure X after a branch on its first
 * word. -DENTRIES="X(j_makee) ..." */
#define _GNU_SOURCE
#include <dirent.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/auxv.h>
#include "ct.h"
#include "moulin.h"
typedef uint8_t u8;
typedef uint64_t u64;
typedef struct { u8 *p; u64 n; } bytes;
#ifndef PAGES
#define PAGES 320 /* calls that touch more pages of the secret store are not timed */
#endif
enum { PAGE = 4096, LIVES = 9, MOST = 512, ROOM = 1 << 17 };
typedef void entry(const moulin_io *, moulin_work *, u8 *, u64, u8 *, u64, const u8 *, u64, const u8 *, u64, const u8 *, u64, const u8 *, u64);
#define X(e) {#e, moulin_##e},
static const struct { const char *name; entry *f; } entries[] = {ENTRIES};
static const struct part { const char *name; int scalars, arrays; struct { u64 width, size, written; } array[33]; } parts[] = {
#include "parts.h"
    {0}};
extern const void *const part_at[];
u64 enter(void *frame, const void *procedure);
/* The head of X.part.  Its secret is the scalars and then the arrays, each filled up to eight bytes. */
struct shape { u64 bytes, out_len, length[33], offset[33]; }; /* offset: the address modulo 64 */
static struct call {
    char path[512], name[64];
    struct { char entry[32]; u64 pub, sec, priv, coins, lives; } head;
    entry *f;
    bytes pub_pages, sec_pages, pub, inp, msg, life[LIVES];
    u8 *varies, *pub_store, *sec_store, *tape; /* varies: the bits in which the lives differ */
    int control;
    const struct part *part;
    struct shape shape;
} calls[MOST];
static struct ct_op ops[MOST];
static struct ct_lib lib = {CT_ABI, "moulin", 0, ops};
static moulin_work work __attribute__((aligned(64)));

static u8 *tape, folded[8];
static int recording, control;
static void fold(const u8 *p, u64 n) {
    u64 first = 0, last = 0, x;
    memcpy(&first, p, n < 8 ? n : 8), memcpy(&last, p + n - (n < 8 ? n : 8), n < 8 ? n : 8), memcpy(&x, folded, 8);
    x = (x << 29 | x >> 35) ^ first ^ (last << 14 | last >> 50), memcpy(folded, &x, 8);
}
static void reveal(void *c, u8 *p, u64 n) {
    (void)c;
    fold(p, n);
    if (recording) memcpy(tape, p, n);
    else if (!control) memcpy(p, tape, n);
    tape += n;
}
static void reveal32(void *c, uint32_t *p, u64 n) { reveal(c, (u8 *)p, 4 * n); }
static int commit(void *c, u8 *p, u64 n, const u8 *s, u64 m) { (void)c, (void)p, (void)n, (void)s, (void)m; return 1; }
static void reply(void *c, const u8 *o, u64 n, const u8 *s, u64 m) { (void)c, (void)o, (void)n, fold(s, m); }
static const moulin_io io = {0, commit, reveal, reply, reveal32};

static void steady(void) { /* as in moulin/caller/system.c; run.sh asks for SSBD */
#ifdef __x86_64__
    static const uint32_t sticky = 0x1fbf;
    __asm__ volatile("ldmxcsr %0\n lfence" ::"m"(sticky) : "memory");
#else
    static long dit = -1;
    if (dit < 0) dit = getauxval(AT_HWCAP) >> 24 & 1;
    if (dit) __asm__ volatile(".inst 0xd503415f\n dsb nsh\n isb" ::: "memory");
#endif
}
static const u8 *lay(u8 *store, bytes pages, const u8 *from) {
    for (u64 i = 0; i < pages.n / 8; i++, from += PAGE) memcpy(store + PAGE * ((u64 *)pages.p)[i], from, PAGE);
    return from;
}
static int run(const struct ct_op *op, u8 *out, const u8 *secret) {
    const struct call *c = op->arg;
    lay(c->pub_store, c->pub_pages, c->pub.p);
    const u8 *priv = lay(c->sec_store, c->sec_pages, secret);
    tape = c->tape, memset(folded, 0, 8), control = c->control;
    steady();
    ct_mark();
    c->f(&io, &work, c->pub_store, c->head.pub, c->sec_store, c->head.sec, c->inp.p, c->inp.n, c->msg.p, c->msg.n,
         priv, c->head.priv, priv + c->head.priv, c->head.coins);
    memcpy(out, folded, op->out_len);
    return 0;
}

static int run_part(const struct ct_op *op, u8 *out, const u8 *secret) {
    static u8 room[ROOM + 33 * 128] __attribute__((aligned(64)));
    const struct call *c = op->arg;
    const struct part *p = c->part;
    u64 *frame = (u64 *)&work, *word = frame + 1 + p->scalars;
    u8 *at[33], *free = room;
    frame[0] = (u64)&io, memcpy(frame + 1, secret, 8 * p->scalars), secret += 8 * p->scalars;
    for (int i = 0; i < p->arrays; i++) {
        u64 n = c->shape.length[i] * p->array[i].width;
        at[i] = memcpy(free + c->shape.offset[i], secret, n), *word++ = (u64)at[i];
        if (!p->array[i].size) *word++ = c->shape.length[i];
        secret += (n + 7) & ~7ull, free += (n + 127) & ~63ull;
    }
    tape = c->tape, memset(folded, 0, 8), control = 0;
    steady();
    ct_mark();
    if (c->control && !*(volatile uint32_t *)at[0]) __asm__ volatile("nop; nop; nop");
    u64 result = enter(frame, part_at[p - parts]);
    fold((u8 *)&result, 8);
    for (int i = 0; i < p->arrays; i++)
        if (p->array[i].written) fold(at[i], c->shape.length[i] * p->array[i].width < 16 ? 0 : 16);
    memcpy(out, folded, op->out_len);
    return 0;
}

static bytes next(FILE *f) {
    bytes x;
    if (fread(&x.n, 8, 1, f) != 1) abort();
    x.p = aligned_alloc(64, x.n / 64 * 64 + 64);
    if (fread(x.p, 8, (x.n + 7) / 8, f) != (x.n + 7) / 8) abort();
    return x;
}
static void load(const struct ct_op *op) {
    struct call *c = (struct call *)op->arg;
    FILE *f = fopen(c->path, "rb");
    u8 out[8];
    fseek(f, c->part ? sizeof c->shape : sizeof c->head, SEEK_SET);
    if (c->part) c->tape = next(f).p;
    else c->pub_pages = next(f), c->sec_pages = next(f), c->pub = next(f), c->inp = next(f), c->msg = next(f);
    c->varies = calloc(op->work_len + 8, 1);
    for (int k = 0; k < LIVES; k++) {
        c->life[k] = next(f);
        for (u64 i = 0; i < op->work_len; i++) c->varies[i] |= c->life[k].p[i] ^ c->life[0].p[i];
    }
    fclose(f);
    if (c->part) return;
    c->pub_store = aligned_alloc(PAGE, c->head.pub / PAGE * PAGE + PAGE), c->sec_store = aligned_alloc(PAGE, c->head.sec / PAGE * PAGE + PAGE);
    c->tape = malloc(16 << 20), recording = 1;
    run(op, out, c->life[0].p), recording = 0;
}

#define FITTING "Secret:random|own|other|low|high|sparse|equal" /* these keep the bits that do not vary; arguments of procedures may be public */
#define CLASSES FITTING "|zero|ones|bytes|pointer,seed:8"
/* In each array whose secret words lie below a modulus m of the programs and reach its upper half, these words become (m - 1) / by. */
static void residues(const struct call *c, u8 *w, u64 by) {
    static const u64 moduli[] = {3329, 8380417, 0x3cb0d0799};
    u64 at = 8 * c->part->scalars;
    for (int i = 0; i < c->part->arrays; i++) {
        u64 width = c->part->array[i].width, end = at + width * c->shape.length[i], most = 0;
        for (u64 j = at; j < end; j += width)
            for (int k = 0; k < LIVES; k++) {
                u64 x = 0, v = 0;
                memcpy(&x, c->life[k].p + j, width), memcpy(&v, c->varies + j, width);
                if (v && x > most) most = x;
            }
        for (int m = 0; m < 3; m++)
            for (u64 j = at, x = (moduli[m] - 1) / by; most < moduli[m] && most >= moduli[m] / 2 && j < end; j += width) {
                u64 v = 0;
                memcpy(&v, c->varies + j, width);
                if (v) memcpy(w + j, &x, width);
            }
        at = (end + 7) & ~7ull;
    }
}
static void prepare(const struct ct_op *op, u8 *w, u8 *secret, const u8 *in) {
    const struct call *c = op->arg;
    if (!c->tape) load(op);
    u64 s, one = 0;
    memcpy(&s, in + 1, 8);
    const u8 *other = c->life[1 + s % (LIVES - 1)].p;
    for (u64 i = 0; i < op->work_len; i += 8) {
        u64 own, v, r = s += 0x9e3779b97f4a7c15, x, n = op->work_len - i < 8 ? op->work_len - i : 8;
        r = (r ^ r >> 30) * 0xbf58476d1ce4e5b9, r = (r ^ r >> 27) * 0x94d049bb133111eb, r ^= r >> 31; /* splitmix64 */
        memcpy(&own, c->life[0].p + i, 8), memcpy(&v, c->varies + i, 8), one = i ? one : r;
        switch (c->part && in[0] > 6 ? 0 : in[0]) {
        case 0: x = own ^ (r & v); break;                                   /* random in the bits that vary among lives */
        case 1: x = own; break;                                             /* the secrets that fit the public inputs */
        case 2: memcpy(&x, other + i, 8); break;                            /* those of another life */
        case 3: x = own & ~v; break;                                        /* the bits that vary are zero */
        case 4: x = own | v; break;                                         /* or one */
        case 5: x = (own & ~v) | (r * r >> 60 ? 0 : r & v); break;          /* or zero in 15 of 16 words */
        case 6: x = (own & ~v) | (one & v); break;                          /* or the same in all words */
        case 7: x = 0; break;
        case 8: x = ~0ull; break;
        case 9: x = r; break;
        default: x = (uintptr_t)work.bytes + (r % sizeof work & ~7ull);     /* addresses in the workspace */
        }
        memcpy(w + i, &x, n);
    }
    if (c->part && in[0] > 6) residues(c, w, in[0] - 6);
    memset(secret, 1, op->work_len);
}

/* Calls that reveal nothing but verdicts: the tools must not expect other outputs for other secrets. */
static int few_bits(const char *name) {
    static const char *const list[] = {"sign3", "assist3", "join1", "join7", "batch20", "c_frame", "control_sign2", "control_c_place"};
    for (size_t i = 0; i < sizeof list / sizeof *list; i++)
        if (!strcmp(name, list[i])) return 1;
    return 0;
}
static int is_call(const struct dirent *e) { return strstr(e->d_name, ".call") || strstr(e->d_name, ".part"); }
const struct ct_lib *ct_open(const char *folder) {
    struct dirent **list;
    int n = scandir(folder, &list, is_call, versionsort);
    for (int i = 0; i < n && lib.n_ops + 2 <= MOST; i++)
        for (int control = 0; control <= !!strstr(" sign2.call c_place.call kem_add.part ", list[i]->d_name); control++) {
            struct call *c = calls + lib.n_ops;
            u64 pages[2];
            snprintf(c->path, sizeof c->path, "%s/%s", folder, list[i]->d_name);
            snprintf(c->name, sizeof c->name, "%s%.*s", control ? "control_" : "", (int)strcspn(list[i]->d_name, "."), list[i]->d_name);
            FILE *f = fopen(c->path, "rb");
            if (strstr(c->path, ".part")) {
                if (fread(&c->shape, sizeof c->shape, 1, f) != 1) abort();
                fclose(f);
                for (c->part = parts; strcmp(c->part->name, c->name + 8 * control);) c->part++;
                c->control = control;
                ops[lib.n_ops++] = (struct ct_op){PROGRAM, c->name, FITTING "|last|middle,seed:8", c->shape.out_len, 0, c->shape.bytes, prepare, run_part, c, 0};
                continue;
            }
            if (fread(&c->head, sizeof c->head, 1, f) != 1 || fread(pages, 8, 1, f) != 1 || fseek(f, pages[0], SEEK_CUR) || fread(pages + 1, 8, 1, f) != 1) abort();
            fclose(f);
            for (size_t k = 0; k < sizeof entries / sizeof *entries; k++)
                if (!strcmp(entries[k].name, c->head.entry)) c->f = entries[k].f;
            if (pages[1] / 8 > PAGES) continue;
            c->control = control;
            ops[lib.n_ops++] = (struct ct_op){PROGRAM, c->name, CLASSES, few_bits(c->name) ? 1 : 8, 0, pages[1] / 8 * PAGE + c->head.priv + c->head.coins, prepare, run, c, 0};
        }
    return lib.n_ops ? &lib : NULL;
}
