/* stores.c: the low byte of every word that an operation stores on its stack or in its work area, input by input.
 *
 *   stores ADAPTER[:ARG] CURVE OP IN OUT
 *
 * IN holds the inputs of the records one after another (u32 records, u32 length first).  The operation is
 * single-stepped with the trap flag.  A first pass over three records finds the places (step, word).
 * OUT: u64 places; per place u64 address of the instruction in its file and u32 step, u32 bytes below the
 * caller's stack pointer; then one byte per place and record.  follow.py joins this with the times.
 * AREA=OFFSET,BYTES (in the adapter's file) adds the words stored there (bytes below: 2^29 + offset in the area).  x86-64 only. */
#define _GNU_SOURCE
#include <alloca.h>
#include <signal.h>
#include <ucontext.h>
#include "load.h"

void ct_mark(void) {}

#define SPAN (1 << 17)
#define MOST (1 << 23)
static struct place { uint64_t ip; uint32_t step, below; } *places, *found;
static uint64_t n_places, n_found, at, step, top, low, previous, before[SPAN / 8];
static uint8_t *bytes;
static volatile int on, finding;
static uint64_t *area, *area_before, area_words;

static void trap(int s, siginfo_t *i, void *p) {
    (void)s, (void)i;
    greg_t *g = ((ucontext_t *)p)->uc_mcontext.gregs;
    if (!on) {
        g[REG_EFL] &= ~0x100;
        return;
    }
    if (finding) { /* the live part of the stack, and the lines just below it */
        uint64_t from = (g[REG_RSP] - 256) & ~63ul, *m = (uint64_t *)(top - SPAN);
        if (from < low) low = from;
        size_t first = (low - (top - SPAN)) / 8;
        if (memcmp(before + first, m + first, SPAN - 8 * first))
            for (size_t w = first; w < SPAN / 8; w++)
                if (before[w] != m[w] && n_found < MOST) before[w] = m[w], found[n_found++] = (struct place){previous, step, SPAN - 8 * w};
        if (memcmp(area_before, area, 8 * area_words))
            for (size_t w = 0; w < area_words; w++)
                if (area_before[w] != area[w] && n_found < MOST) area_before[w] = area[w], found[n_found++] = (struct place){previous, step, 1u << 29 | 8 * w};
    } else {
        for (; at < n_places && places[at].step == step; at++)
            bytes[at] = places[at].below >> 29 ? (uint8_t)area[places[at].below % (1 << 29) / 8] : *(uint8_t *)(top - places[at].below);
    }
    previous = g[REG_RIP], step++;
}
static int order(const void *a, const void *b) {
    const struct place *x = a, *y = b;
    return x->step != y->step ? (x->step > y->step) - (x->step < y->step) : (x->below > y->below) - (x->below < y->below);
}

int main(int argc, char **argv) {
    if (argc != 6) return 2;
    const struct ct_op *op = find(load(argv[1]), argv[2], argv[3]);
    static uint8_t alt[1 << 16], in[4096] __attribute__((aligned(64))), out[4096] __attribute__((aligned(64)));
    volatile uint8_t *pad = alloca(16 + ((uintptr_t)__builtin_frame_address(0) & 4095)); /* the same place in a page in every run */
    *pad = 0;
    sigaltstack(&(stack_t){.ss_sp = alt, .ss_size = sizeof alt}, 0);
    sigaction(SIGTRAP, &(struct sigaction){.sa_sigaction = trap, .sa_flags = SA_SIGINFO | SA_ONSTACK}, 0);
    uint32_t head[2];
    FILE *fi = fopen(argv[4], "rb"), *fo = fopen(argv[5], "wb");
    if (op->prepare || !fi || fread(head, 4, 2, fi) != 2) return 2;
    found = malloc(MOST * sizeof *found);
    Dl_info d;
    dladdr((void *)op->run, &d);
    char *end, *given = getenv("AREA");
    if (given) area = (uint64_t *)((char *)d.dli_fbase + strtoull(given, &end, 0)), area_words = strtoull(end + 1, 0, 0) / 8;
    area_before = malloc(8 * area_words + 8);
    for (finding = 1; finding >= 0; finding--) {
        fseek(fi, 8, SEEK_SET);
        for (uint32_t r = 0; r < (finding ? 3 : head[0]) && fread(in, head[1], 1, fi) == 1; r++) {
            op->run(op, out, in);
            __asm__ volatile("mov %%rsp, %0" : "=r"(top));
            top &= ~7ul, low = top - 512, at = step = 0;
            memcpy(before, (void *)(top - SPAN), SPAN);
            memcpy(area_before, area, 8 * area_words);
            on = 1;
            __asm__ volatile("pushfq; orq $0x100, (%%rsp); popfq" ::: "memory", "cc");
            op->run(op, out, in);
            on = 0;
            if (!finding) fwrite(bytes, 1, n_places, fo);
        }
        if (finding) {
            qsort(found, n_found, sizeof *found, order);
            places = found;
            for (uint64_t i = 0; i < n_found; i++)
                if (!n_places || order(&found[i], &places[n_places - 1])) places[n_places] = found[i], places[n_places++].ip -= (uint64_t)d.dli_fbase;
            bytes = malloc(n_places);
            fwrite(&n_places, 8, 1, fo), fwrite(places, sizeof *places, n_places, fo);
        }
    }
    return fclose(fo) != 0;
}
