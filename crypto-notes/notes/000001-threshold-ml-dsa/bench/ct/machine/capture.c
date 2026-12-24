/* capture CALLS OUT (x86-64): writes OUT/X.part for each procedure X that gets a secret. Each call in CALLS runs on the secrets of the nine
 * lives with a breakpoint on every procedure, which copies the arguments of its first use. Anything that differs among the lives is secret.
 * Among the calls that use a procedure, the one in which the most bytes differ counts; arrays of more than ROOM bytes in total do not. */
#define PAGES (1 << 20)
#include "adapter.c"
#include <signal.h>
#include <sys/mman.h>
#include <ucontext.h>
enum { PARTS = sizeof parts / sizeof *parts - 1 };
static struct seen { struct shape shape; u8 *life[LIVES], *tape; u64 differ, tape_len; } now[PARTS], best[PARTS];
static u8 first[PARTS];
static int life;
void ct_mark(void) {}

static void trap(int s, siginfo_t *info, void *context) {
    (void)s, (void)info;
    greg_t *r = ((ucontext_t *)context)->uc_mcontext.gregs;
    int k = 0;
    for (r[REG_RIP]--; part_at[k] != (void *)r[REG_RIP];) k++;
    *(u8 *)part_at[k] = first[k];
    const struct part *p = parts + k;
    const u64 *frame = (u64 *)r[REG_R15], *word = frame + 1 + p->scalars;
    const u8 *at[33];
    struct shape h = {8 * p->scalars, 8, {0}, {0}};
    for (int i = 0; i < p->arrays; i++) {
        at[i] = (u8 *)*word++, h.length[i] = p->array[i].size ? p->array[i].size : *word++;
        h.offset[i] = (u64)at[i] % 64, h.bytes += (h.length[i] * p->array[i].width + 7) & ~7ull;
    }
    if (h.bytes > ROOM) return;
    u8 *to = now[k].life[life] = calloc(h.bytes + 8, 1);
    memcpy(to, frame + 1, 8 * p->scalars), to += 8 * p->scalars;
    for (int i = 0; i < p->arrays; i++) memcpy(to, at[i], h.length[i] * p->array[i].width), to += (h.length[i] * p->array[i].width + 7) & ~7ull;
    if (life && (memcmp(h.length, now[k].shape.length, sizeof h.length) || tape != now[k].tape)) abort(); /* the path followed a secret */
    now[k].shape = h, now[k].tape = tape;
}
static void put(FILE *f, const u8 *p, u64 n) { fwrite(&n, 8, 1, f), fwrite(p, 1, n, f), fwrite("\0\0\0\0\0\0", 1, -n % 8, f); }
static void save(const char *path, const struct seen *b) {
    FILE *f = fopen(path, "wb");
    fwrite(&b->shape, sizeof b->shape, 1, f), put(f, b->tape, b->tape_len);
    for (int j = 0; j < LIVES; j++) put(f, b->life[j], b->shape.bytes);
    fclose(f);
}

int main(int argc, char **argv) {
    struct sigaction s = {.sa_sigaction = trap, .sa_flags = SA_SIGINFO};
    if (argc != 3 || !ct_open(argv[1]) || sigaction(SIGTRAP, &s, 0)) return 2;
    for (int k = 0; k < PARTS; k++) first[k] = *(u8 *)part_at[k], mprotect((void *)((u64)part_at[k] / PAGE * PAGE), PAGE, PROT_READ | PROT_WRITE | PROT_EXEC);
    for (const struct ct_op *op = ops; op < ops + lib.n_ops; op++) {
        const struct call *c = op->arg;
        u8 out[8];
        if (c->control) continue;
        load(op), memset(now, 0, sizeof now);
        for (life = 0; life < LIVES; life++) {
            for (int k = 0; k < PARTS; k++) *(u8 *)part_at[k] = 0xcc;
            run(op, out, c->life[life].p);
        }
        for (int k = 0; k < PARTS; k++) {
            *(u8 *)part_at[k] = first[k];
            for (u64 i = 0; now[k].life[0] && i < now[k].shape.bytes; i++) now[k].differ += now[k].life[0][i] != now[k].life[1][i];
            now[k].tape_len = tape - now[k].tape;
            if (now[k].differ > best[k].differ) best[k] = now[k];
        }
    }
    for (int k = 0; k < PARTS; k++) {
        struct call c = {.part = parts + k, .shape = best[k].shape};
        struct ct_op op = {.out_len = 8, .work_len = c.shape.bytes, .arg = &c};
        static u8 w[ROOM + 64], secret[ROOM + 64];
        u64 in[2] = {0}, got[1024];
        if (!best[k].differ) continue;
        snprintf(c.path, sizeof c.path, "%s/%s.part", argv[2], parts[k].name);
        save(c.path, best + k);
        u8 *end = 0;
        for (int i = 0; i < 1024; i++) { /* how far it reads the reveals, and whether other secrets give other outputs */
            in[0] = (u64)i << 8, prepare(&op, w, secret, (u8 *)in), run_part(&op, (u8 *)(got + i), w), end = tape;
            for (int j = 0; j < i; j++) if (got[j] == got[i]) best[k].shape.out_len = 1;
        }
        best[k].tape_len = end - c.tape, save(c.path, best + k);
    }
}
