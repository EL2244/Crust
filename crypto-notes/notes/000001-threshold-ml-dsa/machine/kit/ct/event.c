/* The slow hash with places: compiled with -mgeneral-regs-only, since it runs between two instructions of the traced code. */
#include "ct.h"
#include "shared.h"
uint64_t ct_g, ct_s0, ct_s1, ct_val, ct_site, ct_vec[8] __attribute__((aligned(64)));
struct ct_shared *ct_out;
void ct_event(uint64_t site, uint64_t value) {
  struct ct_shared *o = ct_out;
  uint64_t g = (ct_g ^ value) * 0x9e3779b97f4a7c15ull; g = (g ^ g >> 29) + site; g = (g ^ g >> 32) * 0xd6e8feb86659fd93ull; ct_g = g;
  if (!o) return;
  uint64_t n = o->events++, k = site & (CT_SITES - 1), h = (o->site[k] ^ value) * 0x9e3779b97f4a7c15ull;
  o->site[k] = (h ^ h >> 31) + 1; o->name[k] = site;
  if (n >> CT_CHUNK == o->want) { o->log[n & ((1 << CT_CHUNK) - 1)][0] = site; o->log[n & ((1 << CT_CHUNK) - 1)][1] = value; }
  if ((n + 1) % (1 << CT_CHUNK) == 0 && n >> CT_CHUNK < CT_CHUNKS) o->chunk[n >> CT_CHUNK] = g;
}
#ifdef __x86_64__
__asm__(".text\n.globl ct_tramp\nct_tramp:\n pushfq\n push %rax\n push %rcx\n push %rdx\n push %rsi\n push %rdi\n push %r8\n push %r9\n"
        " push %r10\n push %r11\n push %rbp\n mov %rsp, %rbp\n and $-16, %rsp\n mov ct_site(%rip), %rdi\n mov ct_val(%rip), %rsi\n call ct_event\n"
        " mov %rbp, %rsp\n pop %rbp\n pop %r11\n pop %r10\n pop %r9\n pop %r8\n pop %rdi\n pop %rsi\n pop %rdx\n pop %rcx\n pop %rax\n popfq\n ret\n");
#endif
