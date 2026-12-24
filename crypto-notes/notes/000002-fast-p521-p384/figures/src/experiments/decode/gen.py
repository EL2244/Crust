#!/usr/bin/env python3
"""Writes decode.S and decode.h: loops whose bodies repeat three independent vector instructions (6, 6 and 8 bytes) up to a given size."""
SIZES = [1,2,3,3.5,4,4.5,5,5.5,6,6.5,7,7.5,8,8.5,9,10,11,11.5,12,12.5,13,14,16,18,20,24,28,30,32,34,36,40,48,64]
S = [".text"]; H = ["static const struct { void (*f)(long, void *); int bits, triples; } loops[] = {"]; D = []
for bits, r in ((128, "xmm"), (256, "ymm"), (512, "zmm")):
    for kb in SIZES:
        n = int(kb * 1024 / 20); name = f"loop_{bits}_{n}"
        S += [".p2align 6", f".globl {name}", f"{name}:", "push %r12", "mov %rsi, %r12", "lfence", "nop", "nop", "nop", "nop", ".p2align 6", "1:"]
        for i in range(n):
            S += [f"vpmuludq %{r}16, %{r}17, %{r}{18 + (2*i) % 8}", f"vpmuludq %{r}17, %{r}16, %{r}{18 + (2*i+1) % 8}",
                  f"vpaddq {bits//8 * (1 + i % 8)}(%r12), %{r}16, %{r}{26 + i % 4}"]
        S += ["dec %rdi", "jnz 1b", "vzeroupper", "pop %r12", "ret"]
        D.append(f"void {name}(long, void *);"); H.append(f"{{{name}, {bits}, {n}}},")
open("decode.S", "w").write("\n".join(S) + '\n.section .note.GNU-stack,"",@progbits\n')
open("decode.h", "w").write("\n".join(D + H + ["};"]) + "\n")
