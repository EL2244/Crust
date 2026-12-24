#!/usr/bin/env python3
"""ports.py x86_64|aarch64 > ports.c: loops of independent instructions, alone and mixed, as operations for solo.

An operation runs each instruction of its mix 56,000 times. A mix that takes the sum of the times of its
parts shares their ports, and one that takes the largest of them does not. On x86-64 the vectors have 512 bits.
"""
import sys

X86 = {
    "aes": "vaesenc %zmm31, %zmm{0}, %zmm{0}",
    "dpwssd": "vpdpwssd %zmm31, %zmm30, %zmm{0}",
    "maddwd": "vpmaddwd %zmm31, %zmm30, %zmm{0}",
    "mullw": "vpmullw %zmm31, %zmm30, %zmm{0}",
    "add": "vpaddw %zmm31, %zmm{0}, %zmm{0}",
    "xor": "vpxorq %zmm31, %zmm{0}, %zmm{0}",
    "unpack": "vpunpcklwd %zmm31, %zmm30, %zmm{0}",
    "ternlog": "vpternlogq $0x96, %zmm31, %zmm30, %zmm{0}",
    "rol": "vprolq $3, %zmm30, %zmm{0}",
}
# {0} is one of v2 to v29, and {1} one of x3 to x16. aes is the pair that the cores fuse. chain-ror waits for itself.
ARM = {
    "aes": "aese v{0}.16b, v0.16b\\naesmc v{0}.16b, v{0}.16b",
    "mla": "mla v{0}.8h, v0.8h, v1.h[1]",
    "sdot": "sdot v{0}.4s, v0.16b, v1.4b[1]",
    "eor": "eor v{0}.16b, v{0}.16b, v1.16b",
    "shl": "shl v{0}.2d, v0.2d, #3",
    "sri": "sri v{0}.2d, v0.2d, #61",
    "xar": "xar v{0}.2d, v0.2d, v1.2d, #3",
    "bcax": "bcax v{0}.16b, v0.16b, v1.16b, v30.16b",
    "eor3": "eor3 v{0}.16b, v0.16b, v1.16b, v30.16b",
    "rax1": "rax1 v{0}.2d, v0.2d, v1.2d",
    "eor-ror": "eor x{1}, x1, x2, ror #13",
    "bic-ror": "bic x{1}, x1, x2, ror #13",
    "eor-x": "eor x{1}, x1, x2",
    "chain-ror": "eor x3, x1, x3, ror #13",
}
SHA3 = {"xar", "bcax", "eor3", "rax1"}

if sys.argv[1:] not in (["x86_64"], ["aarch64"]):
    sys.exit("ports.py x86_64|aarch64")
if sys.argv[1] == "x86_64":
    OPS, FIRST = X86, 0
    MIXES = [[name] for name in OPS] + [["aes", name] for name in OPS if name != "aes"]
    MIXES += [["dpwssd", "add"], ["aes", "dpwssd", "add"], ["aes", "dpwssd", "add", "add"], ["ternlog", "rol"]]
    ENTER, LEAVE = ["mov $2000, %ecx"], ["dec %ecx", "jnz 1b", "vzeroupper", "ret"]
    RUNS = '__builtin_cpu_supports("avx512vnni") && __builtin_cpu_supports("vaes")'
else:
    OPS, FIRST = ARM, 2
    MIXES = [[name] for name in OPS] + [["aes", name] for name in ("mla", "sdot", "eor")]
    MIXES += [["mla", "eor"], ["shl", "eor"], ["xar", "bcax"], ["xar", "eor"], ["xar", "shl"], ["xar", "eor", "eor", "eor"]]
    MIXES += [["eor", "eor-ror"], ["aes", "mla", "eor-ror"]]
    KEPT = [f"d{r}, d{r + 1}, [sp, #{8 * r - 64}]" for r in range(8, 16, 2)]
    ENTER = [".arch armv8.2-a+aes+dotprod+sha3", "sub sp, sp, #64", *(f"stp {k}" for k in KEPT), "mov x0, #2000"]
    LEAVE = ["subs x0, x0, #1", "b.ne 1b", *(f"ldp {k}" for k in KEPT), "add sp, sp, #64", "ret"]
    RUNS = "!ALL[i].sha3 || getauxval(AT_HWCAP) & HWCAP_SHA3"
    print("#include <sys/auxv.h>")

for i, mix in enumerate(MIXES):
    share = 28 // len(mix)
    body = [OPS[name].format(FIRST + q * share + r % share, 3 + r % 14) for r in range(28) for q, name in enumerate(mix)]
    text = "\\n".join([".pushsection .text", ".balign 64", f"mix{i}:", *ENTER, "1:", *body, *LEAVE, ".popsection"])
    print(f'__attribute__((visibility("hidden"))) void mix{i}(void);\n__asm__("{text}");')
print("static const struct op { const char *name; void (*run)(void); int sha3; } ALL[] = {")
print(*(f'    {{"{"+".join(mix)}", mix{i}, {int(bool(SHA3 & set(mix)))}}},' for i, mix in enumerate(MIXES)), "};", sep="\n")
print(f"""static const struct op *chosen[sizeof ALL / sizeof *ALL];
static int count;
void kb_setup(void) {{
    for (unsigned i = 0; i < sizeof ALL / sizeof *ALL; i++)
        if ({RUNS}) chosen[count++] = ALL + i;
}}
int kb_n(void) {{ return count; }}
const char *kb_name(int i) {{ return chosen[i]->name; }}
void kb_op(int i) {{ chosen[i]->run(); }}""")
