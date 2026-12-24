"""parts.py PROGRAM x64|a64 OUT: writes OUT/parts.h, the arguments of each procedure of the binary, and OUT/parts.s, the binary
with a table of its procedures and a function enter(frame, procedure). A frame holds the callbacks, the scalars, and for each
array its address and, if the size is open, its length. Procedures take it in r15 or x28 and keep no register."""
import json, os, re, sys
program, arch, out = sys.argv[1:]
M = os.path.dirname(os.path.abspath(__file__)) + f"/../../../machine/{program}/moulin"
image = f"{M}/binary/gen/{arch}/image.s"
labels = set(re.findall(r"^m_(\w+):", open(image).read(), re.M))
parts = [p for p in json.load(open(M + "/gen/manifest.json"))["procs"] if p["name"] in labels]
row = lambda a: "{%d, %d, %d}" % (a["bits"] // 8, a["size"] or 0, a["written"])
with open(out + "/parts.h", "w") as f:
    for p in parts:
        print('{"%s", %d, %d, {%s}},' % (p["name"], len(p["scalars"]), len(p["arrays"]), ", ".join(map(row, p["arrays"])) or "{0}"), file=f)
kept = ["rbx", "rbp", "r12", "r13", "r14", "r15"]
pairs = list(enumerate(["x19, x20", "x21, x22", "x23, x24", "x25, x26", "x27, x28", "d8, d9", "d10, d11", "d12, d13", "d14, d15"], 1))
enter = ([f"push %{r}" for r in kept] + ["mov %rdi, %r15", "call *%rsi"] + [f"pop %{r}" for r in kept[::-1]] if arch == "x64" else
         ["stp x29, x30, [sp, #-160]!"] + [f"stp {p}, [sp, #{16 * i}]" for i, p in pairs] + ["mov x28, x0", "blr x1"]
         + [f"ldp {p}, [sp, #{16 * i}]" for i, p in pairs] + ["ldp x29, x30, [sp], #160"])
print(f'.include "{image}"', ".text", ".globl enter, part_at", "enter:", *enter, "ret", '.section .data.rel.ro,"aw"', ".balign 8", "part_at:",
      *[".quad m_" + p["name"] for p in parts], sep="\n", file=open(out + "/parts.s", "w"))
