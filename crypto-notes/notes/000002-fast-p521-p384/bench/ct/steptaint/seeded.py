#!/usr/bin/env python3
"""seeded.py BUILD: puts a leak into a copy of ../../../code/small or ../../../go, one at a time; steptaint has to report it."""
import os, re, shutil, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
HERE, BUILD = os.path.dirname(os.path.abspath(__file__)), os.path.abspath(sys.argv[1])
TOP = HERE + "/../../.."
NOP = '__asm__ volatile("nop")'
A, P = "515", "0"  # assembly, portable
x86 = lambda unit, r: [("branch", f"\n{unit}:\n", f"\n{unit}:\n\ttestb $2, {r if "(" in r or r[-1] == "b" else f"({r})"} /* {unit} */\n\tje 97f\n\tnop\n97:\n")]
SMALL = [  # report, old text, new text; file, builds, operation
    *((k, a, b, "c/curve.c", f"gcc:{A} clang:{P}", "384 ecdh ") for k, a, b in [("branch", "  SLOT_AT(m, T2)[4] = 1;", f"  SLOT_AT(m, T2)[4] = 1; if (SLOT_AT(m, T2)[3] >> 63) {NOP};")]),
    ("address", "  factor(m, k->seed);", "  factor(m, k->seed); __builtin_prefetch(m->w + (k->seed[31] & 7));", "c/curve.c", f"clang:{A}", "384 ecdh_peer"),
    ("branch", "    fastp_affine(f, points[0], points[1], over, 1);", "    if (blind) mul(f, over, over, scale);\n    fastp_affine(f, points[0], points[1], over, 1);", "c/comb.c", f"gcc:{A} gcc:{P}", "384 prepare"),
    ("branch", "  return digits;", f"  if (digits & 2) {NOP};\n  return digits;", "c/machine.c", f"gcc:{P} clang:{P}", "384 mul_base"),
    ("address", "  quad want =", "  __builtin_prefetch(t + index);\n  quad want =", "c/words.h", f"gcc:{P} clang:{P}", "384 ecdh_with"),
    ("branch", "public && all_zero", "all_zero", "c/modulus.c", f"gcc:{P} clang:{P}", "384 ecdsa_sign"),
    ("branch", "SLOT * T2..], seed);\n", "SLOT * T2..], seed);\n    if m.0[SLOT * T2 + 3] >> 63 != 0 { core::hint::black_box(&m.0[0]); }\n", "rust/src/curve.rs", f"rust:{A} rust:{P}", "384 ecdh "),
    ("branch", "public && differs", "differs", "rust/src/modulus.rs", f"rust:{P}", "384 ecdh_with"),
    ("address", "digit >> 1);", "digit >> 1);\n    core::hint::black_box(t[index as usize & 3]);", "rust/src/words.rs", f"rust:{P}", "521 ecdh_with"),
]
SMALL += [(*s, "asm/machine_x86_64.S", f"clang:{m} rust:{m}", "ecdh_with") for u, r, m in (
    ("Lreduce", "%rsi", 2), ("LSCAN384x_half", "%r13", 2), ("LSTEP521x", "%rsi", 2), ("Lavx2384scan_pass", "%rdx", 34), ("Lavx2521scan_pass", "%rdx", 34), ("Lavx2384step_loop", "%r11", 34),
    ("Lifma384scan4_block", "%rdx", 515), ("Lifma521scan4_block", "%rdx", 579), ("Lifma384step_loop", "%r11", 1539), ("Lifma521mul8_block", "%rsi", 163), ("Ldigits_four", "%rsi", 163)) for s in x86(u, r)]
SMALL += [(*s, "asm/machine_x86_64.S", f"gcc:{m} rust:{m}", o) for u, r, m, o in (  # ifma128, the routines, and the inversions that go with them
    ("Lifma128384scan_block", "%rdx", 16387, "384 ecdh_with"), ("Lfastp384_comb_end", "2464(%rsp)", 65539, "384 mul_base"), ("Lfastp521_comb_join", "2240(%rsp)", 74243, "521 mul_base"),
    ("Lfastp521_comb_zen5_join", "2304(%rsp)", 65699, "521 mul_base"), ("Ltimes384add", "128(%r10)", 66115, "384 ecdh "), ("Lfastp521_windows_point", "%rsi", 67075, "521 ecdh "),
    ("Lfastp384_base_adx_end", "224(%rsp)", 65538, "384 mul_base"), ("Lfastp384_times_adx_add", "368(%rsp)", 65826, "384 ecdh "), ("Lfastp521_times_adx_add", "12544(%rsp)", 65538, "521 ecdh "),
    ("Lfastp521avx2_times_tenth", "960(%rdi)", 65570, "521 ecdh "), ("Linvert52_pass", "%r8b", 66115, "521 ecdh "), ("Lpair384_pass", "%r8b", 65539, "384 ecdsa_sign"),
    ("Lpair4_pass", "%r8b", 66115, "521 ecdsa_sign"), ("Lpair8_pass", "%r8b", 65699, "521 ecdsa_sign")) for s in x86(u, r)]
SMALL += [("address", "\nLavx2521set:\n", "\nLavx2521set:\n\tmovq (%rsi), %rax\n\tprefetcht0 (%r14,%rax)\n", "asm/machine_x86_64.S", "gcc:34", "521 prepare"),
          ("branch", "\tje Linvert_group\n", "", "asm/machine_x86_64.S", "gcc:34", "384 ecdsa_sign")]
V = "ifma"
GO = [("branch", "\tx.setLimbs(&k.x)\n\tclearRegisters()\n", "\tx.setLimbs(&k.x)\n\tclearRegisters()\n\tif x[1]&2 != 0 {\n\t\tleak(&x[0])\n\t}\n", "ecdh.go", V, "384 ecdh_with|521 mul_base"),
      ("address", "\t\tvar nonce words\n", "\t\tvar nonce words\n\t\tsink += uint64(f.block[random[3]])\n", "ecdsa.go", V, " sign "),
      ("branch", "\t\tsignature, err = k.signWith", "\t\tif nonce[2]&4 != 0 {\n\t\t\tleak(&nonce[0])\n\t\t}\n\t\tsignature, err = k.signWith", "ecdsa.go", V, " sign "),
      ("shift count", "\t\tsignature, err = k.signWith", "\t\tsink += nonce[1] << (nonce[2] & 63)\n\t\tsignature, err = k.signWith", "ecdsa.go", V, " sign "),
      ("branch", "\tt0, c := bits.Sub64(z[0]&^mask, z[0]&mask, 0)\n", "\tif mask != 0 {\n\t\tleak(&z[0])\n\t}\n\tt0, c := bits.Sub64(z[0]&^mask, z[0]&mask, 0)\n", "p384.go", "go", "384 (sign|ecdh_with) "),
      ("address", "\tf.clear()\n", "\tsink += uint64(f.block[byte(x[1])])\n\tf.clear()\n", "ecdh.go", V, "384 ecdh_with|521 sign "),
      ("copy left", "\tx.setLimbs(&k.x)\n\tclearRegisters()\n", "\tx.setLimbs(&k.x)\n\tclearRegisters()\n\tkept = x\n", "ecdh.go", V, "384 ecdh_with")]
test = lambda r: f"\tTESTB $2, ({r})\n\tJEQ 2(PC)\n\tBYTE $0x90\n"
GO += [("branch", old, old + test(r), name, lib, "384 ecdh_with|521 ecdh_with") for old, r, name, lib in (
    (" (DX), K7, X0\n", "DX", "ifma_amd64.s", "ifma"), ("\tVBROADCASTI128 (DX), Y14\n", "DX", "avx2_amd64.s", "avx2"),
    ("\nsecret:\n", "R8", "ifma_amd64.s", "ifma"))]
run = lambda *c: subprocess.run(c, capture_output=True, text=True).stdout


def seed(n, part, report, old, new, name, builds, only):
    lines = []
    top, out = f"{BUILD}/seeded/{n}", f"{BUILD}/seeded/{n}/build"
    shutil.rmtree(top, ignore_errors=True), shutil.copytree(f"{TOP}/{part}", f"{top}/{part}"), os.makedirs(top + "/code", exist_ok=True)
    text = open(f"{top}/{part}/{name}").read()
    assert text.count(old) >= 1, old
    open(f"{top}/{part}/{name}", "w").write(text.replace(old, new, 1))
    if part == "go": open(top + "/go/leak.go", "w").write("package fastp\n\nvar sink uint64\nvar kept words\n\n//go:noinline\nfunc leak(p *uint64) { sink = *p }\n")
    for build in builds.split():
        cc, _, cpu = build.partition(":")
        target = "go" if part == "go" else "step"
        subprocess.run(["make", "-s", "-C", HERE + "/..", f"OUT={out}", f"GO={top}/go", f"SMALL={top}/code/small", "CC=" + ("gcc" if cc == "rust" or not cpu else cc), target], check=True, capture_output=True)
        found = (run(sys.executable, HERE + "/gostep.py", out, cc, "--only", only, "--tool", BUILD + "/steptaint") if part == "go" else
                 run(sys.executable, HERE + "/steptaint.py", f"{out}/step_{cc}.so:{cpu}", "--build", BUILD, "--only", only, "--discloses", r"\[3 times;.*result\.rs"))
        hit = re.search(f"^     {report}: ", found, re.M)
        lines.append(" ".join(("caught" if hit else "MISSED", report, name, build, "|", new.replace(old, "").strip().split("\n")[0][:70] if old in new else new or "without " + old.strip())))
    shutil.rmtree(top)
    return lines


missed, jobs = 0, [(part, *s) for part, seeds in (("code/small", SMALL), ("go", GO)) for s in seeds]
with ThreadPoolExecutor(int(os.environ.get("WORKERS", 4))) as pool:
    for lines in pool.map(lambda x: seed(x[0], *x[1]), enumerate(jobs)):
        missed += sum(l.startswith("MISSED") for l in lines)
        print(*lines, sep="\n", flush=True)
print(missed, "missed")
sys.exit(missed != 0)
