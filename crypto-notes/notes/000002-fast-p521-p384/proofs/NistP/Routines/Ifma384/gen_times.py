#!/usr/bin/env python3
"""gen_times.py [K0..]: stage files and Lean files for fastp384_times (gen/times384.go), for these values of k0; all use the stages of 0.  Needs symx and stagex.  Not trusted."""
import json, os, subprocess, sys
HERE = os.path.dirname(os.path.realpath(__file__)); sys.path.insert(0, HERE + "/..")
import lanes
FILE, TOP = "fastp384_times", "Lfastp384_times"
T = lanes.Text(os.path.join(HERE, FILE + ".S"))
BYTES, LIFT, ROW = "const k2 0xf0f0f0f0f0f0f0f0", 1 << 38, (1 << 48) + (1 << 44)
stage = lambda doc, name, label, *l: lanes.stage(doc, name, label, "p384", "opt given", "opt lowAtomise 100000", *l)
span = dict(X=(LIFT, 2 * ROW), N=(LIFT, ROW), Z=(LIFT, ROW), f2=(0, 4 * ROW), f3=(0, ROW), f1=(LIFT, ROW), g1=(0, 4 * ROW))
def row(way, name, base, at, r): return "%s %s r48 %s : %d..%dx8" % (way, name, " ".join("[%s%+d]" % (base, at + 32 * (j % 2) + 8 * (j // 2)) for j in range(8)), *r)
def held(way, name, v, r): return "%s %s r48 %s : %d..%dx8" % (way, name, " ".join("v%d.%d" % (v + j % 2, j // 2) for j in range(8)), *r)
def state(way, names="X N Z f1 f2 f3 g1 M"):      # N lies in registers and, as M, in memory
    o, l = "'" * (way == "out"), []
    for n in names.split():
        if n in ("N", "f1", "g1"): l.append(held(way, n + o, dict(N=0, f1=2, g1=4)[n], span[n]))
        else: l.append(row(way, n + o, "r9", 64 * dict(X=0, M=1, Z=2, f2=3, f3=4)[n], span["N" if n == "M" else n]))
    if "g1" in names: l.append("%s cong p384 : g1%s - 2^192 f1%s" % (way, o, o))
    if "M" in names: l.append("%s cong p384 : M%s - N%s" % (way, o, o))
    return l

def stages(P, k):
    out, same = lanes.steps(P, T, "p384", [BYTES])
    for i, l in enumerate(out):
        if l == "  mod p384": out[i] += "\n  opt given\n  opt lowAtomise 100000" + ("" if "sums" in out[i - 1] else "\n  stop " + T.upto(out[i - 1].split()[2], "testl %ebp"))      # the fence stays outside
    PACED = "const rbp %d" % (k & 1)
    fresh, high = "0..%dx8" % (9 << 45), "%d..%dx8" % (19 << 45, 42 << 45)
    plane = lambda way, o: ["%s %s%s r48 [r9+%d]x8:32 : %s" % (way, n, o, 8 * i, high if n == "H" else fresh) for i, n in enumerate(["s", "eta", "t", "H"])]
    loop = "Lu_times384plane_free0"
    out += stage("A doubling in the slope plane.", "plane", loop, "stop " + T.upto(loop, "decl"), PACED, BYTES, "ptr r9 B0 0", "ptr r14 B1 0",
                 "ptr rax Lu_wide " + T.find("Lu_times384plane", r"leaq Lu_wide\+(\d+)")[1], *["const k%d %d" % x for x in ((1, 0x44), (3, 0x77), (4, 0x33), (5, 0xdd), (6, 0xee), (7, 0x22))],
                 *plane("in", ""), *plane("out", "'"), "w = H - s", "e = w - t", "G = s e", "ww = w^2", "F = G - ww", "ee = e^2", "tt = t^2", "s' = ee G", "t' = F^2", "H' = tt F", "eta' = eta F")
    line = [BYTES, "const k3 0x11", "const k4 0x33", "const k5 0x66", "ptr r9 B0 0", "ptr r14 B1 0"]
    loop = "Lu_times384double_free0"
    out += stage("From the state of A to that of -2A.", "double", loop, "stop " + T.upto(loop, "decl"), PACED, *line, *state("in"), *state("out"),
                 "L = f1 f2 + f3 N", "g = N^2", "Z' = N Z", "A = L^2", "b = g X", "f1' = A - 3 b", "X' = A - 2 b", "N' = 2 L f1' + g^2", "f2' = f1'", "f3' = L", "g1' = 2^192 f1'", "M' = N'")
    out += stage("From the state of A and the point T to that of -(A + T).", "add", "Lu_times384add_free0", PACED, *line, *state("in", "X N Z"),
                 row("in", "x", "r9", 640, (0, 9 << 45)), row("in", "n", "r9", 704, (0, 9 << 45)), *state("out"),
                 "ZZ = Z^2", "t = n Z", "H = x ZZ - X", "f3' = t ZZ - N", "I = 4 H^2", "J = H I", "V = X I", "rr = f3'^2", "f1' = rr - 3 V - J", "X' = rr - 2 V - J",
                 "N' = 2 (f3' f1' + N J)", "Z' = 2 H Z", "f2' = f1' - J", "g1' = 2^192 f1'", "M' = N'")
    at = T.find(TOP, r"vmovdqu64 %ymm0, (\d+)\(%rsp\)")[1]
    out += stage("The point in limbs.", "load", T.upto(TOP, r"movl \$0x11, %eax"), "stop " + T.upto(TOP, r"vpbroadcastq \(%rsi\)"), *["in %s r64 [rdx+%d]x6" % (c, 48 * i) for i, c in enumerate("xyz")],
                 *["out r%d r48 [rsp+%d]x8:32 : 0..%dx8" % (j, int(at) + 8 * j, 2**49 - 2) for j in range(4)], "r0 = x", "r1 = 2 y", "r2 = z", "r3 = 2 y")
    chain, column = TOP + "_chain", TOP + "_column"
    u = int(T.find(chain, r"vmovdqu (\d+)\(%rsp\)")[1]); other = lambda n, a: ["in %s_%d word [rsp+%d]x8:32" % (n, i, a + 8 * i) for i in (1, 2, 3)]
    out += stage("The state of the top column.", "start", T.upto(chain, "vmov"), "stop " + T.upto(chain, r"movl .*(?<!%eax)$"), *line[:5], "ptr r10 B2 0", "ptr rsp B3 0", "in u r48 [rsp+%d]x8:32 : %s" % (u, fresh), *other("u", u),
                 row("in", "x", "r10", 0, (0, 9 << 45)), row("in", "n", "r10", 64, (0, 9 << 45)), *state("out"), "X' = x", "N' = n", "Z' = 1", "f1' = x - u", "f2' = 3 (x + u)", "f3' = 0", "g1' = 2^192 f1'", "M' = N'")
    z = min(int(m[1]) for l in T.l[T.l.index(column + ":"):T.l.index("Lu_times384plane:")] for m in [lanes.re.search(r" (\d{4,})\(%rsp\)", l)] if m and int(m[1]) >= 8832)      # the scale of the columns, in a slot
    out += stage("The result in six words a coordinate.", "finish", T.upto(column, r"movl \$1, %ebx", 2), "stop " + T.upto(column, "movq %r13, %rsp"), *line[:4], "ptr r9 B0 768", "ptr rsp B3 0", "ptr r12 B2 0", "in f mask [rsp+96]",
                 *[row("in", n + s, "r9", 64 * i - 768 * (s == "m"), span[n]) for s in "mt" for i, n in enumerate("XNZ")], "in c r48 [rsp+%d]x8:32 : %s" % (z, fresh),
                 *["out %s r64 [r12+%d]x6" % (c, 48 * i) for i, c in enumerate("xyz")], "x = 4 sel(f, Xm, Xt)", "y = 4 sel(f, Nm, Nt)", "w = sel(f, Zm, Zt)", "z = 2 w c")
    out += ["seg recode " + T.upto(TOP, r"vpbroadcastq \(%rsi\)"), "  stop " + T.upto(TOP, "leaq Lu_times384plane"), "  in [rsi]x6", "  out [rsp]x7 [rsp+64] [rsp+96]", "end"]
    words = lambda o: " ".join("[rsp+%d]" % (128 + 256 * (q // 16) + 64 * (q % 4) + o + 8 * (q // 4 % 4)) for q in range(96))
    first = T.upto(TOP + "_planes", r"vpbroadcastq 0\(%rsp\)")
    out += ["seg digits " + first, "  stop %s+%d" % (TOP + "_planes", int(first.split("+")[1]) + next(i for i, l in enumerate(T.l[T.l.index("  vpbroadcastq 0(%rsp), %ymm0"):]) if "leaq" in l)), "  in [rsp]x7 [rsp+64]", "  out %s %s" % (words(0), words(32)), "end"]
    same += [(n, n) for n in "plane double add load start finish recode digits".split()]
    out += lanes.entry(TOP, "out:144 in:48 in:144", k, same)
    return "\n".join(["file %s.S" % FILE, "fmt lanes 2^0 2^48 2^96 2^144 2^192 2^240 2^288 2^336"] + out) + "\n", same

TOPLEAN = """-- Generated by gen_times.py. Do not edit.
import NistP.Routines.Ifma384.TimesLink
import NistP.Routines.Ifma384.{n}Code
namespace NistP.Routines.Ifma384.{n}
open Isa Isa.Sym NistP.Word Isa.Word

theorem same : table = Times0.table := by {same}

/-- The call that the theorem speaks of. -/
theorem sig : code.core.sig.stack < 32768 ∧ code.core.sig = {{ code.core.sig with
    args := [⟨144, true⟩, ⟨48, false⟩, ⟨144, false⟩], «alias» := false, clears := false, mx := some 0x1fbf, k0 := some {k}, lost := [] }} := by decide +kernel

-- CERT fastp384_times whole correct,constant-time,safe,abi NistP.Routines.Ifma384.{n}.layer
/-- STATUS: with {k} in the mask register k0, MXCSR = 0x1fbf and a result apart from its inputs, fastp384_times touches only its buffers, its stack and constant data,
keeps the System V convention and runs in constant time. For 1 ≤ k < n and a finite point P of the curve in canonical Jacobian coordinates it writes Jacobian
coordinates of [k]P, six words each. It clears neither registers nor stack. -/
theorem layer : Layer prog "Lfastp384_times" code.core.sig false Shell.P384.CoreMulScaled :=
  have impl {{i f}} (h : table[i]? = some (some f)) : Impl calls i f := ⟨fun x => (implements i f h x).1, fun x => (implements i f h x).2.1⟩
  have top : code.core_2.fn = Times0.code.core_2.fn := Option.some.inj (Option.some.inj (congrArg (·[{last}]?) same))
  code.core.layer {impls} (pre {last} _ rfl) (top ▸ Shell.P384.coreScaled (Times0.correct (same ▸ implements)))

end NistP.Routines.Ifma384.{n}
"""
def link(same):
    own = same[:-2]; t = open(HERE + "/TimesLink.lean.in").read()
    for a, b in dict(STAGES=",\n   ".join("⟨%s.inp, %s.out, .call code.%s.id⟩" % (a, a, b) for a, b in own), CHAINS=", ".join(a + ".chain" for a, _ in own), N=str(len(own)),
                     MEET="".join("  | %d, h => cases h; exact e code.%s.id _ rfl (%sFlow.meets_chain (%s.refines F) rfl)\n" % (i, b, "" if a == b else "(show code.%s.fn = code.%s.fn by native_decide) ▸ " % (a, b), a) for i, (a, b) in enumerate(own))).items():
        t = t.replace("@%s@" % a, b)
    open(HERE + "/TimesDigits.lean", "w").write("-- Copied by gen_times.py from TimesDigits.lean.in. Do not edit.\n" + open(HERE + "/TimesDigits.lean.in").read())
    open(HERE + "/TimesLink.lean", "w").write("-- Generated by gen_times.py from TimesLink.lean.in. Do not edit.\n" + t)

if __name__ == "__main__":
    P = json.load(open(HERE + "/pieces.json"))
    for k in map(int, sys.argv[1:] or (0, 1)):
        t, same = stages(P, k); n = "Times%d" % k
        open(HERE + "/%s.stages" % n, "w").write(t)
        subprocess.run([sys.executable, HERE + "/../../../tools-machine/stage.py", "lean", n + ".stages", "-o", "."], cwd=HERE, check=True)
        if k: os.remove(HERE + "/%s.lean" % n); [os.remove(HERE + "/%s/%s" % (n, f)) for f in os.listdir(HERE + "/" + n) if f.endswith((".cert", ".spec"))]      # the word functions are those of Times0
        else: link(same)
        open(HERE + "/%sTop.lean" % n, "w").write(TOPLEAN.format(n=n, k=k, same="native_decide" if k else "rfl", last=len(same) + 1, impls=" ".join("(impl rfl)" for a, b in same if a == b)))
