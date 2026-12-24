#!/usr/bin/env python3
"""gen_base.py: writes Base/, Base.lean and BaseLook0..3.lean for base.S, which ../cut.py takes from the text of the machine.  Nothing here is trusted."""
import os, re, sys
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.realpath(__file__))
sys.path.append(HERE + "/../../Cores/P384Adx")
import carve
carve.OPEN = carve.OPEN[:-2] + ' NistP.Cores NistP.Cores.P384Adx\n\n'

NS, ENTRY, LEAF = "NistP.Routines.Adx384.Base", "Lfastp384_base_adx", "Lu_full384"
text = open(HERE + "/base.S").read()
FRAME = int(re.search(r"subq \$(\d+), %rsp", text[text.index(ENTRY + ":"):])[1])
LOW = 32                # below the frame, for calls
slot = dict(xU=128, yU=176, xV=224, yV=272, W=320, out=1664, K=1680, rows=2320)      # gen/base384x.go
at = lambda n, k=6, d=0: "[rsp%+d]x%d" % (slot[n] + d, k)
L = lambda s: ENTRY + "_" + s
BOUND = dict(T="0..p384-1", P="0..p384", Y="%#x..%#x" % (carve.H, carve.H + carve.P))


def stage(name, label, ins, outs, lines, extra=()):
    """ins, outs: (name, words, class); T is below p, P at most p, Y from H to H + p (2H + 1 = 2^384 - p), L any words."""
    s = ["stage %s %s" % (name, label)] + ["  " + e for e in extra] + ["  mod p384"]
    for side, l in (("in", ins), ("out", outs)):
        for n, w, c in l:
            s += ["  %s %s r64 %s" % (side, n, w)] + ["  %s bound %s %s" % (side, n, BOUND[c]) for _ in BOUND.get(c, "")[:1]]
    return "\n".join(s + ["  " + l for l in lines] + ["end", ""])


seg = lambda name, label, lines: "\n".join(["seg %s %s" % (name, label)] + ["  " + l for l in lines] + ["end", ""])
a, b, r = ("a", "[rsi]x6", "L"), ("b", "[rcx]x6", "L"), ("r", "r8 r9 r10 r11 r12 r13", "P")
wide = lambda n: (n, "[rsp+32]x12", "L")
leaves = dict(mul=([a, b], r, "a b"), sqr=([a], r, "a^2"), mulwaits=([a, b], wide("r"), "a b"), mulwide=([a, b, wide("c")], r, "a b + c"),
              sqrless=([a, ("c", "[r15]x6", "P")], r, "a^2 - 2 c"))
out = "file ../base.S\n" + "".join(stage(n, LEAF + n, i, [o], ["r = " + e]) for n, (i, o, e) in leaves.items())
use = "use " + " ".join(leaves)
state = lambda t: [(n + t, at(n), "P") for n in ("xU", "yU", "xV", "yV", "W")]
row = lambda f: [x for e in range(4) for x in (("x%d" % e, f(96 * e), "T"), ("y%d" % e, f(96 * e + 48), "Y"))]
frame = ["region B0 0 %d w" % (LOW + FRAME), "align B0 16 0", "ptr rsp B0 %d" % LOW]
out += stage("first", L("first") + "-2", [("x", at("rows", 6, 288), "T"), ("y", at("rows", 6, 336), "Y")] + row(lambda d: at("rows", 6, 384 + d)), state("'"), [],
             ["stop %s-1" % L("next"), use] + frame)
out += stage("column", L("column"), state("") + row(lambda d: "[B1+%d]x6" % d), state("'"), [],
             ["stop %s-3" % L("end"), use, "region B0 0 1624 w", "region B1 0 384 r", "ptr rsp B0 8", "ptr v13.0 B1 0"])
N = LOW + FRAME
out += stage("last", L("end"), state(""), [(n, "[B1+%d]x6" % d, "L") for n, d in (("X", 0), ("Y", 48), ("Z", 96))], [],
             ["stop ret", use, "region B0 0 %d w" % N, "region B0 %d %d r" % (N, N + 8), "region B1 0 144 w", "align B0 16 0", "ptr rsp B0 %d" % LOW,
              "ptr B0:%d B1 0" % ((LOW + slot["out"]) // 8)])
count = lambda x, y: len(re.findall(r"(?m)^  [a-z]", text[text.index(x):text.index(y, text.index(x))]))
begin = "%s+%d" % (ENTRY, count("  subq $%d" % FRAME, "  movq 0(,%rsi,1)"))
out += seg("recode", begin, ["stop " + L("digits"), "region B0 0 64 w", "ptr rsp B0 -%d" % slot["K"], "region B1 0 48 r", "ptr rsi B1 0", "in [rsi]x6", "out %s v15x2" % at("K")])
for g in (4, 8):
    w = "%slook%dx14x384_word" % (LEAF, g)
    out += seg("word%d" % g, w, ["stop %s+%d" % (w, count(w + ":", "  addq $%d, %%rdi" % (128 * g))), "out *rsi"])
k, rows = (LOW + slot["K"]) // 8, at("rows", 636, 288)
out += seg("select", L("digits"), ["stop %s-2" % L("first")] + frame + ["const B0:%d 0" % (k + 6), "const B0:%d 0" % (k + 7), "in %s v15x2" % at("K"), "out " + rows, "use word4 word8"])
out += seg("pick", begin, ["stop %s-2" % L("first")] + frame + ["region B1 0 48 r", "ptr rsi B1 0", "in [rsi]x6", "out " + rows, "use recode select"])
out += "entry core %s out:144 in:48\n  apart\n  keeps\n  void\n  const mxcsr 0x1fbf\n  use pick first column last\nend\n" % ENTRY
carve.HEAD = carve.HEAD.replace("gen.py", "gen_base.py")
os.makedirs(HERE + "/Base", exist_ok=True)
carve.put(HERE + "/Base/base.stages", out)
glued, segs = carve.main(HERE + "/Base/base.stages", HERE + "/Base", NS)
carve.put(HERE + "/Base.lean", open(HERE + "/Base.lean.txt").read().replace("IMPLS", " ".join(["(impl rfl)"] * (len(segs) - 2))))
for s in "0123": carve.put(HERE + "/BaseLook%s.lean" % s, open(HERE + "/BaseLook.lean.txt").read().replace("lookN", "look" + s).replace("fn N", "fn " + s))
