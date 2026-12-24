#!/usr/bin/env python3
"""gen.py: writes Times/ and Times.lean for times.S, which ../cut.py takes from the text of the machine.  Nothing here is trusted."""
import os, re, sys
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.realpath(__file__))
sys.path.append(HERE + "/../../Cores/P384Adx")
import carve
carve.OPEN = carve.OPEN[:-2] + ' NistP.Cores NistP.Cores.P384Adx\n\n'

NS, ENTRY, LEAF = "NistP.Routines.Adx384.Times", "Lfastp384_times_adx", "Lu_full384"
text = open(HERE + "/times.S").read()
if "#@ cut recode" not in text:
    i = text.index("  movq 0(,%rsi,1)", text.index(ENTRY + ":"))
    text = text[:i] + "#@ cut recode\n" + text[i:]
    open(HERE + "/times.S", "w").write(text)
FRAME = int(re.search(r"subq \$(\d+), %rsp", text[text.index(ENTRY + ":"):])[1])
LOW = 32                # below the frame, for calls
slot = dict(g=128, X=176, D=224, L=272, N=320, Z=368, out=848, minus=864, K=880, F=1072, table=1120, rows=4192)      # gen/times384x.go
at = lambda n, k=6, d=0, r="rsp", o=0: "[%s%+d]x%d" % (r, slot[n] + d - o, k)
L = lambda s: ENTRY + "_" + s


def stage(name, label, ins, outs, lines, extra=()):
    """ins, outs: (name, words, class); T is below p, P at most p, L any words."""
    s = ["stage %s %s" % (name, label)] + ["  " + e for e in extra] + ["  mod p384"]
    for side, l in (("in", ins), ("out", outs)):
        for n, w, c in l:
            s.append("  %s %s r64 %s" % (side, n, w))
            if c != "L":
                s.append("  %s bound %s 0..p384%s" % (side, n, "-1" * (c == "T")))
    return "\n".join(s + ["  " + l for l in lines] + ["end", ""])


a, b, r = ("a", "[rsi]x6", "L"), ("b", "[rcx]x6", "L"), ("r", "r8 r9 r10 r11 r12 r13", "P")
c, wide = lambda k: ("c", "[r15]x6", k), lambda n: (n, "[rsp+32]x12", "L")
leaves = dict(mul=([a, b], r, "a b"), sqr=([a], r, "a^2"), mulless=([a, b, c("P")], r, "a b - c"), mulplus=([a, b, c("L")], r, "a b + c"),
              mulminus=([a, b], r, "0 - a b"), mulwaits=([a, b], wide("r"), "a b"), mulwide=([a, b, wide("c")], r, "a b + c"),
              sqrless=([a, c("P")], r, "a^2 - 2 c"), sqrplus=([a, c("L")], r, "a^2 + 2 c"), sqrminus=([a], r, "0 - a^2"),
              sqrwaits=([a], wide("r"), "a^2"), sqrwide=([a, wide("c")], r, "a^2 + 2 c"))
names = [n for n in leaves if LEAF + n + ":" in text]
out = "file ../times.S\n" + "".join(stage(n, LEAF + n, leaves[n][0], [leaves[n][1]], ["r = " + leaves[n][2]]) for n in names)
use = "use " + " ".join(names)
kind = lambda n: "L" if n in "LD" else "P"
E = lambda l, new="": [(n + new, at(n), kind(n) if new else "L") for n in l]      # what a step reads of the state goes into products
near = ["region B0 0 416 w", "ptr rsp B0 0", "ptr rsi B0 256"]
out += stage("double", L("double"), E("gXNZL"), E("XDNZ", "'"), ["T = X g", "X' = L^2 + 2 T", "D' = X' + T", "N' = g^2 + 2 L D'", "Z' = Z N"], ["stop %s-4" % L("add")] + near)
out += stage("tangent", L("tangent"), E("DNL"), E("gL", "'"), ["g' = 0 - N^2", "L' = D^2 + L N"], ["stop " + L("double")] + near)
row = [("x", "[B1]x6", "L"), ("u", "[B1+48]x6", "L")]
out += stage("window", L("window"), E("XNZL") + row + E("g"), E("XNZLg", "'"), [],
             ["stop %s-2" % L("end"), use + " double tangent", "region B0 0 808 w", "region B1 0 96 r", "ptr rsp B0 8", "ptr v13.0 B1 0"])
frame = ["region B0 0 %d w" % (LOW + FRAME), "align B0 16 0", "ptr rsp B0 %d" % LOW]
entries = [("%s%d" % (n, 2 * j + 1), at("table", 6, 96 * j + d), "P") for j in range(32) for n, d in (("x", 0), ("u", 48))]
out += stage("table", L("table"), [(n, at("rows", 6, 48 * i), "T") for i, n in enumerate("xyz")], entries + E("F"), [], ["stop " + L("planes"), use] + frame)
out += stage("start", L("start"), [("x", at("rows"), "P"), ("u", at("rows", 6, 48), "L")] + E("F"), E("Lg"),
             ["L = 3 (x - F^2) (x + F^2)", "g = 0 - u^2"], ["stop " + L("window"), use] + frame)
N = LOW + FRAME
out += stage("fin", L("end"), E("NZF"), [("Y", "[B1+48]x6", "L"), ("W", "[B1+96]x6", "L")], ["Y = N / 2", "W = Z F"],
             ["stop ret", use, "region B0 0 %d w" % N, "region B0 %d %d r" % (N, N + 8), "region B1 0 144 w", "align B0 16 0", "ptr rsp B0 %d" % LOW,
              "ptr B0:%d B1 0" % ((LOW + slot["out"]) // 8)])
count = lambda x, y: len(re.findall(r"(?m)^  [a-z]", text[text.index(x):text.index(y, text.index(x))]))
out += "seg recode @recode\n  stop %s\n  in [rsi]x6\n  out %s %s\nend\n" % (L("table"), at("K"), at("minus", 2))
w = LEAF + "look2x16x96_word"
out += "seg word %s\n  stop %s+%d\n  out *rsi\nend\n" % (w, w, count(w + ":", "  addq $256, %rdi"))
k = (LOW + slot["K"]) // 8
out += "seg select %s\n  stop %s\n  %s\n  const B0:%d 0\n  const B0:%d 0\n  in %s %s %s\n  out %s\n  use word\nend\n" % (
    L("planes"), L("start"), "\n  ".join(frame), k + 6, k + 7, at("K"), at("minus", 2), at("table", 384), at("rows", 768))
out += "entry core %s out:144 in:48 in:144\n  apart\n  keeps\n  void\n  const mxcsr 0x1fbf\n  use recode table select start window fin\nend\n" % ENTRY
os.makedirs(HERE + "/Times", exist_ok=True)
carve.put(HERE + "/Times/times.stages", out)
glued, segs = carve.main(HERE + "/Times/times.stages", HERE + "/Times", NS)
top = open(HERE + "/Times.lean.txt").read().replace("IMPLS", " ".join(["(impl rfl)"] * (len(segs) - 2)))
carve.put(HERE + "/Times.lean", top)
carve.put(HERE + "/TimesSelect.lean", open(HERE + "/TimesSelect.lean.txt").read())
