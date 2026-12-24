"""What the generators of the routines share: stages for the steps in four or eight lanes (gen/lanes.go, dumped by gen/pieces.go), and the glue.  Not trusted."""
import os, re
class Text:
    def __init__(s, path): s.l = open(path).read().split("\n")
    instr = staticmethod(lambda l: l.startswith("  ") and not l.startswith(("  .", "  lfence", "  nop")) and not re.match(r"  prefetch.*%rip", l))      # as the job files count
    def upto(s, label, line, more=0, nth=0):
        """LABEL+N at the first (or a later) such line behind the label"""
        i = s.l.index(label + ":"); j = [k for k in range(i, len(s.l)) if re.match(line, s.l[k].strip())][nth]
        return "%s+%d" % (label, sum(map(s.instr, s.l[i:j])) + more)
    def find(s, label, line): i = s.l.index(label + ":"); return next(m for l in s.l[i:] for m in [re.match(line, l.strip())] if m)
    def has(s, label): return label + ":" in s.l
spans = lambda r: " ".join("%d..%d" % tuple(x) for x in r)
def stage(doc, name, label, mod, *lines): return ["## " + doc, "stage %s %s" % (name, label), "  mod " + mod] + ["  " + l for l in lines] + ["end"]

def step(p, name, mod, fixed, w=4):
    ins, outs, n = ["rsi", "rdx", "rcx", "r8"], ["rdi", "rbx", "r11"], len(p["Out"][0])
    l = ["ptr r14 B8 0"] + (["ptr r10 B9 0"] * (w == 4) + fixed) * (p["Kind"] != "sums") + ["ptr rax Lu_wide %d" % p["Seeds"]] * (p["Seeds"] >= 0)
    for j in range(w):
        l += ["out %s%d lanes [%s+%d]x%d:%d : %s" % ("xyz"[i], j, outs[i], 8 * j, n, 8 * w, spans(r)) for i, r in enumerate(p["Out"])]
        l += ["in %s%d lanes [%s+%d]x%d:%d : %s" % ("abcd"[i], j, ins[i], 8 * j, n, 8 * w, spans(r)) for i, r in enumerate(p["In"]) if p["Kind"] != "sums" or any(t[0] == i and t[6] >> c & 1 and t[2 + c] == j % 4 for s in p["Sums"] for t in s for c in range(4))]
    for j in range(w):
        if p["Kind"] == "sums": l += ["%s%d = 0 %s" % ("xyz"[i], j, " ".join("%s %d %s%d" % ("+-"[t[1] < 0], abs(t[1]), "abcd"[t[0]], t[2 + j % 4] ^ j & 4) for t in s if t[6] >> j % 4 & 1)) for i, s in enumerate(p["Sums"])]
        else: l.append({"mul": "x# = a# b#", "mul2": "x# = a# b# + c# d#", "lessmul": "x# = a# b# - c#", "mulless": "x# = 2 (a# b#) - c#", "sqr": "x# = a#^2", "sqrless": "x# = a#^2 - b#"}[p["Kind"]].replace("#", str(j)))
        if p["Kind"] == "sqrless" and len(p["Out"]) > 1: l.append("y# = 2 x# - b#".replace("#", str(j)))
    return stage("four at once" if w == 4 else "eight at once", name, "Lu_" + p["Label"], mod, *l)

def steps(P, text, mod, fixed, w=4):
    """Products and carried sums that the text has; other sums run inline.  Pairs: stage, first stage with its code."""
    out, same, first, seen = [], [], {}, []
    for p in P:
        if p["Kind"] == "sums" and 2 not in p["Forms"] or p in seen or not text.has("Lu_" + p["Label"]): continue
        seen.append(p); name = "%s_%d" % (p["Kind"], len(seen)); out += step(p, name, mod, fixed, w)
        same.append((name, first.setdefault((p["Label"], p["Seeds"]), name)))
    return out, same

def entry(label, args, k0, same):
    return ["entry core %s %s" % (label, args), "apart", "keeps", "void", "const mxcsr 0x1fbf", *["const k0 %s" % k0] * (k0 is not None), "use " + " ".join(a for a, b in same if a == b), "end"]

def glue(template, same, **more):
    """{stages}, {runs}, {impls}, {last} for a stage file whose stages are same, in order, and then the entry"""
    order = [a for a, b in same]; imp = lambda n: "(implements %d _ rfl)" % order.index(n)
    return template.format(last=len(order) + 1, impls="\n    ".join("⟨fun x => (%s x).1, fun x => (%s x).2.1⟩" % (imp(a), imp(a)) for a, b in same if a == b),
        stages=",\n  ".join("stageOf %s.spec (.call code.%s.id)" % x for x in same),
        runs="\n  ".join("all_cons (runs_call (%s.holds calls) %s %s) <|" % (a, imp(b), "rfl" if a == b else "(by native_decide)") for a, b in same), **more)

def signature(con):
    """what the statement spells out"""
    w = next(l for l in open(con) if l.startswith("abi ")).split()
    return dict(stack=w[3], kept="[%s]" % ", ".join(x[5:] for x in w if re.fullmatch(r"keep:\d+", x)))
