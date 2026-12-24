# tables.py OUT LISTS NUMBERS [B...]: writes the modules KS* for the kernel's test on tables. LISTS holds B.trw for small system
# bytes of one form or of the two on the ring digest, by default the six of the module form, or middleN.trw for the joins of trees,
# and NUMBERS is the file of Numbers.lean. The terms of the codes 8 to 13 are cut to blocks of 32 rows, with each
# product worked out, and code 10 is turned, one term an entry. A wrong number fails its test in the kernel.
# ../aggregate-kernel.sh says what a reader trusts.
import sys, collections
from data import read, Out, nt, pack, write, listed, MODULE, ANY, JOIN
def kmul(a, b):
    r = 0
    while b:
        if b & 1: r ^= a
        b >>= 1; a <<= 1
        if a >> 64: a ^= (1 << 64) | 0x1b
    return r
def ymul(p): return (p[3], p[0] ^ kmul(p[3], 3), p[1], p[2] ^ p[3])
def mul(p, q):
    r = (0, 0, 0, 0)
    for x in q:
        r = tuple(u ^ kmul(v, x) for u, v in zip(r, p)); p = ymul(p)
    return r
def fulls(L, ty):
    st, dims, vals, tpls, terms = L; out = []; memo = {}
    for t in terms:
        if t[0] != ty: continue
        _, tp, r0, sr, c0, sc, ln, k = t; rb, es = tpls[tp]; assert rb in (5, 6) and es == sorted(es)
        b = [(p >> 12, p >> 6 & 63, p & 63, memo.setdefault((k, v), pack(mul(vals[k], vals[v]), 64))) for p, v in es]
        if ty == 10:
            for i in range(ln):
                for s, r, c, e in b:
                    x = 64 * (c0 + sc * i) + c; y = 4 * ((r0 + sr * i << rb) + r) + s
                    out.append((x >> 5, 0, y >> 6, 0, 1, ((64 * (x & 31) + (y & 63), e),)))
        else:
            for h in range(1 << rb - 5):
                out.append(((r0 << rb - 5) + h, sr << rb - 5, c0, sc, ln, tuple((4096 * s + 64 * (r & 31) + c, e) for s, r, c, e in b if r >> 5 == h)))
    return sorted(out)
CLASS = {16: 8, 20: 8, 24: 10, 28: 10, 48: 12, 52: 12, 17: 8, 21: 8, 113: 10, 117: 10, 25: 12, 121: 12, 61: 8, 93: 10,
         109: 6, 13: 8, 29: 8, 141: 10, 169: 10, 308: 8, 310: 10, 314: 10}
def data(out, lists, numbers, systems):
    sets = {}
    for c in systems:
        n = CLASS[c]; L = read(listed(lists, c))
        for ty in range(8, 14):
            key = "s%d" % ty + ("n%d" % n if ty in (10, 11, 12) else ""); x = fulls(L, ty)
            assert sets.setdefault(key, x) == x, (c, key)
    vid = {1: 0}; rid = {(): 0}; tid = {}; o = Out(0); tops = []; last = {}
    def tpl(es):
        by = collections.OrderedDict()
        for p, e in es: by.setdefault(p >> 6, []).append(p & 63 | vid.setdefault(e, len(vid)) << 6)
        return tid.setdefault(tuple(key | rid.setdefault(tuple(r), len(rid)) << 8 for key, r in by.items()), len(tid))
    for key, fs in sets.items():
        node = collections.defaultdict(list); last[key] = 0
        for r0, sr, c0, sc, ln, es in fs:
            a, b = r0, r0 + sr * (ln - 1); s = max(3, (a ^ b).bit_length()); t = (tpl(es), r0, sr, c0, sc, ln, 0)
            assert max(t) < 65536 and b < 8192; node[s, a >> s].append(t); last[key] = max(last[key], b)
        live = set()
        for (s, b) in node:
            while s <= 13 and (s, b) not in live: live.add((s, b)); s += 1; b >>= 1
        def tt(s, b):
            if (s, b) not in live: return ".e"
            l = node.get((s, b), []); n = pack([pack(t, 16) for t in l], 112) << 16 | len(l)
            return o.cut("TT", "(.n %s %s %s)" % (hex(n) if n else "0", tt(s - 1, 2 * b), tt(s - 1, 2 * b + 1)))
        tops.append("def %s : TT := %s" % (key, tt(13, 0))); print(key, "terms", len(fs), "largest node", max(map(len, node.values())), "last block", last[key])
    assert len(rid) < 65536 and len(vid) < 16384 and len(tid) < 65536 and max(map(len, rid)) < 256 and max(map(len, tid)) < 256
    print("values", len(vid), "rows", len(rid), "templates", len(tid)); pv = list(vid)
    tops.append("def tpls : NT := " + nt(o, [pack(t, 24) << 8 | len(t) for t in tid]))
    tops.append("def rows : NT := " + nt(o, [pack(r, 20) << 8 | len(r) for r in rid]))
    tops.append("def vals : NT := " + nt(o, [pack(pv[k:k + 4], 256) for k in range(0, len(pv), 4)]))
    ls = open(numbers).read().strip().split("\n"); heads = [l for l in ls if " " in l]; ex = [int(x) for x in ls[len(heads):]]
    while ex[-1] == 0: ex.pop()
    tops.append("def exprs : NT := " + nt(o, ex))
    for l in heads:
        w = [int(x) for x in l.split()]; tops.append("def k%d : StackNums := ⟨%s, %s⟩" % (w[0], ", ".join(map(str, w[1:7])), hex(w[7])))
    ns = [int(l.split()[0]) for l in heads]
    by = lambda s: "fun n => " + " (".join("cond (Nat.beq n %d) %s%d" % (n, s, n) for n in ns[:-1]) + " %s%d" % (s, ns[-1]) + ")" * (len(ns) - 2)
    tops.append("def data : StackData :=\n  ⟨tpls, rows, vals, exprs, %d, s8, s9, s13, %s,\n    %s,\n    %s,\n    %s⟩" % (len(ex), by("s10n"), by("s11n"), by("s12n"), by("k")))
    o.files.append(tops); write(o, out, "KSD", "MSD", "Aggregate.Kernel.Proof.TablesData", "Data for the codes 8 to 13 of the %s lists" % {3: "three", 5: "five", 6: "six", 8: "eight"}[len(systems)])
    return last, len(ex), ls[0].split()[1:3], ns
def module(out, name, imports, doc, body):
    head = "".join("import %s\n" % i for i in imports) + "\n/-! %s, written by tables.py. -/\n\nset_option Elab.async false\nset_option maxRecDepth 100000\n\n" % doc
    head += "namespace Aggregate.Iop.Fidelity.Kernel.MSD\n\nopen Aggregate.Iop.Inner Aggregate.Circuit.Rounds.Circ.Slot.Each\n\n"
    open("%s/%s.lean" % (out, name), "w").write(head + "\n".join(body) + "\n\nend Aggregate.Iop.Fidelity.Kernel.MSD\n")
def spans(step, live):
    r = []; a = 0
    while a < 8192:
        n = min(step if a <= live else 2048, 8192 - a); r.append((a, n)); a += n
    return r
def main():
    out, lists, numbers = sys.argv[1:4]; systems = [int(x) for x in sys.argv[4:]] or MODULE
    last, count, k8, ns = data(out, lists, numbers, systems); a, b, c3 = ns[0], ns[1], ns[-1]; two = systems == ANY
    tabs, lemmas, tested = ("Mod.Tables.tabs%d", "TablesPass", "Tested") if systems == MODULE else ("Inner.Tables.tabs%d", "RingJoin", "TestedRing")
    if systems == JOIN: lemmas, tested = "TreeBytes", "TestedTree"
    circ, p8, p9, p13 = "eachCirc", "plan8 ex", "plan9 ex", "plan13"
    if two:  # tables 8 and 9 hold a second circuit, and table 13 has twice the rows and columns
        tabs, lemmas, tested = "(plainTabs Any.Pin.tabs%d)", "AnyTables", "TestedAny"
        circ, p8, p9, p13 = "Aggregate.Circuit.Unregistered.sigCirc", "both8 ex blockOnes", "both9 ex blockBit", "wide13"
    plans = ["abbrev dt := codeDat tpls rows vals", "noncomputable section", "def ex := exOf exprs %d" % count, "def q8 := " + p8, "def q9 := " + p9, "def q13 := " + p13]
    for n in ns: plans += ["def q%dn%d := k%d.q%d %s" % (c, n, n, c, tabs % n) for c in (10, 11, 12)]
    module(out, "KSPlans", ["KSD", "Aggregate.Kernel.Proof." + lemmas], "The plans", plans + ["end"])
    walks = [(g, 32) for g in range(0, 512, 32)] + [(512, 512)]
    items = [(45, "theorem w%d : walkE ex %d %d (%s.genRows.drop %d) = true := by decide +kernel" % (g, n, g, circ, g)) for g, n in walks]
    items.append((45, "theorem wu : unitsE %s ex = true := by decide +kernel" % circ)); ups = []
    for key in last:
        c = key[1:]; sp = spans({"8": 48 if two else 96, "9": 256 if two else 1024, "13": 2048}.get(c, 128 if c.startswith("10") else 256), last[key])
        items += [(10 if c == "8" else 7, "theorem t%s_%d : spanW (dt %s) q%s %d %d = true := by decide +kernel" % (c, s, key, c, s, n)) for s, n in sp]
        items.append((1, "theorem ok%s : codeOkD (dt %s) = true := by decide +kernel" % (c, key)))
        ups.append("theorem up%s : Upto (dt %s) q%s 8192 :=\n  %sUpto.zero%s" % (c, key, c, "(" * len(sp), "".join(").more (m := %d) t%s_%d rfl\n    " % (s + n, c, s) for s, n in sp)))
    for n in ns:
        items.append((5, "theorem lens%d : lensOk %s.cells k%d.mc k%d.lmc k%d.lens = true := by decide +kernel" % (n, tabs % n, n, n, n)))
        items.append((1, "theorem fits%d : k%d.fits %s = true := by decide +kernel" % (n, n, tabs % n)))
    mods = [[]]; cost = 0
    for w, t in items:
        if cost + w > 60: mods.append([]); cost = 0
        mods[-1].append(t); cost += w
    for i, m in enumerate(mods): module(out, "KSP%d" % i, ["KSPlans"], "Pieces of the test on tables, for the kernel", m)
    same = "theorem same : Same %s ex 8192 := same_of wu fun i hi =>\n" % circ + "".join("  if h : i < %d then walkE_at w%d i (by omega) h else\n" % (g + n, g) for g, n in walks) + "  absurd hi (by omega)"
    cls = lambda n: "⟨fits%d, lens%d, ⟨ok10n%d, up10n%d⟩, ⟨ok11n%d, up11n%d⟩, ok12n%d, up12n%d⟩" % ((n,) * 8)
    top = "theorem tested : data.%s :=\n  ⟨same, ⟨ok8, up8⟩, ⟨ok9, up9⟩, ⟨ok13, up13⟩, %s⟩" % (tested, ",\n    ".join(map(cls, ns)))
    module(out, "KSAll", ["KSP%d" % i for i in range(len(mods))], "The pieces joined", [same] + ups + [top])
    no = lambda name, ts: "theorem %s : %s := by decide +kernel" % (name, " ∧\n    ".join(t + " = false" for t in ts))
    moved = "fun h R => ex h (R + 1)"
    second = [no("c8second", ["spanW (dt s8) (plan8 ex) 100 1", "spanW (dt s8) (both8 ex fun h R => blockOnes h (R + 1)) 100 1",
                              "spanW (dt s8) (both8 ex fun h R b => blockOnes h R (b ^^^ 8)) 100 1", "spanW (dt s8) (both8 ex fun _ => blockOnes 0) 100 1"]),
              no("c9second", ["spanW (dt s9) (plan9 ex) 0 64", "spanW (dt s9) (both9 ex fun h R => blockBit h (R + 1)) 1 1",
                              "spanW (dt s9) (both9 ex fun _ => blockBit 0) 0 64"]),
              no("c13wide", ["spanW (dt s13) plan13 0 32", "spanW (dt s13) plan13 32 32", "spanW (dt .e) q13 32 32"])] if two else []
    module(out, "KSCtl", ["KSPlans"], "Controls: each test refuses data or a plan of another code, class or place", [
        "theorem passes : spanW (dt s8) q8 100 1 = true := by decide +kernel",
        no("c8", ["spanW (dt s9) q8 100 1", "spanW (dt .e) q8 100 1", "spanW (dt s8) (%s) 100 1" % ("both8 (%s) blockOnes" % moved if two else "plan8 " + moved)]),
        no("c9", ["spanW (dt s8) q9 100 1", "spanW (dt .e) q9 0 64"]),
        no("c10", ["spanW (dt s10n%d) q10n%d 0 8" % (a, b), "spanW (dt .e) q10n%d 0 8" % a, "lensOk %s.cells %s %s 0" % (tabs % a, *k8)]),
        no("c11", ["spanW (dt s12n%d) q11n%d 100 1" % (a, a), "spanW (dt s11n%d) q11n%d 0 2048" % (b, a)]),
        no("c12", ["spanW (dt s11n%d) q12n%d 100 1" % (a, a), "spanW (dt .e) q12n%d 100 1" % c3]),
        no("c13", ["spanW (dt .e) q13 0 32", "spanW (dt s8) q13 100 1"]),
        no("numbers", ["k%d.fits %s" % (a, tabs % b), "k%d.fits %s" % (c3, tabs % ns[-2])]),
        no("circuit", ["walkE ex 1 1 %s.genRows" % circ, "unitsE %s (fun _ => ex 0)" % circ])] + second)
    print("pieces", len(items), "modules", len(mods))
if __name__ == "__main__": main()
