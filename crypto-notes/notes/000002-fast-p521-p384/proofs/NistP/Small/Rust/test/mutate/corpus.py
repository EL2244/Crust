#!/usr/bin/env python3
"""corpus.py WORK [DIR..]: cases, expected and pairs for mutate.py, from ReaderTest.lean, own.txt and the corpora in DIR; units of C with what gcc, clang and their sanitizers give."""
import ast, glob, os, random, re, sys
here = os.path.dirname(os.path.realpath(__file__)); work = os.path.realpath(sys.argv[1]); os.makedirs(work + "/ll", exist_ok=True)
layout = 'target datalayout = "e-m:e-i64:64-i128:128-n8:16:32:64-S128"\n'
cases, expected, pairs = [], [], []; sys.path.insert(0, os.environ.get("ORACLE", here + "/.."))
def add(text, args, want, junk=0, strict=0, more=""):
    f = f"ll/{len(cases)}.ll"; open(f"{work}/{f}", "w").write(text if "target datalayout" in text else layout + text)
    for m in ("a", "l", "r"):
        if (want != "noalias" or m == "a") and not (strict and m == "a"): cases.append(f"{f} f {junk} {'c' * strict + m + more} 256 {args}"); expected.append(want.replace("noalias", "ub"))
    if want == "ub":      # where a promise is broken the run goes on, if what is outside answers, and shows the answer
        for m in ("lu", "luo")[:1 + (len(cases) % 9 == 0)]: cases.append(f"{f} f {junk} {'c' * strict + m} 256 {args}"); expected.append("any")
        if m == "luo": pairs.append(f"shown {len(cases) - 2} {len(cases) - 1}")
    return len(cases) - 1
test = open(here + "/../../ReaderTest.lean").read()
for l in test.splitlines():
    if m := re.fullmatch(r'  \(("(?:\\.|[^"\\])*"), (\d+), (\d+), (\d+)\)[,\]]', l): add(ast.literal_eval(m[1]), f"{m[2]} {m[3]}", m[4])
    elif m := re.fullmatch(r'  ("(?:\\.|[^"\\])*")[,\]]', l): add(ast.literal_eval(m[1]), "1 2", "ub")
# own.txt: "=== a b -> value|ub|noalias [junk J] [strict] [made]; .." (noalias: refused with aliases; made: by the parser's own rules) or "=== differ|same a b, a b [other] [junk J]" (other: the second run has another word of junk), then the text; without a define, the body of @f
for part in open(here + "/own.txt").read().split("\n=== ")[1:]:
    head, text = part.split("\n", 1)
    if "define" not in text:
        top = "".join(l + "\n" for l in text.splitlines() if re.match(r"@|%\S+ = type|declare|attributes|!|target", l))
        text = top + "define i64 @f(i64 %a, i64 %b) {\nstart:\n" + "".join(("" if l.endswith(":") else "  ") + l.strip() + "\n" for l in text.splitlines() if l.strip() and l + "\n" not in top) + "}\n"
    for c in head.split(";"):
        if m := re.fullmatch(r" *(differ|same) (.*), ([\d ]*?)( other)?(?: junk (\d+))?", c): pairs.append(f"{m[1]} {add(text, m[2], 'any', m[5] or 0)} {add(text, m[3], 'any', m[5] or 0, 0, 'o' * bool(m[4]))}")
        else:
            m = re.fullmatch(r" *(.*) -> (\w+)(?: junk (\d+))?( strict)?( made)?", c); add(text, m[1], m[2], m[3] or 0, int(bool(m[4])))
            if os.environ.get("UBI") and not m[5]:      # LLVM's interpreter and compiled code agree, unless the outcome is made
                import oracle
                w = oracle.expect(text if "target datalayout" in text else oracle.LAYOUT + text, [("f", list(map(int, m[1].split())))])[0]
                if w[0] != m[2] and (w[0].isdigit() or m[2].isdigit()) or "COMPILED" in w[2]: print("differs:", c, w, text, sep="\n")
hash_ = lambda s: sum(s.encode())
for d in sys.argv[2:]:
    d = os.path.realpath(d)
    rows = [l.split("\t") for l in open(d + "/cases.tsv").read().splitlines()]      # ../corpus.py; with SKIP, without the files that match
    files = {f: i for i, f in enumerate(dict.fromkeys(r[0] for r in rows))}; n = int(os.environ.get("SAMPLE", 1))      # of the large parts every n-th file, each in one mode; the crate, whose cases are slow, only from n = 40 on and a sixth of its cases
    for k, (junk, m) in enumerate(((0, "r"), (165, "a"), (256, "l"), (257, "r"))):
        for f, mode, words, fn, args, want, *_ in rows:
            if not f.startswith(("hand", "llvm", "own")) and (f.startswith("tests") or f.startswith("crate") and (n < 40 or hash_(args) % 6) or files[f] % n or files[f] // n % 4 != k): continue
            cases.append(f"{d}/{f} {fn} {junk} {mode}{m if mode + m != 'ca' else ''} {words} {args.replace(',', ' ')}".rstrip()); expected.append(want if want.isdigit() else "any" if want.startswith("open") else "ub")
            if junk == 257 and not want.isdigit():      # what depends on junk shows it
                cases.append(cases[-1].replace(" 257 ", " 257 o")); expected.append(expected[-1]); pairs.append(f"shown {len(cases) - 2} {len(cases) - 1}")
for n, l in (("cases", cases), ("expected", expected), ("pairs", pairs)): open(f"{work}/{n}", "w").write("".join(x + "\n" for x in l))
if not os.path.exists(work + "/units"):
    os.environ["EDGEX"] = work + "/base/edgex"; sys.path.insert(0, here + "/../../../../Edge/test"); sys.modules["edge_cross"] = sys
    import fuzz, run
    run.BUILDS += [("gcc", "-O0"), ("clang", "-O0 -fsanitize=undefined -fsanitize-trap=all")]; os.makedirs(work + "/c", exist_ok=True); units = []
    for seed in range(1, 4):
        R = random.Random(seed); g = fuzz.Gen(R); d = f"{work}/c"
        def accepted(f): open(d + "/one.c", "w").write(fuzz.HEAD + f); return run.sh(run.edgex, "types", run.G, d + "/one.c", *glob.glob(run.inc + "/*.h")).returncode == 0
        fs = [f for f in (g.func(f"f{k}") for k in range(150)) if accepted(f)]
        open(f"{d}/unit.c", "w").write(fuzz.HEAD + "".join(fs)); open(f"{d}/u{seed}.c", "w").write(fuzz.HEAD + "".join(fs))
        calls = ["%s b:%s %d %d %d" % (f[9:f.index("(")], run.rnd(32), R.choice([0, 1, 2 ** 64 - 1, R.getrandbits(64), R.getrandbits(20)]), R.choice([0, 2 ** 31, R.getrandbits(32), 5]), R.randrange(256)) for f in fs for _ in range(4)]
        theirs = run.native(run.G, d + "/unit.c", calls, d, [], mock=False)
        want = [("ub" if len(s) > 1 or "undefined" in s else s.pop().replace(" ", "_")) for s in ({t[k].rstrip() for t in theirs.values()} for k in range(len(calls)))]
        open(f"{d}/u{seed}.calls", "w").write("".join(c + "\n" for c in calls)); open(f"{d}/u{seed}.expected", "w").write("".join(c + "\n" for c in want)); units.append(f"c/u{seed}|{run.G}")
    open(work + "/units", "w").write("".join(u + "\n" for u in units))
print(len(cases), "cases", len(pairs), "pairs")
