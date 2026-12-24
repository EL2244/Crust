#!/usr/bin/env python3
"""corpus.py OUT PART..: writes texts of IR and OUT/PART.tsv, and joins these to OUT/cases.tsv.  Parts: tests, hand=DIR, llvm=DIR (LLVM's tests of llubi), made=SEEDS (shapes.py), rust=SEEDS (fuzz.py), c=SEEDS (cfuzz.py), crate=CODE (wrap.py).
It fails if compiled code differs from what is expected."""
import glob, importlib, os, re, subprocess, sys
from concurrent.futures import ProcessPoolExecutor
sys.dont_write_bytecode = True
here = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, here)
import oracle
out = os.path.abspath(sys.argv[1])
def one(job):
    name, text, mode, words, calls, made, kind, how = job
    os.makedirs(os.path.dirname(f"{out}/{name}"), exist_ok=True); open(f"{out}/{name}", "w").write(text)
    return [f"{name}\t{m}\t{words}\t{f}\t{','.join(map(str, a))}\t{w}\t{by}\t{' '.join(filter(None, [kind.get(f, '') if isinstance(kind, dict) else kind, why]))}\n"
        for m in mode for (f, a), (w, by, why) in zip(calls, oracle.expect(text, calls, made, **how))]
def lean(s): return re.sub(r'\\(.)', lambda m: {"n": "\n"}.get(m[1], m[1]), s)
def tests(_):
    t = open(here + "/../ReaderTest.lean").read()
    for i, m in enumerate(re.finditer(r'(?m)^  (\(?)"((?:[^"\\]|\\.)*)"(?:, (\d+), (\d+), (\d+)\))?', t)):
        yield f"tests/{i}.ll", oracle.LAYOUT + lean(m[2]), "r", 256, [("f", (int(m[3]), int(m[4])) if m[1] else (1, 2))], {0: m[5] if m[1] else "ub"} , "", {}
def hand(d):
    made = dict.fromkeys("asm_alt asm_esc cc_mismatch noalias readnone_lie sym weak_const".split(), "ub") | dict.fromkeys("merge_const address_low".split(), "open")
    for f in sorted(glob.glob(d + "/*.ll")):
        n, t = os.path.basename(f)[:-3], open(f).read()
        yield f"hand/{n}.ll", t if "datalayout" in t else oracle.LAYOUT + t, "r" if n == "noalias" else "rc", 256, [("f", (1, 3))], {0: made[n]} if n in made else {}, n, {}
def llvm(d):
    for f in sorted(glob.glob(d + "/*.ll")):
        t = re.sub(r"(?m)^target .*\n", "", open(f).read())
        t = re.sub(r"(@llvm\.lifetime\.\w+\.p0\()ptr", r"\1i64 -1, ptr", t)
        if "define void @main()" not in t: continue
        r = subprocess.run("opt-18 -S -disable-verify", shell=True, input=oracle.LAYOUT + t + "define i64 @f() {\n  call void @main()\n  ret i64 7\n}\n", capture_output=True, text=True)
        if r.returncode == 0: yield f"llvm/{os.path.basename(f)}", re.sub(r"(?m)^(;|source_filename).*\n| +; preds = .*", "", r.stdout), "r", 256, [("f", ())], {}, os.path.basename(f)[:-3], {"hardware": False}
def fuzzed(script, mode):
    def go(seeds):
        def make(s): d = f"{out}/.work/{script}{s}"; subprocess.run([sys.executable, f"{here}/{script}.py", str(s), d], check=True); return d
        from concurrent.futures import ThreadPoolExecutor
        for s, d in enumerate(ThreadPoolExecutor(16).map(make, range(int(seeds)))):
            calls = [(l.split()[0], tuple(map(int, l.split()[1:]))) for l in open(d + "/calls")]
            for f in sorted(glob.glob(d + "/*.ll")): yield f"{script}/{s}-{os.path.basename(f)}", open(f).read(), mode, 8192, calls, {}, os.path.basename(f)[:-3], {}
            for f in glob.glob(d + "/mo*.ll"):      # without what the optimiser has found out, which is mostly not read
                t = re.sub(r" (nuw|nsw|nusw|exact|inbounds|disjoint|nneg|samesign|returned|nofree|readnone|writeonly|noundef|nonnull|range\([^)]*\)|initializes\(.*?\)\)|#\d+)(?=[ ,)\n])|tail (?=call)|^attributes.*|^@.*", lambda m: m[0] * (m[0][0] == "@"), open(f).read(), flags=re.M)
                yield f"{script}/{s}-bare-{os.path.basename(f)}", t, mode, 8192, calls, {}, "bare-" + os.path.basename(f)[:-3], {}
    return go
parts = {"tests": tests, "hand": hand, "llvm": llvm, "rust": fuzzed("fuzz", "r"), "c": fuzzed("cfuzz", "c"),
    "made": lambda s: importlib.import_module("shapes").jobs(int(s)), "crate": lambda c: importlib.import_module("wrap").jobs(c)}
if __name__ == "__main__":
    for p in sys.argv[2:]:
        name, _, arg = p.partition("=")
        with ProcessPoolExecutor(int(os.environ.get("J", os.cpu_count()))) as x: lines = [l for r in x.map(one, (j for j in parts[name](arg) if re.search(os.environ.get("ONLY", ""), j[0]))) for l in r]
        kept = [l for l in lines if l.split("\t")[5] not in ("invalid", "unknown")]
        open(f"{out}/{name}.tsv", "w").writelines(kept); open(f"{out}/{name}.dropped", "w").writelines(l for l in lines if l.split("\t")[5] in ("invalid", "unknown"))
        print(name, len(kept), "cases;", len(lines) - len(kept), "without an oracle;", sum("compiled" in l.split("\t")[6] for l in kept), "also compiled;", sum("COMPILED" in l for l in kept), "where compiled code differs")
    every = [l for n in parts if os.path.exists(f"{out}/{n}.tsv") for l in open(f"{out}/{n}.tsv")]
    for f, long in (("cases", False), ("long", True)): open(f"{out}/{f}.tsv", "w").writelines(l for l in every if (int(l.split("\t")[2]) > 100000) == long)
    sys.exit(any("COMPILED" in l for l in every))
