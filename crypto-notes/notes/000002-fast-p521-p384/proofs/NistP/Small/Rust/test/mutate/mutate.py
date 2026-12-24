#!/usr/bin/env python3
"""mutate.py WORK WHAT [KEY..]: builds each mutant of Llvm, Core or means (lean and leanc on PATH) and runs it on the cases in WORK/cases (corpus.py).  One line a mutant in WORK/WHAT.txt:
wrong (a value where another or none is expected, or two runs that should differ look alike), stuck (only stuck more often), refused (does not compile, or a proof fails), alive."""
import concurrent.futures, os, re, resource, shutil, subprocess, sys
here = os.path.dirname(os.path.realpath(__file__)); root = os.path.realpath(here + "/../../../../.."); sys.dont_write_bytecode = True
from mutants import keys, mutants
work, what = os.path.realpath(sys.argv[1]), sys.argv[2]
CORE, LLVM, RUN, SIM = "NistP/Edge/Core", "NistP/Small/Check/Llvm", "NistP/Small/Check/LlvmRun", "NistP/Edge/Sim"
C = ["NistP/Edge/" + m for m in "Known Cpp ReadC Switches Print".split()]
source = lambda m: open(f"{root}/{m}.lean").read()
core = source(CORE); cut = core.index("section\nopen Lean.Order")
outcome = re.search(r"def outcome.*?\n\n", source(RUN), re.S)[0].replace("def outcome", "def seen (other : Bool)").replace(": Option Nat :=", ": Option (Nat × List Event) :=").replace("(.int v), _) => some v", "(.int v), s) => some (v, s.seen)").replace("  let m : Mem", "  let w := (List.range 8).foldl (fun w i => w.set! (120 + i) (Cell.byte (if other then 0x33 else if i == 7 then 0xda else 0x5a))) w\n  let m : Mem")
def sh(cmd, d, t=600, memory=None, **k):
    limit = (lambda: resource.setrlimit(resource.RLIMIT_AS, (memory, memory))) if memory else None
    try: return subprocess.run(cmd, shell=True, cwd=d, env=dict(os.environ, LEAN_PATH=d), capture_output=True, text=True, timeout=t, preexec_fn=limit, **k)
    except subprocess.TimeoutExpired as e: return subprocess.CompletedProcess(cmd, 124, (e.stdout or b"").decode(), "")
def parts(t):
    """The parser in four modules, so that a mutant compiles less: the last has the name of the whole."""
    cuts = [0] + [t.rindex("\n\n", 0, t.index(x)) for x in ("\ndef runtime", "\nstructure Module", "\ndef instruction")] + [len(t)]
    head = "namespace NistP.Small.Llvm\nopen NistP.Edge\n"; names = [LLVM + x for x in ("A", "B", "C", "")]
    l = [t[a:b] for a, b in zip(cuts, cuts[1:])]
    return cuts, {names[0]: l[0] + "\nend NistP.Small.Llvm\n", names[1]: "import NistP.Small.Check.LlvmA\n" + head + l[1], names[2]: "import NistP.Small.Check.LlvmB\n" + head + l[2] + "\nend\n",
        names[3]: "import NistP.Small.Check.LlvmB\nimport NistP.Small.Check.LlvmC\n" + head + "section\nvariable (M : Module) (S : Scope)\n" + l[3]}
PARTS = list(parts(source(LLVM))[1])
def changed(t, a):
    p = parts(t)[1]; k = sum(c <= a for c in parts(source(LLVM))[0]) - 1
    return {m: p[m] for m in [PARTS, PARTS[1:2], PARTS[2:], PARTS[3:]][k]} | ({RUN: source(RUN), "Mutrun": MAIN["Mutrun"]} if k == 0 else {})
def build(d, texts, exes):
    """Compiles the texts in d; the other modules are those of base."""
    for m in [CORE, RUN] + PARTS + C:
        os.makedirs(os.path.dirname(f"{d}/{m}"), exist_ok=True)
        if m not in texts: os.symlink(f"{work}/base/{m}.olean", f"{d}/{m}.olean")
    for m, t in texts.items():
        open(f"{d}/{m}.lean", "w").write(t)
        r = sh(f"lean -j1 -o {m}.olean -c {m}.c {m}.lean && leanc -c -O{int(m == CORE or d.endswith('/base'))} -o {m}.o {m}.c", d, 300, 12 << 30)
        if r.returncode: return (r.stdout + r.stderr + "failed")[:300]
    for e, ms in exes.items():
        r = sh(f"leanc -o {e} " + " ".join(f"{d if m in texts else work + '/base'}/{m}.o" for m in ms), d)
        if r.returncode: return "link " + r.stderr[:300]
MAIN = {"Mutrun": open(here + "/Mutrun.lean.in").read().replace("OUTCOME", outcome), "Edgex": open(root + "/tools/Edgex.lean").read()}
EXES = {"mutrun": [CORE] + PARTS + [RUN, "Mutrun"], "edgex": [CORE] + C + ["Edgex"]}
lines = lambda f: open(f"{work}/{f}").read().splitlines() if os.path.exists(f"{work}/{f}") else []
def runs(d, c, stop=lambda i, o: False):
    out, n, tries = [], len(lines("cases")), 0
    while len(out) < n and tries < 2:      # a run that does not end, or fails, counts as stuck
        p = subprocess.Popen(f"ulimit -s 1000000; ulimit -v 6000000; exec timeout {SECONDS} {d}/mutrun cases {len(out)}", shell=True, cwd=work, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True)
        for l in p.stdout:
            out.append(l.rstrip("\n"))
            if stop(len(out) - 1, out[-1]): p.kill(); p.wait(); return out
        p.wait()
        if len(out) < n: out.append("stuck"); tries += 1
    out = out[:n] + ["stuck"] * (n - len(out))
    for u in lines("units") if c else []:
        r = sh(f"ulimit -s 1000000; exec {d}/edgex run '{u.split('|')[1]}' {u.split('|')[0]}.c include/*.h < {u.split('|')[0]}.calls", work, SECONDS, 6 << 30)
        k = len(lines(u.split("|")[0] + ".calls")); l = [x.replace(" ", "_").replace("_#_", " ") for x in r.stdout.split("\n")[:-1]]; out += (l + ["stuck"] * k)[:k]
    return out
want = lines("expected") + [x for u in lines("units") for x in lines(u.split("|")[0] + ".expected")]
same = lambda a, w: a == w or "_" in w and len(a.split("_")) == len(w.split("_")) and all(y == "*" or x.replace("??", "a5") == y for x, y in zip(a.split("_"), w.split("_")))
bad = lambda o, w: o != "stuck" and w != "any" and not same(o.split(" ")[0], w)
def judge(out, base):
    for i, (o, b, w) in enumerate(zip(out, base, want)):
        if bad(o, w) and not bad(b, w): return f"wrong {i}"
    for p in lines("pairs"):
        k, i, j = p.split(" ")[:3]; i, j = int(i), int(j)
        holds = lambda l: max(i, j) >= len(l) or "stuck" in (l[i], l[j]) or (l[i].split(" ")[k != "shown":] == l[j].split(" ")[k != "shown":]) == (k == "same")
        if holds(base) and not holds(out): return f"{'stuck' if k == 'same' else 'wrong'} pair {i} {j}"
    for i, (o, b) in enumerate(zip(out, base)):
        if o == "stuck" != b: return f"stuck {i}"
    return "alive" + " trace" * (out != base)
def tested(d):
    own = sh(f"lean -j1 {here}/TestCore.lean", d, 60, 6 << 30).stdout.strip() or "stuck core" if what == "Core" else "ok"
    if own.startswith("wrong"): return own
    r = judge(runs(d, what == "Core", lambda i, o: bad(o, want[i]) and not bad(base[i], want[i]) or "ALIVE" in os.environ and o == "stuck" != base[i]), base)
    return own[:40] if r.startswith("alive") and own != "ok" else r
def one(m):
    k, (line, kind, a, b, new) = m
    d = f"{work}/m/{what}{k}"; shutil.rmtree(d, ignore_errors=True); os.makedirs(d)
    t = text[:a] + new + text[b:]
    try:
        if what == "means": e = build(d, {CORE: t, SIM: source(SIM)}, {}); verdict = "alive" if not e else "proof" if os.path.exists(f"{d}/{CORE}.o") else "refused"
        else:
            e = build(d, changed(t, a), {"mutrun": EXES["mutrun"]}) if what == "Llvm" else build(d, {CORE: t[:cut + len(t) - len(text)] + "end NistP.Edge\n"}, EXES)
            verdict = "refused" if e else tested(d)
            if e and e.startswith("link"): verdict += " link"
    finally: shutil.rmtree(d, ignore_errors=True)
    flat = lambda s: re.sub(r"\s+", " ", s)[:70]
    start = text.rfind("\n", 0, a) + 1
    return f"{what} {key[k]} {line}:{a - start} {kind} {verdict} | {flat(text[a:b])} -> {flat(new)}"
SECONDS = 600
if not os.path.exists(work + "/base/edgex") or what == "base":
    e = build(work + "/base", {CORE: core, **parts(source(LLVM))[1], **{m: source(m) for m in [RUN] + C}, **MAIN}, EXES)
    if e: sys.exit(e)
    shutil.rmtree(work + "/include", ignore_errors=True); shutil.copytree(root + "/NistP/Edge/include", work + "/include")
    if what == "base": sys.exit()
if what == "Core" and sh(f"lean {here}/TestCore.lean", work + "/base").stdout.strip() != "ok": sys.exit("TestCore fails")
import time; t0 = time.time(); base = runs(work + "/base", what == "Core") if what != "means" else []; SECONDS = int(8 + 3 * (time.time() - t0))
print("base", len(base), "cases", base.count("stuck"), "stuck", int(time.time() - t0), "s", flush=True)
text = source(LLVM) if what == "Llvm" else core
every = list(mutants(text)); key = keys(text, every); lo, hi = map(int, os.environ.get("LINES", "0-99999").split("-"))
todo = [m for m in enumerate(every) if (what == "Llvm" or (m[1][2] > cut) == (what == "means")) and lo <= m[1][0] <= hi]
past = {l.split()[1]: l for l in lines(what + ".txt")}      # with ALIVE=1 only those that an earlier run left alive or did not know
keep = {k for k, _ in todo if (past.get(key[k], "- - - - alive").split()[4] == "alive" if os.environ.get("ALIVE") else key[k] in sys.argv[3:] or len(sys.argv) == 3)}
old = [past[key[k]] for k, _ in todo if k not in keep and key[k] in past]
with concurrent.futures.ThreadPoolExecutor(int(os.environ.get("JOBS", 8))) as pool, open(f"{work}/{what}.new", "w") as f:
    for r in concurrent.futures.as_completed([pool.submit(one, m) for m in todo if m[0] in keep]): f.write(r.result() + "\n"); f.flush(); old.append(r.result())
if len(sys.argv) == 3: open(f"{work}/{what}.txt", "w").write("".join(l + "\n" for l in sorted(old, key=lambda l: [int(x) for x in l.split()[2].split(":")])))
import collections; print(what, dict(collections.Counter(l.split()[4] for l in old)))
