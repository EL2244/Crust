#!/usr/bin/env python3
"""run.py MACHINE [STEP..]: the comparisons of README.md on this processor; writes ../results/MACHINE/scalar.csv.
Steps: test, write, search, read, whole, rows (all, in this order).
WORK     working directory (../../build/ablations/scalar); finished pieces are kept, so a run can be taken up again
CORES    groups of cores, one hardware thread of each ("2,3 4,5"; default: all allowed): a search on each core; whole calls are timed on these cores
SEEDS    searches of each form (5); SCALE: factor on all search times (1)
ONLY     comparisons to run ("mul window"; default: all); the rows of the others stay in scalar.csv
PROCESSES, JOBS, WINDOW, ROUNDS: for the whole calls, as in ../turns.sh"""
import csv, os, queue, re, statistics as st, subprocess, sys, threading
HERE = os.path.dirname(os.path.abspath(__file__)); SMALL = HERE + "/../../../code/small"
env = os.environ.get; WORK = os.path.abspath(env("WORK", HERE + "/../../build/ablations/scalar")); SEEDS = range(1, int(env("SEEDS", 5)) + 1); SCALE = float(env("SCALE", 1)); ONLY = env("ONLY", "").split()
# options of the two fields, -z, shapes of a window (incomplete, complete formulas): the same for all forms of a core
CORE = dict(icx=("row=pair", "t54", "", 2, "cap2100", "cap2100"), glc=("row=odd,sqr=shld", "t54", "", 1, "mix", "mix"),
            zen4=("row=pair,shift=shx", "t54i,sqr=s36,shift=shx", ",shift=shx", 2, "inl", "mix"), zen5=("row=odd,shift=shx", "t54i,sqr=s36,shift=shx", ",shift=shx", 1, "inl", "mix"))


def core():
    c = dict(re.findall(r"^(cpu family|model)\s*: (\d+)", open("/proc/cpuinfo").read(), re.M)); f, m = int(c["cpu family"]), int(c["model"])
    return "zen5" if f == 26 else "zen4" if f == 25 else "icx" if m in (85, 106) else "glc"


def forms(c):
    """kernels: (comparison, curve, op, form, spec, seconds on the model, seconds timed, operations a round, start); the first of a comparison is its base.  whole: (comparison, curve, form, kind, spec)"""
    o, g, shift, _, win, cwin = CORE[c]; f = lambda red="f33": f"{red},{o}"; call = g + ",share=1,lazy=2,loose=8/call"; K = []
    add = lambda cmp, curve, op, model, timed, rows, start=None: K.extend((cmp, curve, op, name, spec, model, timed, per, start) for name, spec, per in rows)
    reductions = [("two folds", "f33"), ("two folds between the rows", "f33,cut=1"), ("both ends", "t24"), ("Montgomery", "m2s"), ("Montgomery between the rows", "m2s,cut=1")]
    add("reduction-product", "P-384", "product", 4, 60, [(n, f"product/{f(r)}/inl", 2) for n, r in reductions])
    add("reduction-doubling", "P-384", "doubling", 10, 200, [(n, f"dbl-tangent/{f(r)}/inl", 1) for n, r in reductions + [("every product reduced", "f33,lazy=0")]])
    add("doubling", "P-384", "doubling", 10, 200, [(n, f"dbl-{k}/{f()}/inl", per) for n, k, per in (("tangent", "tangent", 1), ("textbook 4M+4S", "textbook", 1), ("textbook 3M+5S", "textbook-3m5s", 1), ("modified Jacobian", "modified", 1),
        ("seven first family", "seven", 1), ("seven second family", "second", 1), ("2.5M+4.5S", "pair", 2), ("complete", "complete", 1))])
    add("addition", "P-384", "addition", 10, 200, [(n, f"run-{k}/{f()}/inl", 1) for n, k in (("XYZZ", "xyzz"), ("Jacobian", "jacobian"), ("run of nine", "nine"), ("complete", "complete"))])
    add("window", "P-384", "six-bit window", 30, 500, [(n, f"{k}/{f()}/{s}", 1) for n, k, s in (("tangent", "window-tangent-j", win), ("textbook 4M+4S", "window-textbook", win), ("tangent with the addition in 11", "window-tangent-11", win),
        ("seven first family", "window-seven", win), ("seven second family", "window-second", win), ("complete", "window6-complete-mixed", cwin))])
    add("product", "P-521", "dependent product", 4, 60, [(n, f"p521-product-chain/{k}{shift}/inl", 1) for n, k in (("81 in columns", "s81"), ("Toeplitz 54", "t54"), ("Toeplitz 54 signed", "t54i"), ("Karatsuba 54", "k54"),
        ("symmetric 45", "g45i"), ("nested Toeplitz 36", "n36"), ("nine full words", "full"))])
    add("square", "P-521", "dependent square", 4, 60, [("45", f"p521-square-chain/s81{shift}/inl", 1), ("36", f"p521-square-chain/s81,sqr=s36{shift}/inl", 1)])
    for op, k in ("product", "t54"), ("square", "s81"):
        add("carry-" + op, "P-521", "dependent " + op, 4, 60, [(n, f"p521-{op}-chain/{k},close={c}{shift}/inl", 1) for n, c in (("serial", "serial"), ("three chains of three", "blocks"), ("parallel", "par"))])
    first = f"p521-dbl-scaled/{call}"; add(None, "P-521", "", 10, 200, [("", first, 1)])      # its two routines are where all forms with calls begin
    kinds = (("tangent", "tangent", 1), ("textbook 4M+4S", "textbook", 1), ("textbook 3M+5S", "textbook-3m5s", 1), ("seven first family", "seven", 1), ("seven second family", "second", 1), ("2.5M+4.5S", "pair-a", 2))
    add("doubling", "P-521", "doubling", 10, 200, [(n, f"p521-dbl-{k}/{call}", per) for n, k, per in kinds + (("modified Jacobian", "modified-3m5s", 1), ("complete", "complete", 1))], first)
    add("doubling-in-line", "P-521", "doubling", 15, 300, [(n, f"p521-dbl-{k}/{g}/inl", per) for n, k, per in kinds])
    add("addition", "P-521", "addition", 10, 200, [(n, f"p521-run-{k}/{call}", 1) for n, k in (("XYZZ", "xyzz"), ("Jacobian", "jacobian"), ("run of nine", "nine"), ("complete", "complete"))], first)
    add("window", "P-521", "six-bit window", 15, 300, [(n, f"p521-{k}/{call}", 1) for n, k in (("tangent", "window-tangent"), ("textbook 3M+5S", "window-textbook-3m5s"), ("tangent with the addition in 11", "window-tangent-11"), ("seven first family", "window-seven"),
        ("seven first family with the addition in 11", "window-seven-11"), ("seven second family with the addition in 11", "window-second-11"), ("2.5M+4.5S", "window-pair-c"), ("complete", "window6-complete-mixed"))], first)
    a, b = (lambda w="": f"window{w}-tangent-j/{f()}/{win}"), (lambda w="": f"p521-window{w}-tangent/{call}")
    W = [("mul", "P-384", n, kind, s) for n, kind, s in (("six-bit table", "table6", a()), ("five-bit table", "table5", a(5)), ("six-bit table by an inversion", "affine6", a()), ("merged digits", "merged-level", a(10)),
         ("merged digits by an inversion", "merged-inverse", a(10)), ("textbook with an inverted table", "affine6", f"window-textbook/{f()}/{win}"), ("complete", "affine-y6", f"window6-complete-mixed/{f()}/{cwin}"))]
    W += [("mul", "P-521", n, kind, s) for n, kind, s in (("six-bit table", "table6", b()), ("five-bit table", "table5", b(5)), ("six-bit table by an inversion", "affine6", b()), ("merged digits", "merged-level1", b(10)),
          ("merged digits by an inversion", "merged-inverse1", b(10)), ("textbook with an inverted table", "affine-y6", f"p521-window-textbook-3m5s/{call}"), ("complete", "affine-y6", f"p521-window6-complete-mixed/{call}"),
          ("seven first family with the addition in 11", "table6", f"p521-window-seven-11/{call}"), ("seven second family with the addition in 11", "table6", f"p521-window-second-11/{call}"), ("2.5M+4.5S", "table-s6", f"p521-window-pair-c/{call}"))]
    return K, W


name = lambda spec: WORK + "/" + re.sub(r"\W", "_", spec)
searched = lambda spec: re.sub(r"window(5|10)-", "window-", spec)      # one text serves all widths
cold = lambda W: sorted({f"{k}/{s.split('/')[1]}" for _, _, _, kind, s in W for k in (kind, "ends")})
sh = lambda c, **kw: subprocess.run(c, shell=True, text=True, **kw)


def chosen(K, W):
    """The forms of ONLY, with the kernels that its whole calls are built on (these give no rows)."""
    if not ONLY: return K, W
    W = [w for w in W if w[0] in ONLY]; need = {searched(w[4]) for w in W}; K = [k if k[0] in ONLY else (None, *k[1:]) for k in K if k[0] in ONLY or k[4] in need or k[0] is None]
    return K, W


def pinned(jobs):
    """Each job, a function of a core, on one of CORES."""
    q = queue.Queue(); [q.put(j) for j in jobs]; failed = []
    def work(c):
        while True:
            try: j = q.get_nowait()
            except queue.Empty: return
            try: j(c)
            except Exception as e: failed.append(e)
    t = [threading.Thread(target=work, args=(c,)) for c in env("CORES", " ".join(map(str, sorted(os.sched_getaffinity(0))))).replace(",", " ").split()]; [x.start() for x in t]; [x.join() for x in t]
    if failed: raise failed[0]


def main(machine, steps):
    c = core(); z = CORE[c][3]; K, W = chosen(*forms(c)); os.makedirs(WORK, exist_ok=True); A = WORK + "/anneal"; specs = list(dict.fromkeys(k[4] for k in K))
    sh(f"cc -O2 -o {A} {HERE}/anneal.c -lm", check=True)
    if "test" in steps:
        sh(f"cd {HERE} && python3 test_formulas.py && python3 test_formulas521.py", check=True, stdout=subprocess.DEVNULL)
        pinned([lambda cpu, f=f: sh(f"cd {HERE} && taskset -c {cpu} python3 test_lines.py {f} 2600 > {name('lines-' + f)} || echo FAILED >> {name('lines-' + f)}") for f in {s.split("/")[1] for s in specs if s[:4] != "p521"} if not os.path.exists(name("lines-" + f))])
        assert not sh(f"grep -l FAILED {WORK}/lines_*").returncode == 0, "test_lines.py"
    if "write" in steps:
        one = lambda cmd, out: lambda cpu: os.path.exists(out) or sh(f"taskset -c {cpu} python3 {HERE}/{cmd} {out}.tmp && (mv {out}.tmp.state {out}.state 2>/dev/null; mv {out}.tmp {out})", check=True)
        pinned([one(f"gen.py {s}", name(s) + ".txt") for s in specs] + [one(f"whole.py cold {s}", name("cold-" + s) + ".txt") for s in cold(W)])
    if "search" in steps:
        def search(text, seed, model, timed, start=None):
            def job(cpu):
                out = f"{text}.{seed}"; begin = ""
                if os.path.exists(out + ".s"): return
                if start:
                    sh(f"{A} -z {z} -s {out}.first {text}.txt", stdout=subprocess.DEVNULL, check=True)
                    begin = f"-l {out}.first -K " + sh(f"python3 {HERE}/graft.py {start}.txt {start}.{seed}.genes {text}.txt {out}.first", capture_output=True, check=True).stdout.strip()
                for _ in range(2):
                    if not sh(f"taskset -c {cpu} timeout {int(3 * SCALE * (timed + model)) + 60} {A} {begin} -z {z} -S {seed} -f {model * SCALE} -t {timed * SCALE} -s {out}.genes -o {out}.tmp {text}.txt > {out}.log").returncode:
                        return sh(f"mv {out}.tmp.bin {out}.s.bin; mv {out}.tmp {out}.s")
                raise RuntimeError("no schedule for " + out)
            return job
        time = {k[4]: k[5:7] + (k[8] and name(k[8]),) for k in K}; starts = {k[8] for k in K}
        pinned([search(name(s), n, *time[s]) for s in specs if s in starts for n in SEEDS] + [search(name("cold-" + s), 1, *((10, 0) if s[:4] == "ends" else (20, 150))) for s in cold(W)])
        pinned([search(name(s), n, *time[s]) for n in SEEDS for s in sorted(specs, key=lambda s: -time[s][1])])
    if "read" in steps:
        def read(out, text):
            def job(cpu):
                if os.path.exists(out + ".read") or not os.path.exists(out + ".s"): return
                got = []
                for _ in range(12):
                    r = re.search(r"^READING.*", sh(f"taskset -c {cpu} {A} -l {out}.genes -z {z} -r 41 {text}.txt", capture_output=True).stdout, re.M)
                    if r and "busy" not in r[0]: got.append(r[0])
                    if len(got) == 3: return open(out + ".read", "w").write("\n".join(got) + "\n")
            return job
        pinned([read(f"{name(s)}.{n}", name(s)) for n in SEEDS for s in specs])
    label = lambda i, n: f"w{i}s{n}"
    if "whole" in steps and W:
        lib = WORK + "/small/libfastp.a"; builds = []
        sh(f"make -s -C {SMALL} OUT={WORK}/small {lib} && cc -O2 -I{SMALL}/c -o {WORK}/calls {HERE}/calls.c {lib} -ldl", check=True)
        def build(so, n, more=""):
            return lambda cpu: sh(f"{more} taskset -c {cpu} python3 {HERE}/whole.py build {lib} {WORK}/{so}.so {WORK}/list{n} > {WORK}/{so}.txt; "
                                  f"taskset -c {cpu} {WORK}/calls check {WORK}/{so}.so {WORK}/list{n} > {WORK}/{so}.agree")
        for n in SEEDS:
            lines = []
            for i, (_, curve, _, kind, s) in enumerate(W):
                fs = s.split("/")[1]; t = name(searched(s)); sh(f"cp {t}.txt.state {t}.{n}.txt.state")
                lines.append(f"{label(i, n)} {kind} {s} {t}.{n}.s {name(f'cold-{kind}/{fs}')}.1.s {name('cold-ends/' + fs)}.1.s\n")
            open(f"{WORK}/list{n}", "w").writelines(lines); builds.append(build(f"w{n}", n))
        pinned(builds + [build("control", 1, "NO_FIX=1")]); right = lambda so: open(f"{WORK}/{so}.agree").read().count(" 0 wrong")
        assert all(right(f"w{n}") == len(W) for n in SEEDS) and 0 < right("control") < len(W), "a form is wrong, or the control is not"
        sh(f"sh {HERE}/../turns.sh {WORK}/calls.csv {WORK}/calls time " + " ".join(f"{WORK}/w{n}.so {WORK}/list{n}" for n in SEEDS), check=True)
    if "rows" in steps:
        rows = []; base = {}
        def row(cmp, curve, op, form, v, ns, how, backend="scalar"):
            assert v, f"no reading of {cmp}, {form}"
            m = st.median(v); b = base.setdefault((cmp, curve), (form, m))
            rows.append([cmp, curve, backend, op, form, b[0], "warm", round(m, 1), ns and round(st.median(ns)), round(m / b[1], 4), round((max(v) - min(v)) / m, 4), len(v), how])
        for cmp, curve, op, form, s, model, timed, per, _ in K:
            v = [st.median(float(l.split()[3]) for l in open(f)) / per for n in SEEDS for f in [f"{name(s)}.{n}.read"] if os.path.exists(f)]
            if cmp: row(cmp, curve, op, form, v, None, f"kernel {s}; searched {timed * SCALE:g} s a seed")
        S = {(r["form"], r["curve"]): r for r in csv.DictReader(open(WORK + "/calls.csv"))} if W else {}
        for i, (cmp, curve, form, kind, s) in enumerate(W):
            r = [S[label(i, n), curve] for n in SEEDS]
            row(cmp, curve, "mul", form, [float(x["cycles"]) for x in r], [float(x["ns"]) for x in r], f"call {kind} {s}")
        for (form, curve), x in S.items():
            if form in ("program", "routine"): base["scale", curve] = base["mul", curve]; row("scale", curve, "ecdh", f"C implementation; {form}", [float(x["cycles"])], [float(x["ns"])], "call; for scale", "mulx"); rows[-1][10:12] = x["spread"], x["runs"]
        out = os.path.join(env("RESULTS", os.path.dirname(HERE) + "/results"), machine); os.makedirs(out, exist_ok=True); out += "/scalar.csv"
        if ONLY and os.path.exists(out): rows = [r for r in list(csv.reader(open(out)))[1:] if r[0] not in {x[0] for x in rows}] + rows
        w = csv.writer(open(out, "w"), lineterminator="\n"); w.writerow("comparison curve backend op form base scenario cycles ns ratio spread runs how".split()); w.writerows(rows)


if __name__ == "__main__": main(sys.argv[1], sys.argv[2:] or "test write search read whole rows".split())
