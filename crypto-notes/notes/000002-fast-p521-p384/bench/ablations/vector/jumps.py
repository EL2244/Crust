#!/usr/bin/env python3
"""jumps.py WORK > ../results/MACHINE/jumps.csv: the kernels of the timed searches in WORK (see run.py) that hold jumps to the next instruction, against copies
in which each such jump is a no-op of its length, or is left out.  Times are ratios to the kernel as found, in a long loop and in calls of 12 turns behind other code.
The stored files come from run.py --sets doublings --seeds 2 --steps write search --only
'p384-256-lanes.plane|p521-256-lanes11.plane|p521-256-row.seven-second|p384-512-row.tangent|p521-512-two.six-squares|q521-avx2-row58.seven-second|128.*(plane|seven-second)'."""
import glob, json, os, re, subprocess, sys
import native, run
work = os.path.abspath(sys.argv[1])
JUMP = r"  jmp (\w+_ks\d+)\n\1:\n"
FORMS = {"copy": r"\g<0>", "no_op": "  xchg %ax, %ax\n", "left_out": ""}
groups, jumps = [], {}
for s in sorted(glob.glob(work + "/timed-*/*.s")):
    text, n, search = open(s).read(), os.path.basename(s)[:-2], s.split(os.sep)[-2]
    jumps[n, search] = len(re.findall(JUMP, text))
    if jumps[n, search]:
        groups.append([s[:-2]])
        for form, new in FORMS.items():
            d = f"{work}/jumps/{search}.{form}"
            os.makedirs(d, exist_ok=True)
            open(f"{d}/{n}.log", "w")
            assert not native.wrong(re.sub(JUMP, new, text), json.load(open(f"{work}/text/{n}.cases.json")), f"{d}/{n}.so"), s
            groups[-1].append(f"{d}/{n}")
subprocess.run(["cc", "-O2", "-o", work + "/loops", run.HERE + "/loops.c", "-ldl"], check=True)
print("kernel,search,jumps,scenario,cycles", *FORMS, sep=",")
for scenario, more in ("loop", ()), ("behind other code", ("-t", "12")):
    t = {(x["kernel"], x["search"]): x for x in run.timed(work, groups, 5, more)}
    for (n, search), k in jumps.items():
        if all((n, x) in t for x in [search] + [f"{search}.{f}" for f in FORMS]):
            print(n, search, k, scenario, round(t[n, search]["cycles"], 1), *(f"{t[n, f'{search}.{f}']['ns'] / t[n, search]['ns']:.4f}" for f in FORMS), sep=",")
        elif not k and not more:
            print(n, search, 0, *[""] * 5, sep=",")
