from kit import *
import csv, glob, math, os, statistics, sys
# Costs from experiments/waterfall (the C implementation and AWS-LC in one process, warm, core cycles): lower quartiles, median over processes.
here = os.path.dirname(os.path.abspath(__file__))
def prices(machine):
    v = {}
    for f in glob.glob(f"{here}/experiments/waterfall/results/{machine}-*.csv"):
        for r in csv.reader(open(f)):
            if not r[0].startswith("#") and int(r[1]) >= 100: v.setdefault(r[0], []).append(float(r[2]))
    return {k: statistics.median(x) for k, x in v.items()}
# Counts from experiments/waterfall/counts.py. AWS-LC: doublings and additions of [k]P, mixed additions and doublings of [k]G, and their multiplications.
# The C implementation (mulx): windows of six bits, table, all multiplications of [k]P; additions and doublings of the comb as the textbook makes it,
# and all multiplications of [k]G.
C = {(r["library"], int(r["curve"]), r["quantity"]): (int(r["first"]), int(r["second"])) for r in csv.DictReader(open(f"{here}/experiments/waterfall/results/counts.csv"))}
MS = ": multiplications, squarings"
N = {c: dict(kp=C["AWS-LC", c, "[k]P: doublings, additions"], kg=C["AWS-LC", c, "[k]G: additions, doublings"], **{k: C["AWS-LC", c, k + MS] for k in ("double", "add", "mixadd")},
             win=C["mulx", c, "[k]P: windows, bits of a window"][0], tab=C["mulx", c, "[k]P outside the windows" + MS], P=C["mulx", c, "[k]P" + MS],
             comb=C["mulx", c, "[k]G: additions, doublings"], G=C["mulx", c, "[k]G" + MS]) for c in (384, 521)}
def steps(t, c, op, backends):
    """levels after each step, and what the multiplication and squaring, timed alone, explain of the step to mulx"""
    n, a = N[c], lambda x: t[f"aws{c}_{x}"]
    o = lambda x, b=backends[0]: t[f"{b}{c}_{x}"]
    cost = lambda m, s: m * a("mul2") + s * a("sqr2")
    core, call = ("core_mul", "ecdh") if op == "ECDH" else ("core_base", "base")
    if op == "ECDH":
        was = n["kp"][0] * a("dbl") + n["kp"][1] * a("add")
        now = n["win"] * (6 * a("dbl") + a("madd")) + cost(*n["tab"]) * a("add") / cost(*n["add"])
        textbook, ours = [n["win"] * (6 * d + m) + x for d, m, x in zip(n["double"], n["mixadd"], n["tab"])], n["P"]
    else:
        was, now = (adds * a("madd") + dbls * a("dbl") for adds, dbls in (n["kg"], n["comb"]))
        textbook, ours = [m * n["comb"][0] + d * n["comb"][1] for m, d in zip(n["mixadd"], n["double"])], n["G"]
    d = [a(call) - a(core) - (o(call) - o(core)),       # checks, conversions, inversion
         a(core) - was,                                 # all that AWS-LC's core does outside its point operations
         was - now, cost(*textbook) - cost(*ours),      # fewer operations, other formulas, at AWS-LC's costs
         now - cost(*textbook)]                         # what the point operations cost beyond their multiplications
    L = [a(call)]
    for x in d: L.append(L[-1] - x)
    L += [o(call, b) for b in backends]
    alone = ours[0] * (a("mul2") - t[f"our{c}_mul2"]) + ours[1] * (a("sqr2") - t[f"our{c}_sqr2"])
    return L, alone
MACHINES = {"ice-lake": ["mulx", "ifma"], "cascade-lake": ["mulx"]}
if "table" in sys.argv:
    for m, B in MACHINES.items():
        t = prices(m)
        for op in ("ECDH", "kG") if t else ():
            for c in N:
                L, alone = steps(t, c, op, B)
                print(m, op, c, " ".join(f"{x/1e3:.1f}" for x in L), "| factors", " ".join(f"{x/y:.2f}" for x, y in zip(L, L[1:])),
                      f"| last two {L[4]/L[6]:.2f} | all {L[0]/L[6]:.2f} {L[0]/L[-1]:.2f} | product alone {alone/1e3:.1f} of {(L[5]-L[6])/1e3:.1f}",
                      *[f"| additions in C {N[c]['kg'][0] * (t[f'aws{c}_madd_c'] - t[f'aws{c}_madd']) / 1e3:.1f} of {(L[1]-L[2])/1e3:.1f}"] * (op == "kG"))
    sys.exit()

machine = os.environ.get("MACHINE", "ice-lake"); t = prices(machine)
K, SUB = P['ink'], P['sub']; hue = {384: P['blue'], 521: P['orange']}
mid = lambda fewer: ["AWS-LC", "I/O, inversion", "lookups, other", fewer, "formulas", "field additions", "multiplications", "mulx", "ifma"]
rows = {"ECDH": mid("windows, table"), "kG": mid("fewer points")}
s = SVG(540, 900, "Speedup at each step from AWS-LC to the mulx and ifma backends of the C implementation, for ECDH and for fixed-base multiplication.")
s.title("Speedup over AWS-LC by step,\nfor ECDH and $[k]G$", "Thousand core cycles per call, logarithmic scale; Ice Lake, warm.")
x0, x1, y, pitch, h = 150, 492, 132, 35, 11
X = lambda v: x0 + (x1 - x0) * math.log10(v / 1e4) / 2
for c, x in ((384, 330), (521, 420)):
    s.rect(x, y - 11, 14, h, fill=hue[c]); s.text(x + 20, y, f"P-{c}", size=15.5)
for op in rows:
    s.rich(24, y, "ECDH" if op == "ECDH" else "$[k]G$", size=16, bold=True); y0 = y + 10
    ticks = (10, 20, 50, 100, 200, 500, 1000)
    for v in ticks: s.line(X(v * 1e3), y0, X(v * 1e3), y0 + 9 * pitch, color=P['rule'], w=1)
    for i, name in enumerate(rows[op]):
        named = i in (0, 7, 8); yy = y0 + i * pitch + 3
        s.text(24 if named else 36, yy + 18, name, size=15.5, color=K if named else SUB, bold=named)
        for j, c in enumerate(N):
            L, _ = steps(t, c, op, MACHINES[machine]); L.insert(7, L[6]); yb = yy + j * 16
            was, now = L[max(i - 1, 0)], L[i]
            if was != now:
                up = now > was; lo, hi = sorted((X(was), X(now)))
                s.rect(lo, yb + 1, max(hi - lo, 1.2), h, fill="white" if up else hue[c], stroke=hue[c] if up else "none", opacity=None if up else .55)
                s.text(hi + 5, yb + 12, f"\u00d7{now/was:.2f}" if up else f"\u00f7{was/now:.2f}", size=15.5, color=SUB, halo=True)
            if named:
                s.dot(X(now), yb + 6.5, color=hue[c], r=4.8, ring=1.4)
                s.text(X(now) - 9, yb + 12, f"{now/1e3:.0f}", size=15.5, color=K, anchor="end", halo=True)
    y = y0 + 9 * pitch
    for v in ticks: s.text(X(v * 1e3), y + 18, str(v), size=15.5, color=SUB, anchor="middle")
    y += 52
s.h = int(y - 22)
s.save("E-waterfall")
