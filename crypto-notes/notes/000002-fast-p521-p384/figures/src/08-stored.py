from kit import *
import csv, math, os
# time over that of fastp_verify in the same processes, under the detected CPU feature word, warm; in cycles, on Intel's cores in nanoseconds
TOP = os.path.dirname(os.path.abspath(__file__)) + "/../../bench/ablations/results"
CORES = ["Cascade Lake", "Ice Lake", "Sapphire Rapids", "Emerald Rapids", "Granite Rapids", "Zen 2", "Zen 3", "Zen 4", "Zen 5",
         "Neoverse N1", "Neoverse V1", "Neoverse V2", "Neoverse N3"]
FORMS = ["with 6 multiples", "with 3 multiples", "with 2 multiples", "even parity"]
def row(core, curve):
    t = {r["form"]: float(r["ns" if core.endswith(("Lake", "Rapids")) else "cycles"]) for r in csv.DictReader(open(f"{TOP}/{core.lower().replace(' ', '-')}/further.csv"))
         if r["curve"] == curve and r["backend"] == "detected"}
    return [t[f] / t["verification"] for f in FORMS]
Q = {c: [row(core, c) for core in CORES] for c in ("P-384", "P-521")}
if os.environ.get('LOOK'): print({c: [[round(x, 2) for x in r] for r in z] for c, z in Q.items()})
O, G_, K, SUB = P['orange'], P['green'], P['ink'], P['sub']
s = SVG(540, 520, "Relative time of ECDSA verification with stored multiples of the key and with a guessed sign of R.")
s.title("Stored multiples and a guessed sign\nin ECDSA verification", "Time relative to an ordinary verification on the same core, warm.")
def mark(x, y, i):                                          # squares and a dot: the two hues merge without red cones
    if i == 3: return s.dot(x, y, color=O, r=4.4, ring=1.2)
    s.rect(x - 5.2, y - 5.2, 10.4, 10.4, fill="white")
    s.rect(x - 3.8, y - 3.8, 7.6, 7.6, fill=(G_, "#86d0bc", "white")[i], stroke=G_, sw=1.4)
y = 132
for i, x, lab in ((0, 30, "5"), (1, 72, "2"), (2, 114, "1 stored multiple"), (3, 282, "sign of $R$ guessed correctly")):
    mark(x, y - 5.5, i); s.rich(x + 12, y, lab, size=15.5, color=K)
lo, hi, pitch, y0 = .45, 2.2, 24, y + 46
bottom = y0 + len(CORES) * pitch + 4
for i, core in enumerate(CORES): s.text(24, y0 + (i + .6) * pitch + 5.5, core, size=15.5, color=SUB)
for (curve, z), x0 in zip(Q.items(), (160, 344)):
    X = lambda q: x0 + 168 * math.log(q / lo) / math.log(hi / lo)
    s.text(x0, y0 - 10, curve, size=16, bold=True)
    for q in (.5, .7, 1, 1.4, 2):
        s.line(X(q), y0, X(q), bottom, color=K if q == 1 else P['rule'], w=1.2 if q == 1 else 1)
        s.text(X(q), bottom + 18, f"{q:g}", size=15.5, color=SUB, anchor="middle")
    for i, r in enumerate(z):
        assert lo < min(r) and max(r) < hi
        yy = y0 + (i + .6) * pitch; s.line(X(min(r)), yy, X(max(r)), yy, color=P['g4'], w=1.4)
        for j in (3, 2, 1, 0): mark(X(r[j]), yy, j)
s.h = int(bottom + 38)
s.save("08-stored")
