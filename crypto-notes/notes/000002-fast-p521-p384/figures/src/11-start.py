# Data: the experiment levels of bench/clock, streams of 32-bit multiplications at full rate.
import csv, statistics
from kit import *
from clock_data import TOP, stream, shape
B, O, V, K, SUB = P['blue'], P['orange'], P['vermil'], P['ink'], P['sub']
D = {(cpu, bits): stream(cpu.lower().replace(" ", "-"), w + "mul") for cpu in ("Ice Lake", "Cascade Lake") for bits, w in (("128", "x"), ("256", "y"), ("512", "z"))}
F = {k: shape(d) for k, d in D.items()}; RATE, CLOCK = F["Ice Lake", "128"]["rate"], F["Ice Lake", "128"]["level"]      # full speed: two a cycle at the scalar clock
ms = lambda us: f"{us / 1000 - 1e-9:.2g} ms"; held = lambda k: f"{F[k]['level']:.2f} for {ms(F[k]['hold'])}"
z = F["Ice Lake", "512"]; between = statistics.median(r for t, (g, r) in D["Ice Lake", "512"].items() if z["warm"] <= t < z["steady"]) / RATE
CALL = next(float(r["us"]) for r in csv.DictReader(l for l in open(TOP + "/results/ice-lake-8375c/pauses.csv") if l[0] != "#")
            if (r["library"], r["curve"], r["op"], r["scenario"]) == ("small", "P-521", "ecdh", "warm"))      # microseconds
s = SVG(540, 800, "Relative speed at the start of a stream of vector multiplications, and of the scalar work after its end.")
s.title("Speed of vector multiplications at start-up\nand of the scalar work that follows", "3 ms of full-rate multiplications after a pause, then scalar work.\nHeight: fraction of full speed. Shaded area: time lost.")
x0, K_ = 94, 0.232; GAP = 16; T1, T2 = 500, 1250          # units a microsecond; microseconds shown of the stream's start and after its end
xa = lambda t: x0 + K_ * t; xb = lambda t: x0 + K_ * T1 + GAP + K_ * t
H = 62; y = 150
s.bracket(xa(0), xa(T1), y + 2, "start of the stream", up=True, size=15.5); s.bracket(xb(0), xb(T2), y + 2, "scalar work after it", up=True, size=15.5)
def steps(pts, f, end):      # bins of 25 microseconds as a staircase
    out = []
    for t, v in pts: out += [(f(t), v), (f(min(t + 25, end)), v)]
    return out
notes = {("Ice Lake", "256"): [(xa(165), .62, f"{F['Ice Lake', '256']['start'] / RATE:.2f} for\n{ms(z['warm'])}")], ("Ice Lake", "512"): [(xa(170), .30, f"{between:.2f}"), (xb(550), .50, held(("Ice Lake", "512")))],
         ("Cascade Lake", "256"): [(xb(340), .56, held(("Cascade Lake", "256")))], ("Cascade Lake", "512"): [(xb(340), .44, held(("Cascade Lake", "512")))]}
for cpu in ("Ice Lake", "Cascade Lake"):
    y += 30; s.text(24, y, cpu, size=16, bold=True); y += 10
    for bits, col, wash in (("128", B, P['blueWash']), ("256", O, P['orangeWash']), ("512", V, P['vermilWash'])):
        if (cpu, bits) == ("Cascade Lake", "128"): continue      # flat, as on Ice Lake
        d = D[cpu, bits]; fy = lambda v: y + H - H * min(v, 1)
        a = steps([(t, r / RATE) for t, (g, r) in d.items() if t < T1], xa, T1); b = steps([(t - 3000, g / CLOCK) for t, (g, r) in d.items() if 3000 <= t < 3000 + T2], xb, T2)
        for q, c in ((a, col), (b, P['g1'])):
            s.poly([(q[0][0], fy(1))] + [(x, fy(v)) for x, v in q] + [(q[-1][0], fy(1))], color="none", w=0, fill=wash, closed=True)
            s.line(q[0][0], fy(0), q[-1][0], fy(0), color=P['line']); s.line(q[0][0], fy(1), q[-1][0], fy(1), color=P['line'], w=.7)
            s.poly([(x, fy(v)) for x, v in q], color=c, w=2.2, cap="butt")
        s.text(24, y + H / 2 + 5, bits + " bits", size=15.5, color=col, bold=True)
        for x, v, t in notes.get((cpu, bits), []): s.text(x, fy(v) + 5, t, size=15.5, color=SUB, anchor="middle" if x > xb(0) else "start")
        if cpu == "Ice Lake" and bits == "128":      # one warm ECDH on P-521 in ifma, to scale
            s.rect(xa(0), fy(.42), K_ * CALL, 12, fill=K); s.rich(xa(0) + K_ * CALL + 7, fy(.42) + 11, "one ECDH", size=15.5, color=K)
        y += H + 16
y -= 16
for f, ticks in ((xa, ((0, "0"), (250, ""), (500, "0.5"))), (xb, ((0, "0"), (500, "0.5"), (1000, "1 ms")))):
    for t, l in ticks:
        s.line(f(t), y, f(t), y + 4, color=P['outline'])
        if l: s.text(f(t), y + 21, l, size=15.5, color=SUB, anchor="end" if (f is xa and t == 500) else "start" if t == 0 else "middle")
s.h = int(y + 38)
s.save("11-start"); print(f"one call {CALL:.0f} microseconds")
