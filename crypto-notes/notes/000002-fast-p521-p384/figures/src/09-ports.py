# What one field multiplication asks of an Ice Lake core: the counts of bench/tuning/ports.py, with port assignments as in chapter 1 (a word product:
# ports 1 and 5, two issue slots). Measured: bench/ablations/routines for the shared assembly, ports.py for the test kernel.
import csv, os
from kit import *
from ablations import rows
here = os.path.dirname(os.path.abspath(__file__))
C = {r["routine"]: r for r in csv.DictReader(open(here + "/../../bench/results/tuning/ports.csv"))}
read = lambda n: int(float(C[n]["cycles"] or rows("routines", core="Ice Lake", routine="L" + n)[0]["cycles"]) + 0.5)
D = {"P-384": "full384mul", "P-521, general registers": "p521-product/t54/inl", "P-521, sums in vectors": "product521x"}
s = SVG(540, 674, aria="Cycles for which each resource of the core is busy during one field multiplication, for both primes")
s.title("Execution resources used by one\nfield multiplication with mulx", "Busy cycles per resource, by operation count, Ice Lake.")
x0, u = 176, 3.2; y = 128; base = 622
for t in range(0, 101, 20):
    s.line(x0 + u * t, 140, x0 + u * t, base, color=P['rule'] if t else P['outline'], w=1); s.text(x0 + u * t, base + 20, t, size=15.5, color=P['faint'], anchor="middle")
s.text(x0 - 14, base + 20, "cycles", size=15.5, color=P['faint'], anchor="end")
for name, n in D.items():
    bars = [(lab, float(C[n][k])) for lab, k in (("multiplier port", "multiplier_port"), ("two carry ports", "carry_ports"), ("all four ports", "four_ports"), ("issue, 5 per cycle", "issue"))]
    s.text(24, y + 6, name, size=18, bold=True, halo=True); y += 20; top = y; m = max(v for _, v in bars)
    for lab, v in bars:
        hot = v == m
        s.text(x0 - 10, y + 16, lab, size=15.5, color=P['vermil'] if hot else P['sub'], bold=hot, anchor="end")
        s.rect(x0, y, u * v, 22, fill=P['vermil'] if hot else P['g3'])
        s.text(x0 + u * v + 6, y + 17, int(v + .5), size=15.5, color=P['vermil'] if hot else P['sub'], bold=hot, halo=True); y += 30
    x = x0 + u * read(n); s.line(x, top - 4, x, y - 4, color=P['ink'], w=2)
    s.text(min(x + 40, 520), top - 10, f"measured {read(n)}", size=15.5, bold=True, anchor="end", halo=True)
    y += 34
s.save("09-ports")
