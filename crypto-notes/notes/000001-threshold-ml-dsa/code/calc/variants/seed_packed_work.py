"""The work of values modulo 16 and of blinds on nine slots, for the paragraph on keys and work in section 5 of proofs/seed-engine-packed.md.

Run:  python3 seed_packed_work.py        (seconds)

The engine is that of Table 1 there: 25 holders, 8 corrupt, all seeds, 1,536 places. By section 3 of proofs/cores.md the ring form draws three lifted bits for
a place of a core, and one lifted bit and a dither for a place of an attempt. Lifted bits modulo 8 and 4 are priced as values modulo 16.
The count of _cores.py takes all draws as bits of stream at one rate. Part 3 prices each draw at the number of bits that take as long in
code/experiments/nibble-sums/runs.txt, where a value reads four bits of stream.
"""
import contextlib
import io
import sys
from pathlib import Path

import _cores as CO

HERE = Path(__file__).resolve().parent
PK = {"__file__": str(HERE / "seed_packed_costs.py"), "__name__": "costs"}
with contextlib.redirect_stdout(io.StringIO()):
    exec((HERE / "seed_packed_costs.py").read_text().split("pair = lambda")[0], PK)
e = PK["Slots"](25, 8, 25, 9)
stored = next(x for x in (HERE / "seed_packed_costs.out").read_text().splitlines() if x.startswith("   all seeds | ")).split(" | | ")[1].split(" | ")[1].split(", ")[2]
core = PK["table_row"](e)[3]
good = "%.2g" % core == stored != "%.2g" % PK["table_row"](CO.Engine(25, 8, 25, None, 5))[3]
print(("ok  " if good else "FAIL"), "a core takes %.2f s, as seed_packed_costs.out prints; control: on five packed wires it does not" % core)

print("1. What the count charges: bits for a place and a seed, and seconds for 1,536 places on %d seeds" % e.keys)
m, e.cover = e.matrices()[0], 0      # covers read other keys
lifts = (e.core(18, m, "ring", 5)["stream"] - e.core(18, m, "binary", 5)["stream"]) / e.keys
ring, binary = (e.attempt(11, 9, top, 1, 1)["stream"] / e.keys for top in ("ring", "binary"))
secs = lambda bits: 1536 * bits * e.keys / CO.AES
print("   the three lifted bits of a core %.0f, %.2f; an attempt in the ring form %.0f, %.2f; in the binary form %.1f, %.2f" % (lifts, secs(lifts), ring, secs(ring), binary, secs(binary)))

print("2. What the count adds to a batch for the blinds of eight further slots")
one = PK["SE"]["variant"](PK["SE"]["Cores"], 25, 8, 25, l=256, lr=256, flat=True)
more = [(e.batch(10 ** 6, 10 ** 6, rows)["stream"] - one.batch(10 ** 6, 10 ** 6, rows)["stream"]) / CO.AES for rows in (0, 10 ** 5)]
print("   %.1f s over GF(2^256), and %.1f s over GR(16, 256)" % (more[0], more[1] - more[0]))

print("3. The same by the times of nibble-sums: seconds at the rate of the count, with timed seconds in brackets")
T = {x[0]: float(x[1]) for x in map(str.split, (HERE / "../../experiments/nibble-sums/runs.txt").read_text().splitlines()) if x[0] != "#"}
for wide in ("256", "512"):
    bit, value, dither, field1, field9, ring1, ring9 = (T[wide + "-" + k] for k in ("bit", "value", "dither", "field-blinds-1", "field-blinds-9", "ring-blinds-1", "ring-blinds-9"))
    scale = 1e12 / (bit * CO.AES)
    both = lambda x: "%.2f (%.2f)" % (x, x / scale)
    print("   products on %s bits: a lifted bit takes as long as %.1f bits and a dither as %.1f; a timed second is %.2f s of the count" % (wide, value / bit, dither / bit, scale))
    print("      the lifted bits of a core %s, so a core takes %.1f; an attempt in the ring form %s" % (both(secs(3 * value / bit)), core + secs(3 * value / bit - lifts), both(secs((value + dither) / bit))))
    print("      blinds in eight further slots %s over GF(2^256), and %s over GR(16, 256)" % (both((field9 - field1) * scale), both((ring9 - ring1) * scale)))
sys.exit(0 if good else 1)
