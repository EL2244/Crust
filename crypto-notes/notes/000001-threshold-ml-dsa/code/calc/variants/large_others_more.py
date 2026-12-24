"""Further prices of proofs/large-others-adaptive.md (the paragraph after Table 2): key generation, rows by coordinates, cold starts and the work of wider rings.

Run:  python3 large_others_more.py              (about a minute)

Profiles, rings and prices are those of large_others_costs.py, on pair keys. Key generation of Yedoma is the count at the end of exact_large_costs.py, run under each profile.
The work of a product in a wider field is taken to grow with the square of its bits, or with its words of 64 bits to the power 1.58, as in seed_engine_costs.py.
Neither rule is timed. The core-seconds of exact_large_costs.py price four words at each size.
"""
import contextlib
import io
import re
import sys
import textwrap
from math import ceil
from pathlib import Path

from _large import Large

HERE, bad = Path(__file__).resolve().parent, []
O = {"__file__": str(HERE / "large_others_costs.py"), "__name__": "others"}
with contextlib.redirect_stdout(io.StringIO()):
    exec((HERE / "large_others_costs.py").read_text().split('\nprint("1. Controls")')[0], O)
SE, YE, SET, use, rings, counts, wide = O["SE"], O["YE"], O["SET"], O["use"], O["rings"], O["counts"], Large.batch
LOOP = textwrap.dedent((HERE / "exact_large_costs.py").read_text().split('of cut groups")\n')[1].split("    sys.exit")[0])


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def keygen(name, M, f, T, w, l, size):
    """kB sent and received in key generation: Serac, then Yedoma."""
    use(name, M, f, w); serac = SE["keygen"](Large(M, f, 2, w=w, lanes=l), SE["CODES"][M, f])
    use(name, M, f, w, named=True); space = dict(YE, SIZES=[(M, f, T, (2,), dict(w=w, lanes=l))])
    with contextlib.redirect_stdout(io.StringIO()):
        exec(LOOP, space)
    return (*serac, *space["out"][:2])


entered = []


def coordinates(s, entries, rs=(), leaves=0, dealers=None, primes=(), **k):
    """Rows on tags are read by coordinates: eleven entries for a group modulo q, and l / w for each of the twelve groups modulo 16."""
    rs = [(n, x + 12 * (s.ell // s.w - 1) * (n == 4)) for n, x in rs]
    entered.extend(11 * x for _, x in primes)
    return wide(s, entries, rs, leaves, dealers, [(e, 11 * x) for e, x in primes], **k)


print("1. Key generation, kB sent; received, for Serac and then Yedoma: printed | wider rings (W), with the share more | form first (F')")
got = {}
for s in SET:
    a, b, c = got[s[0]] = [keygen(x, *s) for x in ("printed", "W", "F")]
    more = lambda x: "%.0f; %.0f, %.0f; %.0f (%.1f%%; %.1f%%, %.1f%%; %.1f%%)" % (*x, *[100 * (u / v - 1) for u, v in zip(x, a)])
    print("   %d: %.0f; %.0f, %.0f; %.0f | %s | %s" % (s[0], *a, more(b), more(c)), flush=True)
stored = [x for x in (HERE / "exact_large_costs.out").read_text().splitlines() if x.endswith("}")][-5:]
check("the printed profile returns the last lines of exact_large_costs.out", len(stored) == len(SET) and all("%.0f; %.0f |" % got[s[0]][0][2:] in x for s, x in zip(SET, stored)))
check("control: the wider rings do not", not any("%.0f; %.0f |" % got[s[0]][1][2:] in x for s, x in zip(SET, stored)))

print("\n2. Serac under W: kB more a signature, sent and received, if rows on tags are read by coordinates")
for M, f, T, w, l, size in SET:
    use("W", M, f, w); e = Large(M, f, 2, w=w, lanes=l)
    x = SE["pick"](SE["rows"](e, T, size=size), 10.3)
    Large.batch = coordinates; y = next(z for z in SE["rows"](e, T, size=size) if z["profile"] == x["profile"]); Large.batch = wide
    print("   %d: %.3f; %.3f" % (M, y["kB"] - x["kB"], y["down"] - x["down"]), flush=True)
check("each of the 1,536 places has an entry of its own modulo q (%d to %d entries)" % (min(entered), max(entered)), 1536 <= min(entered) and max(entered) < 2 * 1536)

print("\n3. Rounds of a cold start, printed and under F'. Serac: parts beside nonces and kits, then attempts, with four blocks in the table and with one. Yedoma: parts, then attempts")
for M, f, T, w, l, size in SET:
    out = []
    for name in ("printed", "F"):
        use(name, M, f, w); e = Large(M, f, 2, w=w, lanes=l)
        for gates in ((90, 133, 66), (76, 86, 66)):
            parts, attempts, nonces, kits = SE["pick"](SE["rows"](e, T, size=size, gates=gates), 10.3)["ahead"]
            out.append(max(max(parts, nonces) + attempts, kits))
        use(name, M, f, w, named=True); y = YE["row"](M, f, T, 2, w=w, lanes=l); out.append(y["before"] + y["ahead"])
    print("   %d: %d, %d, %d | %d, %d, %d | more %d, %d, %d" % (M, *out, *[b - a for a, b in zip(out, out[3:])]), flush=True)
four = list(map(int, re.findall(r"rounds of batches \[(\d+), (\d+), (\d+), (\d+)\]", (HERE / "moulin_large_costs.out").read_text())[-1]))
check("among 100 on four blocks the cold start is a batch of parts and one of attempts, %d + %d rounds in moulin_large_costs.out" % tuple(four[:2]), out[0] == four[0] + four[1])
check("control: on one block nonces take longer than parts, and it is not", out[1] != four[0] + four[1])

print("\n4. Bits of the field of links and levels, printed and under W | factor on a product, by bits and by words | share of this field, with the joined products of the sorting, in Yedoma's work")
work = Large.work
for M, f, T, w, l, size in SET:
    a, b = rings(w, 0)[0], rings(w, counts(M, f)[2])[0]
    use("printed", M, f, w, named=True); whole = YE["row"](M, f, T, 2, w=w, lanes=l)["secs"]
    Large.work = lambda s: dict(products=0, stream=0); part = YE["row"](M, f, T, 2, w=w, lanes=l)["secs"]; Large.work = work
    print("   %d: %d, %d | %.2f, %.2f | %.2f of %.2f core-seconds" % (M, a, b, (b / a) ** 2, (ceil(b / 64) / ceil(a / 64)) ** 1.58, part / whole, whole))
sys.exit(1 if bad else 0)
