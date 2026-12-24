"""Work of streams for a signature on cores, on the engine on dealt values (proofs/seed-engine-dealt.md, section 6, the paragraph on work).

Run:  python3 seed_dealt_streams.py

The rows are those of Table 2 there, among 25 with 12 corrupt, found by the searches of seed_dealt_costs.py. Streams are the bits that a party
expands from keys of groups, with their sums and the products that carry a deal to the points, at the unit prices of _cores.py. Keys are one
label on each key of a group in each batch. The check is read from seed_dealt_costs.out. All figures are counts at these unit prices. The bits are
those of _cores.py, as in seed_dealt_costs.py, so drawn residues, witnesses and lifts modulo 16 are left out. One residue for each output of
Nunatak would add under 0.01 s on keys of seven.
"""
import re
import sys
from math import comb
from pathlib import Path

import _cores as CO

HERE, bad = Path(__file__).resolve().parent, []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def part(name, mark):
    space = {"__file__": str(HERE / name), "__name__": "part"}
    exec((HERE / name).read_text().split(mark)[0], space)
    return space


DE, SE = part("seed_dealt_costs.py", 'print("1. Table 1'), part("seed_engine_costs.py", 'print("1. Controls")')
NU, LO = part("nunatak_cores_costs.py", "show = lambda"), part("local_cores_costs.py", 'print("1. Controls")')


class Streams(DE["Dealt"]):
    """The same bytes, with the seconds of streams alone in place of all work."""

    def total(s, items, online=0.0, batch=None, per=1.0):
        bits = sum(l["stream"] * c * n for l, c, n in items) + (batch["stream"] * per if batch else 0)
        return super().total(items, online, batch, per)[:2] + (bits / CO.AES,)


def rows(g, engine=Streams):
    """kB sent, seconds and batches for a signature: Nunatak, local tests with the ring top, and with the binary top."""
    x = NU["best"](engine(25, 12, 13, g), "binary", 3, size=32)
    out = [(x[0], x[2], (x[4] + 1) / 32)]
    for top in ("ring", "binary"):
        y, n, *_ = LO["pick"](LO["table"](engine(25, 12, 25, g), LO["ALL"], top, 128), 16)
        out.append((y[0], y[2], n["attempts"] / 128))
    return out


ring, binary, nunatak = map(float, re.search(r"local tests ([\d.]+) \(ring\), ([\d.]+) \(binary\), of Nunatak ([\d.]+)", (HERE / "seed_dealt_costs.out").read_text()).groups())
print("Core-seconds for a signature: kB sent; streams, keys | with the check. Nunatak in batches of 32 || local tests in batches of 128, ring top || binary top")
got, extra, whole = {}, [], []
for g in (7, 5, 3, 2):
    got[g], cells = rows(g), []
    for (kb, secs, batches), chk in zip(got[g], (nunatak, ring, binary)):
        keys = batches * comb(24, g - 1) * SE["LABEL"]
        extra.append(secs + keys)
        whole.append(secs + keys + chk)
        cells.append("%.0f; %.3f, %.3f | %.2f" % (kb, secs, keys, whole[-1]))
    print(f"   keys of {g}: " + " || ".join(cells), flush=True)
print("   streams and keys add up to %.2f on keys of seven and %.3f on smaller groups; with the check %.2f to %.2f" % (max(extra[:3]), max(extra[3:]), min(whole), max(whole)))
text = (HERE / "seed_dealt_costs.out").read_text()
said = {g: [int(re.search(p % g, text)[1]) for p in (r"13 of 25, keys of %d, batches of 32: \S+ \| (\d+)/", r"ring top {}, keys of %d: [^|]*\| \d+, (\d+),", r"binary top {}, keys of %d: [^|]*\| \d+, (\d+),")] for g in got}
check("the rows send the kB of seed_dealt_costs.out", all([round(x[0]) for x in got[g]] == said[g] for g in got))
check("control: the rows of the signers' own files on keys of three do not", [round(x[0]) for x in rows(3, CO.Engine)] != said[3])
sys.exit(1 if bad else 0)
