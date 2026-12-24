#!/usr/bin/env python3
"""tables.py results/NAME... > RESULTS.md: the table of the C, Rust and Go implementations (results/small.csv), the list of machines, and in results/NAME/README.md the tables from summary.csv.

results/NAME/ABOUT describes the machine, and TITLE names it.
"""
import contextlib, csv, os, sys

OPS = ["mul_base", "mul", "ecdh", "mul2", "mul2_vt", "sign", "verify", "keygen", "ecdhe"]
WORK = [(w, us) for w in ("scalar", "copy", "walk", "sleep") for us in ("30", "300", "3000")]
read = lambda *path: open(os.path.join(*path)).read().strip() if os.path.exists(os.path.join(*path)) else ""

print("# Results\n\nThe main timings and the conditions of their measurement are in [the summary](results/SUMMARY.md).")


def key(up):
    """What the rows, columns and marks mean; up leads from the page to this folder."""
    return f"""- *Rows.* small is the [C implementation]({up}../code/small/C.md) of the note with the [backend]({up}../code/small/README.md#backends) and [routines]({up}../code/small/MACHINE.md#routines) that it selects for the processor. small-no-routines runs bytecode programs only, small-narrow the backend ifma128, small-no-ifma the backend mulx (avx2 on AMD's cores) without routines, small-avx2 the backend avx2 without routines, and small-portable the portable C. The other names are [other libraries]({up}VERSIONS.md).
- *Operations.* mul_base is [k]G, mul [k]P, mul2 [a]G + [b]P, mul2_vt the same in variable time, ecdhe a key generation followed by ECDH. verify_one verifies with tables computed once for the key, and ecdh_one is ECDH with tables stored for the peer.
- *Between calls.* Nothing (back to back); caches emptied (cold); or so many µs of dependent additions (scalar), of these with a short memory copy every 0.4 ms (copy), of dependent loads (walk) or of sleep ([scenarios]({up}README.md#scenarios)). The total cost, or [server cost]({up}README.md#server-cost), is the time of the loop with the call less the time without it.
- *Control.* A chain of 60,000 cycles that is timed like a library and tests the conversion from time to cycles.
- *Marks.* Brackets: this code lowers the clock, and the number in brackets is the same time in cycles of the clock at which scalar code runs. Star: a figure is the median over several processes of the benchmark program, and these differ by more than 5% (least to greatest) or are fewer than three; a starred total at 3 ms can be far off, even below the back-to-back time. Dash: not offered by the library, or not measured. Question mark: too few undisturbed samples."""


print(f"""
## How to read the tables

Written by tables.py; README.md has the method, VERSIONS.md the libraries. This key is for the tables of each [machine](#machines), in thousand cycles unless stated.

{key("")}

The tables with other work between calls show AWS-LC as the only baseline; summary.csv in the machine's folder has the others. Rows without any entry are left out.""")


class Machine:
    def __init__(self, folder):
        self.name, self.about = os.path.basename(folder.rstrip("/")), read(folder, "ABOUT")
        self.data = {((r["library"] + " " + r["variant"]).strip(), r["curve"], r["op"], r["scenario"], r["work_us"], r["what"]): r
                     for r in csv.DictReader(open(os.path.join(folder, "summary.csv")))}

    def libraries(self, curve):
        names = dict.fromkeys(k[0] for k in self.data if k[1] == curve)
        return sorted(names, key=lambda l: (l.startswith("small"), not l.startswith("control")))

    def cell(self, *key, unit=1000):
        r = self.data.get(key)
        if not r or r["processes"] == "0":
            return "?" if r else "–"
        show = lambda v: f"{v:.1f}" if v < 200 else f"{v:.0f}"
        value, timed = float(r["cycles"]) / unit, float(r["at_scalar_clock"]) / unit
        shaky = int(r["processes"]) < 3 or float(r["high"]) - float(r["low"]) > 0.05 * abs(float(r["cycles"]))
        return show(value) + "*" * shaky + (f" ({show(timed)})" if timed > 1.02 * value > 0 else "")

    def table(self, title, head, libraries, cell, control=False):
        merged = {}  # a library's variants that offer different operations share a row
        for l in libraries:
            row = merged.setdefault(l.replace(" table=small", ""), ["–"] * len(head))
            row[:] = [new if old.strip("– /") == "" else old for old, new in zip(row, (cell(l, h) for h in head))]
        rows = [[l] + r for l, r in merged.items() if any(c.strip("–? /") for c in r) and (control or "control" not in l)]
        if head is WORK:  # scenarios that were not run on this machine get no column
            keep = [i for i in range(len(head)) if any(r[i + 1] != "–" for r in rows)]
            head, rows = [head[i] for i in keep], [r[:1] + [r[i + 1] for i in keep] for r in rows]
        if any("control" not in r[0] for r in rows):
            print(f"\n### {title}\n\n| | " + " | ".join(h if isinstance(h, str) else " ".join(h) for h in head) + " |")
            print("|---|" + "--:|" * len(head) + "\n" + "\n".join("| " + " | ".join(r) + " |" for r in rows))

    def tables(self):
        warm = lambda l, c, op, **unit: self.cell(l, c, op, "warm", "0", "call", **unit)
        for c in ("P-384", "P-521"):
            libs = self.libraries(c)
            self.table(f"{c}, back to back", OPS, libs, lambda l, op: warm(l, c, op))
            self.table(f"{c}, cold: L1 and L2 displaced / code and tables in memory", ["mul_base", "ecdh", "sign", "verify"], libs,
                       lambda l, op: " / ".join(self.cell(l, c, op, s, "0", "call") for s in ("cold-l2", "cold-mem")))
            for op in ("mul_base", "ecdh", "ecdhe", "sign"):
                self.table(f"{c}, {op}, with so many µs of other work between calls (total cost; after sleep, the call)", WORK,
                           [l for l in libs if l.startswith(("control", "aws-lc", "small"))],
                           lambda l, h: self.cell(l, c, op, *h, "call" if h[0] == "sleep" else "total"), control=True)
        libs = list(dict.fromkeys(k[0] for k in self.data if k[0].count(" ") == 0))
        both = lambda *ops, curves=("P-384", "P-521"): [(c, op) for c in curves for op in ops]
        self.table("Stored tables, back to back", both("verify_one", "ecdh_one"), libs, lambda l, h: warm(l, *h))
        self.table("Field arithmetic, cycles per operation in a dependent chain", both("fe_mul", "fe_sqr", "fe_inv"), libs, lambda l, h: warm(l, *h, unit=1))
        self.table("Reference curves: P-256 and 25519, back to back", both("mul_base", "ecdh", "sign", "verify", curves=("P-256", "25519")), libs, lambda l, h: warm(l, *h))


small = os.path.join(os.path.dirname(sys.argv[1].rstrip("/")), "small.csv")
if os.path.exists(small):
    CALLS = dict(keygen="keygen", mul_base="mul_base", ecdh="ecdh", sign="sign", verify="verify", verify_one="verify, per-key tables", ecdh_one="ecdh, stored peer tables")
    print("\n## Times of the C, Rust and Go implementations\n\nMicroseconds, calls back to back. A row gives library, compiler and backend: small is the C implementation with gcc or clang and the Rust implementation with rustc, small-go is the Go implementation, the other names that begin with small- or comb- are [builds](VERSIONS.md#builds-of-the-c-implementation) of small, and go is Go's standard library. The file results/small.csv has cold calls, pauses and the time to build tables. "
          "A row ends in the name of its [run](results/SUMMARY.md#the-c-and-rust-implementations), except in the runs beside and mac (Apple's cores) and for small-go in the run go. Two rows can be compared only within one run on one processor. The run alone gets scalar, seed and nonce as inputs, and the times of small-go exclude the cost of entering Go.")
    rows = [r for r in csv.DictReader(open(small)) if r["scenario"] == "warm"]
    for c in ("P-384", "P-521"):
        print(f"\n### {c}\n\n| | | " + " | ".join(CALLS.values()) + " |\n|---|---|" + "--:|" * len(CALLS))
        last = None
        for r in sorted((r for r in rows if r["curve"] == c), key=lambda r: [x["processor"] for x in rows].index(r["processor"])):
            what = ", ".join(dict.fromkeys(filter(None, (r["library"], r["compiler"], r["field"], r["run"] * (r["run"] not in ("beside", "mac"))))))
            print(f"| {r['processor'] * (r['processor'] != last)} | {what} | " + " | ".join(r[k] or "–" for k in CALLS) + " |")
            last = r["processor"]

print("\n## Machines\n\nEach name links to the tables for that machine. On some cores the runs go, go-std and ssbd used [hosts](results/SUMMARY.md#rows-of-the-go-implementation) of another model or clock, and the run mac used Apple M2 and M4 in virtual machines.")
for folder in sys.argv[1:]:
    if not os.path.exists(os.path.join(folder, "summary.csv")):
        continue
    m = Machine(folder)
    title = read(folder, "TITLE") or m.name.replace("-", " ").title()
    print(f"\n**[{title}](results/{m.name}/README.md).** {m.about.replace('](../../', '](')}")
    with open(os.path.join(folder, "README.md"), "w") as f, contextlib.redirect_stdout(f):
        print(f"# {title}\n\nTimes of P-384 and P-521 operations on this machine, for the C implementation of [this note](../../../README.md) and for other libraries, in thousand cycles unless stated.\n\n"
              f"The tables read as follows.\n\n{key('../../')}\n\n{m.about}\n\n## Tables")
        m.tables()
