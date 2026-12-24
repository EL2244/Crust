"""The figures of both hash modes, read from the benchmark files: median and range over the runs, and the ratio of medians."""
import re
from pathlib import Path
from statistics import median

HERE = Path(__file__).parent


def runs(mode, name):
    """(arguments, text) for each run in a file"""
    parts = re.split(r"^== (.*)\n", (HERE / mode / f"{name}.out").read_text(), flags=re.M)
    return list(zip(parts[1::2], parts[2::2]))


def find(mode, name, pattern, cells=None, skip=0):
    out = []
    for args, text in runs(mode, name):
        if cells is None or args.split()[-1] == cells:
            out += [float(x) for x in re.findall(pattern, text, flags=re.M)][skip:]
    return out


def cleared(mode):
    """the absence check at depth 17, per nullifier: a merge of 64 cells with it, less one without"""
    a, b = (find(mode, "bench_nodes", rf"^{k}: .* med (\d+)")[0] for k in ("cleared 17", "plain"))
    return [(a - b) / 128]


def update(mode, k):
    return find(mode, "bench_proofs", r"^update: .*, ([\d.]+) ms per unit")[k::3]


ROWS = []
for title, file in (("preimage-proof signature", "bench_cell"), ("line signature", "bench_line")):
    ROWS += [
        (f"{title}: signing, two passes, ms", lambda m, f=file: find(m, f, r"^sign: ([\d.]+)", "1")),
        ("  hash calls in the cell", lambda m, f=file: find(m, f, r"calls (\d+) of", "1")),
        ("  wallet proof, bytes", lambda m, f=file: find(m, f, r"^(\d+) B ok", "1")),
        ("  making it, ms", lambda m, f=file: find(m, f, r"^prove: ([\d.]+)", "1")),
        ("  peak memory, MB", lambda m, f=file: [x / 1000 for x in find(m, f, r"VmHWM:\s+(\d+)", "1")]),
        ("  checking it, ms", lambda m, f=file: find(m, f, r"^verify: ([\d.]+)", "1")),
        ("  calls to check it", lambda m, f=file: find(m, f, r"vcalls (\d+)", "1")),
        ("  calls in a merge of 64", lambda m, f=file: find(m, f, r"id 2 (\d+)/", "512")),
        ("  merging 512 cells, ms a cell", lambda m, f=file: find(m, f, r"^aggregate: ([\d.]+)", "512")),
        ("  merge proof, bytes", lambda m, f=file: find(m, f, r"^aggregate (\d+) B", "512")),
        ("  merging a lone pair, ms", lambda m, f=file: find(m, f, r"^pair node: ([\d.]+)", "512")),
        ("  its proof, bytes", lambda m, f=file: find(m, f, r"^pair stamp (\d+)", "512")),
        ("  block proof, bytes", lambda m, f=file: find(m, f, r"^seal (\d+) B", "512")),
        ("  making it, after the first, ms", lambda m, f=file: find(m, f, r"^seal: ([\d.]+)", "512", skip=1)),
        ("  checking it, ms", lambda m, f=file: find(m, f, r"^verify seal: ([\d.]+)", "512")),
        ("  validating a block of 511 cells, ms", lambda m, f=file: find(m, f, r"^apply block of 511: ([\d.]+)", "512")),
    ]
ROWS += [
    ("absence at depth 17, ms a nullifier", cleared),
    ("insertion at depth 9, ms a nullifier", lambda m: update(m, 0)),
    ("insertion at depth 17", lambda m: update(m, 1)),
    ("insertion at depth 80", lambda m: update(m, 2)),
    ("merging eight wide proofs, ms", lambda m: find(m, "bench_nodes", r"^merge 8: .* med (\d+)")),
    ("checking a block proof, pruning off, ms", lambda m: [x / 10 for x in find(m, "bench_nodes", r"^10 verify plain: .* med (\d+)")]),
    ("checking a block proof, pruning on, ms", lambda m: [x / 10 for x in find(m, "bench_nodes", r"^10 verify QT: .* med (\d+)")]),
    ("update proof, bytes", lambda m: find(m, "bench_proofs", r"^update: .* unit, (\d+) B")),
]


def show(v):
    f = "{:,.0f}" if max(v) >= 100 else "{:.3g}"
    lo, hi = f.format(min(v)), f.format(max(v))
    return lo if lo == hi else f"{f.format(median(v))} ({lo} to {hi})"


print((HERE / "keyed" / "bench_cell.out").read_text().splitlines()[0])
print(f"{'':50}{'standard':>30}{'keyed':>30}{'ratio':>7}")
for name, get in ROWS:
    s, k = get("standard"), get("keyed")
    print(f"{name:50}{show(s):>30}{show(k):>30}{median(s) / median(k):7.2f}")
