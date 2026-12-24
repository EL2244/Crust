# Unit times in core-seconds, read from the saved benchmarks of the cell prototype and of the two scans.
import re
from pathlib import Path

CODE = Path(__file__).parent / "../.."
BENCH = CODE / "systems/cell-design/bench"


def units(mode):
    read = lambda name: (BENCH / mode / f"{name}.out").read_text()
    node = {n: float(t) / 1e3 for n, t in re.findall(r"^(.+?): min .* med (\d+) ms", read("bench_nodes"), re.M)}
    # keys in one update proof of each class, and cells in one first-level merge proof
    classes = re.findall(r"class UClass { c: \d+, n: (\d+), d: \d+, k: (\d+), r: (\d+) }", read("bench_proofs"))
    keys = [2 * int(k) * int(r) // int(n) * int(n) for n, k, r in classes]
    cells = int(re.search(r"wide (\d+) cells", read("bench_proofs")).group(1))
    # what the Cleared checks add to a first-level merge proof
    clear = (node["cleared 17"] - node["plain"]) / (2 * cells)
    assert clear > 0, "noisy run"
    merge = node["merge 8"] / 8  # an update proof's share of the merge proof above it
    update = [(node[n] + merge) / k for n, k in zip(("U 256/9", "U 256/17", "U 16/full"), keys)]
    rebuild = float(re.findall(r"build ([\d.]+) us/key", read("bench_native"))[1]) / 1e6  # a shard in year 10
    return clear, *update, rebuild


def first(path, pattern):
    return float(re.search(pattern, (CODE / path).read_text(), re.S).group(1)) / 1e6


CLEAR, UPD9, UPD17, UPD80, REBUILD = units("keyed")
# a cell's trials on vector code: the diversified KEM at L34, then wrapped ML-KEM-1024
TRIAL = [first("systems/cell-design/scan.out", r"== L34.*?cell: In \+ Own x2 \+ Out +median +([\d.]+)"),
         first("wallets/scan-stateless-wallet/scan/time.out", r"1024, vector code\s+four trials, a stranger's cell +([\d.]+)")]

if __name__ == "__main__":
    for mode in ("keyed", "standard"):
        u = units(mode)
        print(mode, "ms per key: Cleared %.3f, Update %.3f %.3f %.3f" % tuple(1e3 * x for x in u[:4]))
