"""The format pass under wider steering, read from code/glaze/joined/runs: failures of the hints per 100,000 attempts, by the deviation of the second
part (lines) and of the centred row (columns), on three files with 640 attempts each, an ideal hash and normal noise. A rule is (centrings, moves), and
moves = 0 is the first admissible point. QUARTERS holds failures per 10,000 in four quarters of the attempts, picked and sorted by the expected count of
hints, and SCORED the same by the score of SteerC. glaze_joined_passes.py sets these tables beside runs of the crate's own rule."""
from collections import defaultdict
from pathlib import Path

report = lambda name: [x.split() for x in (Path(__file__).resolve().parents[2] / "glaze/joined/runs" / name).read_text().splitlines() if x[:1].isdigit()]


def _means(name):
    """By format, dev2 and dev0: the mean of each column over the keys."""
    found = defaultdict(list)
    for x in report(name):
        found[int(x[0]), int(x[2]), int(x[3])].append(list(map(float, x[4:])))
    return {k: [sum(column) / len(v) for column in zip(*v)] for k, v in found.items()}


_widths, _parts = _means("widths.txt"), _means("quarters.txt")
_axis = lambda table, fmt, at: sorted({k[at] for k in table if k[0] == fmt})
SECOND_87, CENTRED_87, SECOND_65, CENTRED_65 = (_axis(_widths, fmt, at) for fmt in (87, 65) for at in (1, 2))
RULES = [(8, 0), (32, 0), (64, 0), (8, 6), (8, 8), (8, 10), (32, 10), (64, 12)]
FAILS = {(fmt, *rule): [[round(1e5 * (1 - _widths[fmt, a, b][2 * j])) for b in _axis(_widths, fmt, 2)] for a in _axis(_widths, fmt, 1)]
         for fmt in (87, 65) for j, rule in enumerate(RULES)}
QUARTER_COLUMNS = _axis(_parts, 65, 2)
_quarters = lambda of: {(fmt, *rule): {a: [[round(1e4 * (1 - of(_parts[fmt, a, b], j, k))) for k in range(4)] for b in QUARTER_COLUMNS] for a in _axis(_parts, fmt, 1)}
                        for fmt in (87, 65) for j, rule in enumerate(RULES[-2:])}
QUARTERS = _quarters(lambda x, j, k: sum(x[16 * j + 4 * k:16 * j + 4 * k + 4]) / 4)
SCORED = _quarters(lambda x, j, k: x[32 + 4 * j + k])
