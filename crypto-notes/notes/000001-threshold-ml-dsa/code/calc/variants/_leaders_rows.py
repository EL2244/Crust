"""The rows of nunatak_leaders_costs.out, for the controls of other counts.

TABLE gives, by f, attempts, kB sent, kB received less own entries and new nonces at f + 1 of 2f + 1. SPARE gives kB sent at f + 1 of 3f + 2.
"""
import re
from pathlib import Path

TEXT = Path(__file__).with_name("nunatak_leaders_costs.out").read_text()
TABLE = {int(t) - 1: tuple(float(v.replace(",", "")) for v in (a, s, r, n)) for t, a, n, s, r in re.findall(r"^   (\d+) of \d+ \(.*\): ([\d.]+), ([\d.]+) \| ([\d.]+), [\d,]+, ([\d,]+) \|", TEXT, re.M)}
SPARE = {int(t) - 1: float(x) for t, x in re.findall(r"^   (\d+) of \d+ \(.*\): ([\d.]+), \d+, \d+ \|", TEXT, re.M)}
