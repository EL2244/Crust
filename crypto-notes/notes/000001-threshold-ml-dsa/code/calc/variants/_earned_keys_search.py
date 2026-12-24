"""The search behind part 5 of earned_keys_costs.py: rows of Rime with earned responses on small groups whose rests have w times the variance."""
import json
import sys
from multiprocessing import Pool
from pathlib import Path

import rime_earned_costs as EC

STORE = Path(__file__).resolve().parent/"_earned_keys_rows.json"
EC.GROUPS[7, 10, 3] = 1.972
SIZES, WS = ((17, 25, 5), (13, 19, 3), (7, 10, 3)), (1, 1.25, 1.5, 2, 3, 5)
jobs = lambda: [(T, N, h, w, lv) for w in (2, 1.25, 1.5, 3, 1, 5) for T, N, h in SIZES for lv in ("two", "level")]
name = lambda j: "|".join(map(str, j))
def find(j, first=None):
    T, N, h, w, lv = j
    try: r = EC.row("narrower", lv, T, N, "groups %d" % h, first=first, m0=round(w*EC.GROUPS[T, N, h], 4))
    except TypeError: r = None      # no row under e^16 attempts
    return name(j), r and {k: float("%.6g" % v) if isinstance(v, float) else v for k, v in r.items() if k not in ("tot", "sv")}
def better(got):
    """At w = 5 the shapes of w = 3 are tried too."""
    for j in (j for j in jobs() if j[3] == 5):
        r = find(j, got[name((*j[:3], 3, j[4]))])[1]
        if r and (got[name(j)] is None or r["kB"] < got[name(j)]["kB"]): got[name(j)] = r
if __name__ == "__main__":
    got = json.loads(STORE.read_text()) if STORE.exists() else {}
    with Pool(2) as p:
        for k, r in p.imap_unordered(find, [j for j in jobs() if name(j) not in got]):
            got[k] = r; print(k, r and round(r["kB"], 1), file=sys.stderr, flush=True)
            STORE.write_text(json.dumps(got, indent=0, separators=(",", ":")).replace(",\n", ",").replace("},", "},\n"))
    better(got); STORE.write_text(json.dumps(got, indent=0, separators=(",", ":")).replace(",\n", ",").replace("},", "},\n"))
