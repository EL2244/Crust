# Rows of bench/ablations/results/MACHINE/NAME.csv (ABLATIONS names another folder).
import csv, glob, os
TOP = os.environ.get("ABLATIONS") or os.path.dirname(os.path.abspath(__file__)) + "/../../bench/ablations/results"
CORES = {"ice-lake": "Ice Lake", "sapphire-rapids": "Sapphire Rapids", "granite-rapids": "Granite Rapids", "zen-3": "Zen 3", "zen-4": "Zen 4", "zen-5": "Zen 5"}
def rows(name, **where):
    out = []
    for m, core in CORES.items():
        for p in glob.glob(f"{TOP}/{m}/{name}.csv"):
            out += [q for r in csv.DictReader(open(p)) for q in [dict(r, core=core)] if all(q[k] == v for k, v in where.items())]
    return out
