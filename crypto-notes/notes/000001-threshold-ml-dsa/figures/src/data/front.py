# Refreshes the measured bytes and work in front.json from the tables of benchmarks/README.md and the pages of the designs.
# A value stays if the measured one lies within half a unit of its last digit. It stops where a run strays from a counted price by over 15%.
import glob, json, os, re, sys
from decimal import Decimal, ROUND_HALF_UP
here = os.path.dirname(os.path.abspath(__file__))
read = lambda name: open(os.path.join(here, "../../../benchmarks", name), encoding="utf-8").read().split("\n")
UNIT = {"B": 1, "kB": 10**3, "MB": 10**6, "µs": Decimal("1e-6"), "ms": Decimal("1e-3"), "s": 1}
num = lambda cell: Decimal(cell.split()[0].replace(",", "")) * UNIT[cell.split()[1]]
TABLES = [line.split(" | ") for line in read("README.md")]
def table(page, setting):
    """Bytes, bytes after the message and work, from the line of the tables on signing, where most rows are scaled to the design's pass rate."""
    cells = next((c for c in TABLES if len(c) > 9 and re.search(r"\(designs/%s(-\d)?\.md#%s\)" % (page, setting), c[0])), None) or sys.exit("the tables have no line for %s %s" % (page, setting))
    return {"bytes": num(cells[2]), "online": num(cells[3]), "work": num(cells[7])}
def row(page, name):
    cells = next((l.split(" | ") for part in [page + ".md"] + glob.glob(page + "-[0-9].md", root_dir=os.path.join(here, "../../../benchmarks/designs")) for l in read("designs/" + part) if 'id="%s"' % name in l), None) or sys.exit("%s has no row %s" % (page, name))
    return num(cells[1])
page = lambda name, setting: {"bytes": row(name, "bytes-later-" + setting), "work": row(name, "cpu-party-" + setting)}
SEEDS = "slots9-circuits-deep-streams-aes-keygen-run"
# What the two votes of Freshet and its dealing add to one vote of a list.
freshet = sum(row("freshet", x) for x in ("bytes-offline-t17-n25-f8-views1024", "vote-bytes-notarize-t17-n25-f8", "vote-bytes-finalize-t17-n25-f8")) - 3309
# id: digits of the bytes, digits of the work, the measured values
RUNS = {
    "frost": (2, 2, table("frost", "t17-n25-f16-suite-ed25519-stock1")),
    "list": (3, 2, table("list-certificate", "t17-n25-f16-library-aws-lc")),
    "nilas": (2, 2, table("nilas", "t17-n25-f16")),
    "freshet": (2, 0, {"bytes": freshet}),
    "rime": (3, 2, table("rime", "t3-n5-f2-set65")),
    "frazil": (2, 2, page("frazil", "t17-n25-f8-rounds3-width3-ahead3-length9-batch36-" + SEEDS)),
    "frazil-large": (3, 1, table("frazil-large", "t17-n25-f8-batch40-kits260-batches6-slots5-chain0-keys2-circuits-deep-keygen-run")),
    "frazil-outside": (2, 0, page("outside-tables", "t17-n25-f16-helpers25-h8-width2-early0-length6-batch36-" + SEEDS + "-role-signer")),
    "pingo": (2, 2, table("pingo", "t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no")),
    "pingo-helped": (2, 2, page("glaze-dealt-check", "t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-no")),
    "yedoma": (2, 2, table("yedoma", "t9-n25-f8-online25-batch36-slots9-at-once1-ahead-no-streams-aes-keygen-run")),
    "nunatak-cores": (2, 2, page("nunatak-cores", "t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-approve17")),
    "moulin-majority": (2, 2, table("moulin-majority", "t17-n25-f8-batch32-sealed1")),
    "moulin-packed": (3, 1, table("moulin-packed", "t17-n25-f8-batch32-sealed1")),
    "moulin-helped": (3, 2, table("moulin-helped", "t17-n25-f12-batch32-pack0-sealed1")),
    "moulin-unaided": (3, 2, table("moulin-unaided", "t17-n25-f16-batch32-key-standard")),
    "moulin-blocks": (3, 1, table("block-sessions-ring", "t17-n25-f16-batch238")),
    "glaze": (3, 1, table("glaze", "t7-n10-f6-bits192-coins-engine-key-groups-stock4-pool16380")),
    "graupel": (3, 2, table("graupel", "t17-n25-f16-block7-threads8")),
    "gyre": (3, 1, table("gyre", "t17-n25-f8-batch32-at-once1")),
    "gyre-helped": (3, 2, page("gyre-helped", "t13-n25-f12-m25-h12-k1-groups32")),
    "gyre-outside": (2, 0, {"bytes": table("gyre-helped", "t17-n25-f16-m25-h8-k5-groups7-helpers-keyless")["online"]}),
    "moraine-flat": (2, 0, {"bytes": row("moraine-flat", "verify-bytes-signers683-keys1024-category1-form-no-digest-small")}),
    "moraine-two": (2, 0, {"bytes": row("moraine-two-layer", "verify-bytes-t10923-n16128-f10922-form-module-threads8-messages-each-set-small")}),
}
# The bytes of these rows are counts, which the runs must meet. Where the page holds short runs as they fell, the work is scaled by the bytes to the count.
COUNTED, SCALED = ["frazil", "yedoma", "moulin-helped", "moulin-unaided", "moulin-blocks", "graupel", "gyre-helped"], ["frazil", "gyre-helped"]
def renewed(old, new, digits):
    unit = Decimal(1).scaleb(new.adjusted() - digits + 1)
    if abs(Decimal(str(old)) - new) <= unit / 2:
        return old
    new = (new / unit).quantize(1, ROUND_HALF_UP) * unit
    return int(new) if new == int(new) else float(new)
path = os.path.join(here, "front.json")
d = json.load(open(path, encoding="utf-8"))
for name, r in d["rows"].items():
    digits, work_digits, run = RUNS.get(name) or sys.exit("RUNS lacks the row " + name)
    ratio = Decimal(r["bytes"]) / run["bytes"]
    if name not in COUNTED:
        r["bytes"] = renewed(r["bytes"], run["bytes"], digits)
    elif abs(ratio - 1) > Decimal("0.15"):
        sys.exit("%s is counted at %s bytes, and its run sent %s" % (name, r["bytes"], run["bytes"]))
    if "online" in r:
        r["online"] = renewed(r["online"], run["online"], 3)
    if "work" in r:
        r["work"] = renewed(r["work"], run["work"] * (ratio if name in SCALED else 1), work_digits)
# Work on KMAC over work on AES, from the runs among 25.
work = open(os.path.join(here, "../../../code/calc/variants/frazil_work.out"), encoding="utf-8").read()
d["rows"]["frazil"]["kmac"] = float(re.search(r"among 25, three rounds, the crate on Keccak: [\d.]+, or ([\d.]+) times", work)[1])
open(path, "w", encoding="utf-8").write(json.dumps(d, indent=1, ensure_ascii=False) + "\n")
