# Refreshes the measured rows of planes-small.json from the tables of benchmarks/README.md, or from the row that they name on a design's page.
import glob, json, re, os
here = os.path.dirname(os.path.abspath(__file__))
lines = [l.split(" | ") for l in open(os.path.join(here, "../../../benchmarks/README.md")).read().split("\n")]
UNIT = {"B": 1, "kB": 1e3, "MB": 1e6, "µs": 1e-3, "ms": 1, "s": 1e3}
num = lambda cell: round(float(cell.split()[0]) * UNIT[cell.split()[1]])
def row(scheme, t, n, f):
    key = r"designs/%s(-\d)?\.md#t%d-n%d-f%d\b" % (re.sub(r"-\d$", "", scheme), t, n, f)
    return next(c for c in lines if len(c) > 9 and re.search(key, c[0]))
path = os.path.join(here, "planes-small.json")
d = json.load(open(path))
for r in d["rows"]:
    if r["source"] == "benchmarks/README.md":
        c = row(r["scheme"], r["t"], r["n"], r["f"])
        r["value"] = num(c[2])
        if "work" in r:
            r["work"] = num(c[7])
    elif "row" in r:
        r["value"] = num(next(l for part in glob.glob(os.path.join(here, "../../..", re.sub(r"(-\d)?\.md$", "", r["source"])) + "*.md") if re.search(r"/%s(-\d)?\.md$" % re.sub(r"(-\d)?\.md$", "", os.path.basename(r["source"])), part) for l in open(part) if 'id="' + r["row"] in l).split(" | ")[1])
for scheme in d["work"]:
    d["work"][scheme] = num(row(scheme, 17, 25, 16)[7])
dump = lambda x: json.dumps(x, separators=(",", ":"), ensure_ascii=False)
open(path, "w").write('{"about":%s,\n"rows":[\n%s\n],\n"work":%s,\n"plain":%s}\n' % (dump(d["about"]), ",\n".join(map(dump, d["rows"])), dump(d["work"]), dump(d["plain"])))
