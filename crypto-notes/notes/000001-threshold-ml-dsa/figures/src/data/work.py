# Renews the measured values of designs.json and frontier.json from benchmarks/ and from two scripts that scale runs of Frazil to the computed numbers of attempts.
# Run: python3 work.py. It stops where a value has no line or row. Tables and pages print three digits, so a value with more digits stays where it rounds to theirs.
import glob, json, os, re, sys
here = os.path.dirname(os.path.abspath(__file__))
read = lambda path: open(os.path.join(here, "../../..", path), encoding="utf-8").read()
UNIT = {"B": 1, "kB": 1e3, "MB": 1e6, "µs": 1e-3, "ms": 1, "s": 1e3}
num = lambda cell: float(cell.split()[0].replace(",", "")) * UNIT[(cell.split() + ["B"])[1]]
COLUMN = {"bytes": 2, "value": 2, "online": 3, "rounds": 5, "work": 7}
ROW = {"bytes": "bytes-later", "value": "bytes-later", "online": "bytes-online", "rounds": "rounds-online", "work": "cpu-party", "reads": "verify-bytes"}
stem = lambda page: re.sub(r"-\d$", "", page)  # a long page has further parts, which bear a number
def cells(paths, mark):
    found = [l.split(" | ") for path in paths for l in read(path).split("\n") if re.search(mark, l) and l.startswith("|")]
    return found[0] if found else sys.exit("%s has no line with %s" % (paths[0], mark))
def table(run, column):
    page, setting = run.split("#")
    return num(cells(["benchmarks/README.md"], r"\(designs/%s(-\d)?\.md#%s\)" % (stem(page), setting))[column])
def page(run, row):
    name, setting = run.split("#")
    return num(cells(["benchmarks/designs/%s.md" % stem(name)] + glob.glob("benchmarks/designs/%s-[0-9].md" % stem(name), root_dir=os.path.join(here, "../../..")), 'id="%s-%s"' % (row, setting))[1])
def printed(script, pattern):
    found = re.search(pattern, read("code/calc/variants/%s.out" % script), re.M)
    return [float(x) for x in found.groups()] if found else sys.exit("%s.out has no line for %s" % (script, pattern))
def scaled(name, key, row):
    if name == "frazil":
        rounds, sent, seconds = printed("frazil_rows_scaled", r"^ +17 of 25, 3 rounds \|.*\| [\d.]+ attempts, ([\d.]+) rounds: ([\d.]+); \d+; ([\d.]+) \|")
        return {"bytes": sent * 1e3, "rounds": rounds, "work": seconds * 1e3}[key]
    if name == "frazil-large":
        return printed("frazil_rows_scaled", r"^ +%d of %d, keys of 2 \|.*\| [\d.]+: ([\d.]+);" % (row["t"], row["n"]))[0] * 1e3
    sent = printed("names_tables_costs", r"^ +25; 0 \|.*\|.*\| ([\d.]+), [\d.]+; \d+ \|")[0] * 1e3  # robust Frazil, whose work follows its bytes
    return sent if key == "bytes" else page(row["run"], "cpu-party") * sent / page(row["run"], "bytes-later")
three = lambda x: float("%.3g" % x)
def renew(name, key, value, row):
    run, source = value.get("run") or row.get("run"), value.get("from")
    if source not in ("table", "page", "scaled"):
        return
    new = table(run, value.get("column") or COLUMN[key]) if source == "table" else page(run, value.get("row") or ROW[key]) if source == "page" else scaled(name, key, row)
    if three(value["value"]) != three(new):
        value["value"] = int(three(new)) if three(new) == int(three(new)) else three(new)
def edit(name, change):
    path = os.path.join(here, name)
    d = json.load(open(path, encoding="utf-8"))
    change(d)
    open(path, "w", encoding="utf-8").write(json.dumps(d, indent=1, ensure_ascii=False) + "\n")
def designs(d):
    for name, row in d["designs"].items():
        for key, value in row.items():
            if isinstance(value, dict) and "value" in value:
                renew(name, key, value, row)
    for name, value in d["life"].items():
        renew(name, "value", value, value)
def frontier(d):
    for name, points in d["series"].items():
        for point in points:
            renew(name, "value", point, point)
edit("designs.json", designs)
edit("frontier.json", frontier)
