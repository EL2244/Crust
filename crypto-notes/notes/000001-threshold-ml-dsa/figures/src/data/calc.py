# Refreshes the values that scripts of code/calc print: margins.json from margins/tables.out, and the curves of attempts.json from bounds/reject.out.
# Run: python3 calc.py. Where a cell gives two online errors, the first is for classical queries, and the figures show it.
import json, os, re, sys
here = os.path.dirname(os.path.abspath(__file__))
printed = lambda name: open(os.path.join(here, "../../../code/calc", name), encoding="utf-8").read()
# The row of tables.out behind each label, and after it the row of the same design whose proof ends on rung 2.
ROWS = {"plain list": ["Plain list"], "Rime": ["Rime"], "Nilas": ["Nilas, at its own widths", "Nilas, on MLWE-65"],
        "Unaided Moulin": ["Unaided Moulin"], "Majority Moulin": ["Majority Moulin, plain or packed"], "Helped Moulin": ["Helped Moulin"],
        "Graupel": ["Graupel, dealt key"], "Gyre, short masks": ["Gyre, short masks at their own width", "Gyre, short masks on MLWE-65"],
        "Gyre, band opening": ["Gyre, band opening"], "Rime on a ramp": ["Rime on a ramp"], "Pingo": ["Pingo, on a ramp"],
        "Glaze, samples, ML-DSA-87": ["Glaze with commitments by one sample"], "Serac": ["Serac"], "Yedoma": ["Yedoma with eight corrupt"],
        "Frazil": ["Frazil"], "Ogive": ["Ogive, three signers, stock pieces"],
        "Rime, earned, ML-DSA-87": ["Rime with earned responses on ML-DSA-87, narrower key"],
        "Moulin in blocks": ["One block per session on the large ring"]}
def table(name):
    head, _, *lines = [l.strip("| ").split(" | ") for l in printed("margins/tables.out").split("### %s\n\n" % name)[1].split("\n\n")[0].split("\n")]
    plain = lambda cell: re.sub(r"\[(.*)\]\(.*\)", r"\1", cell).rstrip("†‡")
    number = lambda cell: json.loads(("%.1f" % float(re.match(r"[+-]?[\d.]+", cell.strip("*").replace("−", "-"))[0])).removesuffix(".0"))
    def row(design):
        found = [c for c in lines if plain(c[0]) == design]
        if len(found) != 1:
            sys.exit("the table %s has %d rows named %s" % (name, len(found), design))
        return number(found[0][head.index("Gates")]), re.search(r"-\d+", found[0][head.index("Online error")])
    return row
def edit(name, change, **form):
    path = os.path.join(here, name)
    d = json.load(open(path, encoding="utf-8"))
    change(d)
    open(path, "w", encoding="utf-8").write(json.dumps(d, ensure_ascii=False, **form) + "\n")
def margins(d):
    for part, rows in (("rows", table("Signers")), ("further", table("Variants"))):
        for row in d[part]:
            found = [rows(name) for name in ROWS.get(row[0]) or sys.exit("ROWS lacks the label " + row[0])]
            row[2], row[3] = found[0][0], found[1][0] if found[1:] else None
            row[5] = max((int(error[0]) for _, error in found if error), default=None)
def curves(d):
    lines = printed("bounds/reject.out").split("free inputs: at least")[1].split("\n")
    cells = [re.match(r" +(\d+) \| +(\S+) +\S+ \| +(\S+) +(\S+) \| +(\S+)", l) for l in lines]
    sizes = [row[0] for row in d["curves"]["rows"]]
    d["curves"]["rows"] = [[json.loads(re.sub(r"\.0*$", "", x)) for x in c.groups()] for c in cells if c and int(c[1]) <= 17]
    if not set(sizes) <= {row[0] for row in d["curves"]["rows"]}:
        sys.exit("part 3 of reject.out lacks a row in the expected form")
edit("margins.json", margins, separators=(",", ":"))
edit("attempts.json", curves, indent=1)
