"""The tables of security/margins.md, from the stored prices.

Run: python3 tables.py
"""
import json
import os
from math import log2
from multiprocessing import Pool

import _coresvp as coresvp
import _margins as margins
import _model as model

HERE = os.path.dirname(os.path.abspath(__file__))
NAMES = ("yardstick", "short-keys", "rime-gyre", "hidden", "aggregates-seeds", "explored", "further")
FILES = [os.path.join(HERE, "_data", f + ".json") for f in NAMES]
PRICES = json.load(open(os.path.join(HERE, "_data", "prices.json")))
COUNTED = json.load(open(os.path.join(HERE, "_counted.json")))
ROWS = [r for f in FILES for r in json.load(open(f)).get("rows", [])]
CATEGORY = {1: (143, 157), 3: (207, 221), 5: (272, 285)}  # NIST: classical gates, and quantum gates times MAXDEPTH
LABELS = {"mlwe": "MLWE", "stmsis": "SelfTargetMSIS", "msis": "MSIS", "mlwe-65": "MLWE-65", "stmsis-65": "SelfTargetMSIS-65",
          "msis-65": "MSIS-65", "mlwe-87": "MLWE-87", "stmsis-87": "SelfTargetMSIS-87", "msis-87": "MSIS-87",
          "mldsa-65": "ML-DSA-65", "mldsa-65-suf": "ML-DSA-65", "mldsa-87": "ML-DSA-87", "mlkem-768": "ML-KEM-768",
          "mlkem-1024": "ML-KEM-1024", "key-256": "a 256-bit key", "collision-384": "collisions on 384 bits",
          "collision-512": "collisions on 512 bits"}
ORDER = (("plain list",), ("rime",), ("nilas",), ("freshet",), ("moulin",), ("graupel",), ("gyre",), ("nunatak",), ("stateless",), ("stock tests",), ("glaze",))

instances, designs = margins.load(FILES)
models = margins.models()
pricers = {name: margins.Pricer(instances, designs, m) for name, m in models.items()}
PLACE = {id(d): i for i, d in enumerate(designs)}
DONE = {}
rooted = margins.Pricer(instances, designs, models["gates"], root_rule=True)


def rows(table):
    rank = lambda r: next(i for i, words in enumerate(ORDER) if any(x in r.get("family", r["name"]).lower() for x in words))
    picked = [r for r in ROWS if r["table"] == table]
    late = lambda r: any(x in r["name"].lower() for x in ("seed", "timelock", "prf", "votes with", "varve", "term roots", "pads", "beacon", "lock", "engine", "dealings", "ibe"))
    return sorted(picked, key=late if table == "others" else rank)


def entry(row, oracle, strong=False):
    if oracle == "QROM" and "quantum_entry" in row:
        row = dict(row, entry=row["quantum_entry"])
    hits = [d for d in designs if d["id"] == row["id"] and d["model"] == oracle and margins.is_strong(d) == strong
            and d.get("entry", row.get("entry")) == row.get("entry", d.get("entry"))
            and all(d["setting"].get(k) == v for k, v in row.get("cell", {}).items())]
    return hits[0] if hits else None


def main_entry(row, oracle):
    return entry(row, oracle) or entry(row, oracle, True)


def result(row, oracle, strong=None, parts=False, **over):
    d = main_entry(row, oracle) if strong is None else entry(row, oracle, strong)
    if oracle == "QROM" and "table" in row and "quantum" not in row:  # no theorem for quantum queries
        return None
    if not d:
        return None
    counts = {**row.get("counts", {}), **over}
    key = (PLACE[id(d)], tuple(sorted(counts.items())))
    if (key, True) not in DONE and (key, parts) not in DONE:
        DONE[key, parts] = margins.row(d, pricers, counts, parts)
    return DONE.get((key, True)) or DONE[key, parts]


def ahead(row):
    """All results that the tables take from one row, so that the rows can be computed side by side."""
    for oracle in ("ROM", "QROM"):
        result(row, oracle, parts=True)
        for w in row.get("without", []):
            result(row, oracle, **w["counts"])
    return DONE


def other(row, key):
    """The row for another entry of the same design, such as its adaptive form."""
    x = row[key]
    return {"id": x.get("id", row["id"]), "cell": row.get("cell", {}), "counts": {**row.get("counts", {}), **x.get("counts", {})},
            **({"entry": x["entry"]} if "entry" in x else {})}


def signed(x):
    return "0.0" if abs(x) < 0.05 else ("%+.1f" % x).replace("-", "\u2212")


def plain(x):
    return "over 500" if x >= 500 else "%.1f" % x


def power(x):
    return "none" if x <= margins.NEG else "$2^{%d}$" % -int(0.05 - x)


def label(name):
    if name.startswith("hash: "):
        return name[6:]
    dagger = "\u2020" if any(p.is_partial(name) for p in pricers.values()) else ""
    i = instances[name]
    far = "\u00a7" if i["kind"] not in ("STD", "SYM") and (PRICES["block-size"].get(model.key(i)) or 0) > 1024 else ""
    return LABELS.get(name, i.get("label", name)) + dagger + far


def binds(r, m):
    """The term that binds, with its loss: its price less the level."""
    name = r["binds"]
    return label(name) if name.startswith("hash: ") else "%s, %.1f" % (label(name), max(0.0, pricers[m].price(name) - r["level"]))


def added(r):
    return "%s, %s" % (signed(r["added"][0] - r["base"]), label(r["added"][2])) if r["added"] else "none"


def online(row, g, q):
    """The online error, and the one for quantum queries where it is larger."""
    return power(g["online"]) + ("; " + power(q["q40"]["online"]) if q and q["q40"]["online"] > g["online"] + 2 else "")


def linked(row):
    return "[%s](%s)" % (row["name"], row["link"]) if "link" in row else row["name"]


def marked(row):
    return row["name"] + ("\u2021" if row.get("capped") else "")


def evidence(row):
    q = row.get("quantum", row["evidence"])
    return row["evidence"] + ("" if q == row["evidence"] else "; quantum: " + q)


def size(row):
    s = main_entry(row, "ROM" if main_entry(row, "ROM") else "QROM")["setting"]
    return row.get("size") or "%d of %d, %d" % (s["T"], s["N"], s["f"])


def table(title, head, body):
    print("### " + title + "\n")
    print("| " + " | ".join(head) + " |")
    print("|" + "-|" * len(head))
    for r in body:
        print("| " + " | ".join(r) + " |")
    print()


def least(setting, inst):
    return min(list(PRICES[setting][model.key(inst)].values()) + [margins.BEYOND])


def facts():
    for name, p in pricers.items():
        yield [name, "%.1f" % margins.yardstick(p, False), "%.1f" % margins.yardstick(p, True)]


def standards():
    """The printed figures go by part. No margin reads MSIS at ML-DSA-44, so it has no figure and no row."""
    core = {"ML-DSA-44": (123, 123), "ML-DSA-65": (182, 186, 176), "ML-DSA-87": (252, 265, 253),
            "ML-KEM-512": (118,), "ML-KEM-768": (183,), "ML-KEM-1024": (256,)}
    for name, parts in model.STANDARD.items():
        for (part, inst), p in zip(parts.items(), core[name]):
            spec = PRICES["core-classical"][model.key(inst)]
            yield [name + ", " + LABELS[part], str(p), plain(spec.get("primal", spec.get("lattice"))),
                   plain(models["core"].price(inst)), plain(least("core-quantum", inst)), plain(models["rough"].price(inst)),
                   plain(models["gates"].price(inst)), plain(models["q40"].price(inst))]


def reserves():
    for name in ("mlkem-768", "mlkem-1024", "mldsa-87", "key-256", "collision-384", "collision-512"):
        yield [LABELS[name]] + [signed(p.price(name) - margins.yardstick(p, False)) for p in pricers.values()]


def settings():
    for row in rows("signers"):
        yield [linked(row), size(row), row["corruption"], row["counted"], row["core"], row["machinery"], row["signs"], row["evidence"]]


def strong_cell(row):
    r = result(row, "ROM", True) if entry(row, "ROM") else None
    return signed(r["gates"]["margin"]) + (", " + row["strong"] if row.get("strong", row["evidence"]) != row["evidence"] else "") if r else "no theorem"


def signers():
    for row in rows("signers"):
        r = result(row, "ROM", parts=True)
        g = r["gates"]
        yield [marked(row), signed(r["core"]["margin"]), signed(r["rough"]["margin"]), "**%s**" % signed(g["margin"]),
               binds(g, "gates"), added(g), strong_cell(row), online(row, g, result(row, "QROM"))]


def root_margin(row):
    d = main_entry(row, "ROM")
    stock = next(x for x in designs if x["id"] == ("mldsa-65-suf" if margins.is_strong(d) else "mldsa-65") and x["model"] == "ROM")
    void = rooted.level(d, row.get("counts", {}))[3]
    return signed(void - rooted.level(stock)[3]), label(max(rooted.bound(d, void, row.get("counts", {}))[1])[1])


def factors():
    margin = lambda row, **over: signed(result(row, "ROM", **over)["gates"]["margin"])
    for row in rows("signers"):
        yield [row["name"], margin(row),
               margin(row, **row["fewer"]) if "fewer" in row else "",
               margin(row, **row["restarts"]) if "restarts" in row else "",
               "%s; %s" % (margin(other(row, "stricter")), row["stricter"]["counted"]) if "stricter" in row else "",
               "%s; %s" % (margin(other(row, "adaptive")), row["adaptive"]["note"]) if row["corruption"] == "static" and "adaptive" in row else
               "as above" if row["corruption"].startswith("adaptive") else "as each part" if "part" in row["corruption"] else "no theorem",
               "%s, %s" % root_margin(row)]


def quantum():
    for row in rows("signers"):
        r = result(row, "QROM", parts=True)
        if r:
            yield [row["name"]] + [x for m, depth in (("q40", 40), ("q64", 64)) for x in (
                signed(r[m]["margin"]), binds(r[m], m), signed(r[m]["level"] - CATEGORY[3][1] + depth))] + [row["quantum"]]


def variants():
    for row in rows("variants"):
        r, q = result(row, "ROM", parts=True), result(row, "QROM")
        g = r["gates"]
        yield [linked(row) + ("\u2021" if row.get("capped") else ""), size(row), row["core"] + "; " + row["machinery"], row["signs"], signed(g["margin"]), binds(g, "gates"),
               row.get("next") or added(g), "%s, %s" % (signed(q["q40"]["margin"]), signed(q["q64"]["margin"])) if q else row.get("no_quantum", "no theorem"),
               online(row, g, q), evidence(row)]


def others():
    for row in rows("others"):
        r, q = result(row, "ROM", parts=True), result(row, "QROM")
        g = r["gates"]
        both = lambda x: plain(x["level"]) + (" (%s)" % plain(x["void"]) if x["void"] > x["level"] + 2 else "")
        yield [linked(row), size(row), both(g), label(g["binds"]), plain(g["core"][0]) if g["core"] else ""] + (
              [both(q["q40"]), both(q["q64"])] if q else ["no theorem"] * 2) + [
               row.get("online_text") or online(row, g, q), evidence(row)]


def premises():
    for row in ROWS:
        for w in row.get("without", []):
            cells = []
            for oracle, names in (("ROM", ("gates",)), ("QROM", ("q40", "q64"))):
                if w.get("oracle", oracle) != oracle:
                    cells += [""] * len(names)
                    continue
                a, b = result(row, oracle), result(row, oracle, **w["counts"])
                cells += ["%s to %s" % (plain(a[m]["level"]), plain(b[m]["level"])) if a and abs(a[m]["level"] - b[m]["level"]) > 0.05
                          else "same" if a else "" for m in names]
            yield [row["name"] + (", " + row["size"] if "size" in row else ""), w["premise"]] + cells


def counted():
    """Steps at 2^13 steps per permutation are worth 72 gates each; the stock signer's own count has a factor of 5.4, and 11.1 with kept states."""
    for c in COUNTED:
        gates = c["steps"] + log2(c.get("gates_per_step", 72))
        more = lambda r, own: "not counted" if r is None else "%.1f" % log2(r / own) if r > own else "none"
        yield [c["name"], label(c["instance"]), "$2^{%d}$" % round(gates), "%.1f" % c["r"], more(c["r"], 5.4), more(c.get("kept"), 11.1),
               power(c["loss"] + gates - pricers["gates"].price(c["instance"]))]


def fixed():
    for row in ROWS:
        r, q = result(row, "ROM"), result(row, "QROM")
        if r and r["gates"]["plateau"] > margins.NEG:
            yield [row.get("fixed_name", row["name"]) + (", " + row["size"] if "size" in row else ""), power(r["gates"]["plateau"])] + [
                power(q[m]["plateau"]) if q else "" for m in ("q40", "q64")]


def small_advantage():
    for name in ("mlwe-gyre-mask", "mlwe-nilas-g"):
        n, _, lq, secret, error = model.as_lwe(instances[name])
        yield [label(name)] + ["%.1f" % coresvp.dual(n, lq, model.widths(secret, error), "classical", -a)[0] for a in (0, 20, 40, 66)]


def describe(d):
    t = d["type"]
    if t == "uniform":
        return "uniform on %d" % (2 * d["eta"] + 1 if "eta" in d else d["hi"] - d["lo"] + 1)
    if t == "cbd":
        return "binomial %d" % d["eta"]
    if t == "ternary":
        return "ternary, density %.3g" % model.variance(d)
    width = model.variance(d) ** 0.5
    return "binary" if t == "binary" else "width %.3g" % width if width < 1000 else "width $2^{%.1f}$" % log2(width)


def lattice():
    seen = set()
    for name, i in instances.items():
        if name in LABELS or i["kind"] in ("STD", "SYM") or model.key(i) in seen:
            continue
        seen.add(model.key(i))
        if i["kind"] in ("MSIS", "SIS"):
            height, cols, lq, bound, norm = model.as_sis(i)
            shape = "SIS, %s by %s, bound $2^{%.1f}$ in $\\ell_{%s}$" % (
                format(height, ","), format(cols, ","), log2(bound), "\\infty" if norm == "linf" else "2")
        else:
            n, m, lq, secret, error = model.as_lwe(i)
            whole = log2(13 * model.variance(secret[0][0])) > 2 * lq
            shape = "%s unknowns, $2^{%.1f}$ samples; secret %s; error %s" % (
                format(n, ","), log2(m), "uniform" if whole else describe(secret[0][0]), describe(error[0][0]))
        yield [label(name), shape, "%.1f" % lq] + [plain(models[m].price(i)) for m in ("core", "rough", "gates", "q40")] + [
            format(PRICES["block-size"][model.key(i)] or "none", "") if model.key(i) in PRICES["block-size"] else "none"]


def failed():
    for name, i in instances.items():
        if i["kind"] not in ("STD", "SYM"):
            attacks = sorted({a for m in models.values() for a in m.partial.get(model.key(i), [])})
            if attacks:
                yield [label(name), ", ".join(attacks)]


def games():
    for row in rows("variants"):
        yield [row["name"], row["corruption"], row["counted"]]


def unpriced():
    """The forms that take the row of another design, or that have none."""
    for d in json.load(open(os.path.join(HERE, "_data", "index.json"))):
        yield ["[%s](../%s)" % (d["design"], d["link"]), "; ".join(x.split("@")[0] for x in d["rows"]) or "none", d["why"], d["evidence"]]


def notes(name):
    print("### Notes on " + name + "\n")
    said = set()
    for row in rows(name):
        if row.get("note") and row["note"] not in said:
            said.add(row["note"])
            print("- *%s.* %s" % (row["name"], row["note"]))
    print()


if __name__ == "__main__":
    with Pool() as pool:
        for done in pool.map(ahead, ROWS, 1):
            DONE.update(done)
    table("Yardstick", ["Model", "ML-DSA-65", "Strong form"], facts())
    table("Standards", ["Problem", "Core-SVP, printed", "Primal or SIS", "Core", "Core, quantum", "Rough", "Gates", "Quantum sieve"],
          standards())
    table("Reserves", ["Primitive", "Core", "Rough", "Gates", "Depth $2^{40}$", "Depth $2^{64}$"], reserves())
    table("Settings", ["Design", "$T$ of $N$, $f$", "Corruption", "A message counts once", "Core", "Machinery", "Signatures", "Evidence"],
          settings())
    table("Signers", ["Design", "Core", "Rough", "Gates", "Binds, loss", "Next term", "Strong, gates", "Online error"], signers())
    table("Factors", ["Design", "As above", "$2^{40}$ signatures", "$2^{10}$ key generations", "Stricter notion", "Adaptive",
                      "Root rule, bound at 1"], factors())
    table("Quantum", ["Design", "Depth $2^{40}$", "Binds, loss", "Over category 3", "Depth $2^{64}$", "Binds, loss", "Over category 3",
                      "Evidence"], quantum())
    table("Variants", ["Variant", "$T$ of $N$, $f$", "Rungs", "Signatures", "Gates", "Binds, loss", "Next term",
                       "Depth $2^{40}$, $2^{64}$", "Online error", "Evidence"], variants())
    table("Others", ["Design", "Size", "Gates", "Binds", "Core terms", "Depth $2^{40}$", "Depth $2^{64}$", "Online error", "Evidence"], others())
    table("Premises", ["Design", "Premise", "Gates", "Depth $2^{40}$", "Depth $2^{64}$"], premises())
    table("Counted", ["Design", "Problem", "Own work, gates", "$r_H$", "Bits beyond the stock proof", "With kept states", "Plateau"], counted())
    table("Fixed", ["Design", "Gates", "Depth $2^{40}$", "Depth $2^{64}$"], fixed())
    table("Small advantage", ["Instance", "Constant", "$2^{-20}$", "$2^{-40}$", "$2^{-66}$"], small_advantage())
    table("Instances", ["Instance", "Shape", "$\\log_2 q$", "Core", "Rough", "Gates", "Quantum sieve", "Block size"], lattice())
    table("Games", ["Row", "Corruption", "A message counts once"], games())
    table("Index", ["Form", "Rows that hold", "Why, or why none", "Evidence"], unpriced())
    table("Failed", ["Instance", "Attacks with no result"], failed())
    for name in ("signers", "variants", "others"):
        notes(name)
