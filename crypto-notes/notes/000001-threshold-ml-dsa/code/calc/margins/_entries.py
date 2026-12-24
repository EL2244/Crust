"""Single entries of _data at other counts, or with changed terms, on the stored prices of _data/prices.json."""
import copy
import json
import os
import re

import _margins as mg

HERE = os.path.dirname(os.path.abspath(__file__))
NAMES = ("yardstick", "short-keys", "rime-gyre", "hidden", "aggregates-seeds", "explored", "further")
instances, designs = mg.load([os.path.join(HERE, "_data", n + ".json") for n in NAMES])
pricers = {name: mg.Pricer(instances, designs, m) for name, m in mg.models().items()}
WEAK = "2*log2(weak(D))"  # c_D^2 of the weak tests


def entry(name, oracle, strong=False, **cell):
    """A copy of the first entry with this id whose cell has these values. row=None picks a cell that names no row."""
    return copy.deepcopy(next(d for d in designs if d["id"] == name and d["model"] == oracle and mg.is_strong(d) == strong
                              and all(d["setting"].get(k) == v for k, v in cell.items())))


def result(d, **counts):
    """Levels and margins in the models of the entry. A count that the entry does not read is refused."""
    text = json.dumps([d.get(k) for k in ("let", "terms", "hash", "stat", "renyi_fn", "fixed_work", "online")])
    idle = [k for k in counts if k in d.get("let", {}) or not re.search(r"\b%s\b" % k, text)]
    assert not idle, (d["id"], idle)
    return mg.row(d, pricers, counts, parts=False)


def margins(d, **counts):
    """(gates,) for a classical entry, and (depth 2^40, depth 2^64) for a quantum one."""
    r = result(d, **counts)
    return tuple(r[m]["margin"] for m in (("q40", "q64") if d["model"] == "QROM" else ("gates",)))


def online(d, **counts):
    r = result(d, **counts)
    return max(x["online"] for x in r.values())


def binds(d, **counts):
    r = result(d, **counts)
    return "; ".join(r[m]["binds"].replace("hash: ", "") for m in (("q40", "q64") if d["model"] == "QROM" else ("gates",)))


def signed(xs, digits=2):
    return "; ".join("%+.*f" % (digits, x) for x in xs)


def show(label, d, **counts):
    print("   %s: %s | %s | 2^%.1f" % (label, signed(margins(d, **counts)), binds(d, **counts), online(d, **counts)))


def alone(d, instance, model, without=(), **counts):
    """The margin of the terms on one instance by themselves, at the caps, less the causes of loss named in without."""
    p = pricers[model]
    env = p.env(d, None, counts)
    loss = mg.lsum([sum(mg.ev(x, env) for k, x in t.get("loss", {}).items() if k not in without) for t in d["terms"] if t["instance"] == instance])
    return p.price(instance) - loss - mg.yardstick(p, False)


def times(d, bits):
    """The entry with 2^bits on all its terms."""
    d = copy.deepcopy(d)
    for part, key in (("terms", "loss"), ("hash", "under"), ("stat", "under")):
        for x in d[part]:
            x[key] = {**x.get(key, {}), "all": bits}
    return d


def ciphertexts(d, **counts):
    """log2 of the ciphertexts over which the first term on ML-KEM-1024 runs its hybrid."""
    return mg.ev(next(t for t in d["terms"] if t["instance"] == "mlkem-1024")["loss"]["hybrid"], pricers["q64"].env(d, None, counts))


def printed(name):
    """The cells of the row of tables.out, table Variants or Quantum, whose name is this one."""
    text = open(os.path.join(HERE, "tables.out")).read().replace("\u2212", "-")
    for title in ("Variants", "Quantum"):
        part = text.split("### " + title + "\n")[1].split("\n### ")[0]
        for line in part.splitlines():
            cells = [c.strip() for c in line.split("|")[1:-1]]
            if cells and re.sub(r"^\[(.*)\]\(.*$", r"\1", cells[0]) == name:
                return [float(x) for x in (cells[7].split(", ") if title == "Variants" else (cells[1], cells[4]))]


def premise(name, words):
    """The levels after "to" in the line of tables.out, table Premises, for this design and a premise that holds these words."""
    part = open(os.path.join(HERE, "tables.out")).read().split("### Premises\n")[1].split("\n### ")[0]
    cells = next(c for c in (x.split(" | ") for x in part.splitlines()) if c[0] == "| " + name and words in c[1])
    return [float(x.split()[2]) if " to " in x else None for x in cells[2:5]]


def levels(d, **counts):
    r = result(d, **counts)
    return [r[m]["level"] for m in (("q40", "q64") if d["model"] == "QROM" else ("gates",))]


def check(label, ours, stored, spoiled, within=0.0501):
    """ours must meet the stored figures, and the spoiled figures must miss them."""
    near = lambda xs: all(y is None or abs(x - y) < within for x, y in zip(xs, stored))
    print("check: %s: %s; control, %s" % (label, "met" if near(ours) else "MISMATCH", "missed" if not near(spoiled) else "met as well"))
    assert near(ours) and not near(spoiled)


def control(rows):
    """rows: (name in tables.out, quantum entry, counts). The entries give the printed cells, and miss them if their bounds are doubled."""
    near = lambda xs, ys: all(abs(x - y) < 0.0501 for x, y in zip(xs, ys))
    good = [near(margins(d, **c), printed(n)) for n, d, c in rows]
    moved = [near(margins(times(d, "1"), **c), printed(n)) for n, d, c in rows]
    print("check: %d of %d entries give the cells of tables.out%s" % (sum(good), len(rows), "" if all(good) else " MISMATCH"))
    print("control: with each bound doubled, %d of them still do" % sum(moved))
    assert all(good) and not any(moved)
