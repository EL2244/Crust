"""Counts of the steps on limbs that a list of calls takes. A limb is one element of the large ring modulo one prime."""
from collections import Counter, defaultdict

from _acyclic_base import BASE, SHAPES, count, last_lines, lines
from _acyclic_clear import ids, pairs, read, reads


def tally(calls, shape, n=None):
    """Counts by kind of call and level. shape gives the digits and the special primes of a switch. Images of one wire under switches of one shape share their digits."""
    whole, cut = defaultdict(Counter) if n is None else n, set()

    def switch(k, l, s, wire=None):
        starts, sp = shape(k)
        cuts = [a for a in starts if a < l] + [l]
        if wire is None or (wire, tuple(cuts), sp, s) not in cut:
            cut.add((wire, tuple(cuts), sp, s))
            n.update(cuts=1, back=l, forth=sum(l + s - b + a for a, b in zip(cuts, cuts[1:])), convert=sum((l + s - b + a) * (b - a) for a, b in zip(cuts, cuts[1:])),
                     embed=(len(cuts) - 1) * bounded)
        n.update(switches=1, key=2 * (len(cuts) - 1) * (l + s))

    for c in calls:
        op, d, s = c["op"], int(c.get("drop", 0)), int(c["sp"])
        l, n = int(c["lvl"]) + d, whole[op, int(c["lvl"])]
        bounded = l > 6 or c["part"] == "block"      # the last stage and the load carry no bounds, so they embed nothing
        n.update(calls=1)
        if op in ("apply", "shift") and "key" in c:
            switch(c["key"], l, s, c["in"])
        if op == "mulsum":
            n.update(limb=4 * l * len(pairs(c)))
            for k in c.get("keys", c.get("key")).split(","):
                switch(k, l, s)
        if op in ("apply", "mixsum", "mulsum", "rescale"):
            n.update(divisions=1, back=2 * (s + d), forth=2 * (l - d), convert=2 * (s + d) * (l - d), embed=2 * bounded)
        if op in ("lin", "mixsum"):
            n.update(limb=2 * (l + s) * len(reads(c)))
        if op in ("power", "root", "dual", "fold", "widen"):
            n.update(limb=2 * l)
    return whole


total = lambda whole: sum(whole.values(), Counter())


def chain(text):
    head, calls, _ = read(text)
    shape = lambda k: (head["switch"][k][0]["digits"], head["switch"][k][0]["sp"])
    return tally([c for c in calls if c["part"] != "load"], shape), tally([c for c in calls if c["part"] == "load"], shape)


def cycle():
    shape = lambda k: (tuple(SHAPES[k][3]), SHAPES[k][2])
    n, part = tally(read("\n".join(lines()))[1], shape), {}
    for line in last_lines():
        w = line.split()
        if w[0] == "list":
            now = part.setdefault(w[1], [])
        else:
            f = dict(x.split("=") for x in w if "=" in x)
            op = w[w[0].isdigit()]
            now.append(dict(f, op={"turn": "apply", "add": "lin", "sub": "lin"}.get(op, op), lvl=6, sp=SHAPES[f["key"]][2] if "key" in f else 0, part="last"))
    for _ in range(8):
        tally(part["split"], shape, n)
    return tally(part["heads"], shape, n), tally(part["split"], shape)
