"""Tests on the text of a keyed list: order, names, types, moduli, the last stage and its worst case."""
import math
from collections import defaultdict

from _acyclic_base import BASE, FROB, ID, SHAPES, compose, last_lines, rot
from _acyclic_clear import formal, ids, map_of, pairs, read, reads, tidy

ONE, ERR = 175.28, 42200


def faults(text):
    head, calls, ends = read(text)
    out, q, order = [], head["primes"], [s["name"] for s in head["secret"]]
    need = lambda ok, what: ok or out.append(what)
    rank, sw = {k: i for i, k in enumerate(order)}, {k: v[0] for k, v in head["switch"].items()}
    need(len(rank) == len(order) and order[-1] == "ok" and [s["n"] for s in head["secret"]].count("small") == 1, "order")
    need(all(len(v) == 1 for v in head["switch"].values()) and len({(r["name"], r["n"]) for r in head["row"]}) == len(head["row"]), "name")
    need(len({(w["from"], w["by"], w["to"]) for w in sw.values()}) == len(sw), "name")
    need(len(set(q)) == len(q) and all(p % 197120 == 1 and p < 2**30 for p in q), "primes")
    for k, w in sw.items():
        other = w["by"][6:] if w["by"][:5] == "times" else w["from"]
        need(rank[w["from"]] < rank[w["to"]] and rank[w["from"]] <= rank[other] <= rank[w["to"]] - (other == w["from"]), "edge " + k)
        need(len(set(w["sp"])) == len(w["sp"]) and min(w["sp"]) >= w["lvl"] and max(w["sp"]) < len(q), "special primes " + k)
        need(w["digits"][0] == 0 and list(w["digits"]) == sorted(set(w["digits"])) and w["digits"][-1] < w["lvl"], "digits " + k)
    kinds = [l.split()[1] for l in text.splitlines() if l.startswith(("row", "switch"))]
    need(q[:6] + q[29:31] == BASE[:6] + BASE[29:31] and kinds[:24] == ["signing-key"] + ["zero"] * 3 + ["lock"] * 20, "J1")
    need(all((w["lvl"], w["sp"], w["digits"]) == (6, (29, 30), tuple(range(6))) for w in sw.values() if w["to"] == "ok"), "J2")
    need(all(int(r["lvl"]) <= 6 and set(ids(r.get("sp"))) <= {29, 30} for r in head["row"] if r["under"] == "ok"), "J2")
    small = [("signing-key", 0, None)] + [("zero", i, None) for i in range(3)] + [("lock", i, "29,30") for i in range(20)]
    need([(r["name"], int(r["n"]), r.get("sp"), r["under"], r["lvl"]) for r in head["row"][:24]] == [x + ("ok", "6") for x in small] and all(r["under"] != "ok" for r in head["row"][24:]), "J1")
    need([(r["name"], int(r["n"])) for r in head["row"][24:]] == [("seed", b) for b in range(48)] + [("sbar", i) for i in range(5)] + [("gamma", 0)], "rows")
    need(all(any(w["from"] == k and w["by"] == "id" and max(q[i] for i in w["sp"]) > 84400 for w in sw.values()) for k in order[:-1]), "J3")
    if out:
        return out
    rows, wire, used = {(r["name"], r["n"]): r for r in head["row"]}, {}, set()
    for c in calls:
        op, x, to, d, s = c["op"], reads(c), c["under"], int(c.get("drop", 0)), int(c["sp"])
        l, keys, tag = int(c["lvl"]) + d, c.get("keys", c.get("key", "")).split(","), "call %d" % c["out"]
        if not all(i in wire for i in x) or c["out"] in wire:
            out.append(tag)
            continue
        src, keys = [wire[i] for i in x], [sw[k] for k in keys if k]
        used.update(id(w) for w in keys)
        need(d >= 0 and all(y["lvl"] >= l and y["e"] == (1 if op in ("widen", "raise") else int(c["e"])) and (y["open"] is None) == (op != "mixsum") for y in src), tag)
        need(all(w["to"] == to and l <= w["lvl"] and 0 < s <= len(w["sp"]) and w["sp"][:s] == keys[0]["sp"][:s] for w in keys), tag)
        if op in ("seed", "sbar", "gamma"):
            r = rows[op, c.get("b", c.get("i", "0"))]
            need((r["under"], int(r["lvl"])) == (to, l), tag)
        elif op in ("apply", "shift") and keys:
            need(keys[0]["from"] == src[0]["key"] and keys[0]["by"][:2] in ("id", "ma") and src[0]["lvl"] == l, tag)
        elif op == "mulsum":
            parts = {(wire[r]["key"], "id") for r in ids(c["rest"])}
            for a, b in pairs(c):
                lo, hi = sorted((wire[a]["key"], wire[b]["key"]), key=rank.get)
                parts |= {(lo, "id"), (hi, "id"), (lo, "sq" if lo == hi else "times:" + hi)}
            need(parts - {(to, "id")} == {(w["from"], w["by"]) for w in keys}, tag)
        else:
            need(all(y["key"] == to for y in src), tag)
            need(op != "mixsum" or len({y["open"] for y in src}) == 1 and len(src[0]["open"]) == s and src[0]["lvl"] == l, tag)
            need(op != "fold" or to == "ok", tag)
        seeds = op == "seed" or op != "absorb" and any(y["seeds"] for y in src)
        need(c["e"] == "4" if op in ("widen", "raise") else c["e"] in ("1", "4"), tag)
        need(op == "seed" or not seeds or op in ("lin", "apply", "shift", "mixsum") and not d, "seed term " + tag)
        wire[c["out"]] = dict(key=to, lvl=l - d, e=int(c["e"]), seeds=seeds, open=keys[0]["sp"][:s] if op == "shift" else None)
    need(len(used) == len(sw), "a switch is not used")
    need(all((wire[i]["lvl"], wire[i]["e"], wire[i]["seeds"], wire[i]["open"]) == (6, 4, False, None) for v in ends.values() for i in v), "outputs")
    attempts = [k for k in ends if k[0] == "u"]
    need(len(ends["outputs"]) == 3 + 2 * len(attempts) and 14 * len(attempts) == 98 and len(ends["gamma"]) == 16, "J1")
    need(2 * 4 + sum(len(ends[k]) for k in attempts + ["hot", "packed"]) == 137, "J1")
    need(all(wire[i]["key"] == "ok" for k, v in ends.items() for i in (v[:2] if k == "outputs" else v)), "outputs")
    return out


def joins(text, m, front):
    """What the pieces of the comparison in the clear leave out. m names the wires of the cuts, and front holds the lines eps, giant and along of the base."""
    head, calls, ends = read(text)
    by, out, at = {c["out"]: c for c in calls}, [], lambda k: [x.wire for x in m[k]]
    need = lambda ok, what: ok or out.append(what)
    of = lambda op, f: [(c["out"], c.get(f)) for c in calls if c["op"] == op]
    need([l for l in text.splitlines() if l.split()[:1] in (["eps"], ["giant"], ["along"])] == front, "exponents")
    need(of("seed", "b") == [(b, str(b)) for b in range(48)] and of("sbar", "i") == [(x, str(i)) for i, x in enumerate(at("sbar"))] and len(at("sbar")) == 5, "rows")
    need([i for _, i in of("absorb", "i")] == list("01234567") and (not head["secret"] or of("absorb", "trace") == [(x, "1") for x in at("residue")]), "absorb")
    need(of("widen", "in") == list(zip(at("wide"), map(str, at("looked")[:6] + at("sign")))) and all(x.factor % 769 == 1 for x in m["looked"][:6] + m["sign"]), "widen")
    need(ends["outputs"] == at("out"), "order of outputs")
    scalar = lambda k: k[0] == "s" or k.lstrip("-").isdigit()
    for ins, outs in ((at("residue"), at("looked")), (at("wide"), at("table") + at("lifted"))):
        for x, y in zip(ins, outs, strict=True):
            seen, todo = set(), [y]
            while todo:
                i = todo.pop()
                if i not in seen:
                    seen.add(i)
                    todo += [] if i in ins else reads(by[i])
            inside = [by[i] for i in seen if i not in ins]
            need(seen & set(ins) == {x} and all(reads(c) and c["op"] in ("lin", "apply", "mulsum", "rescale") for c in inside), "one input %d" % y)
            need(all(scalar(k) for c in inside for k in c.get("k", "0").split(",") + [c.get("k0", "0")]), "scalars %d" % y)
            need(all(map_of(head, c["key"]) == ID for c in inside if c["op"] == "apply"), "slot by slot %d" % y)
    return out


def instances(text):
    """For each key, the primes of its rows and its count of samples in its own ring."""
    head, _, _ = read(text)
    primes, count = defaultdict(set), defaultdict(int)
    for (w,) in head["switch"].values():
        primes[w["to"]] |= {*range(w["lvl"]), *w["sp"]}
        count[w["to"]] += len(w["digits"]) * (4 if w["to"] == "ok" else 1)
    for r in head["row"]:
        primes[r["under"]] |= {*range(int(r["lvl"])), *ids(r.get("sp"))}
        count[r["under"]] += 1
    return {s["name"]: (sum(math.log2(head["primes"][i]) for i in primes[s["name"]]), count[s["name"]]) for s in head["secret"]}


def whole_seeds(text, wires=None):
    """Each absorb, or each listed wire, reads the sum of the 16 images of its eight inner products, and nothing else."""
    head, calls, _ = read(text)
    inner = [dict(c, op="dual", w=c["k"].split(".")[0] + "." + c["k"].split(".")[1], gain="", **{"in": "0"}) if c.get("k", "0")[0] == "a" else c for c in calls if c["lvl"] == "29"]
    v = formal(head, inner)
    want = lambda i: {(("a%s.%d" % (i, g), "", 0), compose(rot(16 * g), f)): {(0, 0): 1} for g in range(8) for f in (ID, FROB)}
    rows = all(c["in"] == ",".join(map(str, range(48))) and c["k"] == ",".join("%s.%d" % (c["k"].split(",")[0][:-2], b) for b in range(48)) for c in calls if c.get("k", "0")[0] == "a")
    rows &= all(c.get("k0", "0") == "0" for c in calls if c["lvl"] == "29")
    return rows and all(v[x] == want(i) for i, x in enumerate([w.wire for w in wires] if wires else [int(c["in"]) for c in calls if c["op"] == "absorb"]))


def base_last():
    """The lists split and heads of the base as calls, with the input of split named in."""
    out, part = {}, None
    for line in last_lines():
        w = line.split()
        if w[0] == "list":
            part = out.setdefault(w[1], [])
        else:
            f = dict(x.split("=") for x in w if "=" in x)
            part.append(dict(f, out=int(w[0]), op=w[1]) if w[0].isdigit() else dict(f, out=1000 + len(part), op="fold"))
    return out


def same_last(text):
    """The strands and the packed heads are those of the base, as sums of images of the weighted outputs."""
    head, calls, ends = read(text)
    base, blank, by = base_last(), {"switch": {}}, {c["out"]: c for c in calls}
    o, gamma = ends["outputs"], next(c["out"] for c in calls if c["op"] == "gamma")
    folds = lambda v: [v[k] for k in sorted(v) if k >= 1000]
    dual = lambda w, x, out: {"op": "dual", "w": w, "gain": "80", "in": str(x), "out": out}

    def above(wires):
        seen, todo = set(), list(wires)
        while todo:
            i = todo.pop()
            if i not in seen and by[i]["part"] != "block" and by[i]["op"] != "gamma":
                seen.add(i)
                todo += reads(by[i])
        return [by[i] for i in sorted(seen)]

    want = {"u%d" % k: [dual("all", o[2 + k], 0)] for k in range(7)} | {"gamma": [dual("zero", gamma, 0)]}
    want["hot"] = [dual("hot%d" % k, o[16], -1 - k) for k in range(7)] + \
        [{"op": "lin", "out": 0, "in": ",".join(str(-1 - k) for k in range(7)), "k": ",".join(["1"] + ["x%d" % (32 * k) for k in range(1, 7)])}]
    split, done, ok = folds(formal(blank, [dual("in", 0, 0)] + base["split"][1:])), {}, True
    for k, lead in want.items():
        part = above(ends[k])
        start = reads(next(c for c in part if "key" in c))[0]
        ok &= tidy(formal(head, above([start]))[start]) == tidy(formal(blank, lead)[0])
        rest = [dict(c, out=c["out"] - start, **{"in": ",".join(str(i - start) for i in reads(c))}) for c in part if c["out"] > start]
        shape = repr([sorted((a, b) for a, b in c.items() if a != "part") for c in rest] + [i - start for i in ends[k]])
        if shape not in done:
            v = formal(head, [dual("in", 0, 0)] + rest)
            done[shape] = [v[i - start] for i in ends[k]] == split
        ok &= done[shape]
    heads = [dict(c, **{"in": str(o[9 + int(c["w"][4:])])}) if c["op"] == "dual" else c for c in base["heads"]]
    return ok and folds(formal(blank, heads)) == [formal(head, above(ends["packed"]))[ends["packed"][0]]]


def worst(calls, term, bound):
    """The worst case of the noise of each wire, in the norm over all embeddings: one rounding for each division and one term for each switch."""
    C, v = math.sqrt(256 * 385 * 61440) * (0.5 + 2**-30), {}
    for c in calls:
        op, x = c["op"], [v.get(i, 0) for i in reads(c)]
        y = 0 if op in ("dual", "input", "gamma") else sum(x)
        if op in ("apply", "turn", "shift"):
            y += C * term(c)
        if op in ("apply", "turn", "mixsum"):
            y += C * (1 + bound(c))
        if op == "fold":
            m = list(map(int, c["m"].split(",")))
            y *= math.sqrt(5 * sum(a * a for a in m) - sum(m)**2)
        v[c["out"]] = y
    return v


def further(text=None, smax=643.8):
    """log2 of the two further terms, on v and on 1 - b, over Q."""
    Q = math.prod(BASE[:6])
    cuts = lambda starts: [a for a in starts if a < 6] + [6]
    sizes = lambda q, starts: sum(math.prod(q[a:b]) for a, b in zip(cuts(starts), cuts(starts)[1:]))
    if text is None:
        err = lambda k: ERR if k in ("ks1", "frob", "rs8") else 2 * ERR
        term = lambda c: ONE * err(c["key"]) * sizes(BASE, SHAPES[c["key"]][3]) / math.prod(BASE[29:29 + SHAPES[c["key"]][2]])
        s, h = (max(y for k, y in worst(l, term, lambda c: 902.5 if c["key"] == "ks1" else smax).items() if k >= 1000) for l in base_last().values())
        u = g = hot = s
    else:
        head, calls, ends = read(text)
        q, sw = head["primes"], {k: v[0] for k, v in head["switch"].items()}
        term = lambda c: ONE * ERR * sizes(q, sw[c["key"]]["digits"]) / math.prod(q[i] for i in sw[c["key"]]["sp"][:int(c["sp"])])
        v = worst([c for c in calls if c["part"] != "block"], term, lambda c: 902.5 if c["under"] == "ok" else smax)
        top = lambda *ks: max(v[i] for k in ks for i in ends[k])
        u, g, hot, h = top(*("u%d" % k for k in range(7))), top("gamma"), top("hot"), top("packed")
    return math.log2((h + 49 * u + 400 * g) / Q), math.log2(11 * hot / Q)
