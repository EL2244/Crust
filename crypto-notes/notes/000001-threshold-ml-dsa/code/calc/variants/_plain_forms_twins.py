"""A holder of plain_forms_inputs.py: joint parts as twins on dealt values (rows E12 to E19). Slot s stands at -s, from 0. A drawn twin sums one dealing of each preparer."""
from _plain_forms_batch import *


def family(p): return sorted({tuple(sorted(O + (j,))) for O in p["anchors"] for j in range(1, p["N"] + 1) if j not in O})


def word(p, prep, group, j):
    """The value at j of the one word on this set, up to a factor. A set of kappa parties or fewer has the word 0 only."""
    if len(group) <= p["kappa"]:
        return 0
    return int(np.prod([(j + s) % Q for s in range(p["kappa"])] + [(j - l) % Q for l in prep if l not in group], dtype=object) % Q)


class Twins(Preparer):
    def take_twins(s, p):
        k, f = p["kappa"], p["f"]
        base(2 <= k <= f + 1 and p["M"] >= 2 * (f + k - 1) + 1 and p["masks"] == "signers", "A2")
        base(all(any(set(O) <= set(x) for O in p["anchors"]) for x in combinations(range(1, p["N"] + 1), p["M"] - f)), "A4")
        s.need(anchor_size=all(len(O) == k for O in p["anchors"]), blind_dealers=p["blind"] > f, one_radix=not p["mixed"])

    def join_twins(s): s.need(cover_keys=s.covers.keys() == {x for x in family(s.p) if s.me in x})

    def uses(s): return [(d, use, d[4] // s.p["kappa"]) for d in s.digits() for use in ("pi", "zeta")[d[3] == 3 and d[4] > NW + 8:d[3] - 1]] + [("blind", "", DEG)]

    def through(s, x):
        """The own point of the polynomial of degree kappa - 1 through these slots."""
        k = s.p["kappa"]
        return sum(weight(-i, tuple(range(0, -k, -1)), s.me) * x[i::k] for i in range(k)) % Q

    @step()
    def deal(s):
        """For each receiver, its point of the packed form and of each single one, under a pad."""
        w, k, seed, out = s.work, s.p["kappa"], s.fresh(), {j: {} for j in s.work["prep"]}
        base(w and w["stage"] == 1 and "dealt" not in w, "order")
        w["dealt"] = True
        for d, use, n in s.uses():
            if d != "blind" or s.me in w["prep"][-s.p["blind"]:]:
                values, rest = draw(seed, (d, use), (k, n)), draw(seed, (d, use, "rest"), (k + 1, s.f, n))
                single = s.twist(d, use, values.copy())
                for j in w["prep"]:
                    at = lambda known: fit(known, len(known) - 1, at=j)[0]
                    pts = [at({-i: values[i] for i in range(k)} | {100 + i: rest[k][i] for i in range(s.f)})] + [at({0: single[i]} | {100 + l: rest[i][l] for l in range(s.f)}) for i in range(k)]
                    out[j][d, use] = np.stack(pts) if j == s.me else (np.stack(pts) + draw(s.pairs[j], ("deal", w["rid"], s.me, j, d, use), (k + 1, n))) % Q
        w["own deal"] = out.pop(s.me)
        return out

    def twist(s, d, use, values): return values

    @step("slices")
    def slices(s, slices):
        w, k = s.turn(2), s.p["kappa"]
        for d, use, n in s.uses():
            dealers = [j for j in (w["prep"][-s.p["blind"]:] if d == "blind" else w["prep"])]
            s.stop(all(residues(slices[j].get((d, use)), (k + 1, n)) for j in dealers if j != s.me), "form")
            x = sum(w["own deal"][d, use] if j == s.me else slices[j][d, use] - draw(s.pairs[j], ("deal", w["rid"], j, s.me, d, use), (k + 1, n)) for j in dealers) % Q
            w["wires"][d, use + "P"], w["wires"][d, use], w["wires"][d, use + "all"] = x[0], x[1:].T.reshape(-1), x
        for d in [d for d in s.digits() if d[3] == 3 and d[4] > NW + 8]:
            w["wires"].update({(d, x): w["wires"][(*d[:2], 0, 2, d[4]), x] for x in ("pi", "piP")})
        w["note"] = s.fresh()
        return w["note"]

    def alpha(s, d, use, n): return draw(s.work["view"] if s.has("late weights") else s.work["rid"], ("form", d, use), (DEG, 1, n))
    def list_macs(s, lists, to=None): return {l: H("list", s.pairs[l], s.work["view"], (s.me, l) if to else (l, s.me), lists[s.me if to else l]) for l in s.work["prep"] if l != s.me}

    @step("notes")
    def form(s, notes):
        w = s.turn(3, notes)
        s.stop(len(notes) == len(w["prep"]) and notes[w["prep"].index(s.me)] == w["note"], "own note")
        blind = w["wires"]["blind", "all"].T * s.has("blind") * (1 if s.has("whole blind") else (np.arange(DEG) == 0)[:, None])
        w["list"] = (blind + sum((s.alpha(d, use, n) * w["wires"][d, use + "all"] % Q).sum(2) for d, use, n in s.uses()[:-1])) % Q
        return dict(points=w["list"], macs=s.list_macs({s.me: w["list"]}, True))

    def products(s, rnd):
        w, out = s.work, {}
        for d in s.digits():
            if rnd == 0 or d[3] == 3:
                x = w["wires"][d, "piP"] * w["wires"][d, "sqP" if rnd else "piP"] - (w["wires"][d, "zetaP"] if d[3] == 3 and not rnd else 0)
                at = d if s.has("cover position") else len(x)
                cover = sum(draw(key, ("cover", rnd, w["view"] if s.has("cover digest") else b"", at), len(x)) * word(s.p, w["prep"], group, s.me) % Q for group, key in s.covers.items() if set(group) <= set(w["prep"]))
                out[d] = (x + cover * s.has("cover")) % Q
        return out

    @step("lists", "macs")
    def squares(s, lists, macs):
        w, k = s.work, s.p["kappa"]
        s.stop(w and w["stage"] == 4 and list(lists) == w["prep"] and all(residues(x, (DEG, k + 1)) for x in lists.values()) and np.array_equal(lists[s.me], w["list"]) and macs == s.list_macs(lists), "C11")
        s.turn(4, lists)
        packed = [fit({j: x[:, 0] for j, x in lists.items()}, s.f + k - 1, at=-i) for i in range(k)]
        single = [fit({j: x[:, 1 + i] for j, x in lists.items()}, s.f) for i in range(k)]
        try:
            s.need(packed_degree=packed[0][1], single_degree=all(x[1] for x in single), agree=all(np.array_equal(x[0], y[0]) for x, y in zip(packed, single)))
        except Refused:
            s.work = None
            raise
        return s.products(0)

    @step("sums")
    def cubes(s, sums):
        s.turn(5, sums)
        s.shown(0, sums)
        return s.products(1)
