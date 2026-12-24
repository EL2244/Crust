"""Robust Yedoma, a dealer, key generation with names and the levers (proofs/exact-robust.md, Tables A to C): parties that take messages, and one play for each tested row.

Run:  python3 robust_paper_inputs.py   (about three minutes)

One small prime field stands for all rings. Seeds, words, pads, tallies, folds, the lock, Open, claims, key disputes, accounts, audits, certificates and repairs run on points.
The set-up of the holders, signatures, links and the verifier are ideal. A sign stands for a coefficient of the key, and a short program for a batch and for a run.
"""
import sys

from _robust_paper_levers import *

FIRST = [("square",), ("top",), "rho", "t", ("entry", "join"), ("entry", "last"), "lock", ("level",), ("open",), "ready"]      # in key generation
LATER = [("square",), ("aux",), ("entry", "join"), ("entry", "last"), "lock", ("level",), ("open",), ("top",), "fetch", "mark", "low", "band", ("z",), ("entry", 1), ("entry", 2), ("entry", "audit"), "value", "signature"]
OWN_ = {1: ["tags"], 4: [("verdict",), ("passes",)], 6: ["keys", "hash"]}      # what only this lever has
NOT = {4: [("entry", 1), ("entry", 2)]}
SPOT = [("spot", "value"), ("spot", "other"), ("spot", "signature"), ("spot", "silent"), "keypoint"]      # in a key dispute: the true pad, a third value, a false signature, silence, a false point
COUNT = dict(signed=0, named=0, events={}, certificates=0, keygen=0, derived=0, low=0)


def calm(N, origin, lever):
    """All follow the code. One holder is absent from key generation, all restart, and one holder is then left out."""
    def run(n):
        c = Lead(n, N, (), origin, lever, setup=origin != "dealer")
        if origin == "dealer":
            k, out = c.dealer.seeds(); c.adopt([c.H[j].take_seeds(**out[j]) for j in c.all][0], k, origin=c.dealer.vk); c.deal()
        else: c.key(prep=c.all[1:] if origin == "names" else None)
        ok = published(c, c.kid, c.reports(c.kid), (c.dealer.vk,) * 2 if origin == "dealer" else None) == c.kid and c.sign(b"a")
        for h in c.H.values(): h.restart()
        c.stock = []; ok = ok and c.sign(b"b"); c.named, c.stock = {N}, []; ok = ok and c.sign(b"c")
        b = c.batch(); ok = ok and (b.void or not c.batch(carried=(b.out["parts"][0],)).ends.keys() - set(c.active()))
        COUNT["signed"] += 3 * ok
        return ok and not c.ever and not n.refused
    return run


def beside(N, origin, lever, spot, fitted):
    """An honest coordinator, and cheaters that lie at one kind of place as often as they can. With 'fitted' they also lie in their claims, so that these fit the lie at a place or in the last tally."""
    def run(n):
        c = Lead(n, N, (2,) if N == 4 else (1, 2), origin, lever, cap=20); c.attest, told = lever in (0, 5), []
        cause = {"keys": ("entry", "last"), "hash": ("entry", "last")}.get(spot, ("entry", "audit") if lever == 4 else "fetch") if spot in ("value", "signature", "tags", "keys", "hash") else None
        def change(x, by): return H(x) if isinstance(x, bytes) else False if x is True else {t: change(y, by) for t, y in x.items()} if isinstance(x, dict) else tuple(change(y, by) for y in x) if isinstance(x, tuple) else x + by
        place = ("square",) if spot in SPOT else spot
        def hit(name, at_): return name == at_ or isinstance(name, tuple) and name[:len(at_)] == at_
        def lie(j, by):
            def f(name, x):
                if fitted and name[:2] in (("claim", "place"), ("claim", "tally")) and hit(name[2], place):
                    return x | {l: x[l] + (by if j < l else -by) for l in sorted(set(x) - set(c.C))[:1]} if isinstance(x, dict) else x + by * inv(name[3])
                if spot in SPOT[:4] and name[:2] == ("spot", "signature" if spot[1] == "signature" else "value"):
                    told.append(name)
                    if spot[1] == "silent": raise Refused("silent")
                    return H(x) if spot[1] == "signature" else x + 7 * by if spot[1] == "other" else x - (by if j < name[2] else -by)
                if hit(name, spot): told.append(name); return change(x, by)
                return change(x, by) if name == cause or name == "tags" and spot == "signature" or spot in SPOT and hit(name, place) else x
            return f
        for j in c.C: c.H[j].lie = lie(j, j * j)
        if spot in (("level",), ("open",)): c.late, c.queue = {N}, [N]
        ok, k = bool(c.key() if origin == "names" else c.deal()) and c.runs <= 14, 0
        while ok and (k < 2 or not told and k < 9): ok, k = c.sign(b"m%d" % k), k + 1
        names = [certificate(n, c.prof, k, x) for k, x in zip(c.under, c.certs)]; ok = ok and bool(told) and not c.ever - set(c.C) and all(x and x <= set(c.C) for x in names)
        for k, x in dict(signed=k * ok, named=len(c.named), certificates=len(names), keygen=sum(k != c.kid for k in c.under), derived=sum(x[0] == "derived" for x in c.on), low=sum(x[0] == "low" and len(x[1]) > 0 for x in c.on)).items(): COUNT[k] += x
        for e in c.events: COUNT["events"][e.at] = COUNT["events"].get(e.at, 0) + 1
        if not ok: print("  failed:", N, origin, lever, spot, fitted, bool(told), [(e.at, e.named, e.late) for e in c.events][:4])
        return ok
    return run


good = []
def check(text, ok): print("%s  %s" % ("ok  " if ok else "FAIL", text), flush=True); good.append(ok)


if __name__ == "__main__":
    quiet = [calm(N, o, 0) for N in (4, 7) for o in ("base", "dealer")] + [calm(N, "names", lever) for N in (4, 7) for lever in range(7)]
    first = [beside(4, "names", lever, s, x) for lever in (0, 3) for s in FIRST for x in (False, True)] + [beside(7, "names", lever, ("square",), True) for lever in (0, 3)] + [beside(4, "names", 0, s, True) for s in SPOT]
    later = [beside(4, "dealer", lever, s, x) for lever in range(7) for s in LATER + OWN_.get(lever, []) for x in (False, True) if s not in NOT.get(lever, [])]
    later += [beside(7, "dealer", lever, s, True) for lever, s in enumerate([("aux",), "tags", ("z",), ("level",), ("verdict",), ("entry", 1), "keys"])]
    later += [beside(4, "dealer", lever, s, True) for lever in (0, 1, 2, 4, 5) for s in SPOT] + [beside(7, "dealer", 0, s, True) for s in SPOT]
    lies = first + later
    table, idle = TABLE_A + TABLE_B + TABLE_C, IDLE_AB + IDLE_C
    controls(check, [(r, "%s, %s: %s" % (row, r, what), plays) for r, row, what, plays in table], [(r, "%s, %s" % (row, r), plays) for r, row, plays in idle], quiet + lies, World)
    check("the play on C15 works once section 4 falls too", all(false_pass(2, shown_pads)(World(i, ["no claim on a Verdict", "nothing of a run opens"])) for i in range(2)))
    turns = [World(i, ["a part is carried once"]) for i in range(2)]
    check("two runs in turn on one carried part show no key, since the first close erases the part", all(not carried_twice(False)(n) and {j for j, at_, why in n.refused if (at_, why) == ("start", "items")} == {1, 2, 3} for n in turns))
    print("%d runs with no lie and %d beside liars gave %d signatures and %d names; events: %s" % (len(quiet), len(lies), COUNT["signed"], COUNT["named"], ", ".join("%s %d" % x for x in sorted(COUNT["events"].items()))))
    print("%d of these runs have their lies in key generation, at %d kinds of place, and %d under a dealt key, at %d kinds" % (len(first), len(FIRST + SPOT), len(later), len(LATER + SPOT) + sum(map(len, OWN_.values()))))
    print("beside liars: %(derived)d signatures on derived seeds, %(low)d at a lower degree; %(certificates)d certificates, %(keygen)d of them in key generation" % COUNT)
    print("%d rows with a play that works (%d plays), %d of them on a pair of rules; %d idle rules (%d plays)" % (len(table), sum(len(x[-1]) for x in table), sum(", " in x[0] for x in table), len(idle), sum(len(x[-1]) for x in idle)))
    sys.exit(0 if all(good) else 1)
