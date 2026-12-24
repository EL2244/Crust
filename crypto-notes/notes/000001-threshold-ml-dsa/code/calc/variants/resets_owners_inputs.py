"""Plays on the tables of inputs of proofs/resets-lift-seeds-options.md: parts under seals (Table A), and links for Serac and Frazil (Table B).

Run: python3 resets_owners_inputs.py   (about five minutes)
Processes take messages and make the tests of the tables. For links, values are forms over a small field, and the rank of the view decides what shows, as in resets_links_inputs.py.
Parts run on a small key generation of their own, with real hashes, where a list has 32 numbers modulo 251, each of which reads one open value, and no check tests an input. Set-ups, hashes, MACs, the KEM and the verdict bit of an attempt are ideal. A key, chain or lock opens once the view fixes the values that it hashes.
Serac has one coefficient of the key for the response and one for each block. Its response holds the nonce and new noise of each signer for each attempt. It has no Check, and one field for Open and Answer. In the second kind Mask goes under the seal of the last stage, as in specs/serac.md.
Frazil has three rounds, and one coefficient for the key in each of its T - f lanes. The key counts only if all of them show. The verdict belongs to the attempt and reads neither kit nor D. On a spent kit, whose keys have shown, a rejection stands for a false D.
A play counts only if at most f holders have fallen and each name keeps its budget of guards that are good and never fall, or fall after a period on a secret draw with no copy.
"""
from functools import partial as on

import _resets_owners_parts as parts
from _resets_owners_plays import *


def honest(n, kind, f=1, size=None, named=None, T=None):
    """Two periods. Passes give the true response, rejected responses and the key stay hidden, freed items serve again, and nothing outlasts the period."""
    pro = form(kind, f, size, named, T)
    st, ps, kid, lid = born(n, pro)
    n.late, S, ok = None, list(range(pro["T"])), True
    for turn in range(2):
        if kind == "frazil":
            g, h = (make(n, ps, kid, lid, S if pro["named"] else sorted(ps), "stock") for _ in range(2))
            n.reject.add(item(g, "attempt", 0))
            for coin, places, counts, at in ((item(g, "coin", 0), [place(g, 0), place(g, 1), place(h, 0)], (1, 1, 0), 1), (item(h, "coin", 0), [place(h, 0)], (1, 0), 0)):
                got, (b, _, a) = frazil(n, ps, kid, S, coin, places, counts=counts), places[at][0]
                rid = next(r for r in n.names if any(p.own(kid, "noise", r, a, 0).c.keys() <= got["z"][0].c.keys() for p in ps.values()))
                ok &= got["at"] == at and all(z == n.noise(kid, panel(pro, sorted(ps), a), rid, a, t) + got["c"] * n.keys[t] and n.can(z) for t, z in enumerate(got["z"]))
        else:
            pool, nonce, g = stock(n, ps, kid, lid, S)
            g = stock(n, ps, kid, lid, S, pool, nonce, (g, "block"))[2]
            true, z = serac(n, ps, kid, S, g, (pool, "kit", 0))
            ok &= z == true and n.can(z)
            g = stock(n, ps, kid, lid, S, pool)[2]
            n.reject.add((g, "attempt"))
            serac(n, ps, kid, S, g, (pool, "kit", 1))
        period(*ps.values())
        ok &= not any(p.mem[x] for p in ps.values() for x in ("links", "layer", "items", "lists"))
        lid = links(n, ps, list(ps))["lid"]
    return ok and len(n.hidden) == 2 * (len(lanes(pro)) or 1) and n.covered(f) and not (n.can(n.key) or n.sums_on_key() or rejected(n, f)() or twice_masked(n, f)() or twice_answered(n, f)())


one, two = on(recorded, kind="serac1"), on(recorded, kind="serac2")
helped = [on(left, kind="serac1", f=f, helper="stands") for f in (1, 2)]
keys = [on(lists, judge=won), on(lists, judge=won, size=4), on(lists, judge=won, size=4, named=True), on(lists, judge=won, size=5, f=2)]
table = [
    ("kit lid", "Serac, second kind: the kit has the link of the attempt: two values under one mask", [on(carried, kind="serac2", what="kit")]),
    ("pool lid, kit lid", "Serac, first kind: the pool has the link of the batch, with the test on the kit: the same", [on(carried, kind="serac1", what="kit")]),
    ("nonce lid", "Serac, second kind: the nonce has the link of the batch: two responses on one nonce", [on(carried, kind="serac2", what="nonce")]),
    ("block lid", "Serac: a block has the link of the batch: the key", [on(carried, kind=k, what="block") for k in ("serac1", "serac2")]),
    ("serac lid", "Serac: a step reads the link of its attempt: the key", [on(moved, kind=k) for k in ("serac1", "serac2")]),
    ("step pads", "Serac, first kind: pads of steps 1 to 3 under link keys: the key", [one, on(one, f=2)]),
    ("step tags", "Serac, second kind: tags under link keys: a block opens twice", [on(two, judge=twice_opened), on(two, f=2, judge=twice_opened)]),
    ("release pads", "Serac, first kind with no helper, or with one that falls, also after its period: pads of Open and Answer under link keys: two responses on one nonce",
     [on(left, kind="serac1"), on(left, kind="serac1", f=2)] + [on(left, kind="serac1", f=2, helper=h) for h in ("corrupt", "late")]),
    ("release pads", "the same rule, with no helper: a rejected response", [on(blind, helper=False)]),
    ("release pads", "Serac, second kind: pads of the release under link keys: two responses on one nonce", [left, on(left, f=2)]),
    ("release pads, hand link", "Serac, first kind beside a helper that never falls: pads of Open and Answer, and hand pads, under link keys: a rejected response", [blind]),
    ("release pads, hand link", "the same rules, on the true view of a stopped attempt: two responses on one nonce", helped),
    ("list attempts", "Frazil: attempts have the link of the coin: the key", [on(mixed, what="attempt", judge=won)]),
    ("list kits", "Frazil: kits have the link of the coin: two values under one mask, and a rejected response", [on(mixed, what="kit", judge=j) for j in (twice_masked, rejected)]),
    ("list kits", "the same rule, where the shown keys of the kit free an attempt that has answered: the key", [freed]),
    ("list lid", "Frazil: a list reads the link of its items: the key", [on(mixed, what="named", judge=won)]),
    ("list pads", "Frazil: pads of lists under link keys: two values under one mask", [on(p, judge=twice_masked) for p in keys]),
    ("list pads, list tags", "Frazil: pads and tags of lists under link keys: the key", keys),
]
idle = [
    ("pool lid", "Serac, first kind: the pool alone", [on(carried, kind="serac1", what="kit")]),
    ("kit lid", "Serac, first kind: the kit alone", [on(carried, kind="serac1", what="kit")]),
    ("nonce lid", "Serac, first kind: the nonce", [on(carried, kind="serac1", what="nonce")]),
    ("nonce lid", "Serac, second kind: the nonce, for the key", [on(carried, kind="serac2", what="nonce", judge=won)]),
    ("release pads, hand link", "Serac: pads of the release and hand pads, for the key", [on(left, judge=won), on(left, kind="serac1", judge=won), on(helped[0], judge=won)]),
    ("step pads", "Serac, second kind: pads of steps 1 to 3", [two, on(two, f=2), left, on(blind, kind="serac2")]),
    ("release pads", "Serac, first kind beside a helper that never falls: pads of Open and Answer alone, on views that pass Check", [blind, *helped]),
    ("hand link", "Serac: hand pads alone", [one, on(one, f=2), blind, *helped]),
    ("list tags", "Frazil: tags alone", keys), ("commit link", "Frazil: pads of Commit", keys), ("erase lists", "Frazil: lists at the end of a period", [on(lists, judge=j, stays=True, size=k) for j in (won, rejected, twice_masked) for k in (3, 4)]),
]
runs = [on(honest, kind="serac1"), on(honest, kind="serac1", f=2), on(honest, kind="serac1", T=3), on(honest, kind="serac2"), on(honest, kind="serac2", size=4),
        on(honest, kind="frazil"), on(honest, kind="frazil", size=4), on(honest, kind="frazil", size=4, named=True)]

bad = []
def check(text, ok):
    print("pass" if ok else "FAIL", "|", text, flush=True)
    if not ok:
        bad.append(text)

seen = [("sum before part", "Parts: the test of K before the own list enters its hash: a private value", [parts.guess] * 3),
        ("sender sees its part", "Parts: the sender of an input sees its part: a shifted input passes", [parts.shifted] * 3)]
unseen = [("no input in a part", "Parts: the rule for carriers", [on(parts.guess, carriers=True), parts.other_hash])]
controls(check, seen, unseen, [on(parts.whole, carriers=c, unseen=u) for c, u in ((False, (1,)), (False, (2,)), (False, None), (True, None))])
controls(check, table, idle, runs, Owners)
check("runs judged on the key that show a part of it and not all: %d" % len(PARTS), not PARTS)
for f in (1, 2):
    n = Owners(f, ["step tags"])
    two(n, f=f, judge=twice_opened)
    check("Serac, second kind, tags under lasting keys, f = %d: blocks whose openers miss the gone signer open twice, %d of %d" % (f, n.sums_on_key(), len(n.keys)), n.sums_on_key() == f and not n.can(n.key))
print("rows with a play: %d; plays: %d; rows with no play found: %d" % (len(seen + table), sum(len(p) for _, _, p in seen + table), len(unseen + idle)))
raise SystemExit(bool(bad))
