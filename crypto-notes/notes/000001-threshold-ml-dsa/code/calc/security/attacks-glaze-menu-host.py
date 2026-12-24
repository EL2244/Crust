#!/usr/bin/env python3
"""The plays on a host of Glaze on a menu (proofs/glaze-menu.md, the host), each with the event that it brings, and the price of a late binding.
Run: python3 attacks-glaze-menu-host.py   (from code/calc/security; needs numpy, scipy, mpmath and numba; about three minutes)

Part 1 runs the plays of variants/glaze_menu_host_toy.py, at 3 of 5 on eight coefficients, with engine, toss, samples and proofs ideal. That toy counts a play as won on any bad event. Here the event must be the one that the text names.
Part 2 plays three rows again. The toy gives a host outside the set two more cheaters, and here it has one, so that T - 1 parties are corrupt. A named role meets a judge that reads the sent score.
Two hosts meet a judge that counts the scores in a released total, and cheaters that also move a total into the window.
Part 3 prices rules that are bound after the toss. It assumes that a corrupt host picks the best of b challenges, and takes its term in the count b times. Deviations and block stay, and level and chain rise.
"""
import sys
from importlib import import_module
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "variants"))
rows, toy = import_module("glaze_menu_host"), import_module("glaze_menu_host_toy")

CHOICE, WINDOW, PLACE = "off the choice", "outside the window", "two samples at a place"
NAMED = [CHOICE] * 9 + [WINDOW, "a nonce that no test read", "two challenges on a nonce", "a soft release", PLACE, PLACE, "no host in a release", "two challenges in a release"]


def events(play, drop):
    n = toy.World(0, drop)
    play(n)
    return n.events & toy.BAD


def bare(n):
    """An honest remote signer answers on a score that is its share of the coin alone."""
    for _ in range(40):
        r = toy.Run(n, [0, 1, 2], 0, (0, 1), score={2: dict(host=2)})
        for got in n.answers.values():
            s, k = got[2][:2]
            if s.scores[k] == n.box[s.leaf[k]]["E"]:
                return True
        n.answers.clear()


def five(n, S=(0, 1, 2, 3, 4), told={0: 2, 1: 2, 2: 0, 3: 0, 4: 0}):
    """Cheaters 0 and 2 name each other as host. It gives the releases in which all five members added a score, and the refusals."""
    n.setup(toy.Small(), toy.SMALL)
    n.approved, won, H, K = {b"m"}, 0, toy.H, toy.SMALL["K"]
    for run in range(80):
        p, nonce = {i: toy.Signer(n, i, i in (0, 2)) for i in S}, n.rng.bytes(8)
        nodes = {i: p[i].start(S=list(S), host=told[i], nonce=nonce)["node"] for i in S}
        out = {i: p[i].commit(nodes=nodes) for i in S}
        sums = [sum(out[i]["cells"][k] for i in S) % 2048 for k in range(K)]
        heads = [H("sum", k, x) for k, x in enumerate(sums)]
        seeds = {i: p[i].reveal(e=H("e", {j: out[j]["cm"] for j in S}, heads), msg=b"m")["seed"] for i in S}
        x = [(y - sum(n.a.cover(z, k) for z in seeds.values())) % 2048 for k, y in enumerate(sums)]
        got = {i: p[i].score(cts=[n.a.steer(n.a.digest(b"m"), y)["ct"] for y in x])["scores"] for i in S}
        for k in range(K * (run % 2)):
            got[0][k] = p[0].scores[k] = (got[0][k] + toy.UNIT - sum(got[i][k] for i in S)) % toy.P
        for k in [k for k in range(K) if not toy.start_of(x[k], 3) and toy.SMALL["low"] <= sum(got[i][k] for i in S) % toy.P < toy.SMALL["high"]][:1]:
            proofs = {i: p[i].prove(k=k, l=0, sums=sums[k], heads=heads, seeds=seeds, scores={j: got[j][k] for j in S}, gaps={}) for i in S}
            answered = None not in proofs.values() and None not in [p[i].answer(proofs=proofs) for i in S]
            won += answered and all(got[i][k] != n.box[p[i].leaf[k]]["E"] for i in S)
    return won, len(n.refused)


def late(row, share, b):
    r = rows.hosted(row, share, b)
    count = rows.Level(r)
    holds = lambda level, chain: b * max(sum(count.parts(level / 1000, chain, h)) for h in r.honest if h <= count.s) <= r.opt.mu
    level = rows.least(r.level, 9000, lambda x: holds(x, 80))
    return rows.hosted(row._replace(level=level + 5, chain=rows.least(r.chain, 40, lambda n: holds(level + 5, n))), share, b)


if __name__ == "__main__":
    failed = []
    check = lambda text, ok: (print(("ok    " if ok else "FAIL  ") + text, flush=True), ok or failed.append(text))
    print("1. rules dropped: events; under all rules")
    for (rules, _, (play,)), named in zip(toy.TABLE, NAMED, strict=True):
        gone, kept = events(play, rules.split(", ")), events(play, ())
        check("%s: %s; %s" % (rules + " (three cheaters)" * (rules == "host in the set"), ", ".join(sorted(gone)), sorted(kept)), named in gone and not kept)
    print("2. three rows again")
    outside = toy.play(S=(1, 2, 3), bad=(0, 1), **toy.moved(lambda l: l + 1))
    gone, kept = events(outside, ["host in the set"]), events(outside, ())
    check("host in the set, with two cheaters: %s; %s" % (", ".join(sorted(gone)), sorted(kept)), CHOICE in gone and not kept)
    gone, kept = (bool(bare(toy.World(0, drop))) for drop in (["role from the state"], ()))
    check("role from the state: a response on a score that reads no nonce %s; under the rule %s" % (gone, kept), gone and not kept)
    gone, kept = (five(toy.World(0, drop)) for drop in (["host in the task"], ()))
    check("host in the task: %d releases on five scores at the level for four; under the rule %d, with %d refusals" % (gone[0], *kept), gone[0] and not kept[0] and kept[1])
    print("3. row: first signature within 22 rounds, kB sent; received (rounds) | no host | host | host with a late binding (level, chain)")
    for plain, new, share, b in rows.PAIRS[:3]:
        x = late(new, share, b)
        price = [rows.cells_of(r, first=(22,), later=(), sure=())["again"][0] for r in (rows.lift(plain), rows.hosted(new, share, b), x)]
        check("%d, b = %d | %s (%.3f, %d)" % (plain.no, b, " | ".join(map(rows.show, price)), x.level / 1000, x.chain), price[2]["cost"][0] > price[0]["cost"][0] > price[1]["cost"][0])
    print("all checks hold" if not failed else "FAILED")
    sys.exit(1 if failed else 0)
