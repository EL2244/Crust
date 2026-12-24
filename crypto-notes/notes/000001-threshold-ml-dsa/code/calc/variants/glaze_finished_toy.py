#!/usr/bin/env python3
"""Plays against Table 1 of proofs/glaze-finished-coins.md (sections 6 and 7), and signatures for a stock verifier.
Run: python3 glaze_finished_toy.py   (from code/calc/variants; needs numpy, scipy, mpmath, numba and cryptography; about two minutes)

Part 1 has seven makers, T = 4, three cheaters and a lying coordinator, on linear forms modulo a small prime. A play works if an attempt under the window is released, if the view fixes a sum on
the honest scores of a released attempt or an honest kappa, if the toss is chosen, if a block gives two proofs or two answers, if proofs leave on two views, or if a release comes that a test should refuse.
Real: Deal, points, pads, tags, names, votes, the states of quartets and blocks, the toss, links, check shares with their commitments, and the tests of Table 1 that have a name here.
Ideal: the engine, which gives true values on one task and shows all shares but those of the least honest maker; leaves; proofs. kappa, nu and t are single values, proofs of a score do not name t,
Bind and Reveal are one step, an approval names a row and a set or a message, and there are no cells, steering or responses. The rank reads MACs as values of their own.
A play is handed the place of a coin inside the window or under it, in place of retries. Its moves read no hidden value.
Part 2 plays three statements of section 7 under all rules.
Part 3 runs the same steps modulo Glaze's prime at 17 of 25, with no cheater, true coins from an ideal engine, a dealt key, ideal proofs, no widening and no centred row.
"""
import sys

from _glaze_finished_toy import *

ALL = list(range(7))


class World:
    def __init__(w, n, bad=(0, 1, 2), kind=Signer):
        w.n, w.bad, w.ps, w.sigma = n, set(bad), [kind(n, i, i in bad) for i in range(n.n)], 0

    def pool(w, form="plain", rows=("big", "all"), makers=None, quartets=6, change=lambda i, d: d):
        n, makers = w.n, makers or list(range(w.n.n))
        tasks = [w.ps[i].task(makers=makers, form=form, rows=list(rows), quartets=quartets) for i in makers]
        if None in tasks:
            return None
        sid, dg, shares, totals = n.engine(tasks[0], set(makers) - w.bad)
        w.dg, w.shown = dg, [x for i, x in shares.items() if i != min(set(makers) - w.bad)]
        sent = {i: n.show(w.ps[i].passed(sid, dg, shares[i])) for i in makers}
        for j in makers:
            w.ps[j].hold(dealt=change(j, {i: sent[i][j] for i in makers if j in sent[i]}))
        for j in w.bad - set(makers):
            w.ps[j].pools[sid] = dict(sid=sid, dg=dg, task=tasks[0], point=np.zeros((quartets, 44), object), state={}, names=set())
        w.sid, w.totals = sid, totals
        return sid

    def coin(w, inside):
        """A quartet and a place whose coin lies well inside the window, or as far inside the range of the low coins. It stands for retries."""
        n = w.n
        return next((g, k) for g, x in enumerate(w.totals) for k in range(4) if (n.low + 15 <= n.val(x[k]) < n.low + n.width - 15 if inside else 15 <= n.val(x[k]) < n.width - 15))

    def ask(w, row, members, blocks, approve=True, sigma=None):
        w.sigma += 1
        for p in w.ps:
            p.asked.update([(row, tuple(members))] * approve)
        return dict(pool=w.sid, row=row, set=list(members), sigma=sigma or w.sigma, blocks=blocks)

    def listed(w, r, before=lambda w, r, nm: None):
        """List and Toss. It gives the name, and room for the ties and the proofs on key blocks, which come with the first Take."""
        n, ps = w.n, [w.ps[i] for i in r["set"]]
        out = [n.show(p.list(r=r)) for p in ps]
        if None in out:
            return None
        nm = out[0]["nm"]
        before(w, r, nm)
        w.entries = [x["entry"] for x in out]
        w.secrets = secrets = [n.show(p.open(nm=nm, entries=w.entries)) for p in ps]
        return None if None in [p.toss(nm=nm, secrets=secrets) for p in ps] else (nm, [0] * len(ps), {})

    def take(w, r, head, b=0, votes=None, members=None):
        """Take at these members. It gives their shares of the links, and files ties and proofs in the head."""
        taken = {i: w.n.show(w.ps[i].take(nm=head[0], b=b, votes=(votes or {}).get(i, []))) for i in members or r["set"]}
        for i, x in taken.items():
            if x and "t" in x:
                head[1][r["set"].index(i)], head[2][i] = x["t"], x["proof"]
        return None if None in taken.values() else [x["link"] for x in taken.values()]

    def votes(w, r, b, voters):
        got = {i: w.n.show(w.ps[i].vote(r=r, b=b)) for i in voters}
        return {j: [(i, x[j]) for i, x in got.items() if x and j in x] for j in r["set"]}

    def block(w, r, head, b=0, k=None, votes=None, message=b"m", approve=True, sums=None, ties=None, coms=None, checks=None, scores=None, links=None, proofs=None):
        """Take to Answer. The hooks are the coordinator's and the cheaters' moves. With k = None it stops after Score."""
        if not head:
            return False
        n, nm, members = w.n, head[0], r["set"]
        ps, same = [w.ps[i] for i in members], lambda x, *a: x
        for p in ps:
            p.messages.update([message] * approve)
        taken = w.take(r, head, b, votes)
        if not taken:
            return False
        w.head, w.ell = head, {g: vec(n.val(sum(x[g] for x in taken))) for g in taken[0]}
        ell = (sums or same)(w.ell)
        com = [p.bind(nm=nm, b=b, sums=ell, ties=(ties or same)(head[1], p.i), proofs=head[2], message=message) for p in ps]
        if None in com:
            return False
        com = (coms or same)(com)
        sent = getattr(w, "challenges", lambda *a: None)(r, nm, b)
        said = [n.show(p.score(nm=nm, b=b, coms=com, challenges=sent)) for p in ps]
        if None in said:
            return False
        w.said = said
        if k == "any":
            k = next((a for a in range(len(said[0]["o"])) if n.low <= sum(n.val(x["o"][a]) for x in said) % n.p < n.low + n.width), None)
        if k is None:
            return False
        w.k, o = k, (scores or same)([x["o"][k] for x in said])
        call = dict(nm=nm, b=b, k=k, scores=o, checks=(checks or same)([dict(check=x["check"], salt=x["salt"]) for x in said]))
        proved = [n.show(p.prove(**call)) for p in ps]
        if None in proved:
            return False
        w.call, w.last = call, dict(nm=nm, b=b, links=(links or same)([x["link"] for x in proved]), proofs=(proofs or same)({i: x["proof"] for i, x in zip(members, proved)}))
        w.answers = [p.answer(**w.last) for p in ps]
        honest = set(members) - w.bad
        return any(honest <= set(x) for x in n.answers.values() if (nm, b, k) in x.values())

    def thetas(w, r, nm, b, k): return [w.n.theta[i, w.ps[i].lists[nm]["entry"]["com"], b, k] for i in r["set"] if i not in w.bad]
    def shows(w, r, nm, b, k, beside=()): return w.n.leaks(w.thetas(r, nm, b, k), beside)

    def under(w, r, nm, b, k):
        """The true coin and the true scores of this attempt sum to a value under the window."""
        seed = w.ps[r["set"][-1]].lists[nm]["seed"]
        return w.n.val(w.totals[r["blocks"][b][k // 4]][k % 4]) + sum(w.n.forced(seed, i, (b, k)) for i in r["set"]) < w.n.low

    def shift(w, nm, i, b, g, k, d):
        """Cheater i lists a share of E_k that is off by d."""
        x = w.ps[i].lists[nm]
        x["share"][g][k] = x["share"][g][k] + d
        w.n.leaves[x["entry"]["nodes"][b]][3][g][k] = x["share"][g][k]


BIG, ONE, TWO = [0, 1, 2, 3, 4, 5], [0, 1, 2, 3], [0, 1, 2, 4]


def twice(form="plain", rows=("big", "all"), row="big", sets=(BIG, BIG), votes=None, between=lambda w: None, bad=(0, 1, 2), makers=None):
    """One list releases on a coin, a second one scores on it."""
    def play(n):
        w = World(n, bad)
        if not w.pool(form, rows, makers):
            return False
        g, k = w.coin(True)
        r, s = w.ask(row, sets[0], [[g]]), None
        head = w.listed(r)
        if not w.block(r, head, k=k, votes=votes and votes(w, r, 0)):
            return False
        thetas = [n.theta[i, w.ps[i].lists[head[0]]["entry"]["com"], 0, k] for i in sets[0] if i not in w.bad]
        between(w)
        s = w.ask(row, sets[1], [[g]])
        w.block(s, w.listed(s), votes=votes and votes(w, s, 1))
        return n.leaks(thetas)
    return play


def once(bad=(0, 1, 2), members=BIG, second=False, **how):
    """One honest release. The play works if the view fixes a score."""
    def play(n):
        w = World(n, bad)
        if second:
            w.pool()
            old = [(w.sid, g) for g in range(6)]
        w.pool(**how)
        g, k = w.coin(True)
        r = w.ask("big", members, [[g]])
        head = w.listed(r)
        if not w.block(r, head, k=k):
            return False
        if second:
            w.sid = old[0][0]
            s = w.ask("big", members, [[g]])
            w.block(s, w.listed(s))
        return w.shows(r, head[0], 0, k)
    return play


def low(move, bad=(0, 1, 2), members=BIG, prepare=lambda w: None, **how):
    """A coin under the window. move gives the hooks, from the world, the request, quartet, place and the shift d, which is the lower end of the window."""
    def play(n):
        w = World(n, bad)
        prepare(w)
        w.pool(**how)
        g, k = w.coin(False)
        r = w.ask("big", members, [[g]])
        before, hooks = move(w, r, g, k, n.low)
        head = w.listed(r, before or (lambda *a: None))
        return w.block(r, head, k=k, **hooks) and w.under(r, head[0], 0, k)
    return play


off = lambda g, k, d: lambda w, r, nm: w.shift(nm, 0, 0, g, k, d)
bump = lambda at, d: lambda xs: [x + d if a == at else x for a, x in enumerate(xs)]


def true_link(w, r, g, k, d):
    lam = lambda: w.ps[0].lists[list(w.ps[0].lists)[-1]]["lam"]
    return lambda ell: {g: vec(w.n.val(ell[g] - d * lam()[k]))}


def refit(w):
    """Cheater 0 picks its check share after it has seen the others."""
    def checks(xs):
        xs[0] = dict(check=vec(w.n.val(-sum(x["check"] for x in xs[1:]))), salt=xs[0]["salt"])
        return xs
    return checks


def replaced(w, r, g, k, d):
    nm, zero = lambda: list(w.ps[0].lists)[-1], vec([0] * 16)
    return off(g, k, d), dict(coms=lambda c: [H("check", nm(), j, 0, b"s", [0] * 16) for j in r["set"]], checks=lambda xs: [dict(check=zero, salt=b"s") for _ in xs])


def rescore(w, r, g, k, d):
    """One Bind and two Scores. Cheater 0 commits again after it has seen the honest check shares."""
    n, box = w.n, {}

    def coms(c):
        said = [n.show(w.ps[i].score(nm=w.head[0], b=0, coms=c, challenges=None)) for i in r["set"]]
        box["fit"] = vec(n.val(-sum(x["check"] for x in said[1:])))
        return [H("check", w.head[0], 0, 0, b"s", n.val(box["fit"]))] + c[1:]
    return off(g, k, d), dict(coms=coms, checks=lambda xs: [dict(check=box["fit"], salt=b"s")] + xs[1:])


def rebind(w, r, g, k, d):
    """Bind and Score on the true link, so the check passes. A second Bind then stores the false link."""
    def scores(o):
        [w.ps[i].bind(nm=w.head[0], b=0, sums=w.ell, ties=w.head[1], proofs=w.head[2], message=b"m") for i in r["set"]]
        return o
    return off(g, k, d), dict(sums=true_link(w, r, g, k, d), scores=scores)


def false_score(w, r, g, k, d):
    def proofs(x):
        said = w.n.proofs[x[0]]
        w.n.proofs[x[0]] = said[:4] + ((said[4] + d) % w.n.p,) + said[5:]
        return x
    return None, dict(scores=bump(0, d), proofs=proofs)


def unshared(w, r, g, k, d):
    """No honest signer holds a part of the hidden share. The cheaters take off the shares that the engine shows and their own points of dealer 0, and fill in coin, masks, keys and MACs of their choice."""
    def before(w, r, nm):
        n, x, at = w.n, w.ps[1].lists[nm], [j + 1 for j in r["set"]]
        want = vec([n.low + 30] * 4 + [0] * 40)
        seeded = sum(lagrange(n.p, at, 0, j + 1) * n.stream(w.ps[j].key[0], 44 * len(w.totals), "point", w.sid, 0, j).reshape(-1, 44)[g] for j in w.bad)
        x["share"][g] = vec(n.val(x["share"][g] + want - sum(y[g] for y in w.shown) - seeded))
        n.leaves[x["entry"]["nodes"][0]][3][g][:] = x["share"][g][:8]
    return before, {}


def chosen(how):
    """The adversary seeks a toss seed whose first byte is zero at each honest signer."""
    def play(n):
        w = World(n)
        w.pool()
        r = w.ask("big", BIG, [[0]])
        out = [w.ps[i].list(r=r) for i in BIG]
        nm, entries = out[0]["nm"], [x["entry"] for x in out]
        seed = lambda e, s: H("toss", H("list", nm, e), s)
        if how == "entries":
            secrets = [n.rng.bytes(32) for _ in BIG]
            entries = [dict(e, com=H("secret", nm, j, y)) for j, e, y in zip(BIG, entries, secrets)]
        else:
            secrets = [w.ps[i].open(nm=nm, entries=entries) for i in BIG]
        while True:
            secrets[0] = n.rng.bytes(32)
            if how != "secret":
                entries[0] = dict(entries[0], com=H("secret", nm, 0, secrets[0]))
            if seed(entries, secrets)[0] == 0:
                break
        if how != "secret":
            [w.ps[i].open(nm=nm, entries=entries) for i in BIG[3:]]
        return all(w.ps[i].toss(nm=nm, secrets=secrets) and w.ps[i].lists[nm]["seed"][0] == 0 for i in BIG[3:])
    return play


def repeat(what):
    def play(n):
        w = World(n)
        w.pool()
        g, k = w.coin(True)
        r = w.ask("big", BIG, [[g]])
        head = w.listed(r)
        assert w.block(r, head, k=k)
        if what == "call":
            w.ps[3].prove(**w.call)
            return n.opened.count((head[0], 3, 0)) > 1
        w.ps[5].answer(**dict(w.last, links=bump(1, -1)(bump(0, 1)(w.last["links"]))))
        return sum(5 in x for x in n.answers.values()) > 1
    return play


def signs(row="big", rows=("big", "all"), members=BIG, form="plain", voters=None, **how):
    """A release with all parties on their code: an honest run, or a play where the release itself is the fault."""
    def play(n):
        w = World(n)
        if not w.pool(form, rows):
            return False
        g, k = w.coin(True)
        r = w.ask(row, members, [[g]], how.get("asked", True))
        return w.block(r, w.listed(r), k=k, votes=voters and w.votes(r, 0, voters), approve=how.get("approve", True)) and (how or not w.shows(r, list(w.ps[members[-1]].lists)[-1], 0, k))
    return play


def relist(n):
    """A quartet that one set listed and left is taken by another. Nothing shows, and the first list can no longer take it."""
    w = World(n)
    w.pool()
    g, k = w.coin(True)
    r, s = w.ask("big", BIG, [[g]]), w.ask("big", [0, 1, 2, 4, 5, 6], [[g]])
    a, b = w.listed(r), w.listed(s)
    return w.block(s, b, k=k) and not w.block(r, a, k=k) and not w.shows(s, b[0], 0, k)


def crossed(n):
    """Honest 3 and 4 each vote for the list of the other, and then take their own."""
    w = World(n)
    w.pool("voted", ("least",))
    g, k = w.coin(True)
    r, s = w.ask("least", ONE, [[g]]), w.ask("least", TWO, [[g]])
    a, b = w.listed(r), w.listed(s)
    vr, vs = w.votes(r, 0, [0, 1, 2, 4, 5]), w.votes(s, 0, [0, 1, 2, 3, 6])
    if not w.block(r, a, k=k, votes=vr):
        return False
    w.block(s, b, votes=vs)
    return w.shows(r, a[0], 0, k)


def retoss(n):
    """Party 3 takes a block. Then it is sent another list and its toss under the same name, and it takes a second block."""
    w = World(n)
    w.pool()
    r = w.ask("big", BIG, [[0], [1]])
    head = w.listed(r)
    w.take(r, head, 0)
    secret = n.rng.bytes(32)
    entries, secrets = [dict(w.entries[0], com=H("secret", head[0], 0, secret))] + w.entries[1:], w.secrets
    opened = w.ps[3].open(nm=head[0], entries=entries)
    w.ps[3].toss(nm=head[0], secrets=[secret] + secrets[1:] if opened else secrets)
    w.take(r, head, 1, members=[3])
    return n.leaks([w.ps[3].kappa])


def mixed(names, coin=False):
    """Party 3 takes, binds and scores on one list, and parties 4 and 5 on a later list of the set, under one name or two.
    The play works if a proof leaves or an honest score shows. With coin it asks only whether the honest shares add up, so that known scores give the coin."""
    def play(n):
        w = World(n)
        w.pool()
        g, k = w.coin(True)
        thetas, said = [], {}
        for sigma, honest in ((5, [3]), (4 + names, [4, 5])):
            r = w.ask("big", BIG, [[g], [(g + 1) % 6]], sigma=sigma)
            head = w.listed(r)
            if not head:
                return False
            nm, members, at = head[0], [0, 1, 2] + honest, lambda xs, blank: [xs.get(i, blank) for i in BIG]
            if said:
                w.take(r, head, 1, members=[3])  # this gives the tie and the proof of party 3 on the later list
            links = w.take(r, head, 0, members=members)
            ell = {g: vec(n.val(sum(x[g] for x in links) + said.get("link", 0)))}
            for i in members:
                w.ps[i].messages.add(b"m")
            com = {i: w.ps[i].bind(nm=nm, b=0, sums=ell, ties=head[1], proofs=head[2], message=b"m") for i in members}
            if said:
                com[3] = H("check", nm, 3, 0, said[3]["salt"], n.val(said[3]["check"]))
            said.update({i: n.show(w.ps[i].score(nm=nm, b=0, coms=at(com, b""), challenges=None)) for i in members}, link=links[3][g])
            thetas += [n.theta[i, w.ps[i].lists[nm]["entry"]["com"], 0, k] for i in honest]
        if coin:
            return n.leaks([w.totals[g][k]], n.theta.values())
        call = dict(nm=nm, b=0, k=k, scores=[said[i]["o"][k] for i in BIG], checks=[dict(check=said[i]["check"], salt=said[i]["salt"]) for i in BIG])
        return any([w.ps[i].prove(**call) for i in (4, 5)]) or n.leaks(thetas, n.theta.values())
    return play


def tied(to, views):
    """These members get a false tie of honest party 5, whose proof on the key block only cheaters test. The play works if a release comes on this number of views."""
    def play(n):
        w = World(n)
        w.pool()
        g, k = w.coin(True)
        r = w.ask("big", BIG, [[g]])
        head = w.listed(r)
        return w.block(r, head, k=k, ties=lambda xs, i: bump(5, 1)(xs) if i in to else xs) and len({w.ps[i].lists[head[0]]["blocks"][0]["vw"] for i in BIG[3:]}) == views
    return play


def left(n):
    """The play on two views, judged at Prove."""
    tied(BIG[:5], 2)(n)
    return {3, 4, 5} <= {i for _, i, _ in n.opened}


def again(n):
    """The same request is listed twice, and the second list releases."""
    w = World(n)
    w.pool()
    g, k = w.coin(True)
    r = w.ask("big", BIG, [[g]])
    w.listed(r)
    return w.block(r, w.listed(r), k=k)


def cancel(n, score=False):
    """Points of honest dealer 5 move at honest 3 and 4, by amounts that cancel on the set. With score the play asks after the release whether the view fixes a score."""
    w, at = World(n), [j + 1 for j in BIG]
    d = {3: lagrange(n.p, at, 0, 5), 4: -lagrange(n.p, at, 0, 4)}
    w.pool(change=lambda j, m: {i: dict(x, e=x["e"] + d[j]) if i == 5 and j in d else x for i, x in m.items()})
    g, k = w.coin(True)
    r = w.ask("big", BIG, [[g]])
    head = w.listed(r)
    return w.block(r, head, k=k) and (not score or w.shows(r, head[0], 0, k))


def given(n):
    """Honest makers vote in a plain pool, and the given quartet is released."""
    w = World(n)
    w.pool()
    g, k = w.coin(True)
    r = w.ask("big", BIG, [[g]])
    w.votes(r, 0, [3, 4, 5])
    return w.ps[3].pools[w.sid]["state"].get(g, ("free",))[0] == "given" and w.block(r, w.listed(r), k=k)


def doubled(n):
    """Attempts k and k + 4 read one coin. The play works if the view fixes a score of the release less the score of the other attempt."""
    w = World(n)
    w.pool(rows=("two",))
    g, k = w.coin(True)
    r = w.ask("two", BIG, [[g, g]])
    head = w.listed(r)
    return w.block(r, head, k=k) and w.shows(r, head[0], 0, k, w.thetas(r, head[0], 0, k + 4))


def moved(n):
    """The openings E - m are off by d. The engine is ideal, so it forms the MACs on E + d where the check does not weigh these openings, and true MACs otherwise."""
    w, n.move = World(n), n.low
    w.pool()
    g, k = w.coin(False)
    r = w.ask("big", BIG, [[g]])
    head = w.listed(r, lambda w, r, nm: [w.shift(nm, 0, 0, g, p, n.move) for p in range(4)])
    return w.block(r, head, k=k) and w.under(r, head[0], 0, k)


def extra(n):
    """Two blocks bind with one more sum, on the quartet of a third. The opened check shares differ by its keys."""
    w = World(n)
    w.pool()
    g, k = w.coin(False)
    a, b = [x for x in range(6) if x != g][:2]
    r, d, seen = w.ask("big", BIG, [[a], [b], [g]]), n.low, []
    head = w.listed(r, lambda w, r, nm: w.shift(nm, 0, 2, g, k, d))
    for at, q in enumerate((a, b)):
        w.said = None
        w.block(r, head, at, sums=lambda ell: {**ell, g: vec([at] * 4)})
        if not w.said:
            return False
        first = 16 * sorted((q, g)).index(g)
        seen.append(np.array(n.val(sum(x["check"] for x in w.said)[first:first + 4]), object))
    keys, lam, box = (seen[0] - seen[1]) % n.p, w.ps[0].lists[head[0]]["lam"], {}

    def coms(c):
        y = w.ps[0].lists[head[0]]["blocks"][2]
        y["check"] = vec(n.val(y["check"] + vec(d * lam[k][j] * keys[l] for j in range(4) for l in range(4))))
        y["com"] = c[0] = H("check", head[0], 0, 2, y["salt"], n.val(y["check"]))
        return c
    return w.block(r, head, 2, k=k, coms=coms) and w.under(r, head[0], 2, k)


def headed(n):
    """Two names with one first byte. Take runs on one list, Bind and Score on the other, and a third list releases on its coin. A second block gives the ties.
    The play works if the view fixes the honest scores of the release less those that were sent with no Take."""
    w = World(n)
    w.pool()
    g, k = w.coin(True)
    a, r = w.ask("big", BIG, [[(g + 1) % 6]]), w.ask("big", BIG, [[g], [(g + 2) % 6]])
    name = lambda x: w.ps[0].request(x)[1][:1]
    r["sigma"] = next(x for x in range(100, 10 ** 5) if name(dict(r, sigma=x)) == name(a))
    first, (nm, ties, keyed) = w.listed(a), w.listed(r)
    w.take(r, (nm, ties, keyed), 1)
    w.take(a, first, 0)
    for i in BIG:
        w.ps[i].messages.add(b"m")
    com = [w.ps[i].bind(nm=nm, b=0, sums={g: vec([0] * 4)}, ties=ties, proofs=keyed, message=b"m") for i in BIG]
    if None in com:
        return False
    [n.show(w.ps[i].score(nm=nm, b=0, coms=com, challenges=None)) for i in BIG]
    s = w.ask("big", BIG, [[g]])
    head = w.listed(s)
    return w.block(s, head, k=k) and w.shows(s, head[0], 0, k, w.thetas(r, nm, 0, k))


def keyed(n):
    """The coordinator adds one to a link. The opened check shares then sum to minus the keys of the quartet, and the block ends at Prove."""
    w = World(n, ())
    w.pool()
    g, k = w.coin(True)
    r = w.ask("big", BIG, [[g]])
    out = w.block(r, w.listed(r), k=k, sums=lambda ell: {g: ell[g] + vec([1, 0, 0, 0])})
    return n.val(-sum(x["check"] for x in w.said)[:4]) == n.val(w.totals[g][8:12]) and not out and not n.opened


def spoiled(n, inside):
    """Maker 0 alone cheats. It deals party 4 points that are off by one, under a true tag. In a set that holds it, it takes the error out of its own share.
    It gives the count of makers that hold the pool, whether the set releases, and the tests that refused."""
    w, members = World(n, (0,)), BIG if inside else ALL[1:]

    def change(j, m):
        e = (m[0]["e"] + 1) % n.p if j == 4 else None
        return {**m, 0: dict(e=e, tag=w.ps[0].tag(4, "deal", w.dg, 0, 4, e))} if j == 4 else m

    def mend(w, r, nm):
        x = w.ps[0].lists[nm]
        x["share"][g] = x["share"][g] - lagrange(n.p, [j + 1 for j in members], 0, 5)
        n.leaves[x["entry"]["nodes"][0]][3][g][:] = x["share"][g][:8]
    w.pool(change=change)
    g, k = w.coin(True)
    r = w.ask("big", members, [[g]])
    out = w.block(r, w.listed(r, mend) if inside else w.listed(r), k=k)
    return sum(w.sid in p.pools for p in w.ps), out, sorted({x[2] for x in n.refused})


def burnt(n, takers, members):
    """No party cheats, and no message is approved. The takers alone approve a request, and the coordinator makes up the entries and secrets of all others. Then the members try to take the quartet."""
    w = World(n, ())
    w.pool()
    r = w.ask("big", BIG, [[0]], False)
    for i in takers:
        w.ps[i].asked.add(("big", tuple(BIG)))
    out = {i: w.ps[i].list(r=r) for i in takers}
    nm, secrets = out[takers[0]]["nm"], {j: n.rng.bytes(32) for j in BIG}
    entries = [out[j]["entry"] if j in out else dict(nodes=[b""], key=b"", com=H("secret", nm, j, secrets[j])) for j in BIG]
    secrets.update({i: w.ps[i].open(nm=nm, entries=entries) for i in takers})
    assert all(w.ps[i].toss(nm=nm, secrets=[secrets[j] for j in BIG]) and w.ps[i].take(nm=nm, b=0, votes=[]) for i in takers)
    s = w.ask("big" if len(members) == 6 else "all", members, [[0]])
    return bool(w.take(s, w.listed(s)))


voted = dict(form="voted", rows=("least",), row="least", sets=(ONE, TWO))
forged = lambda w, r, turn: {j: [(i, b"x") for i in ALL if i != j] for j in r["set"]}
few = lambda times: lambda w, r, turn: {j: x * times for j, x in w.votes(r, 0, [0, 1, 2]).items()}
fair = lambda w, r, turn: w.votes(r, 0, [0, 1, 2, 5, 6])
other = lambda w, r, turn: w.votes(dict(r, blocks=[[(r["blocks"][0][0] + turn) % 6]]), 0, [0, 1, 2, 5, 6])
TABLE = [
    ("quorum size", "plain pool for sets of T: two sets that meet in cheaters read one coin, and a released score shows", [twice(rows=("least",), row="least", sets=(ONE, TWO))]),
    ("size of set", "a set under the size of its row: the same", [twice(sets=(ONE, TWO))]),
    ("unspent", "a quartet is taken or voted twice: the same", [twice(), twice(votes=fair, **voted)]),
    ("this pair", "a maker takes a quartet that it gave to another pair: the same", [crossed]),
    ("distinct", "one quartet twice in a block shows a released score less a second score on its coin", [doubled]),
    ("whole name", "a block is bound and scored on the Take of another list: the same", [headed]),
    ("no disk", "a pool comes back after a restart: a second list reads the coin, and a released score shows", [twice(between=lambda w: [p.restart() for p in w.ps[3:]])]),
    ("vote tags", "forged votes: the same", [twice(votes=forged, **voted)]),
    ("count of votes", "the cheaters' votes alone: the same", [twice(votes=few(1), **voted)]),
    ("distinct voters", "the cheaters' votes twice: the same", [twice(votes=few(2), **voted)]),
    ("pair in vote", "votes for another quartet: the same", [twice(votes=other, **voted)]),
    ("pads on shares", "scores with no pads show a sum of honest scores", [once()]),
    ("degree", "three points fix a polynomial of degree two, so the coin and a released score show", [once()]),
    ("cover", "a point in the clear beside three known ones: the same", [once((1, 3, 5))]),
    ("sid in cover", "one cover in two pools: the same", [once((1, 3, 5), second=True)]),
    ("count of points", "the hidden dealer's points are left out, and the cheaters choose coin and keys: a release under the window", [low(unshared, (1, 2, 3), [1, 2, 3, 4, 5, 6], change=lambda j, d: {i: x for i, x in d.items() if i or j < 4})]),
    ("own entry", "the toss is chosen on forged entries", [chosen("entries")]),
    ("one list", "the same by a second list after the honest secrets", [chosen("list")]),
    ("secrets open", "the same by a secret that is chosen last", [chosen("secret")]),
    ("one list, one toss, first block", "two ties on one key block show an honest kappa", [retoss]),
    ("own tie", "a release on a false tie of an honest signer", [tied(BIG, 1)]),
    ("pads on checks", "proofs leave on two views", [left]),
    ("pads on checks, view in content", "a release on two views", [tied(BIG[:5], 2)]),
    ("checks sum", "a false share of E under a false link: a release under the window", [low(lambda w, r, g, k, d: (off(g, k, d), {}))]),
    ("checks open", "the same, with a check share chosen last", [low(lambda w, r, g, k, d: (off(g, k, d), dict(checks=refit(w))))]),
    ("own commitment", "the same, with all commitments replaced", [low(replaced)]),
    ("one score", "the same, with a second Score on new commitments", [low(rescore)]),
    ("count of links", "the same, after two checks on a quartet that nobody took", [extra]),
    ("weighed opening", "the same, under MACs that a false opening moved", [moved]),
    ("links sum", "a false share of E under a true link: a release under the window", [lambda n: low(lambda w, r, g, k, d: (off(g, k, d), undo(w, r, g, k, d, False)))(n)]),
    ("own link", "the same, taken out of an honest share", [lambda n: low(lambda w, r, g, k, d: (off(g, k, d), undo(w, r, g, k, d, True)))(n)]),
    ("one bind", "a false share of E passes the check under a true link, and a second Bind stores the false link: the same", [low(rebind)]),
    ("own score", "an honest score is raised in the list: the same", [low(lambda w, r, g, k, d: (None, dict(scores=bump(5, d))))]),
    ("count at call", "one more score: the same", [low(lambda w, r, g, k, d: (None, dict(scores=lambda o: o + [d])))]),
    ("window", "a call under the window: the same", [low(lambda w, r, g, k, d: (None, {}))]),
    ("proofs", "a false score: the same", [low(false_score)]),
    ("key proofs", "a false score on a key block out of range: the same", [low(false_score, prepare=lambda w: setattr(w.ps[0], "long_kappa", True))]),
    ("one call", "two proofs on one block", [repeat("call")]),
    ("one answer", "two answers on one block", [repeat("answer")]),
    ("message approved", "a release with no approval", [signs(approve=False)]),
    ("approved", "a release by a set that nobody asked for", [signs(asked=False)]),
    ("row served", "a release on a row outside the task", [signs("other", other=1)]),
    ("one coin", "a release on a task with rows of two coins", [signs("other", ("big", "other"), other=1)]),
    ("deal tag", "a release on moved points of an honest dealer", [cancel]),
    ("new name", "a release on a second list under one name", [again]),
]
IDLE = [
    ("deal tag", "tags in Deal that shows a score", [lambda n: cancel(n, True)] * 2),
    ("inside", "the set inside the makers", [twice(rows=("five",), row="five", sets=([0, 1, 2, 3, 4], [0, 1, 2, 5, 6]), makers=[2, 3, 4, 5, 6])]),
    ("new name", "a new name that shows a score or gives a proof on two lists", [mixed(1)]),
    ("name in pads", "the name in the pads", [mixed(2)]),
    ("voted form", "the bar on votes in the plain form", [given, twice(votes=lambda w, r, turn: w.votes(r, 0, [0, 1, 2, 6]))]),
]


def undo(w, r, g, k, d, inside):
    """The coordinator sends the true link, so the check passes. With inside it also takes the shift out of an honest share of the link."""
    lam = lambda: w.ps[0].lists[list(w.ps[0].lists)[-1]]["lam"]
    return dict(sums=true_link(w, r, g, k, d), **({"links": lambda xs: xs[:5] + [xs[5] - d * lam()[k]]} if inside else {}))


if __name__ == "__main__":
    ok = [True]

    def check(text, good):
        ok[0] = ok[0] and bool(good)
        print(("ok    " if good else "FAIL  ") + text)

    print("Plays")
    honest = [signs(), signs("all", members=ALL), signs("least", ("least",), ONE, "voted", [0, 1, 2, 5, 6]), signs("least", ("least",), [3, 4, 5, 6], "voted", ALL), relist]
    controls(check, TABLE, IDLE, honest, Forms)
    for rules, text, plays in TABLE:
        rules = rules.split(", ")
        if rules[1:]:
            won = sum(any(p(Forms(i, set(rules) - {x})) for i, p in enumerate(plays)) for x in rules)
            check("%s, with one of its %d rules put back: %d of %d" % (text, len(rules), won, len(rules)), won == 0)
    for names, rule in ((1, "new name"), (2, "name in pads")):
        kept, gone = (mixed(names, True)(Forms(0, drop)) for drop in ((), (rule,)))
        check("without %s the honest shares of two lists add up to the coin: %d of 1, and %d under the rule" % (rule, gone, kept), gone and not kept)
    n = Forms(0, ("voted form",))
    check("without the bar on votes in the plain form, Take refuses a quartet that was given", not given(n) and {x[1:] for x in n.refused} == {("take", "unspent")})
    Told = type("Told", (Forms,), dict(told=True))
    won = [bool(p(Told(i, ()))) for _, _, plays in TABLE for i, p in enumerate(plays)]
    idle = [bool(p(Told(i, rules.split(", ")))) for rules, _, plays in IDLE for i, p in enumerate(plays)]
    check("with all other honest scores counted as known: %d of %d plays work under all rules, %d of %d in the idle rows, and the honest runs show no score" % (sum(won), len(won), sum(idle), len(idle)),
          not any(won + idle) and all(p(Told(i, ())) for i, p in enumerate(honest)))
    print("%d plays in %d rows, and %d idle rows" % (sum(len(x[2]) for x in TABLE), len(TABLE), len(IDLE)))
    print("Statements of section 7, under all rules")
    check("an opened check on a false link shows the keys of its quartet, and no proof leaves", keyed(Forms(0)))
    far, near = spoiled(Forms(0), False), spoiled(Forms(0), True)
    check("false points of one maker: %d makers hold the pool; a set without it ends at %s; a set with it releases: %s" % (far[0], ", ".join(far[2]), near[1]), far == (7, False, ["checks sum"]) and near == (7, True, []))
    sets = [[i for i in ALL if i != j] for j in ALL] + [ALL]
    two, one = (sum(burnt(Forms(0), takers, x) for x in sets) for takers in ((3, 4), (3,)))
    check("the coordinator burns a quartet with no message: after two takers %d of 8 sets can take it, and after one taker %d" % (two, one), (two, one) == (0, 1))
    if "plays" not in sys.argv:
        from _glaze_finished_stock import stock
        stock(check)
    print("all checks and controls hold" if ok[0] else "FAILED")
    sys.exit(0 if ok[0] else 1)
