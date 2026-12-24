"""Weaker rules for spreading lists of votes, and the moves of cheaters against each.

Run: python3 attacks-relay-rules.py   (about three minutes on four cores)

The engine, the links and the rules are in _relay_model.py. It is a model: its times show the moves, and are no measurement of a node.
Links have 50 ms and uplinks 1 Gbit/s unless a line says otherwise. A view is lost if its leader is honest and it is nullified.
The cheaters act on the messages that reach them. Each move stands beside the same scene under another rule, or with no move.

1. Withheld votes. f honest validators are out of reach. In each phase the cheaters wait for all near honest votes and then vote to one holder.
2. Pulls. A cheater that leads shows its block to f + 1 honest validators, and the cheaters vote to one of them. Each cheater also answers
   each announcement with an ask that claims no vote. Or each announces the notarization as soon as the block is out, and never answers.
3. Relay sets. f honest validators are 250 ms further away, and the cheaters vote to one near validator, a new one in each view.
4. Waits. The fixed wait meets links of 150 ms. The learned wait meets cheaters that never vote to three validators and show their blocks to f + 1 others. Each list that reaches
   a starved validator late raises the wait for the next one, and the views that it leads time out.
5. One list in a round trip. The cheaters lead f views in a row and send their nullify votes for all of them ahead, but not to one validator that is 120 ms away. Then they fall silent, so the next
   block needs this validator, which needs all f nullifications. The limit is put on the rule that asks, and the voter nullifies as soon as it holds the leader's own nullify vote.
6. Single votes under a low rate, at N = 10. The leaders of a turn are a, j1, b, j2, c, j3, d and the three cheaters, who vote and propose to a, b, c and d alone and never finalize.
   They hand each j the notarizations of two views of the turn, so that it can lead, and it may pull those of two more. So each notarization reaches two j at most, and each view
   has six finalize votes at most. A holder needs 248 ms for one pull, which is longer than a turn. On each link toward a j the network lets messages through once in a turn, in their
   order, right behind the announcement of a list that this j may pull. A free holder then always finds such a pull on top. The bound on delays is 300 ms.
"""
import multiprocessing
import random
from statistics import mean, median

from _relay_model import *

flat = lambda ms: lambda i, j: ms * MS
third = lambda size: [i for i in range(0, size, 3)][:(size - 1) // 3]
first_time = lambda n, kind, view: min((x.when[kind, view] for x in n.v.values() if (kind, view) in x.when), default=None)


def span(n, start):
    """The views whose first certificate came after the start and a second before the end."""
    ended = {v: min(t for k in (NOTARIZE, NULLIFY) if (t := first_time(n, k, v)) is not None) for v in {v for x in n.v.values() for k, v in x.when if k != FINALIZE}}
    return [v for v, t in sorted(ended.items()) if start * 10**6 <= t <= n.now - 10**6]


def covered(x, kind, view): return min((t for (k, v), t in x.when.items() if (k, v) == (kind, view) or k == FINALIZE and view <= v <= view + 60), default=x.n.now)
def lost(n, views): return sum(n.leader(v) in n.v and first_time(n, NULLIFY, v) is not None for v in views)
def pace(n, views, start): return (n.now - 10**6 - start * 10**6) / len(views) / MS
def waits(n, views, who): return [(covered(n.v[i], NOTARIZE, v) - t) / MS for v in views if n.leader(v) in n.bad and (t := first_time(n, NOTARIZE, v)) for i in who]
def sent(n, views, start): return mean(sum(b for (i, t), b in n.list_bytes.items() if i == j and start * 10 <= t < (n.now - 10**6) // (100 * MS)) for j in n.good) / len(views)
def rule(base, **change): return type(base.__name__, (base,), change)


def withheld(form, sig, move=True):
    class Last(Adversary):
        def voted(s, kind, view): return near[:1] if move else near
        def ready(s, kind, view): return view == 1 and s.votes[kind, view] >= set(near)
    bad = third(100)
    good = [i for i in range(100) if i not in bad]
    near, far = good[:34], set(good[34:])
    n = Net(100, form, Last, bad, lambda i, j: (10**4 if i in far or j in far else 50) * MS, sig=sig, turns=near[1:2]).run(0.9)
    return max(n.v[i].when[FINALIZE, 1] for i in near) / MS


class Lone(Adversary):
    """One honest holder of the notarization in each view of a cheater."""
    asks, false = 0, False

    def shown(s, view): return random.Random(view).sample(s.n.good, s.n.f + 1)
    def voted(s, kind, view): return s.shown(view)[:1] if kind == NOTARIZE and s.n.leader(view) in s.n.bad else s.n.good

    def lead(s, view, parent):
        super().lead(view, parent)
        for i in s.n.bad if s.false else ():
            for j in s.n.good:
                s.n.send(i, j, SHORT, "have", NOTARIZE, view, frozenset(s.n.bad + s.shown(view)))

    def heard_have(s, j, to, kind, view):
        for _ in range(s.asks):
            s.n.send(to, j, SHORT, "ask", kind, view, frozenset())


def pulls(size, mbit, tries, seconds, **move):
    n = Net(size, rule(Pulling, tries=tries) if tries else Whole, rule(Lone, **move), third(size), flat(50), mbit, jitter=10 * MS).run(seconds)
    views = span(n, 2)
    return f"{sent(n, views, 2) / 1e6:.2f} MB of votes beside its own and {pace(n, views, 2):.0f} ms a view, longest wait for a notarization {max(waits(n, views, n.good)):.0f} ms, timeouts in {sum(any((NULLIFY, v) in x.cast for x in n.v.values()) for v in views)} of {len(views)} views"


def relayed(form, sig, move=True):
    class One(Adversary):
        def shown(s, view): return near if move else s.n.good
        def voted(s, kind, view): return [random.Random(view).choice(near)] if move else s.n.good
    bad = third(100)
    good = [i for i in range(100) if i not in bad]
    random.Random(5).shuffle(good)
    near, far = good[:34], set(good[34:] if move else [])
    n = Net(100, form, One, bad, lambda i, j: (300 if i in far or j in far else 50) * MS, sig=sig, jitter=10 * MS).run(11 if move else 4)
    views = span(n, 1)
    return pace(n, views, 1), mean(max(covered(n.v[i], FINALIZE, v) for i in near) - n.proposed[v] for v in views) / MS


def slow_links(form, ms):
    n = Net(25, form, Adversary, [], flat(ms), jitter=10 * MS).run(12)
    views = span(n, 4)
    return f"{sent(n, views, 4) / 1e3:,.0f} kB of lists a view"


def starved(form, seed, move=True):
    class Starve(Adversary):
        def shown(s, view): return random.Random(view).sample(others, s.n.f + 1) if move else s.n.good
        def voted(s, kind, view): return others if move else s.n.good
    bad = third(25)
    good = [i for i in range(25) if i not in bad]
    victims, others = good[5:8], good[:5] + good[8:]
    n = Net(25, form, Starve, bad, flat(50), jitter=10 * MS, seed=seed).run(71)
    views = span(n, 10)
    return median(waits(n, views, victims)), lost(n, views), len(views)


def runs_of_nullified(limit, far, move=True):
    class Skip(Adversary):
        def lead(s, view, parent):
            if not move:
                return s.vote(NOTARIZE, view, parent)
            for v in range(view, view + 8):
                if s.n.leader(v) in s.n.bad and (NULLIFY, v) not in s.cast:
                    s.vote(NULLIFY, v)

        def voted(s, kind, view):
            if not move or s.n.leader(view) in s.n.bad:
                return s.n.good[move:]
            return [] if kind != NULLIFY and s.n.leader(view - 1) in s.n.bad else s.n.good
    n = Net(25, rule(Asking, limit=limit), Skip, list(range(8)), lambda i, j: (far if 8 in (i, j) else 50) * MS, jitter=10 * MS, turns=[*range(8), *range(9, 25), 8], skip=True).run(61)
    views = span(n, 0)
    after = [v for v in views if v % 25 == 8 and v > 8]
    ends = lambda v: min(t for k in (NOTARIZE, NULLIFY) if (t := first_time(n, k, v)))
    return mean(ends(v) - ends(v - 1) for v in after) / MS, lost(n, after), len(after)


def low_rate(form, feeds=True, aim=True):
    a, j1, b, j2, c, j3, d, *bad = range(10)
    fast, fed = [a, b, c, d], {0: j1, 6: j1, 2: j2, 7: j2, 4: j3, 8: j3}
    shield = {(j1, j2): 0, (j1, j3): 6, (j2, j1): 7, (j2, j3): 2, (j3, j1): 4, (j3, j2): 8, **{(p, j): v for p in fast for j, v in ((j1, 7), (j2, 8), (j3, 6))}}

    class Feed(Adversary):
        def shown(s, view): return fast
        def voted(s, kind, view): return fast if kind == NOTARIZE else []

        def spread(s, kind, view, signers):
            if kind == NOTARIZE and view % 10 in fed and (feeds or view % 10 < 6):
                s.n.send(bad[0], fed[view % 10], s.n.votes_size(7), "votes", kind, view, signers)

    kept = defaultdict(list)

    def release(i, j, batch):
        if kept[i, j] is batch:
            kept[i, j] = []
            for m, left in batch:
                n.at(n.now + 5 * MS, n.deliver, i, j, m, left)

    def hold_back(i, j, m):
        if (i, j) in shield:
            if not kept[i, j]:
                n.at(n.now + 285 * MS, release, i, j, kept[i, j])
            kept[i, j].append((m, n.now))
            if m[0] == "have" and m[2] % 10 == shield[i, j]:
                release(i, j, kept[i, j])
            return True

    n = Net(10, form, Feed, bad, flat(5), turns=list(range(10)))
    n.hold_back = hold_back if aim else None
    n.run(62)
    views = span(n, 1)
    assert n.longest < 300 * MS
    return f"{sum(first_time(n, FINALIZE, v) is not None for v in views)} of {len(views)} views finalized in 60 s, {sum(first_time(n, NULLIFY, v) is not None for v in views)} nullified, longest delay {n.longest / MS:.0f} ms"


JOBS = dict(
    bls=lambda: withheld(Whole, 48), knowing=lambda: withheld(Knowing, 3309), whole=lambda: withheld(Whole, 3309), bls_all=lambda: withheld(Whole, 48, False), whole_all=lambda: withheld(Whole, 3309, False),
    calm=lambda: pulls(100, 1000, 1, 6), one=lambda: pulls(100, 1000, 1, 6, asks=1), two=lambda: pulls(100, 1000, 2, 6, asks=2),
    thin=lambda: pulls(100, 100, 2, 12), thin_one=lambda: pulls(100, 100, 1, 40, asks=1), thin_two=lambda: pulls(100, 100, 2, 40, asks=2), thin_whole=lambda: pulls(100, 100, 0, 40),
    true=lambda: pulls(25, 1000, 1, 32), false=lambda: pulls(25, 1000, 1, 32, false=True),
    far_relay=lambda: relayed(Relaying, 3309), far_bls=lambda: relayed(Whole, 48), far_knowing=lambda: relayed(Knowing, 3309), calm_relay=lambda: relayed(Relaying, 3309, False), calm_bls=lambda: relayed(Whole, 48, False),
    near=lambda: slow_links(Waiting, 50), slow=lambda: slow_links(Waiting, 150), slow_learned=lambda: slow_links(Learning, 150), plain=lambda: slow_links(Whole, 150),
    **{f"{name}{seed}": (lambda form=form, seed=seed, move=move: starved(form, seed, move)) for name, form, move in (("learned", Learning, True), ("fixed", Waiting, True), ("unmoved", Learning, False)) for seed in (1, 2, 3)},
    **{f"{name}{far}": (lambda limit=limit, far=far, move=move: runs_of_nullified(limit, far, move)) for name, limit, move in (("limit", True, True), ("free", False, True), ("still", True, False)) for far in (120, 180)},
    starve=lambda: low_rate(Single), lists=lambda: low_rate(Whole), twice=lambda: low_rate(rule(Single, rate=80_000)), thrice=lambda: low_rate(rule(Single, rate=120_000)), quick=lambda: low_rate(rule(Single, rate=1_562_500)), unfed=lambda: low_rate(Single, feeds=False), unaimed=lambda: low_rate(Single, aim=False))


def job(name): return name, JOBS[name]()


if __name__ == "__main__":
    with multiprocessing.Pool(4) as pool:
        r = dict(pool.map(job, JOBS, 1))
    show = lambda kind, text, out: print(f"{kind:7} | {text} | {out}")
    number = lambda text, before: float(text.split(before)[0].split()[-1].replace(",", ""))
    show("event", "1. N = 100, a holder that knows what each peer lacks", f"finality {r['knowing'] - r['bls']:.1f} ms behind BLS")
    show("event", "1. the same, whole lists to all", f"finality {r['whole'] - r['bls']:.1f} ms behind BLS")
    show("control", "1. whole lists to all, and the cheaters vote to all near validators", f"finality {r['whole_all'] - r['bls_all']:.1f} ms behind BLS")
    assert 54.9 < r["knowing"] - r["bls"] < 65 < r["whole"] - r["bls"]
    for kind, text, name in (("control", "N = 100, a lone holder, no asks from cheaters", "calm"), ("event", "each cheater draws one list for each announcement", "one"), ("event", "two lists", "two"),
                             ("control", "N = 100, 100 Mbit/s, no asks from cheaters", "thin"), ("event", "one list", "thin_one"), ("event", "two lists", "thin_two"), ("control", "whole lists to all, with no asks", "thin_whole"),
                             ("control", "N = 25, a lone holder, no false announcement", "true"), ("event", "f false announcements first", "false")):
        show(kind, "2. " + text, r[name])
    assert number(r["calm"], " MB") < 1 < 13 < number(r["one"], " MB") and number(r["thin_one"], " ms a view") > 3 * number(r["thin"], " ms a view") and number(r["false"], " ms, ") > 1600 > 200 > number(r["true"], " ms, ")
    for kind, text, name, base in (("control", "N = 100, relay sets in calm", "calm_relay", "calm_bls"), ("event", "relay sets under the move", "far_relay", "far_bls"), ("control", "a holder that knows what each peer lacks, under the move", "far_knowing", "far_bls")):
        show(kind, "3. " + text, f"views take {r[name][0]:.0f} ms, {r[name][0] / r[base][0]:.2f} times BLS's, and finality {r[name][1]:.0f} ms, {r[name][1] / r[base][1]:.2f} times")
    assert r["calm_relay"][0] < 1.1 * r["calm_bls"][0] and r["far_relay"][0] > 1.4 * r["far_knowing"][0]
    for kind, text, name in (("control", "N = 25, the fixed wait on links of 50 ms", "near"), ("event", "the fixed wait on links of 150 ms", "slow"), ("control", "whole lists to all", "plain"), ("control", "the learned wait on links of 150 ms", "slow_learned")):
        show(kind, "4. " + text, r[name])
    for kind, text, name in (("event", "the learned wait, three starved validators", "learned"), ("control", "the fixed wait, the same move", "fixed"), ("control", "the learned wait, no move", "unmoved")):
        runs = [r[f"{name}{seed}"] for seed in (1, 2, 3)]
        show(kind, "4. " + text, "median wait " + ", ".join(f"{x[0]:,.0f}" for x in runs) + " ms; views lost in 60 s " + ", ".join(f"{x[1]} of {x[2]}" for x in runs))
        assert all((x[1] > 10) == (kind == "event") and (x[1] > 0) == (kind == "event") for x in runs)
    for far in (120, 180):
        for kind, text, name in (("event", "one list in a round trip", "limit"), ("control", "no limit, the same move", "free"), ("control", "the limit, no move", "still")):
            show(kind, f"5. N = 25, one validator {far} ms away, {text}", f"the view after the cheaters' run takes {r[name + str(far)][0]:,.0f} ms, {r[name + str(far)][1]} of {r[name + str(far)][2]} lost")
        assert r[f"limit{far}"][0] > 3 * r[f"free{far}"][0] and r[f"free{far}"][1] == 0
    for kind, text, name in (("event", "N = 10, 40,000 bytes a second toward each peer", "starve"), ("event", "80,000 bytes a second", "twice"), ("control", "120,000 bytes a second", "thrice"), ("control", "1,562,500 bytes a second", "quick"), ("control", "whole lists to all", "lists"),
                             ("control", "only three notarizations of a turn are handed out", "unfed"), ("control", "the network holds nothing back", "unaimed")):
        show(kind, "6. " + text, r[name])
        assert (number(r[name], " of ") == 0) == (kind == "event")
