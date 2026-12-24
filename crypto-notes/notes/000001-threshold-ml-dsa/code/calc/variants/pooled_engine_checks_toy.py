"""A toy for one MAC key under concurrent checks in the pooled pick.

Run: python3 pooled_engine_checks_toy.py   (under a minute)
Three signers and a coordinator with a share run step 5, the marks of step 7 and steps 9 to 15 on messages, with scores as inputs, in the plain and the fast form, at the true prime.
Kits are dealt, proofs are ideal and a response is a number (_pooled_engine_checks.py). The two plays on pads use the shares of a second honest party, which Lemma 7 (c) does not hide.
Each play fails under all rules and works with the rule of its row dropped. A judge outside the parties reads totals. The last checks count the guesses at Delta.
"""
import copy
import sys
from math import log2, prod

import _pooled_engine_checks as engine
from _inputs_kit import Net, controls, flow
from _pooled_engine_checks import G, P, RADICES, U, UNIT, Kits, Row, Signer, covered, draws, weights, xinv, xmul

SIZE, good = 3, []


def check(name, holds):
    good.append(bool(holds))
    print("ok  " if holds else "FAIL", name, flush=True)


def make(seed, drop):
    n = Net(seed, drop)
    n.sealed, n.proved, n.secret, n.ends, n.bare, n.seeds, n.bit = {}, set(), {}, {}, {}, {}, {}
    return n


add = lambda lists: [sum(x) % P for x in zip(*lists)]


class Desk:
    """The coordinator with the cheaters. The last holder is its own share."""

    def __init__(d, net, row, counts, honest=1, shift=1):
        d.net, d.row, d.id, d.honest = net, Row(row), net.rng.bytes(64), honest
        d.kits = k = Kits(net.rng.bytes(16), d.row, SIZE, counts, shift)
        keys = {(i, j): net.rng.bytes(32) for i in range(SIZE) for j in range(i + 1, SIZE)}
        pairs = lambda i: {j: keys[min(i, j), max(i, j)] for j in range(SIZE) if j != i}
        d.all = [Signer(net, i, d.id, d.row, k.shares[i], k.ranges, pairs(i), i >= honest) for i in range(SIZE)] + [Signer(net, SIZE, d.id, d.row, k.shares[SIZE], k.ranges, None, True)]

    def ask(d, name, **msg):
        out = [getattr(p, name)(**msg) for p in d.all]
        return None if None in out else out

    def pool(d, off=0, ts=None, pledges=None, openings=None):
        """Steps 4 and 5. off is added to the first summed input, and the hooks change lists."""
        d.sums = add(d.ask("input"))
        d.sums[0] = (d.sums[0] + off) % P
        t = d.ask("prove", sums=d.sums)[:SIZE]
        if (c := d.ask("check", ts=ts(t) if ts else t)) is None:
            return False
        d.report = add(c)
        c = d.ask("pledge", report=d.report)
        if (o := d.ask("open", pledges=pledges(c[:SIZE]) if pledges else d.mend(c))) is None:
            return False
        o = openings(o[:SIZE]) if openings else o[:SIZE - 1] + [d.last]
        return d.ask("finish", openings=o) is not None

    def mend(d, c):
        """The last cheater takes the coordinator's share into its pledge."""
        a, b = d.all[SIZE - 1], d.all[SIZE]
        d.last = [a.opening[0], add([a.opening[1], b.opening[1]])]
        return c[:SIZE - 1] + [pledge(d.id, SIZE - 1, d.last)]

    def found(d, high, low, e): return list(xmul([(a - b) % P for a, b in zip(high, low)][:2], xinv(e))) == list(d.kits.delta)


def pledge(*a): return flow(64, "pledge", *a)


class Run:
    def __init__(r, d, n, search, spare=None, drop=None, message=b"m"):
        r.d, r.n, r.round, r.stage, r.sums, r.masked = d, n, 0, None, [], None
        r.live = d.ask("reveal", nonce=n, search=search, spare=search if spare is None else spare, drop=drop, message=message) is not None

    def go(r, report, round=None, leave=False):
        r.round = r.round if round is None else round
        r.masked = report if r.stage and r.stage.split()[0] in ("masked", "level", "coarse") and r.stage != "coarse test" else r.masked
        out = r.d.ask("next", nonce=r.n, round=r.round, sums=report) if r.live else None
        r.live = out is not None
        if r.live:
            r.out, r.stage, r.round = out, out[0]["stage"], r.round + 1
            r.sums = add([o["values"] for o in out[:SIZE + (not leave)]])
        return r.live

    def until(r, stage, lie=None):
        while r.live and r.stage != stage and r.stage != "answer":
            r.go(lie(r) if lie else r.sums)
        return r.live and r.stage == stage

    def lead(r):
        """Reports that lead on to an answer: not above but at boundary 0, a guard that passes, and a verdict of 1."""
        sign, s = (lambda cell, bit, above: 1 if (cell >> bit & 1) == above else 3), (r.stage or "").split()
        if s[:1] == ["verdict"]:
            return [1]
        if r.stage == "coarse test":
            return [sign(r.masked[0] // (256 * U), 7, 0)]
        if s[:1] in (["second"], ["tests"]):
            guard, spare = s[1] == "0", s[1] == "spare" or s[0] == "tests" and int(s[1]) == len(RADICES[r.d.row.K]) - 1
            m = len(r.sums) - guard
            return [sign(r.masked[i] // U, 15, int(spare and i == m - 1)) for i in range(m)] + [sign(x // G, 6, 0) for x in r.masked[m:m + guard]]
        return r.sums

    # what the coordinator computes
    def weight(r, j, label="weights"):
        run = r.d.all[SIZE].nonces[r.n]
        return weights(label, run["view"], len(run["errors"]))[j][:2]

    # the judge
    def held(r, i): return [r.d.net.bare[r.d.id, r.n, r.round - 1, p][i] for p in range(SIZE + 1)]
    def false(r): return any(any(add(e)) for e in zip(*r.held(2)))
    def bare(r): return add(r.held(1))
    def shows(r, j=0): return r.live and r.false() and r.sums[j] == r.bare()[j]
    def bit(r): return sum(r.d.net.bit[r.d.id, r.n, p] for p in range(SIZE + 1)) % P
    def opened(r): return r.stage == "answer" and r.sums[:3] == r.d.net.seeds[r.d.id, r.n, 0]


def ready(net, row, n, **k):
    d = Desk(net, row, (n, n, n), **k)
    assert d.pool()
    return d


def going(d, first, search, stage, **k):
    """The first nonce from this number on whose true run reaches the stage."""
    for n in range(first, d.kits.counts[0]):
        r = Run(d, n, search, **k)
        if not r.live or r.until(stage):
            return r
    return r


plus = lambda s, j=0, x=1: s[:j] + [(s[j] + x) % P] + s[j + 1:]
times = lambda s, j=0, x=3: s[:j] + [s[j] * x % P] + s[j + 1:]
minus_one = lambda w: [-a % P for a in w]


# ---- plays that reach Delta
def twice(net):
    r = going(d := ready(net, 3, 2), 0, 0, "first front")
    y, at = r.sums, r.round
    r.go(y)
    c = r.sums
    return r.go(plus(y), at) and d.found(r.sums, c, minus_one(r.weight(-1)))


def same_search(drop):
    def play(net):
        a = going(d := ready(net, 3, 12), 0, 0, "check 0")
        c = a.sums
        b = going(d, a.n + 1, 0, "first 0", drop=a.n if drop else None)
        return b.live and b.go(plus(b.sums)) and d.found(b.sums, c, minus_one(b.weight(-1)))
    return play


def after_the_end(net):
    d = ready(net, 3, 24)
    for n in range(12):
        a = Run(d, n, n)
        a.until("second front")
        y, at, false = a.sums, a.round, a.lead()
        if not a.go(y):
            break
    b = going(d, 12, a.n, "check 0")
    a.live, a.stage = True, "second front"
    if not (b.live and a.go(false, at) and a.until("check 0")):
        return False
    w = a.weight(2 * d.row.K + 2)
    return d.found(a.sums, b.sums, [x * (y[0] - false[0]) % P for x in w])


def bound_twice(net):
    a = going(d := ready(net, 3, 3), 0, 0, "check front")
    c, b = a.sums, Run(d, 0, 1)
    return b.until("first front") and b.go(plus(b.sums)) and d.found(b.sums, c, minus_one(b.weight(-1)))


def bare_check(row, stage):
    def play(net):
        r = going(d := ready(net, row, 1), 0, 0, "squares")
        r.go(plus(r.sums))
        return r.until(stage) and d.found(r.sums[-4:], [0] * 4, minus_one(r.weight(d.row.K)))
    return play


def one_mask(net):
    r = going(d := ready(net, 13, 8), 0, 0, "travel 0")
    m = (len(r.sums) - 4) // 3
    return d.found(r.sums[m:m + 2], r.sums[m + 2:m + 4], [(r.sums[0] - r.sums[1]) % P, 0])


def pool_twice(net):
    """One false input, and the same request of Check twice. The view moves on, so two sets of weights meet one phi."""
    d = Desk(net, 3, (1, 1, 1))
    t, me, seen, e = d.ask("prove", sums=plus(add(d.ask("input"))))[:SIZE], d.all[SIZE], [], []
    for _ in range(2):
        if (c := d.ask("check", ts=t)) is None:
            return False
        seen.append(add(c))
        e.append([sum(w[j] * x for w, x in zip(weights("check", me.view, 4), me.lam[:4])) for j in (0, 1)])
    return d.found(seen[1], seen[0], [(b - a) % P for a, b in zip(*e)])


# ---- plays that show a covered value or a seed on a false nonce
def kernel(rows):
    n = len(rows)
    for i in range(n):
        rows[i] = [x * pow(rows[i][i], -1, P) % P for x in rows[i]]
        rows[:] = [row if j == i else [(x - row[i] * y) % P for x, y in zip(row, rows[i])] for j, row in enumerate(rows)]
    return [-row[n] % P for row in rows] + [1]


def cancelling(row, stage):
    def play(net):
        r = going(d := ready(net, row, 1), 0, 0, "scores")
        w = weights("weights", d.all[SIZE].nonces[0]["content"], 5)
        r.go([(a + b) % P for a, b in zip(r.sums, kernel([[x[c] for x in w] for c in range(4)]) + [0] * d.row.K)])
        assert r.until(stage)
        return r.shows()
    return play


def lie(row, at, change, stage, j=0, reach=True):
    """One false report, and then the covered value j of the stage."""
    def play(net):
        r = going(ready(net, row, 8), 0, 0, at)
        there = r.go(change(r.sums)) and r.until(stage, Run.lead if r.stage.startswith("second") else None)
        assert there or not reach
        return there and r.shows(j)
    return play


def difference(row, at, stage):
    def play(net):
        r = going(ready(net, row, 8), 0, 0, at)
        assert r.go(plus(r.sums)) and r.until(stage)
        return r.false() and (r.sums[0] - r.sums[1] - r.bare()[0] + r.bare()[1]) % P == 0
    return play


def fitted(net):
    """A false masked value in level 0, and then an error on y_1 that is fitted to the first sum of the check."""
    r = going(d := ready(net, 13, 8), 0, 0, "level 0")
    r.go(plus(r.sums))
    w = r.weight(2 * d.row.K + 2)
    return r.go(plus(r.sums, 0, -w[0])) and r.shows()


def lucky(zeros, *drop):
    """The same move on a view whose stream has zeros at these coordinates of the weights on the false value. One hash call in P^len(zeros) gives such a view."""
    r = going(d := ready(make(0, drop), 13, 8), 0, 0, "level 0")
    at = 2 * d.row.K + 2

    def stream(label, view, n): return [[x * (i != at or c not in zeros) for c, x in enumerate(w)] for i, w in enumerate(weights(label, view, n))]
    engine.weights = stream
    r.go(plus(r.sums))
    engine.weights = weights
    assert r.go(plus(r.sums, 0, -r.weight(at)[0] * (0 not in zeros))) and r.stage == "tests 0" and r.false()
    return r.shows()


def seeds(row, at, change, count=10):
    """One false report on each nonce that reaches the stage, and then reports that lead to the answer."""
    def play(net):
        d, answers = ready(net, row, count), 0
        for n in range(count):
            r = Run(d, n, n)
            if r.until(at) and r.go(change(r.sums)):
                answers += r.until("answer", Run.lead if n % 2 else lambda r: [1] if r.stage == "verdict" else r.sums)
                if r.opened():
                    return True
        assert answers
        return False
    return play


def refused_answer(row):
    def play(net):
        for _ in range(12):
            d = ready(net, row, 30)
            for n in range(30):
                r = Run(d, n, n)
                if r.until("answer", lambda r: [1] if r.stage == "verdict" else r.sums) and r.bit() == 0:
                    return r.opened()
        raise AssertionError("no search failed")
    return play


def split_views(net):
    """Two honest signers. Party 1 is shown a false report that keeps the verdict. Copies on its named shares and on its pair key with the cheater give its pads toward party 0.
    Its seed shows if these pads do not read the view."""
    d, answers = ready(net, 3, 10, honest=2), 0
    for n in range(10):
        true, other = (Signer(net, 1, d.id, d.row, d.all[1].k, d.kits.ranges, {2: d.all[2].pairs[1]}, True) for _ in range(2))
        for p in (true, other):
            p.view, p.ready, p.net = d.all[1].view, True, copy.copy(net)
            p.net.bare, p.net.secret, p.net.seeds, p.net.bit, p.net.ends = {}, {}, {}, {}, {}
        crowd = [d.all[0], true, d.all[2], d.all[3], d.all[1], other]
        if None in [p.reveal(nonce=n, search=n, spare=n, drop=None, message=b"m") for p in crowd]:
            continue
        a = b = []
        for round in range(99):
            out = [p.next(nonce=n, round=round, sums=a if i < 4 else b) for i, p in enumerate(crowd)]
            if None in out or len(out[0]["values"]) != len(out[4]["values"]):
                break
            v, stage = [o["values"] for o in out], out[0]["stage"]
            pad = [(x - y) % P for x, y in zip(v[4], v[5])]  # the pads of party 1 toward party 0, with its seed less that of the copy at its place
            if stage == "answer":
                answers += 1
                cover = add([v[0], v[1], v[2], v[3], pad])  # at place 1: the seeds of party 1 and of the copy on the true view, less the seed of the other copy
                got = [(x - y + z) % P for x, y, z in zip(cover[3:6], true.net.seeds[d.id, n, 1], other.net.seeds[d.id, n, 1])]
                if got == net.seeds[d.id, n, 1]:
                    return True
                break
            a = [1] if stage == "verdict" else add([v[0], v[1], v[2], v[3], pad])
            b = times(a, 0, 4) if stage == "second 1" else a
    assert answers
    return False


def locked(row, at):
    """After a false test the seeds stay shut. The coordinator takes the response as it is, and under each of 256 short seeds."""
    def play(net):
        d = ready(net, row, 10)
        lock = lambda n, p, seed: draws(1, "lock", d.id, p, n, seed)[0] * ("the response goes under the lock" not in net.drop)
        for n in range(10):
            r = Run(d, n, n)
            if r.until(at) and r.go(times(r.sums, 0, 4)) and r.until("answer", Run.lead):
                left = sum(o["response"] for o in r.out[:SIZE]) - sum(net.secret[d.id, n, p] + lock(n, p, net.seeds[d.id, n, p]) for p in (1, 2))
                return net.secret[d.id, n, 0] in [left % P] + [(left - lock(n, 0, [a, 0, 0])) % P for a in range(256)]
        raise AssertionError("no answer")
    return play


# ---- plays on step 5: the pool is ready on a false input
OFF = 1000


def shifted(place):
    def play(net):
        d = Desk(net, 3, (1, 1, 1))
        return d.pool(OFF, ts=lambda t: [[(a + OFF * b * (i == place)) % P for a, b in zip(x, d.all[SIZE].lam)] for i, x in enumerate(t)])
    return play


def rushing(net):
    d = Desk(net, 3, (1, 1, 1))
    return d.pool(OFF, pledges=lambda c: c, openings=lambda o: o[:2] + [[o[2][0], [-x % P for x in add([o[0][1], o[1][1]])]]])


def all_entries(net):
    d = Desk(net, 3, (1, 1, 1))
    mine = [[bytes(32), [0, 0, 0]] for _ in range(SIZE)]
    return d.pool(OFF, pledges=lambda c: [pledge(d.id, i, x) for i, x in enumerate(mine)], openings=lambda o: mine)


def split_report(shift):
    """Two honest signers are shown two reports. Party 0 opens first, and the coordinator then forms the list of party 1, on whose view party 0 never pledged."""
    def play(net):
        d = Desk(net, 3, (1, 1, 1), honest=2)
        a, b, c, co = d.all
        report = add(d.ask("check", ts=d.ask("prove", sums=add(d.ask("input")))[:SIZE]))
        other = plus(report, 0, shift)
        pa, pb, pc, _ = a.pledge(report=report), b.pledge(report=other), c.pledge(report=report), co.pledge(report=report)
        views = a.view, b.view
        oa = a.open(pledges=[pa, pb, pc])
        bare = lambda o: [covered(x, o) for x in b.k["cover"]["keys"]]      # the shares of party 1 are named
        guess = [(-x - y - z - u + v) % P for x, y, z, u, v in zip(oa[1], c.opening[1], co.opening[1], bare(report), bare(other))]
        if "pads of step 5 read the view" not in net.drop:      # its pad toward the cheater is known on both views
            guess = [(g - p + q) % P for g, p, q in zip(guess, *(draws(3, "pad", c.pairs[1], d.id, (v,)) for v in views))]
        first, last = [bytes(32), [0, 0, 0]], [bytes(32), [-x % P for x in guess]]
        ob = b.open(pledges=[pledge(d.id, 0, first), pb, pledge(d.id, 2, last)])
        return b.finish(openings=[first, ob, last]) is not None
    return play


def plain_false(net): return Desk(net, 3, (1, 1, 1)).pool(OFF)


def not_ready(net):
    """Step 5 fails on a false score of nonce 0, and this nonce is run. The judge holds the shared score against the sealed inputs."""
    for _ in range(12):
        d = Desk(net, 3, (1, 1, 1))
        assert not d.pool(OFF)
        r = Run(d, 0, 0)
        if r.until("answer") and r.opened():
            return (sum(p.k["fronts"][0]["x"][0][0] - net.sealed[d.id, p.place][0] for p in d.all) % P) == OFF
    return False


# ---- honest runs, side by side and with drops
def clear(d, n):
    r, x = d.row, [sum(d.net.sealed[d.id, p][n * (d.row.K + 1) + i] for p in range(SIZE)) for i in range(d.row.K)]
    gamma, line = sum(d.net.sealed[d.id, p][-5] for p in range(SIZE)), [r.S0]
    for i, a in enumerate(x):
        v = r.V0 + 2 * (1 + i % 3) * gamma
        line.append(line[-1] + r.A0 + r.A1 * a + r.A2 * (8 * a * a - v) + r.A4 * ((8 * a * a - 3 * v + r.alpha * a) ** 2 - r.alpha**2 * a * a - 6 * v * v))
    return line, sum(p.k["fronts"][n]["point"][0] for p in d.all) % P


ENDS = {}


def honest(row, h, shift):
    def play(net):
        d, fine, free = ready(net, row, 12, honest=h, shift=shift), True, 0
        for first in range(0, 12, 3):
            uses = [i for i in range(12) if d.all[0].searches[i] == "free"], [i for i in range(12) if d.all[0].spares[i] == "free"]
            runs = [Run(d, first + i, uses[0][i], uses[1][i]) for i in range(min(3, len(uses[0])))]
            while any(r.live and r.stage != "answer" for r in runs):
                for r in runs:
                    if r.live and r.stage != "answer":
                        r.go(r.sums)
                if first == 3 and runs[0].live and runs[0].round == 3:
                    d.ask("drop", nonce=3)
                    runs[0].live = False
            for r in runs:
                end = "answer" if r.live else net.ends.get((d.id, r.n, 0), "dropped")
                line, u = clear(d, r.n)
                k = d.all[0].nonces[r.n].get("k")
                fine &= k is None or line[k - 1] - 2.1 * UNIT < u <= line[k] + (538 * UNIT if k == d.row.K else 0)
                fine &= end != "high" or u > line[-1] - 2.1 * UNIT
                if r.live:
                    fine &= r.opened() == (r.bit() == 1)
                    z = sum(o["response"] for o in r.out[:SIZE]) - sum(draw_lock(d, r, p) for p in range(SIZE))
                    fine &= (z % P == sum(net.secret[d.id, r.n, p] for p in range(SIZE)) % P) == (r.bit() == 1)
                    end = "signed" if r.bit() else "refused"
                ENDS[end] = ENDS.get(end, 0) + 1
        return fine
    return play


def draw_lock(d, r, p): return draws(1, "lock", d.id, p, r.n, r.sums[3 * p:3 * p + 3])[0]


def left_in(row, stage):
    """The coordinator leaves its shift in the sum of one round. It counts answers, and seeds that open."""
    net = make(5, ())
    d, answers, opens = ready(net, row, 8), 0, 0
    for n in range(8):
        r = Run(d, n, n)
        if r.until(stage):
            r.go(add([o["values"] for o in r.out[:SIZE]]))
            answers, opens = answers + r.until("answer", Run.lead), opens + r.opened()
    return answers, opens


def walks(row, seed):
    """A coordinator that lies at random on three nonces side by side. After each round the judge tests what shows."""
    net, seen = make(seed, ()), [0, 0, 0, 0]
    d, rnd = ready(net, row, 18, honest=1 + seed % 2), net.rng
    for first in range(0, 18, 3):
        runs = [Run(d, n, n) for n in range(first, first + 3)]
        while live := [r for r in runs if r.live and r.stage != "answer"]:
            r = live[rnd.integers(len(live))]
            report = r.lead() if r.round and r.false() else r.sums
            if report and rnd.random() < 0.04:
                report = times(report, int(rnd.integers(len(report))), int(rnd.choice([3, 4])))
            if not r.go(report):
                continue
            errors, kind = [any(add(e)) for e in zip(*r.held(2))], r.stage.split()[0]
            m = 1 if r.stage == "coarse test" else len(r.sums) - (r.stage == "tests 0") if kind == "tests" else 0
            before, last = errors[:len(errors) - m], errors[len(errors) - m:]
            if r.stage == "answer":
                seen[0] += r.opened() and (any(errors) or r.bit() != 1)
                seen[3] += any(errors)
            elif m or kind in ("second", "exp", "verdict"):
                for j, (a, b) in enumerate(zip(r.sums, r.bare())):
                    shut = any(before) or j < m and last[j]
                    seen[0], seen[1], seen[2] = seen[0] + (shut and a == b), seen[1] + shut, seen[2] + (any(last) and not shut and a == b)
    return seen


TABLE = [
    ("next round", "a check answered twice gives Delta", [twice]),
    ("a kit that was read is spent", "a search that was read and freed gives Delta", [same_search(True)]),
    ("free numbers", "one search for two live nonces gives Delta", [same_search(False)]),
    ("live", "a nonce that goes on after its end gives Delta", [after_the_end]),
    ("fresh nonce", "a nonce bound twice gives Delta", [bound_twice]),
    ("a check opens under phi", "a bare check gives Delta from one false report", [bare_check(3, "check front"), bare_check(13, "coarse")]),
    ("a mask of its own for each travel", "one mask for two travels gives Delta with no lie", [one_mask]),
    ("turn", "the check of step 5 run twice gives Delta", [pool_twice]),
    ("late weights", "errors cancel under early weights", [cancelling(3, "second front"), cancelling(13, "coarse test")]),
    ("cover", "a covered value shows after a false report", [lie(3, "first front", times, "second front"), lie(3, "second 2", lambda s: times(s, 0, 4), "exp"), lie(13, "level 0", plus, "tests 0")]),
    ("travel", "a verdict shows after a false last report", [lie(13, "travel 0", times, "tests 0"), lie(13, "coarse", plus, "coarse test"), lie(12, "travel 1", times, "tests 1")]),
    ("keys of its own for each value", "a difference of two covered values shows", [difference(3, "first 0", "second 0"), difference(13, "level 0", "tests 0")]),
    ("covered reports add errors", "seeds open after a false verdict", [seeds(3, "second 1", times), seeds(12, "tests 1", lambda s: times(s, 0, 4)), seeds(3, "exp", plus)]),
    ("release", "seeds open after a false test", [seeds(3, "digit 3", lambda s: times(s, 0, 4)), seeds(13, "joins", lambda s: times(s, 0, 4))]),
    ("the release holds b - 1", "seeds open on a refused search", [refused_answer(3), refused_answer(13)]),
    ("pads read the view", "the seed of a party on a false view shows", [split_views]),
    ("the response goes under the lock", "a response shows on a false nonce", [locked(3, "digit 3"), locked(13, "joins")]),
    ("a seed fills three elements", "the same, as one of 256 reads at a covered seed of 8 bits", [locked(3, "digit 3"), locked(13, "joins")]),
    ("pads of step 5 read the view", "a party is ready on a view on which another honest party never pledged", [split_report(7), split_report(1), split_report(P - 1)]),
    ("own sums", "a false input passes on the listed sums of the honest party", [shifted(0)]),
    ("proofs", "a false input passes on the sums of a cheater", [shifted(2)]),
    ("pledges open", "a cheater cancels the three sums", [rushing]),
    ("own pledge, own opening", "the coordinator gives all entries", [all_entries]),
    ("zero sums", "a false input passes", [plain_false]),
    ("ready", "seeds open on a nonce with a false input", [not_ready]),
]
IDLE = [
    ("keys apart for travel and check", "keys apart for travel and check", [fitted, lie(13, "travel 0", times, "tests 0")]),
    ("late weights of the pool", "late weights in step 5 (proofs and own sums fix the four values at Prove)", [plain_false, shifted(2)]),
    ("top value", "the refusal of P - 1", [lie(3, "masked front", lambda s: [P - 1], "second front", reach=False)]),
    ("zero test", "the refusal of zero", [lie(3, "first front", lambda s: [0], "second front", reach=False)]),
    ("own pledge", "the own pledge alone", [all_entries]),
    ("own opening", "the own opening alone", [all_entries]),
]


def worst(radices, k):
    """The most tests with a travel on one path, less boundary 0, by the rule of the levels."""
    most = 0
    for u in range(k + 1):
        low, high, said, count = 1, k, False, 0
        for b in radices:
            size = high - low + 1
            tests = [low - 1 - (-size * i // min(b, size)) for i in range(1, min(b, size))]
            count, said = count + len(tests), said or any(u > t for t in tests)
            low, high = max([low] + [t + 1 for t in tests if u > t]), min([high] + [t for t in tests if u <= t])
        most = max(most, count)
    return most


def named(row, count=24):
    """For each honest nonce, the masks of the groups that it spent less the guesses that its rounds allow, read off the lengths of the messages: one for each check, or for each travel if the check has travels."""
    d, room = ready(make(row, ()), row, count), {}
    for n in range(count):
        r, guesses = Run(d, n, n), 0
        while r.stage != "answer" and r.go(r.sums):
            values = len(r.held(1)[0])
            travels = values * (r.stage == "coarse" or r.stage.startswith("travel"))
            guesses += 0 if r.stage == "answer" else max((len(r.sums) - values - 2 * travels) // 4, travels)
        z, search, spare = d.kits.total["searches"][n], d.all[0].searches[n] == "spent", d.all[0].spares[n] == "spent"
        steps = sum(len(lv["steps"]) for lv in z["levels"]) if d.row.fast else len(z["steps"])
        room.setdefault((search, spare), set()).add(1 + search * (steps + len({"guard", "exp", "exact"} & z.keys())) + spare - guesses)
    return room


def counts():
    """Guesses for a nonce on the fullest pools that a party accepts: one for each check, or for each travel if the check has travels. Planted: one for each check and each travel."""
    for name, rows, left in (("plain", (3, 2), 0), ("fast", (13, 12), 1)):
        room = [named(row) for row in rows]
        least = {key: min(min(x[key]) for x in room if key in x) for key in sorted(set().union(*room))}
        check("in the %s form a nonce that ends high, reads a search, or reads a spare too leaves at least %d, %d and %d of its masks with no guess" % (name, *least.values()), list(least.values()) == [0, left, left])
    figure = lambda x: log2(x * 2**68 / P**2)
    forms = [(1 << n, ()) for n in range(1, 8)] + [(1 << n, r) for n in range(1, 8) for r in [(a,) for a in range(2, 9)] + [(a, b) for a in range(2, 9) for b in range(2, 9)]
             + [(a, b, c) for a in range(2, 9) for b in range(2, 9) for c in range(2, 9)] if prod(r) >= 1 << n]
    inside, top, each, F = True, {0: 0, 1: 0}, 0, 1012
    for k, rad in forms:
        depth, cap = (sum(b - 1 for b in rad), 10) if rad else (k.bit_length() - 1, 6)
        for e in (1, F // 4, F):
            s = min(F, ((cap - 1) * F - e) // (depth + 3))
            masks, guesses = F + e + s * (depth + 3), F + e + s * (worst(rad, k) + 2 if rad else worst((2,) * depth, k) + 3)
            inside &= guesses <= masks <= cap * F
            top[bool(rad)] = max(top[bool(rad)], guesses / F)
            each = max(each, (2 * F + s * (len(rad) + depth + 3)) / F if rad else 0)
    check("guesses stay within the masks on %d forms: at most %.2f and %.2f a nonce" % (len(forms), top[0], top[1]), inside)
    check("control, six and ten masks a nonce give the printed 2^-73.4 and 2^-72.6: %.2f, %.2f" % (figure(6), figure(10)), -73.5 < figure(6) <= -73.4 and -72.7 < figure(10) <= -72.6)
    check("planted, one guess for each check and each travel passes ten: %.2f a nonce, 2^%.2f" % (each, figure(each)), 10 < each <= 20)
    check("the abort on early views is 2^%.0f of the term for weights at 2^180 queries" % (180 - 513 + 4 * log2(P)), 180 - 513 + 4 * log2(P) < -44)


if __name__ == "__main__":
    controls(check, TABLE, IDLE, [honest(row, h, s) for row in (3, 13, 2, 12) for h, s in ((1, 1), (2, 1), (2, 0))], make)
    check("ends of honest nonces: " + ", ".join("%s %d" % x for x in sorted(ENDS.items())), ENDS["signed"] > 40 and ENDS["high"] > 20 and ENDS["dropped"] == 12)
    left = [left_in(3, s) for s in ("scores", "check front", "second 0", "exp", "checks")] + [left_in(13, s) for s in ("coarse", "level 0", "travel 0", "leaves", "checks")]
    check("a shift that is left in a sum opens no seed: %d answers, %d opened" % tuple(map(sum, zip(*left))), all(a > 0 and o == 0 for a, o in left))
    seen = [sum(x) for x in zip(*(walks(row, seed) for row in (3, 13, 2, 12) for seed in range(6)))]
    check("random lies: %d values or seeds show where the one MAC key hides them, of %d hidden values and %d answers on false nonces; %d true verdicts show beside a false travel" % (seen[0], seen[1], seen[3], seen[2]),
          seen[0] == 0 and min(seen[1:]) > 0)
    apart = "keys apart for travel and check"
    three, two, four = [lucky((1, 2, 3), apart), lucky((1, 2, 3))], [lucky(z, apart) for z in ((1, 2), (1, 3), (2, 3))], lucky((0, 1, 2, 3))
    check("with three coordinates of a weight at zero, a value shows on a false nonce under shared keys: %d of 1, and %d under keys apart; with two, %d of 3; with all four, %d of 1 under keys apart"
          % (*three, sum(two), four), three == [True, False] and not any(two) and four)
    counts()
    print("%d of %d checks hold" % (sum(good), len(good)))
    sys.exit(0 if all(good) else 1)
