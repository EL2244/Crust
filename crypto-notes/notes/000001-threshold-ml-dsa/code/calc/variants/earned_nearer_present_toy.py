"""Rime with earned responses on a menu of rows, one for each size of set, as messages between parties, for the stock ML-DSA-87 verifier.

Run: python3 earned_nearer_present_toy.py   (about six minutes)

It extends rime_earned_groups.py by the menu, the row of a state, a credit for each row, and weights and ranges by size.
Plays run at 7 of 10 on groups of two, where parties 0 to 5 cheat (none in the play on a stall). Each must show nothing under all rules, and its event with the rule of its row dropped.
Keys, nonces, tests, masks modulo p' and signatures are at full size. The dealer, hashes, tags and samplers (rounded normals) are ideal, and the rows are not priced.
A run is the dealt key with one change: each party forms the rests in Drawn on all N and on listed sizes on its own build. No round of key generation runs, and a faulty build meets no test vectors.
A stall is read from messages. Counts come from a log of what honest parties opened and answered, and the other events from the true key, rests, variances, M and rows.
Last, a plain model on real normals sets the distance of a sum of clipped responses from the ideal sum beside the bound of the lemma.
"""
import sys
from math import log, pi, sqrt

import numpy as np
from scipy.signal import fftconvolve
from scipy.special import ndtr

import _rime_earned_lead as lead
from _earned_present_toy import MENUS, MINE, ROWS, Menus, Round, Signer, at_size, deal, numbers
from _glaze_groups import key_of
from _inputs_kit import H, controls
from _rime_earned_counts import take
from _rime_earned_dealt import rest
from _rime_earned_lead import approve, signed
from rime_earned_groups import tally, tells

lead.Run = Round
LONE, PAIR, ALL, SHORT = tuple(range(7)), tuple(range(8)), tuple(range(10)), (0, 1, 2, 3, 4, 6)
short = lambda n: tuple(sorted(a for a in n.drop if a.startswith("cd ")))
MINE.update({"Drawn on all N", "Drawn on listed sizes"})


class Drawn(Signer):
    """Drawn also reads the rest on all N parties, as in K3, and one rest for each listed size between T and N (item 3)."""

    def wide(s, k, store, nums):
        t, n, _, rows = MENUS[k.menu]
        sets = s.net.uses("Drawn on all N", [range(n)], []) + s.net.uses("Drawn on listed sizes", [[(s.i + a) % n for a in range(z)] for z in sorted({ROWS[a][2] for a in rows}) if t < z < n], [])
        return H([np.rint(2 ** 20 * rest(k.row, s.i, tuple(sorted(S)), k.record, store, at_size(nums, len(S)))[0]) for S in sets])

    def form_rest(s):
        k, S, _ = s.asked
        h = s.held[k.gid]
        s.need(set_approval=(k.gid, S) in s.disk["sets"], drawn=lambda: h["drawn"] or s.wide(k, h["store"], h["nums"]) == s.disk["wide"][k.gid])
        super().form_rest()


class Wide(Menus):
    run = False

    def start(n, i, keys, corrupt=False, build=()):
        """The value under Drawn comes from the dealer's numbers, or in a run from those of the party's build."""
        p = super().start(i, keys, corrupt, build)
        p.__class__, made = Drawn, p.disk.setdefault("wide", {})
        for k in keys:
            made[k.gid] = made.get(k.gid) or corrupt or p.wide(k, k.store[i], p.numbers_of(k.menu) if n.run else numbers(k.menu))
        return p


def session(n, P, number, S, k=None, to=(), rows=(), build=()):
    """One session up to the flags. to changes fields of a step for party 6, rows names another row to a party, and build gives a party another build."""
    k, to, n.holders = k or deal(4), dict(to), {6, 7, 8, 9}
    for i in set(S) | set(range(6)):
        P[i] = P.get(i) or n.start(i, [k], i < 6, dict(build).get(i, ()))
    x = Round(n, [P[i] for i in S], k.at(number))
    approve(x.P, k, b"m")
    x.all, at = P, lambda a: {6: to.get(a, {})}
    x.commit({i: dict(row=a) for i, a in dict(rows).items()}) and x.open(at("open")) and x.steer() and x.refine(at("refine")) and x.reveal(b"m") and x.sign(at("sign"))
    return x


def play(event, number, S, first=None, shift=0, asked=(), key=None, tries=1, made=False, **how):
    def run(n):
        P, n.shift, n.run = {}, shift, made
        if first:
            session(n, P, *first)
        for _ in range(tries):
            x = session(n, P, number, S, key and key(n), **how)
            for a, i in enumerate(x.S):
                if i > 5:
                    take(x, at=a, **dict(asked if i == 6 else ()))
            if event(n, x):
                return True
    return run


flag, LEFT = (lambda name: lambda n, x: getattr(n, name) and bool(x.flags.get(6))), []


def leaves(n, x):
    """All holders of the set flag an attempt on rests whose weights on inner copies sum to under 1."""
    mine = [p for p in x.P if p.i in n.holders]
    if x.flags and set.intersection(*[set(x.flags[p.i]) for p in mine]):
        left = 1 - sum(a / unit for p in mine for a, _, unit in [p.notes[p.place(x.k, x.S)]])
        LEFT.extend([left] * (left > 1e-9))
        return left > 1e-9


over, joined = (lambda n, x: n.over(6, x.k)), (lambda n, x: n.joined())
harm = lambda n, x: any(n.over(i, x.k) for i in n.holders) or n.far or n.lean or n.long or n.mixed or tells(n, x) or n.off() or n.uncovered() or n.twice()
anything = lambda n, x: harm(n, x) or n.false


def builds(n, build={68: 69}):
    """Eight honest parties, one of them on a build that reads the row for eight with another V_A, and so with other grids. All load the key, and eight sessions give no signature."""
    k = deal(6, 0, short(n))
    P = [n.start(i, [k], False, build if i == 7 else ()) for i in PAIR]
    approve(P, k, b"m")
    for _ in range(8):
        x = Round(n, P, k.at(68))
        if x.ahead() and x.reveal(b"m") and x.sign() and any(x.ask([j]) is True and (sig := x.combine([j], j)) and n.verify(k.gid, k.record, b"m", sig) for j in x.good[:4]):
            return False
    return (7, k.gid) in n.loaded


def rows():
    halved = lambda size, made=False: play(leaves, *{10: (62, ALL), 8: (61, PAIR)}[size], key=lambda n: deal(4, 1, short(n)), build={7: dict(halves=size)}, made=made)
    table = [("row of the menu", "the row lies in the menu: a count over its bound", [play(over, 63, LONE)]),
             ("sizes", "each size is T or more (a faulty list): a response tells", [play(tells, 64, SHORT, key=lambda n: deal(5), tries=2)]),
             ("size at least", "the set is no smaller than its row: a test leaves a part of the hidden key", [play(leaves, 61, LONE), play(leaves, 62, PAIR)]),
             ("weights by size", "weights of the row's size, not of a larger one: the same", [play(leaves, 60, LONE, to=dict(open=dict(size=10))), play(leaves, 61, PAIR, to=dict(open=dict(size=9)))]),
             ("weights by size", "nor of a smaller one: a rest wider than the row's", [play(flag("long"), 62, ALL, to=dict(open=dict(size=7)))]),
             ("size at most", "the set is no larger than its row: a rest on the weights of a smaller size is kept, and tested on the row of the set", [play(flag("long"), 62, ALL, first=(60, ALL))]),
             ("range by size", "the range test of the row's size (fault): a test on a rest out of range", [play(flag("far"), 62, ALL, shift=15)]),
             ("per row", "a credit for each row: a count over its bound", [play(over, 60, LONE, first=(62, ALL))]),
             ("D of the state", "Respond reads D from the state: the same", [play(over, 60, LONE, asked=dict(row=61))]),
             ("K of the state", "Open reads K from the state: the same", [play(over, 60, LONE, to=dict(open=dict(row=62)))]),
             ("kept row at Refine", "Refine reads the row of the state: a flag on other variances than those of the draw", [play(flag("mixed"), 60, LONE, to=dict(refine=dict(row=62)))]),
             ("kept row at Sign", "Sign reads the row of the state: a flag at the M and variances of another row", [play(flag("mixed"), 60, LONE, to=dict(sign=dict(row=62)))]),
             ("rest under set", "a rest is kept under its set, across rows: a test on a false rest", [play(flag("false"), 60, LONE, first=(62, ALL)), play(flag("false"), 62, ALL, first=(60, LONE))]),
             ("view row", "the view hashes the row (two rows of one size): two holders answer one attempt under unequal rows", [play(joined, 61, PAIR, rows={7: 65}, tries=2)]),
             ("cd names rows", "cd names each row (another build): honest signers stall", [builds]),
             ("cd names weights", "cd names the weights (in a run, a build that halves those for 10 or for 8): a test leaves a part of the hidden key", [halved(10, True), halved(8, True)]),
             ("cd names weights, Drawn on all N", "on a deal, cd and the rest on all N in Drawn, together: the same", [halved(10)]),
             ("cd names weights, Drawn on listed sizes", "on a deal, cd and the rests on listed sizes in Drawn, together: the same", [halved(8)])]
    idle = [("view row", "the row in the view, with one row for each size", [play(lambda n, x: anything(n, x) or n.joined(), 61, PAIR, rows={7: 60})]),
            ("cd names weights", "the weights in cd alone, on a deal, where Drawn refuses", [halved(10), halved(8)]), ("Drawn on all N, Drawn on listed sizes", "these rests in Drawn, beside cd", [halved(10), halved(8)])]
    return table, idle


def runs(got, plan):
    """Honest runs on one key. The rows take turns, each signature has a random set, and all parties start again at the fourth."""
    def run(menu, count):
        def go(n):
            k, rs = deal(menu), MENUS[menu][3]
            L, good, N = {a: tally() for a in rs}, dict.fromkeys(rs, 0), k.row.N
            P = [n.start(i, [k]) for i in range(N)]
            for m in range(count * len(rs)):
                P, a = [n.start(i, [k]) for i in range(N)] if m == 3 else P, rs[m % len(rs)]
                S = sorted(n.rng.choice(N, ROWS[a][2], replace=False).tolist())
                sig = signed(n, [P[i] for i in S], k.at(a), b"message %d" % m, L[a], [])
                good[a] += n.verify(k.gid, k.record, b"message %d" % m, sig) and not n.verify(k.gid, k.record, b"another", sig)
            for a in rs:
                r, t = k.at(a).row, L[a]
                got.append((r.T, N, k.nums["h"], r.size, r.M, r.pick[1], r.pick[0], r.K, r.D, good[a], count, t["attempts"] / count, t["asked"] / count, t["waits"] / count, (t["bytes"] + 32 * (r.size - r.T) * t["shown"]) / count / 1e3))
            return all(x == count for x in good.values()) and not (any(n.over(i, k) for i in range(N)) or n.off() or n.uncovered() or n.twice() or n.false or n.far)
        return go
    return [run(*x) for x in plan]


def model(check, nu=.3, lm=.9, d=.004):
    """h responses on one line, or on lines at right angles, each from a clipped test. Gives the chi-square distance of their sum from the ideal sum."""
    z = np.arange(-14, 14 + d / 2, d)
    phi = lambda x, v=1.: np.exp(-x * x / (2 * v)) / sqrt(2 * pi * v)
    theta = nu * z + nu * nu / 2 - lm
    lack, out = phi(z) * -np.expm1(-np.maximum(theta, 0)), []      # the mass that the clip removes
    eps = lack.sum() * d
    def pair(r):
        t = ((lm - nu * nu / 2) / nu - sqrt(r) * z) / sqrt(1 - r)
        return (phi(z) * (nu * sqrt(1 - r) * (phi(t) - t * ndtr(-t))) ** 2).sum() * d
    for h in (1, 2, 3, 5):
        real, one = phi(z) - lack, lack
        for _ in range(h - 1):
            real, one = fftconvolve(real, phi(z) - lack) * d, fftconvolve(one, phi(z)) * d
        x = (np.arange(len(real)) - len(real) // 2) * d
        near = abs(x) < 6.5 * sqrt(h)
        line_ = ((real / (1 - eps) ** h - phi(x, h))[near] ** 2 / phi(x, h)[near]).sum() * d
        cross = (1 + ((eps * phi(x, h) - one)[near] ** 2 / phi(x, h)[near]).sum() * d / (1 - eps) ** 2) ** h - 1
        n2 = pair(1 / h) if h > 1 else (phi(z) * np.maximum(theta, 0) ** 2).sum() * d
        out.append((h, line_, cross, h * h * n2 / (1 - eps) ** (2 * h), h * h * pair(1 / h ** 2) if h > 1 else 0))
    print("clipped tests at nu = %g and ln M = %g, clipped mass 2^%.1f; h: log2 of the distance on one line, at right angles, and of the bound" % (nu, lm, log(eps, 2)))
    print("   " + "; ".join("%d: %.1f, %.1f, %.1f" % (h, *[log(a, 2) for a in r[:3]]) for h, *r in out))
    check("the bound holds at each h and angle, and lies within a factor %.1f of the distance on one line" % max(r[3] / r[1] for r in out), all(max(r[1:3]) <= r[3] for r in out))
    check("control seen to fail: with the correlation 1/h^2 the bound lies under the distance at h = 2 and 3", all(r[4] < r[1] for r in out[1:3]))
    check("for each response the sum of five lies %.0f times nearer than one response alone" % (out[0][1] / (out[3][1] / 5)), out[3][1] / 5 < out[0][1] / 2)


if __name__ == "__main__":
    ok, got = [], []

    def check(name, holds):
        ok.append(bool(holds))
        print("ok  " if holds else "FAIL", name, flush=True)
    table, idle = rows()
    controls(check, table, idle, runs(got, [(1, 8), (2, 8), (3, 4)][:int(sys.argv[1]) if len(sys.argv) > 1 else 3]), Wide)
    print("the part of the hidden key that the tests leave, in the order of these plays: " + ", ".join("%.2f" % x for x in LEFT))
    check("on one build the eight parties of the play on a stall sign, with the rule dropped too", not any(builds(Wide(s, ["cd names rows"]), ()) for s in range(3)))
    n = Wide()
    check("under all rules a lone holder answers, and its response does not tell", not play(tells, 60, LONE, tries=2)(n) and len(n.out) == 2)
    print("honest runs on the widths 0.7 and 0.45, on one key for each menu:")
    for x in got:
        print("   %d of %d, groups of %d, %d sign, M %g, pick %d of %d, K %d, D %d: %d of %d pass the stock verifier; for each %.1f attempts opened, %.2f responses, %.2f waits, %.1f kB" % x)
    r = deal(2).at(23).row
    check("the pick of 5 of 8 has g / k over M and under M^2", r.M < r.pick[0] / r.pick[1] < r.M ** 2)
    c, S, holders = key_of(17, 25, 5), list(range(17)), set(range(16, 25))
    left = [float(1 - sum(w for (z, _), w in c.rest(16, S, c.weights(a)).items() if set(z) <= holders)) for a in (17, 18, 19, 25)]
    check("a lone holder in a set of 17, on the weights for 17, 18, 19 and 25, leaves %.2f, %.2f, %.2f and %.2f of the hidden key untested" % tuple(left), left[0] == 0 < min(left[1:]))
    model(check)
    model(check, .05, .2)
    print("%d rows with %d plays; idle rows: %d" % (len(table), sum(len(x[2]) for x in table), len(idle)))
    print("%d of %d checks hold" % (sum(ok), len(ok)))
    sys.exit(0 if all(ok) else 1)
