"""A toy on messages for the levers of the pooled pick that are not built (proofs/glaze-pooled-levers.md, Table 1).

Run: python3 pooled_levers_inputs_toy.py   (about two minutes)
Three signers and a coordinator with a share take a list, start a pool, open the masked copies and run steps 9 to 15 at the true prime, in nine forms.
Each play fails under all rules and works with the rule of its row dropped. A judge outside the parties reads totals, and in four plays it moves the point
to a place that a uniform point meets rarely. Part 2 counts the lists of the test on blank kits.
"""
import copy
import sys
from itertools import product
from math import log2, prod

from _inputs_kit import Net, Party, controls
from _pooled_engine_checks import E, G, P, U, UNIT, draws, lin, square, weights, xinv, xmul
from _pooled_levers_inputs import Line, Pool, Signer, ext, steps_of, ties

SIZE, good = 3, []
MERGED, ONE = (2, 40, "wide", "merged", (4, 4), True, True, "follows"), (3, 20, "wide", "coarse", (8,), True, True, "follows")
CHAIN, NONE = (3, 20, "wide", "fine", (), True, False, "follows"), (3, 20, "wide", "coarse", (), False, False, "none")
FORMS = [MERGED, ONE, CHAIN, NONE, (2, 40, "wide", "coarse", (4, 4), True, False, "none"), (2, 40, "wide", "merged", (2, 2, 4), False, True, "none"),
         (3, 20, "narrow", "coarse", (), False, False, "none"), (2, 40, "narrow", "coarse", (16,), True, True, "follows"), (2, 40, "narrow", "fine", (4, 4), False, True, "verdict")]
LONG = (2, 10, "narrow", "coarse", (), False, False, "none")      # S_K is near 2.5 R, which the narrow circle bears


def check(name, holds):
    good.append(bool(holds))
    print("ok  " if holds else "FAIL", name, flush=True)


def make(seed, drop):
    n = Net(seed, drop)
    n.engine, n.true, n.secret, n.ends, n.bare, n.seeds, n.bit, n.cell = {}, {}, {}, {}, {}, {}, {}, {}
    return n


add = lambda lists: [sum(x) % P for x in zip(*lists)]
plus = lambda s, j=0, x=1: s[:j] + [(s[j] + x) % P] + s[j + 1:]
times = lambda s, j=0, x=3: s[:j] + [s[j] * x % P] + s[j + 1:]


class Desk:
    """The coordinator with the cheaters. The last holder is its own share."""

    def __init__(d, net, task, count, listed=None, honest=1, shift=1, ends=1, lie=None, cap=10):
        d.net, d.row, d.id, rules = net, Line(*task), net.rng.bytes(64), Party(net, "engine")
        keys = {(i, j): net.rng.bytes(32) for i in range(SIZE) for j in range(i + 1, SIZE)}
        pairs = lambda i: {j: keys[min(i, j), max(i, j)] for j in range(SIZE) if j != i}
        d.all = [Signer(net, i, SIZE, pairs(i), i >= honest) for i in range(SIZE)] + [Signer(net, SIZE, SIZE, None, True)]
        d.ready = d.ask("take", lines={1: listed or task}) and d.ask("start", row=1, task=task, counts=(next(f for f in range(count, 9 * count) if d.row.masks(f, count, count) <= cap * f), count, count))
        if d.ready:
            d.kits = Pool(net.rng.bytes(16), d.row, SIZE, d.all[0].counts, shift, rules.keeps, ends)
            net.engine[d.id], net.true[d.id] = ((task, d.all[0].counts), d.kits.shares), ties(d.kits.total, rules.keeps)
            d.ties = add(d.ask("tie", id=d.id))
            d.ready = d.ask("close_session", sums=lie(d) if lie else d.ties)

    def ask(d, name, **msg):
        out = [getattr(p, name)(**msg) for p in d.all]
        return None if None in out else out

    def plant(d, n, units):
        """The judge moves the point of nonce n by whole units."""
        assert 0 <= d.kits.clear[n]["u"] // UNIT + units < (P - 1) // d.row.n // UNIT + SIZE
        d.kits.clear[n]["u"] += units * UNIT
        for p in d.all:
            p.k["fronts"][n]["point"] = lin((1, p.k["fronts"][n]["point"]), (units * UNIT, p.pub(1)))

    def is_delta(d, x): return [a % P for a in x] == list(d.kits.delta)


class Run:
    def __init__(r, d, n, search=None, spare=None):
        r.d, r.n, r.round, r.stage, r.sums, r.masked, r.said = d, n, 0, None, [], None, []
        r.live = bool(d.ask("reveal", nonce=n, search=n if search is None else search, spare=n if spare is None else spare, message=b"m"))

    def go(r, report):
        r.masked = report if r.stage == "coarse" or (r.stage or "").startswith("masked") else r.masked
        r.report, out = report, r.d.ask("next", nonce=r.n, round=r.round, sums=report) if r.live else None
        r.live = out is not None
        if r.live:
            r.out, r.stage, r.round, r.sums = out, out[0]["stage"], r.round + 1, add([o["values"] for o in out])
        return r.live

    def until(r, stage, lie=None):
        while r.live and r.stage != stage and r.stage != "answer":
            r.go(lie(r) if lie else r.sums)
        return r.live and r.stage == stage

    def mine(r): return r.d.all[SIZE].nonces[r.n]

    def say(r, above):
        """Reports on the tests of a level that give these verdicts, and a guard that passes."""
        sign = lambda cell, bit, a: 1 if (cell >> bit & 1) == a else 3
        return [sign(x // U, 15, a) for x, a in zip(r.masked, above)] + [sign(x // G, 6, 0) for x in r.masked[len(above):]]

    def lead(r):
        """Reports that lead on to an answer."""
        if r.stage == "verdict":
            return [1]
        if r.stage == "coarse test":
            return [1 if r.masked[0] // (256 * U) >> 7 == 0 else 3]
        return r.say([int(i == 0) for i in r.mine()["tests"]]) if r.stage.startswith("tests") else r.sums

    def pattern(r): return [a for _, a in sorted((i, (x // U >> 15) == square(y)) for i, x, y in zip(r.mine()["tests"], r.masked, r.sums))]

    def strip(r, seed):
        """The number of party 0, from the responses and a guess at its seed."""
        net, d, lock = r.d.net, r.d, lambda p, x: draws(1, "lock", r.d.id, p, r.n, x)[0]
        return (sum(o["response"] for o in r.out[:SIZE]) - sum(net.secret[d.id, r.n, p] + lock(p, net.seeds[d.id, r.n, p]) for p in (1, 2)) - lock(0, seed)) % P

    # the judge
    def held(r, i): return [r.d.net.bare[r.d.id, r.n, r.round - 1, p][i] for p in range(SIZE + 1)]
    def false(r): return any(any(add(e)) for e in zip(*r.held(1)))
    def shows(r, j=0): return r.live and r.false() and r.sums[j] == add(r.held(0))[j]
    def bit(r): return sum(r.d.net.bit[r.d.id, r.n, p] for p in range(SIZE + 1)) % P
    def opened(r): return r.live and r.stage == "answer" and r.strip(r.sums[:3]) == r.d.net.secret[r.d.id, r.n, 0]
    def end(r): return r.d.net.ends.get((r.d.id, r.n, 0))

    def passes(r, room):
        """The point lies under the weight of the challenge that the parties hold, up to room units."""
        (S, W, u), k = r.d.kits.line(r.d.row, r.n), r.d.all[0].nonces[r.n]["k"]
        return S[k - 1] - 2.2 * UNIT < u < S[k - 1] + W[k] * (1 if room > 0 else 0.995) + room * UNIT

    def refused(r): return r.stage == "answer" and r.live and not r.passes(1.2)

    def astray(r):
        """The point lies outside the interval of the challenge that the parties hold."""
        (S, _, u), k, row = r.d.kits.line(r.d.row, r.n), r.d.all[0].nonces[r.n]["k"], r.d.row
        return not S[k - 1] - 2.2 * UNIT < u <= S[k] + 538 * UNIT * (k == row.K and row.first == "coarse")


def runs(net, task, count, **k):
    d = Desk(net, task, count, **k)
    return (Run(d, n) for n in range(count)) if d.ready else ()


def going(net, task, stage, count=12):
    return next(r for r in runs(net, task, count) if r.until(stage))


# ---- lists and tasks
def disorder(task, listed=None):
    """A true run shows verdicts that no part of the line gives."""
    return lambda net: any(r.until("tests front") and r.pattern() != sorted(r.pattern(), reverse=True) for r in runs(net, task, 12, listed=listed))


def past_high(net):
    """On a line near 1.25 R of the narrow circle, a true run shows verdicts out of order beside a guard that passes."""
    return any(r.until("tests 0") and r.pattern() != sorted(r.pattern(), reverse=True) and (r.masked[-1] // G >> 6 & 1) != square(r.sums[-1])
               for r in runs(net, (2, 20, "narrow", "coarse", (16,), True, True, "follows"), 24))


def stray(task, count=40, lie=None, ties=None, **k):
    """A response opens whose point does not lie under the weight of its challenge."""
    return lambda net: any(r.until("answer", lie) and r.opened() and r.refused() for r in runs(net, task, count, lie=ties, **k))


def at_the_top(net):
    for r in runs(net, (3, 2000, "narrow", "coarse", (), False, False, "none"), 12):
        r.d.plant(r.n, 2**15 - 1 - r.d.kits.clear[r.n]["u"] // UNIT + SIZE - 1)
        if r.until("masked 0"):
            return True
    return False


def past_the_cap(net): return any(r.until("answer") for r in runs(net, ONE, 6, cap=11))


# ---- masked copies
def shifted_beta(d):
    at, out = 4 * len(steps_of(d.all[SIZE].k)), list(d.ties)
    for z in d.all[SIZE].k["searches"]:
        at += 2 * len(z["release"]["masks"])
        out[at:at + len(z["release"]["betas"])] = [(x + 1) % P for x in out[at:at + len(z["release"]["betas"])]]
        at += len(z["release"]["betas"])
    return out


def mask_bits(net):
    """A shift in one copy of Delta t for each search. A seed then opens only if bits 1 to 3 of this mask are zero. The play asks for three releases."""
    lie = lambda d: [(x + (i < 28 * 160 and i % 28 == 0)) % P for i, x in enumerate(d.ties)]
    seen = [r.d.kits.total["searches"][r.n]["levels"][0]["steps"][0]["bits"][1:4] for r in runs(net, ONE, 160, lie=lie)
            if r.until("first 0") and r.masked[0] // U % 256 != 255 and r.until("answer") and r.opened()]
    return len(seen) >= 3 and not any(map(any, seen))


def two_multipliers(net):
    """Reports with the digit 255 open 3 t at two steps."""
    r = going(net, ONE, "masked 0")
    r.go([255 * U + 1] * len(r.sums))
    at, inv = 28 * r.n, pow((r.sums[0] - r.sums[1]) * pow(3, -1, P), -1, P)
    return r.d.is_delta([(r.d.ties[at + 2 * c] - r.d.ties[at + 4 + 2 * c]) * inv for c in (0, 1)])


def extended(net):
    d = Desk(net, ONE, 1)
    at = 4 * len(steps_of(d.all[SIZE].k)) + 1
    return d.is_delta([d.ties[at + 8] - d.ties[at], d.ties[at + 10] - d.ties[at]])


def copies(d, n):
    """The sums of the copies in the release of search n: pairs by point, then those of the bit."""
    z = d.kits.total["searches"][0]["release"]
    size = 2 * len(z["masks"]) + len(z["betas"])
    at = 4 * len(steps_of(d.kits.total)) + n * size
    return d.ties[at:at + 2 * len(z["masks"])], d.ties[at + 2 * len(z["masks"]):at + size]


def extended_mask(net):
    r = going(net, ONE, "last")
    pairs = copies(r.d, r.n)[0]      # the first vector vanishes at the point 7
    return r.d.is_delta(xmul([(r.sums[5 + c] + pairs[8 + 2 * c] - pairs[12]) % P for c in (0, 1)], xinv([r.sums[0], 0])))


def verdicts(learn):
    """The coordinator shifts the exact test by a third of a mean weight and reads its verdict off the last test. With learn it first reads one bit off a true answer."""
    def play(net):
        right, known = [], None if learn else (0, 0)
        for r in runs(net, ONE, 40):
            if r.until("exact"):
                d, shift = r.d, 0 if known is None else -4 * ((P - 1) // (8 * r.d.row.R)) // 3
                w, cell = add([net.cell[d.id, r.n, p] for p in range(SIZE + 1)])
                h = (r.sums[0] + shift) % P
                assert r.go([h]) and r.until("last")
                flip = (h // E >> 48) == square(r.sums[0])
                if known is None:
                    known = (copies(d, r.n)[1][0], flip ^ (r.until("answer") and r.opened()))
                else:
                    beta = (known[1] + copies(d, r.n)[1][0] - known[0]) % P if learn else 0
                    right.append((1 - beta if flip else beta) == ((4 * w - 4 * UNIT * cell - d.kits.total["searches"][r.n]["fraction"][0] + shift) % P < P // 2))
        assert len(right) >= 16
        return all(right)
    return play


def blank(net):
    """Beside zero shares, the party takes a pool just if the secret bit of its last test is 1."""
    return all(bool(d.ready) == d.kits.total["searches"][0]["beta"][0] for d in (Desk(net, ONE, 1, shift=None) for _ in range(20)))


# ---- the line and its tests
def clipped(net):
    """The point lies 100 units under the last boundary, and the nonce ends high."""
    for r in runs(net, ONE, 12):
        S, _, u = r.d.kits.line(r.d.row, r.n)
        r.d.plant(r.n, (S[-1] - u) // UNIT - 100)
        if not r.until("masked 0") and r.end() == "high":
            return True
    return False


def planted(net, low, high, cells):
    """20 nonces whose weight lies between these shares of its cell, with the point so many cells under this cell. It gives those that pass."""
    seen = []
    while len(seen) < 20:
        net.engine.clear(), net.bare.clear()
        trial = copy.deepcopy(d := Desk(net, ONE, 1))      # the judge runs a copy, to learn the cell
        if Run(trial, 0).until("exact"):
            w, cell = add([trial.net.cell[d.id, 0, p] for p in range(SIZE + 1)])
            if low <= w % UNIT / UNIT < high:
                d.plant(0, w // UNIT - cell - cells)
                seen.append((r := Run(d, 0)).until("answer") and r.opened())
    return sum(seen)


def lie(task, at, change, stage, j=0):
    """One false report, and then the covered value j of the stage."""
    def play(net):
        r = going(net, task, at)
        assert r.go(change(r.sums)) and r.until(stage)
        return r.shows(j)
    return play


def false_verdict(task, at):
    """The first verdict of the last level is turned on each nonce that reaches it. The search then ends at a false challenge, and the masked score shows."""
    def play(net):
        seen = [r.shows() for r in runs(net, task, 16) if r.until(at) and r.go(times(r.sums)) and r.until("exp", Run.lead) and r.astray()]
        assert seen
        return any(seen)
    return play


def kernel(rows):
    n = len(rows)
    for i in range(n):
        rows[i] = [x * pow(rows[i][i], -1, P) % P for x in rows[i]]
        rows[:] = [row if j == i else [(x - row[i] * y) % P for x, y in zip(row, rows[i])] for j, row in enumerate(rows)]
    return [-row[n] % P for row in rows] + [1]


def cancelled(r, label):
    """Five errors on the values of this round that cancel under weights from the content."""
    at = len(r.mine()["errors"])
    w = weights(label, r.mine()["content"], at + 5)[at:]
    return [(a + b) % P for a, b in zip(r.sums, kernel([[x[c] for x in w] for c in range(4)]) + [0] * len(r.sums))]


def early(task, stage):
    def play(net):
        r = going(net, task, "scores")
        assert r.go(cancelled(r, "weights")) and r.until(stage)
        return r.shows()
    return play


def difference(net):
    r = going(net, MERGED, "masked front")
    assert r.go(plus(r.sums)) and r.until("tests front")
    bare = add(r.held(0))
    return r.false() and (r.sums[0] - r.sums[1] - bare[0] + bare[1]) % P == 0


def travel_keys(net):
    r = going(net, MERGED, "first front")
    assert r.go(plus(plus(r.sums, 0, 5), 1, 5))
    bare = add(r.held(0))
    return r.false() and (r.sums[0] - r.sums[1] - bare[0] + bare[1]) % P == 0


def one_mask(net):
    r = going(net, MERGED, "first front")
    return r.d.is_delta(xmul([(r.sums[4 + c] - r.sums[6 + c]) % P for c in (0, 1)], xinv([(r.sums[0] - r.sums[1]) % P, 0])))


def seeds(task, at, change, count=16, reach=True, astray=False):
    """One false round on each nonce that reaches the stage, then reports that lead on. A response opens on a false nonce, and with astray at a false challenge."""
    def play(net):
        answers = 0
        for r in runs(net, task, count):
            if r.until(at) and r.go(change(r)) and r.false():
                answers += r.until("answer", Run.lead if r.n % 2 else None)
                if r.opened() and (not astray or r.astray() and r.refused()):
                    return True
        assert answers or not reach
        return False
    return play


# ---- the last step
flipped = lambda r: times(r.sums) if r.stage == "last" else r.sums


def refusals(net, task, count=30):
    out = [r for r in runs(net, task, count) if r.until("answer") and r.refused()]
    assert out
    return out


def relation(net):
    """On one point less, a vector that cancels the columns 7 and 8 gives the seed of party 0 from the seeds of the cheaters."""
    a = kernel([[pow(j, p, P) for p in range(SIZE)] for j in (7, 8)])
    for r in refusals(net, ONE):
        seed = [(r.sums[i] + sum(a[p] * (r.sums[3 * p + i] - net.seeds[r.d.id, r.n, p][i]) for p in (1, 2)) * pow(a[0], -1, P)) % P for i in range(3)]
        if r.strip(seed) == net.secret[r.d.id, r.n, 0]:
            return True
    return False


def star(net):
    r = going(net, ONE, "first 0")
    y, o = r.sums[0], r.sums[8:10]
    assert r.until("last", lambda r: r.lead())
    return r.d.is_delta(xmul([(a - b) % P for a, b in zip(r.sums[5:7], o)], xinv([(r.sums[0] - y) % P, 0])))


def late_bytes(task):
    """After a refused answer the adversary reads the memory of party 0."""
    def play(net):
        left = [(r, r.d.all[0].nonces[r.n]["bytes"]) for r in refusals(net, task)]
        return any(b and r.strip(draws(3, "seed", r.d.id, 0, r.n, b)) == net.secret[r.d.id, r.n, 0] for r, b in left)
    return play


def late_search(net):
    for r in refusals(net, ONE):
        me, z, view = r.d.all[0], r.d.all[0].k["searches"][r.n], r.mine()["view"]
        if z:
            pads = me.padded([0] * 3 * SIZE, r.n, r.round - 1, view)      # both pair keys are the cheaters'
            for flip in (False, True):
                cover = me.fold(z["release"], r.report[0], r.report[1:], flip)
                if r.strip([(a - b - c) % P for a, b, c in zip(r.out[0]["values"][:3], pads, cover)]) == net.secret[r.d.id, r.n, 0]:
                    return True
    return False


def late_front(net):
    read = lambda r, f: sum(f(p.k["fronts"][r.n])[0] for p in r.d.all) % P
    return any(r.d.all[0].k["fronts"][r.n] and read(r, lambda f: f["point"]) == r.d.kits.clear[r.n]["u"] and read(r, lambda f: f["x"][0]) == r.d.kits.clear[r.n]["x"][0] % P for r in refusals(net, ONE))


# ---- honest runs, and random lies
ENDS = {}


def honest(task, h, ends):
    def play(net):
        d, fine = Desk(net, task, 12, honest=h, shift=ends, ends=ends), True
        for first in range(0, 12, 3):
            group = [Run(d, first + i) for i in range(3)]
            while live := [r for r in group if r.live and r.stage != "answer"]:
                for r in live:
                    r.go(r.sums)
            for r in group:
                (S, _, u), k, end = d.kits.line(d.row, r.n), d.all[0].nonces[r.n]["k"], r.end()
                fine &= k is None or S[k - 1] - 2.1 * UNIT < u <= S[k] + (538 * UNIT if k == d.row.K and d.row.first == "coarse" else 0)
                fine &= end in (None, "high", "low", "failed") and (end != "high" or u > S[-1] - 2.1 * UNIT * (d.row.first != "coarse"))
                if r.live:
                    z = sum(o["response"] for o in r.out[:SIZE]) - sum(draws(1, "lock", d.id, p, r.n, r.sums[3 * p:3 * p + 3])[0] + net.secret[d.id, r.n, p] for p in range(SIZE))
                    fine &= (z % P == 0) == (r.bit() == 1) and (r.passes(1.2) if r.bit() else not r.passes(-3.2))
                    end = "signed" if r.bit() else "refused"
                ENDS[end] = ENDS.get(end, 0) + 1
        return fine
    return play


def walks(task, seed):
    """A coordinator that lies at random. It counts answers on false nonces, and responses that open there or on a refused point."""
    net, seen = make(seed, ()), [0, 0]
    for r in runs(net, task, 12):
        wrong = False
        while r.live and r.stage != "answer":
            report = r.lead() if wrong else r.sums
            if report and net.rng.random() < 0.08:
                report = times(report, int(net.rng.integers(len(report))), int(net.rng.choice([3, 4])))
            wrong, last = wrong or report != r.sums, r.stage in ("checks", "last")
            r.go(report)
        seen = [seen[0] + (r.live and wrong), seen[1] + (r.opened() and (r.refused() or r.false()))]
    return seen


four = lambda s: times(s, 0, 4)
TABLE = [
    ("merged on the wide circle", "a merged level on the narrow circle shows verdicts out of order", [disorder((2, 16, "narrow") + MERGED[3:])]),
    ("the tail fits the circle", "a long line on the wide circle shows verdicts out of order", [disorder((2, 10) + MERGED[2:])]),
    ("radices from two", "a first level with no test skips the guard: a stray response on a long line", [stray(LONG[:4] + ((1, 2, 8),) + LONG[5:], 60)]),
    ("the task is formed", "the coordinator names a merged level, or a short line with a stray response", [disorder((2, 10) + MERGED[2:], LONG), stray((2, 5) + NONE[2:], listed=LONG)]),
    ("ten masks a front", "a pool past the cap answers", [past_the_cap]),
    ("copies open before the final check", "a shifted copy of beta opens a refused response, and one of Delta t shows bits of a mask", [stray(ONE, ties=shifted_beta), mask_bits]),
    ("a mask of its own for each copy of a MAC", "Delta from two multipliers", [two_multipliers]),
    ("a mask of its own for each extended key", "Delta from the session", [extended]),
    ("a mask of its own for each extended mask", "Delta from the last travel, with no lie", [extended_mask]),
    ("a mask of its own for each copy of the bit", "the last test shows the verdicts of shifted exact tests", [verdicts(True)]),
    ("the keys meet the bit of their search", "a refused response opens with no lie", [stray(ONE)]),
    ("no list of blank kits reads the bit", "the take of a pool shows the bit, 20 times of 20", [blank]),
    ("the gap", "a point under the last boundary ends high", [clipped]),
    ("the narrow circle keeps its guard", "a stray response on a long line", [stray(LONG, 60)]),
    ("high ends the nonce", "past a coarse high, a true run shows verdicts out of order beside a guard that passes", [past_high]),
    ("the fraction fills a unit", "all points in the cell of the weight pass", [lambda net: planted(net, 0.5, 0.75, 0) == 20]),
    ("the factor of the circle", "points a whole cell under the weight are refused", [lambda net: planted(net, 0.01, 0.5, 1) < 18]),
    ("cover", "a verdict shows after a false report", [lie(MERGED, "masked front", plus, "tests front", 1), lie(ONE, "squares", plus, "coarse test")]),
    ("travel", "a verdict shows after a false last report", [lie(MERGED, "first front", four, "tests front"), lie(NONE, "coarse", plus, "coarse test")]),
    ("keys of its own for each value", "a difference of two tests of a merged level shows", [difference]),
    ("keys of its own for each travel", "the same", [travel_keys]),
    ("a mask of its own for each travel", "Delta from a merged level, with no lie", [one_mask]),
    ("late weights", "errors cancel under early weights", [early(MERGED, "tests front"), early(ONE, "coarse test")]),
    ("the cover of step 11", "the masked score shows after a false verdict", [false_verdict(MERGED, "tests 0"), false_verdict(NONE, "tests 2")]),
    ("the cover of step 11, the last check reads the whole list", "a response opens after a false verdict", [seeds(ONE, "tests 0", lambda r: r.say([1, 1, 0, 0, 0, 0, 0, 1]), astray=True)]),
    ("late weights of the last check", "a response opens after errors that cancel", [seeds(ONE, "leaves", lambda r: cancelled(r, "release"))]),
    ("the vector holds the last travel", "a false last test opens a refused response", [stray(ONE, lie=flipped), stray(CHAIN, lie=flipped)]),
    ("the vector holds b - 1", "a refused response opens with no lie", [stray(ONE), stray(CHAIN)]),
    ("b is read as a shared bit", "the same", [stray(ONE), stray(CHAIN)]),
    ("the last multiplier holds the top bit", "the same", [stray(ONE), stray(NONE)]),
    ("the last multiplier holds a secret bit", "the last test shows the verdicts of shifted exact tests", [verdicts(False)]),
    ("the last check holds b - 1", "a refused response opens with no verdict and no lie", [stray(NONE), stray(FORMS[5])]),
    ("six points more than signers", "a refused response opens from the seeds of the cheaters", [relation]),
    ("any T columns are independent", "with the nodes 0 to T - 1 on the rows, a refused response opens with no lie", [stray(ONE)]),
    ("the last travel has a mask of its own", "Delta from two travels", [star]),
    ("the seed goes with its bytes", "a late read opens a refused response", [late_bytes(ONE), late_bytes(NONE)]),
    ("a spent search is wiped", "the same", [late_search]),
    ("the front is wiped", "a late read gives the point and a score of a refused nonce", [late_front]),
]
IDLE = [
    ("merged is not last", "the bar on a merged last level (the first challenge then has no offset)", [stray((3, 20, "wide", "merged", (8,), True, True, "follows"))]),
    ("radices cover the line", "the product of the radices", [stray((3, 20, "wide", "coarse", (2, 2), True, True, "follows"))]),
    ("the point has 14 bits", "the point of 14 bits", [stray(ONE), stray(MERGED)]),
    ("least line", "the least length of a line under a coarse test", [at_the_top]),
    ("verdicts in order", "the refusal of verdicts out of order", [seeds(MERGED, "tests front", lambda r: r.say([0, 1, 0, 0]), reach=False)]),
    ("the last check reads the whole list", "the whole list alone (the cover of step 11 hides the masked score)", [seeds(ONE, "tests 0", lambda r: r.say([1, 1, 0, 0, 0, 0, 0, 1]))]),
    ("the last test is not zero", "the refusal of a zero last test", [stray(ONE, lie=lambda r: [0] + r.sums[1:] if r.stage == "last" else r.sums)]),
]


def counts():
    """On the fullest pools that a party accepts: the lists of mass P^-2 that the test on blank kits reads, for each nonce."""
    top, forms, F = 0, 0, 1012
    for n, first, wide, tree in product(range(1, 8), ("fine", "coarse", "merged"), (0, 1), (0, 1)):
        for rad in [()] + [r for m in (1, 2, 3) for r in product(range(2, 17), repeat=m) if prod(r) >= 1 << n]:
            if first == "merged" and not (wide and len(rad) > 1) or wide and n > 4:
                continue
            front, d = rad[0] if first == "merged" else 1, sum(b - 1 for b in rad[first == "merged":]) if rad else n
            for e in (1, F // 4, F):
                if (s := min(F, ((10 - front) * F - e) // (d + 3 - wide))) >= 1:
                    forms += 1
                    top = max(top, (1 << n) + (4 if first == "coarse" else 2 * front) + (s * (2 * (1 - wide) + (15 if tree else 7) + 1 + 2 * d + 2 * bool(rad)) + 2 * e * (not rad)) / F)
    bound = log2((top * 2**68 + 2**64) / P**2)
    built = max(128 + 4 + (19 + 2 * d) * min(1, 9 / (d + 3)) for d in range(13, 22))
    check("lists of the test on blank kits, on %d pools: at most %.1f a nonce, 2^%.2f in all; control, the fast form gives the printed 157.4: %.1f; planted, 170 give 2^%.2f"
          % (forms, top, bound, built, log2(170 * 2**68 / P**2)), top < 161 and bound < -68.6 and 157.2 < built < 157.4 and log2(170 * 2**68 / P**2) > -68.6)


if __name__ == "__main__":
    controls(check, TABLE, IDLE, [honest(task, h, e) for task in FORMS for h, e in ((1, 1), (2, 0))], make)
    check("ends of honest nonces: " + ", ".join("%s %d" % x for x in sorted(ENDS.items())), min(ENDS[x] for x in ("signed", "refused", "high")) > 20)
    seen = [sum(x) for x in zip(*(walks(task, seed) for task in FORMS for seed in range(3)))]
    check("random lies: %d answers after a false report, %d responses open on a false nonce or a refused point" % tuple(seen), seen[0] > 40 and seen[1] == 0)
    counts()
    print("%d of %d checks hold" % (sum(good), len(good)))
    sys.exit(0 if all(good) else 1)
