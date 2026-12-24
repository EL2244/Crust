"""What copied signers and old keys show in Serac and Nunatak on cores (security/randomness-seeds.md).

Run:  python3 randomness-cores-copy.py   (about four minutes)

Parts 1 to 3 count sets. Parts 1, 2 and 4 also play on a drawn key, and a key counts as found if it equals the true one and signs for the
stock verifier. Part 1 plays the messages of a stage, on ideal cores and pads, and leaves out the window, which a false reply can meet.
Part 2 takes the numbers of dealers, the sums that open and the notes of the link as ideal values. Part 4 takes the masks of kits as shown,
and part 5 prices releases whose noise is partly known. Each part has a control.
"""
import sys
from itertools import combinations
from math import ceil, comb, exp, log2, pi

import numpy as np
from numba import njit
from scipy.optimize import Bounds, LinearConstraint, milp

from _mldsa65 import Key, apply, centre, challenge, conjugate, forges, intt, lagrange, message_hash, mul, sample_in_ball, shake256, zmul

q, good = 8380417, []


def blocks(x, n, f):
    """The numbers of the blocks that the f + 1 parties x open alone, over all sets of 2f + 1 signers among n."""
    x = sorted(x); low, high = x[0], n - 1 - x[-1]
    return {u for u in range(f + 1) if u <= low and f - u <= high} | {a + 1 + f for a in range(f) if x[a + 1] - x[a] > f}


def by_hand(x, n, f):
    out = set()
    for rest in combinations(sorted(set(range(n)) - set(x)), f):
        s = sorted(set(x) | set(rest))
        out |= {b for b in range(2 * f + 1) if {s[(b + i) % len(s)] for i in range(f + 1)} == set(x)}
    return out


def places(bs, t, stages):
    """For each polynomial of s2, the places that these blocks hold."""
    n, out = 1536 // stages, [0] * 6
    for s in range(stages):
        for b in bs:
            for l in range(s * n + b * n // t, s * n + (b + 1) * n // t): out[l // 256] += 1
    return out


def shapes(n, f):
    """All values of blocks, from the holders below and above the f + 1 parties and the long gaps between them, each with one set of parties."""
    out = {}
    for low in range(n - f):
        for high in range(n - f - low):
            inner, ends = n - f - 1 - low - high, {u for u in range(f + 1) if u <= low and f - u <= high}
            for size in range(min(f, inner // f) + 1):
                for g in combinations(range(f), size) if size or inner <= f * (f - 1) else ():
                    gaps = [f * (a in g) + (inner - f * size) * (a == g[0]) if g else min(f - 1, max(0, inner - a * (f - 1))) for a in range(f)]
                    out[frozenset(ends | {a + 1 + f for a in g})] = list(low + np.cumsum([0] + [x + 1 for x in gaps]))
    assert all(blocks(x, n, f) == shape for shape, x in out.items())
    return out


def plan(bs, t, stages, whole):
    """The fewest replayed attempts, as a count for each block. An attempt keeps its signer set, so a replay opens one block of each stage.
    A copy that holds this many ready attempts replays them all in one resumption.
    With t known a place is one equation on s1, and a polynomial of s2 gives 256 at most. With whole, five polynomials give 256 each."""
    bs, k = sorted(bs), len(bs)
    per = np.array([places([b], t, stages) for b in bs]).T
    rule = LinearConstraint(np.block([[per, -256 * np.eye(6)], [np.zeros((1, k)), np.ones((1, 6))]]), [0] * 6 + [5])
    r = np.rint(milp([1] * k + [0] * 6, constraints=rule, integrality=[1] * k + [whole] * 6, bounds=Bounds(0, [np.inf] * k + [1] * 6)).x[:k]).astype(int)
    assert np.minimum(256, per @ r).sum() >= 1280
    return {b: int(x) for b, x in zip(bs, r) if x}


@njit
def big_rank(A, y):
    """Brings A to echelon form modulo q, with the column y beside it."""
    r = 0
    for c in range(A.shape[1]):
        p = r
        while p < A.shape[0] and A[p, c] == 0: p += 1
        if p == A.shape[0]: continue
        for k in range(A.shape[1]): A[r, k], A[p, k] = A[p, k], A[r, k]
        y[r], y[p] = y[p], y[r]
        for i in range(r + 1, A.shape[0]):
            a, b = A[r, c], A[i, c]
            for k in range(c, A.shape[1]): A[i, k] = (A[i, k] * a - A[r, k] * b) % q
            y[i] = (y[i] * a - y[r] * b) % q
        r += 1
        if r == A.shape[0]: break
    return r


@njit
def big_solve(A):
    """The rank of all columns but the last, and the solution if it exists and is unique (else an empty vector). It works on A in place."""
    n = A.shape[1] - 1
    r = big_rank(A[:, :n], A[:, n])
    if r < n or A[n:, n].any(): return r, np.zeros(0, np.int64)
    x = np.zeros(n, np.int64)
    for i in range(n - 1, -1, -1):
        v, a, e = (A[i, n] - (A[i, i + 1:n] * x[i + 1:] % q).sum()) % q, A[i, i], q - 2
        while e:
            if e & 1: v = v * a % q
            a, e = a * a % q, e >> 1
        x[i] = v
    return r, x


times = lambda p: np.array([np.concatenate([-p[len(p) - j:], p[:len(p) - j]]) for j in range(len(p))]).T
rows_of = lambda key: [np.hstack([times(intt(a)) % q for a in row]).astype(float) for row in key.A]     # A on the coefficients of s1
stream = lambda n, *label: np.random.default_rng(list(shake256(repr(label).encode(), 32))).integers(0, q, n)


def found(key, system, rng):
    r, x = big_solve(system)
    s1 = centre(x[:1280]).reshape(5, 256) if len(x) else None
    return r, s1 is not None and bool((s1 == key.s1).all()) and forges(key.pk, s1, rng)


def replays(x, runs, n, stages, case="copy", rng=np.random.default_rng(2)):
    """Party x[0] is copied with its ready attempts, and the others of x cheat. Each run is told another top, so it takes another challenge.
    Cases: copy (one attempt for each block), many (one attempt for each replay), good (x[-1] is honest and answers once), fresh (no copy)."""
    f, key = len(x) - 1, Key(rng)
    t, A, mu, m = 2 * f + 1, rows_of(key), message_hash(key.pk, b"approved"), 1536 // stages
    share = lambda v: (lambda c: {j: (v + sum(ck * pow(int(j) + 1, k + 1, q) % q for k, ck in enumerate(c))) % q for j in x})(rng.integers(0, q, (f, 6, 256)))
    s2, pairs, weight = share(key.s2), {p: rng.bytes(32) for p in combinations(x, 2)}, dict(zip(x, lagrange([int(j) + 1 for j in x], 0)))

    def send(j, core, at, c, view):      # a signer's message for one block number, over all stages
        pad = sum((1 if j < l else -1) * stream(len(at), pairs[min(j, l), max(j, l)], view) for l in x if l != j)
        return (weight[j] * ((core[j] - 16 * mul(c, s2[j])).ravel()[at] % q) + pad) % q

    def run(core, at, old=None):
        while True:
            view, c = challenge(mu, rng.integers(0, 16, (6, 256)))
            if (zmul(c, conjugate(c))[1:128]**2).sum() <= 1700: break
        sent = {j: send(j, core, at, c, view) for j in x}
        if case == "good" and old: sent[x[-1]] = old[x[-1]]
        return c, sent
    system = []
    for b, r in runs.items():
        rest = [j for j in range(x[0])][:b] + [j for j in range(x[-1] + 1, n)][:f - b] if b <= f else list(range(x[b - f - 1] + 1, x[b - f]))[:f]
        signers = sorted(list(x) + rest)
        assert len(signers) == t and {signers[(b + i) % t] for i in range(f + 1)} == set(x)
        at = np.array([l for s in range(stages) for l in range(s * m + b * m // t, s * m + (b + 1) * m // t)])
        for k in range(r):
            if k == 0 or case == "many":
                core = share(rng.integers(0, q, (6, 256)))
                c0, first = run(core, at)
            c, second = run(share(rng.integers(0, q, (6, 256))) if case == "fresh" else core, at, first)
            d, shown = times(c - c0).astype(float), (sum(first.values()) - sum(second.values())) * pow(16, -1, q) % q      # (c - c0) s2
            left = np.vstack([d[at[at // 256 == i] % 256] @ A[i] for i in range(6)]).astype(np.int64) % q
            system.append(np.hstack([left, ((mul(c - c0, key.t).ravel()[at] - shown) % q)[:, None]]))
    system = np.vstack(system)
    return len(system), *found(key, system, rng)


print("1. Serac, second kind: polynomials of s2 that one copied signer opens beside f corrupt ones, with the replayed attempts for")
print("   1,280 equations on s1, and for five whole polynomials")
good.append(all(blocks(x, n, f) == by_hand(x, n, f) for n, f in ((3, 1), (4, 1), (7, 2), (10, 3)) for x in combinations(range(n), f + 1)))
good[-1] &= all(set(shapes(n, f)) == {frozenset(blocks(x, n, f)) for x in combinations(range(n), f + 1)} for n, f in ((4, 1), (7, 2), (10, 3), (13, 4), (16, 5), (19, 6)))
print("   control: the rule for blocks meets a search over all signer sets, and the shapes meet all sets up to 19 holders:", good[-1])
best = {}
for n, f in ((3, 1), (5, 2), (17, 8), (25, 12), (4, 1), (7, 2), (10, 3), (13, 4), (25, 8)):
    row, t, sets = [], 2 * f + 1, shapes(n, f)
    for stages in (1, 2, 3):
        all_ = {x: sorted(places(x, t, stages), reverse=True) for x in sorted(sets, key=sorted)}
        most = max(sum(p > 0 for p in v) for v in all_.values())
        if most > 4:
            (few, x), (five, _) = (min(((plan(x, t, stages, w), x) for x, v in all_.items() if v[4]), key=lambda r: sum(r[0].values())) for w in (0, 1))
            best[t, n, stages] = sets[x], few
        row.append("%d" % most + (" (%d, %d)" % (sum(few.values()), sum(five.values())) if most > 4 else ""))
    print("   %d of %d, one, two and three stages: %s" % (t, n, "; ".join(row)))
for t, n, stages in ((3, 3, 3), (5, 5, 3), (5, 7, 3), (25, 25, 3), (17, 25, 3), (5, 7, 2), (7, 10, 2), (17, 25, 2)):
    x, few = best[t, n, stages]
    rows, r, got = replays(x, few, n, stages)
    good.append(got)
    print("   %d of %d, %d stages, %d replays on %d of the signer sets: %d equations of rank %d, key and forgery: %s" % (t, n, stages, sum(few.values()), len(few), rows, r, got))
cases = [replays(*best[5, 5, 3], 5, 3, case)[2] for case in ("many", "good", "fresh")]
four = replays([1, 2, 3], {1: 9}, 5, 2)
good.append(cases == [True, False, False] and four[0] >= 1280 > four[1])
print("   5 of 5, 3 stages, five attempts that are each replayed once: %s; controls, one good opener: %s, fresh attempts: %s" % tuple(cases))
print("   control, 5 of 5 in two stages: %d equations on four polynomials have the rank %d" % four[:2])

CHAINS = {4: (9, "1 2|4 5|7 8", "10 6 11|9 3 -10|0 -9 11"), 6: (13, "4 5|6 7|8 9|10 11|12 16|3 13", "14 15 17|2 17 18|1 13 15 -16|0 14 -10 18"),
          8: (17, "0 1|2 3|5 6 7|8 9|14 15 16|20 13|12 22|17 -10", "10 11 21 23|4 19 -20 21|18 23 24|19 22 -24")}


def rank(rows):
    rows, r = [list(v) for v in rows], 0
    for c in range(len(rows[0])):
        p = next((i for i in range(r, len(rows)) if rows[i][c] % q), None)
        if p is None: continue
        rows[r], rows[p] = rows[p], rows[r]
        for i in range(r + 1, len(rows)): rows[i] = [(u * rows[r][c] - v * rows[i][c]) % q for u, v in zip(rows[i], rows[r])]
        r += 1
    return r


def fixed(e, x):
    """The sum of lines that reads only the dealers in x, as signed minors of the other columns."""
    k, rest = len(e), np.array([[v[j] for j in range(len(v)) if j not in x] for v in e])
    minors = lambda at: [round((-1) ** i * np.linalg.det(np.delete(rest[:, at], i, 0))) for i in range(k)]
    a = next(m for at in combinations(range(rest.shape[1]), k - 1) for m in [np.array(minors(list(at)))] if m.any())
    assert not (a @ rest).any()
    return a


def openings(a, n, parts="nonce, blocks", most=5, rng=np.random.default_rng(5)):
    """The fewest openings after which the sum a of lines gives s1, by rank modulo q at degree n, or None. An opening shows this sum
    on c s1 in each group of the nonce, and on c s2 = c (t - A s1) in each group of three blocks."""
    A, rows = [np.hstack([times(rng.integers(0, q, n)) for _ in range(5)]).astype(float) for _ in range(6)], []

    def sums(item):
        g = ceil(len(item) / len(a))
        whole = np.arange(min(g, len(item) - g * np.flatnonzero(a)[-1]))      # a group may lack its last line
        return sum(x * item[l * g + whole] for l, x in enumerate(a) if x) % q
    for o in range(1, most + 1):
        c = times(rng.permutation(np.concatenate([rng.choice([-1, 1], 49 * n // 256), np.zeros(n - 49 * n // 256, np.int64)])))
        rows += [sums(np.kron(np.eye(5, dtype=np.int64), c))]
        rows += [sums(np.vstack([c @ A[2 * s], c @ A[2 * s + 1]]).astype(np.int64)) for s in range(3) if "blocks" in parts]
        if sum(map(len, rows)) >= 5 * n and big_rank(np.vstack(rows), np.zeros(sum(map(len, rows)), np.int64)) == 5 * n: return o


def whole_groups(a, n):
    """The groups of an item of n places, and those that hold each line of the sum a."""
    g = ceil(n / len(a))
    return g, min(g, n - g * int(np.flatnonzero(a)[-1]))


def notes(e, x, o, resumed, case="copy", rng=np.random.default_rng(6)):
    """A batch of o attempts in three stages. Dealer x[0] is resumed on false coins of the link, the others of x cheat, and all o attempts open.
    Each number of the hit dealer is then an affine function of s1, and each note gives nine equations. In the case honest, x[-1] shows nothing."""
    e, key = np.array(e), Key(rng)
    a = fixed(e, x) if len(e) > 1 else np.array([1])
    A, b, numbers, base, slope, free = rows_of(key), a @ e, [], [], [], 0
    for _ in range(o):
        c = sample_in_ball(rng.bytes(48))
        C = times(c).astype(float)
        shift = [8 * np.kron(np.eye(5), C)] + [16 * (np.vstack([C @ A[2 * s], C @ A[2 * s + 1]]) % q) for s in range(3)]      # on s1, with s2 = t - A s1
        for n, true, public, on_s1 in zip((1280, 512, 512, 512), [8 * zmul(c, key.s1).ravel(), *-16 * zmul(c, key.s2).reshape(3, 512)],
                                          [0, *16 * mul(c, key.t).reshape(3, 512)], shift):
            g, whole = whole_groups(a, n)
            dealt = rng.integers(0, q, (e.shape[1], g))
            opened = ((e @ dealt).ravel()[:n] + true) % q
            numbers.append(dealt[x[0]])
            line = lambda v: sum(w * v[l * g:l * g + whole] for l, w in enumerate(a) if w) % q
            theirs = sum(b[j] * dealt[j, :whole] for j in x[1:len(x) - (case == "honest")])
            scale = pow(int(b[x[0]]), -1, q)
            base.append(np.concatenate([(line(opened + public) - theirs) % q * scale % q, np.zeros(g - whole, np.int64)]))
            slope.append((-line(on_s1.astype(np.int64)) * scale % q, g - whole))
            free += g - whole
    numbers, base, at, B = np.concatenate(numbers), np.concatenate(base), 0, []
    for rows, k in slope:      # a number in a group that lacks a line of the sum is one more unknown
        B += [np.hstack([rows, np.zeros((len(rows), free), np.int64)]), np.eye(k, 1280 + free, 1280 + at, dtype=np.int64)]
        at += k
    B, nu = np.vstack(B).astype(float), rng.integers(0, q, 9)
    weights = lambda reply: stream((9, len(numbers)), "coin", reply)
    note = lambda reply: ((weights(reply) * numbers % q).sum(1) - nu) % q
    d = np.vstack([weights(r) - weights(0) for r in range(1, resumed + 1)]) % q
    right = np.concatenate([note(r) - note(0) for r in range(1, resumed + 1)]) - (d * base % q).sum(1)
    left = (((d >> 12).astype(float) @ B).astype(np.int64) % q * 4096 + ((d & 4095).astype(float) @ B).astype(np.int64)) % q
    return found(key, np.hstack([left, right[:, None] % q]), rng)


print("2. Nunatak on cores with codes: sets of f + 1 dealers whose values fix a sum of lines. A resumption gives nine equations on the hit dealer's numbers.")
print("   Openings for each sum, by rank at degree 64 (None: not in five). Resumptions for all numbers of the dealer, and for s1 alone")
resume = lambda k, o: ceil(o * (ceil(1280 / k) + 3 * ceil(512 / k)) / 9)
short = lambda a, o, more=0: ceil((1280 + o * (more + sum(g - w for n in (1280, 512, 512, 512) for g, w in [whole_groups(a, n)]))) / 9)
ends, plays = [], [([[1] * 3], (0, 1, 2), 1, 143)]
for f, (d, inner, lines) in CHAINS.items():
    words = [[int(i == j) for j in range(d)] for i in range(d)]
    for part in (inner + "|" + lines).split("|"):
        words.append([sum((-1 if w[0] == "-" else 1) * words[abs(int(w))][j] for w in part.split()) for j in range(d)])
    e = words[-(lines.count("|") + 1):]
    drops = lambda size: [x for x in combinations(range(d), size) if rank([[v[j] for j in range(d) if j not in x] for v in e]) < len(e)]
    many, k = drops(f + 1), len(e)
    sums_ = sorted(((openings(a, 64), openings(a, 64, "nonce"), list(a), x) for x in many for a in [fixed(e, x)]), key=lambda r: r[0])
    ends += [sums_[0], sums_[-1]]
    helped = [r for r in sums_ if r[3][0] < f]      # the first dealer of the set is a helper, so one signer is good
    plays += [(e, x, o, short(a, o)) for o, _, a, x in (helped[0], helped[-1])]
    good.append(not drops(f) and len(many) > 0 and all(y is None or y > o for o, y, _, _ in sums_))
    span = lambda v: "%d to %d" % (min(v), max(v))
    print("   f = %d: %d sets, which hold %d of the %d dealers; openings %s, resumptions %s, and %s; controls, sets of f: %d, and nonces alone: %s" % (
        f, len(many), len(set().union(*many)), d, [o for o, _, _, _ in sums_], span([resume(k, o) for o, _, _, _ in sums_]),
        span([short(a, o) for o, _, a, _ in sums_]), len(drops(f)), [y for _, y, _, _ in sums_]))
    placed = [(frozenset(order[i] for i in x), frozenset(s), [order[i] for i in x if i < f]) for s in combinations(range(d), f + 1)
              for order in [[j for j in range(d) if j not in s] + list(s)] for x in many]      # the order lists the helpers and then the signers
    beside, helpers = {x for x, s, _ in placed if x != s}, {(x, j) for x, _, h in placed for j in h}
    print("          the choice of signers puts %.0f%% of all sets of f + 1 there beside a good signer, and %.0f%% with the hit party as a helper; control, no good signer: %.0f%%" % (
        100 * len(beside) / comb(d, f + 1), 100 * len(helpers) / comb(d, f + 1) / (f + 1), 100 * len({x for x, _, _ in placed}) / comb(d, f + 1)))
    print("          a hit signer in the exact form, whose note also reads 1,536 sums of its masks for each attempt: resumptions %s" % span([short(a, o, 1536) for o, _, a, _ in sums_]))
full, one = [openings(np.array(a), 256) for _, _, a, _ in ends], openings(np.array([1]), 256)
good.append(full == [o for o, _, _, _ in ends] and one == 1)
print("   at degree 256, the first and last sum of each row: %s; with leaders: %d opening, resumptions %d, and %d" % (full, one, resume(1, one), short([1], one)))
for e, x, o, resumed in plays:
    good.append(notes(e, x, o, resumed)[1])
    print("   f = %d, %s, %d of the attempts opened, %d resumptions: key and forgery: %s" % (len(x) - 1, "leaders" if len(e) == 1 else "dealers %s" % list(x), o, resumed, good[-1]))
fewer, honest = notes(*plays[0][:3], 142), notes(*plays[1], "honest")
good.append(fewer[0] < 1280 and not fewer[1] and not honest[1])
print("   controls, leaders with 142 resumptions: rank %d, key: %s; f = 4 with one more honest dealer in the set, key: %s" % (*fewer, honest[1]))


def least(n, f, place):
    """The fewest seeds that hold, for each set, its maker and one more holder. place gives the rank of the maker."""
    sets = []
    for u in combinations(range(n), f):
        held = [j for j in range(n) if j not in u]
        sets.append((held[place(u) % len(held)], set(held)))
    works = lambda d: all(m in d and len(held & d) > 1 for m, held in sets)
    return next(s for s in range(n + 1) if any(works(set(d)) for d in combinations(range(n), s)))


print("3. Lasting ML-KEM seeds that give all seeds of a set-up from its record, with no store")
for n, f in ((3, 1), (5, 2), (7, 3), (9, 4), (7, 2), (10, 3)):
    true, first = least(n, f, sum), least(n, f, lambda u: 0)
    good.append(true == n and (first < n or n == 3))
    print("   N = %d, f = %d: %d; control, the first holder makes each seed: %d" % (n, f, true, first))

print("4. Releases whose test value has shown modulo a quarter of its circle, at the scale 480")
rng, step = np.random.default_rng(1), 480 * q / 2**17
noise, circle, level = (1.7 + 32 * 1183**2 / step**2)**.5, 2**17 / (9 * step), 9.05 * 843 / (3 * step)
turn = np.exp(1j * np.pi * np.arange(256) / 256)
hat = lambda v: np.fft.fft(v * turn)
back = lambda v: (np.fft.ifft(v) * turn.conj()).real
key = Key(rng); s_hat, A = hat(key.s1), rows_of(key)[0][:16].astype(np.int64)


def mended(v):
    """Rounds, and tries up to three other roundings among the 24 closest calls, until t - A s1 is short."""
    s, near = np.rint(v).astype(np.int64), np.argsort(-np.abs(v - np.rint(v)))[:24]
    move, gap = np.sign(v - s).astype(np.int64), key.t[0, :16] - A @ s
    for at in (list(x) for size in range(4) for x in combinations(near, size)):
        if np.abs(centre(gap - A[:, at] @ move[at])).max() <= 4:
            s[at] += move[at]
            return bool((s == key.s1.ravel()).all()) and forges(key.pk, s.reshape(5, 256), rng)
    return False


gram, right, got = np.zeros((1281, 1281)), np.zeros((2, 1281)), []
for chunk in range(1, 33):
    c = np.zeros((4608, 256))
    np.put_along_axis(c, np.argpartition(rng.random((4608, 256)), 49)[:, :49], 1. - 2 * rng.integers(0, 2, (4608, 49)), 1)
    c_hat = hat(c)[:, None, :]
    nu, x = np.rint(back(c_hat * s_hat)), np.rint(rng.normal(0, (9 - 1 / 12)**.5, (4608, 5, 256)))
    theta = -(2 * step * (x * nu).sum((1, 2)) + (nu**2).sum((1, 2))) / (18 * step**2)
    kept = np.flatnonzero(rng.random(4608) < np.exp(theta - level))[:4096]      # the test on the secret coin
    z = x[kept] + rng.normal(0, noise, (4096, 5, 256)) + nu[kept] / step
    rows = np.hstack([back(c_hat[kept].conj() * hat(z)).reshape(4096, 1280), np.ones((4096, 1))])
    shown = np.array([-theta[kept] / circle, rng.random(4096)]) % 0.25      # the masked value less its mask, and less a guess of the mask
    gram += rows.T @ rows
    right += ((shown + 0.125) % 0.25 - 0.125) * circle * 9 * step @ rows
    if chunk in (8, 16, 32):
        guess = [np.linalg.solve(gram, v)[:1280] * (9 + noise**2) / 9 for v in right]
        hits = [int((np.rint(v) == key.s1.ravel()).sum()) for v in guess]
        got.append([mended(v) for v in guess])
        print("   2^%d releases: %d%% of the coefficients of s1 or more, key and forgery after a short search: %s; control with the mask unknown: under %d%%, %s" % (
            log2(4096 * chunk), hits[0] * 20 // 1280 * 5, got[-1][0], hits[1] * 20 // 1280 * 5 + 5, got[-1][1]))
good.append(got[-1] == [True, False])

print("5. Releases for s1 if the noise of all honest signers but one is known, by the ripple of the grid")
info = lambda v: 8 * pi**2 * exp(-4 * pi**2 * 9 * v / (9 + v))      # on a shift, in units of the grid, for noise of variance v
need = lambda v: log2(step**2 / (0.13**2 * 49 * info(v)))
for honest in (2, 3, 5, 9, 13): print("   %d honest signers: 2^%.0f" % (honest, need(noise**2 / honest)))
print("   control, all noise hidden: 2^%.0f" % need(noise**2))


def seen(v, shift=0.1):
    """What 400 samples of 20,000 responses show of the shift. The test centres them, so the shift moves the grid alone."""
    grid = np.arange(-31, 32) + shift
    z = rng.choice(grid, (400, 20000), p=np.exp(-grid**2 / 18) / np.exp(-grid**2 / 18).sum()) + rng.normal(0, v**.5, (400, 20000))
    return 1 / (20000 * (np.angle(np.exp(2j * pi * (9 * z / (9 + v) - shift)).mean(1)) / (2 * pi)).var())


runs = {h: seen(noise**2 / h) for h in (9, 13)}
meets = lambda h, g: bool(2 / 3 < runs[h] / info(noise**2 / g) < 4 / 3)
good.append(need(noise**2) > 90 and meets(9, 9) and meets(13, 13) and not meets(9, 13) and not meets(13, 9))
print("   at 9 and 13 honest signers the phase meets the formula within a third: %s, %s; control, the formula for the other size: %s, %s" % (meets(9, 9), meets(13, 13), meets(9, 13), meets(13, 9)))
print("all checks hold:", all(good))
sys.exit(0 if all(good) else 1)
