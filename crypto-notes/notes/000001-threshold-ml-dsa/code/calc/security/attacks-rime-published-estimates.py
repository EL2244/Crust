"""Published estimates of the share in Rime: false sums make the key check follow chosen signs of the hidden piece.

Run: python3 attacks-rime-published-estimates.py   (about three minutes on four cores; it imports code/rime/reference)

The form. Pieces, noises and the key check are those of parameter set 7 (specs/rime-variants.md, sections 3 to 5).
1. Each set U of T - 1 parties has a piece s_U, which all parties outside U hold.
2. Each pair of parties, and each single party in the rows with own estimates, has a noisy sum of the pieces that its
   members all hold. The least member posts the sum, in 12 bits for each coefficient.
3. A party subtracts from each of its shares the best linear estimate that all posted sums give, with weights in units
   of 2^-16, and runs KeyCheck on what is left. The column nom shrinks with the mean energy of these residuals.
4. The key arrives if all honest parties pass. Otherwise a new run draws new pieces.
The rule that this form drops: an estimate follows from seeds that were bound before the coin toss, and no message sets it.

The move. The cheaters are parties 1 to T - 1, so they hold each piece but one, s*, and they post last.
a. The honest posts give the mean m of each coefficient of s*. Its *sign* tells whether it lies above the floor of m.
b. They move their sums by least squares, so that the honest residuals lose the part that the cheaters can predict.
c. At a chosen coefficient they move their sums further, until one honest residual meets an end of the range
   [-2^nb, 2^nb) just where the sign turns. They prepare this for both signs, at k coefficients.
d. They toss k coins, and post the sums for these signs.
In the tables the judge sets the coins to the true signs, or to the true signs with one turned, which is the luck of a
run with chance near 2^-k. In the free runs nobody sets them.

Powers: "posted" alters each sum that a cheater posts. "closed" alters only sums of groups with no honest member, as if
an honest member of a pair tested the sum against its own pieces.
Controls: "true sums" is the same form with the rule, so a post counts only with its true value. "kept" is parameter set 7 as
specified, where a party derives its estimates and reads no post; the cheaters still see the honest estimates there.
In both, what the honest parties read does not depend on the coins, so they give the honest rate. All counts of a table use
the same keys. No step tests a post beyond its 12 bits.
Real: sizes, rows, weights in integers, line 1 of KeyCheck on every share, and the reference's KeyCheck on the tightest
share of each run. The other shares take lines 2 to 6 in floating point (rime/_keycheck.py).
Ideal: pieces and noises are exact discrete Gaussians, posts reach all parties alike, and the image of s* shows nothing (MLWE).
"""
import importlib
import sys
from dataclasses import replace
from itertools import combinations
from multiprocessing import Pool
from pathlib import Path
from types import SimpleNamespace

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parents[1] / "rime" / "reference"), str(HERE.parent / "rime")]
core, suites, floating = map(importlib.import_module, ("core", "suites", "_keycheck"))
SET = SimpleNamespace(name=65, tau=49)
N1, N2, TOP = 1280, 1536, 2**11  # a posted coefficient lies in [-TOP, TOP)
ROWS, COUNTS, KEYS = ((5, 7), (5, 9), (6, 9), (7, 10)), (1, 2, 3, 8, 32, 96), 50


def gauss(rng, variance, shape):
    x = np.arange(-int(14 * variance**0.5), int(14 * variance**0.5) + 1)
    cdf = np.cumsum(np.exp(-x**2 / (2 * variance)))
    return x[np.searchsorted(cdf, rng.random(shape) * cdf[-1])]


def vectors(rng, variances, count):
    return np.concatenate([gauss(rng, variances[0], (count, N1)), gauss(rng, variances[1], (count, N2))], 1)


class Row:
    """The public data of a row: sets, groups, and the weights of both forms."""

    def __init__(r, T, N):
        P = r.P = suites.params(suites.SUITES["estimates-65"], T, N)
        r.T, r.N, parties = T, N, range(1, N + 1)
        r.sets = list(combinations(parties, T - 1))
        r.groups = list(combinations(parties, 2)) + [(i,) for i in parties if P.estimate[4:]]
        r.noise = np.array([P.estimate[:2] if len(g) == 2 else P.estimate[4:6] for g in r.groups])
        r.prior = np.array([P.vp[0] / 256, P.vp[1] / 16])  # the variances of a scaled piece
        r.member = np.array([[not set(g) & set(U) for U in r.sets] for g in r.groups], dtype=np.int64)
        r.shares = [(i, S) for S in combinations(parties, T) for i in S]
        r.split = np.array([[core.weight(P, i, S, U) for U in r.sets] for i, S in r.shares])
        B, v = r.member.astype(float), r.prior[0]
        best = np.linalg.solve(v * B @ B.T + np.diag(r.noise[:, 0]), v * B @ r.split.T).T
        own = lambda i, S, g: P.estimate[6] if g == (i,) else P.estimate[2 + (set(g) <= set(S))] if i in g and len(g) == 2 else 0
        r.weights = dict(published=np.rint(best * 2**16).astype(np.int64), kept=np.array([[own(i, S, g) for g in r.groups] for i, S in r.shares]))
        energy = {form: sum(n * (r.prior[b] * ((r.split - a / 2**16 @ B)**2).sum() + ((a / 2**16)**2 @ r.noise[:, b]).sum())
                            for b, n in ((0, N1), (1, 2 * N2))) for form, a in r.weights.items()}
        r.shrink = energy["published"] / energy["kept"]
        r.place = dict(kept=P.places[0], published=replace(P.places[0], nom=round(P.places[0].nom * r.shrink / 10**5) * 10**5))


class Party:
    """An honest party. It holds its pieces and the noises of its groups."""

    def __init__(p, row, i, pieces, noises):
        p.row, p.i = row, i
        p.pieces = np.array([s if i not in U else 0 * s for U, s in zip(row.sets, pieces)])
        p.sums = {n: row.member[n] @ p.pieces + noises[n] for n, g in enumerate(row.groups) if i in g}
        p.mine = [m for m, (j, S) in enumerate(row.shares) if j == i]
        p.whole = row.split[p.mine] @ p.pieces

    def post(p):
        return {n: x for n, x in p.sums.items() if p.row.groups[n][0] == p.i}

    def residuals(p, form, board):
        if form == "kept":  # it reads no post, and the weights of all other groups are zero
            board = [p.sums.get(n, 0 * p.whole[0]) for n in range(len(p.row.groups))]
        board = np.array(board)
        assert board.min() >= -TOP and board.max() < TOP
        return p.whole - (p.row.weights[form][p.mine] @ board >> 16)


def verdict(row, form, honest, board):
    """Whether all honest parties pass KeyCheck on all their residuals."""
    place, x = row.place[form], np.concatenate([p.residuals(form, board) for p in honest])
    if x.min() < -2**place.nb or x.max() >= 2**place.nb:
        return False
    power = abs(np.fft.ifft(x.reshape(-1, 11, 256) * floating.TWIST, axis=2)[:, :, :128] * 256)**2
    level = floating.statistic(SET, (power[:, :5].sum(1) + 2 * power[:, 5:].sum(1)) / place.nom, row.P.tilt) + row.P.off / 2**30
    worst = int(np.argmax(level))
    exact = bool(core.key_check(row.P, place, x[worst]))
    assert exact == (level[worst] <= 0) or abs(level[worst]) < 1e-3
    return exact


class Cheaters:
    """Parties 1 to T - 1. They get their own pieces and noises, and the honest posts."""

    def __init__(c, row, pieces, noises, posts, power, rng):
        c.row, c.rng, T = row, rng, row.T
        hidden = row.sets.index(tuple(range(1, T)))
        known = np.array([pieces.get(U, np.zeros(N1 + N2, np.int64)) for U in row.sets])
        c.board = np.array([posts[n] if n in posts else row.member[n] @ known + noises[n] for n in range(len(row.groups))])
        c.true = c.board.copy()
        c.free = [n for n, g in enumerate(row.groups) if g[0 if power == "posted" else -1] < T]
        seen = [n for n in posts if row.member[n, hidden]]  # step a
        part = np.repeat([0, 1], [N1, N2])
        c.precision = 1 / row.prior + (1 / row.noise[seen]).sum(0)
        c.mean = sum((posts[n] - row.member[n] @ known) / row.noise[n, part] for n in seen) / c.precision[part]
        theirs = [m for m, (i, S) in enumerate(row.shares) if i >= T]
        c.a, c.alpha, c.known = row.weights["published"][theirs], row.split[theirs, hidden], row.split[theirs] @ known
        c.f = c.a[:, c.free] / 2**16
        c.gram = c.f.T @ c.f
        c.unit = np.trace(c.gram) / len(c.free) * np.eye(len(c.free))
        left = c.known + np.outer(c.alpha, c.mean) - c.a / 2**16 @ c.board  # step b
        step = np.linalg.solve(c.gram + 1e-3 * c.unit, c.f.T @ left)
        c.board[c.free] = np.clip(c.board[c.free] + np.rint(step).astype(np.int64), -TOP, TOP - 1)

    def below(c, p, x):
        """The chance that coefficient p of s* is at most x, given the view."""
        grid = np.arange(-400, 401)
        mass = np.exp(-(grid - c.mean[p])**2 * c.precision[0] / 2)
        return mass[grid <= x].sum() / mass.sum()

    def ends(c, p, column):
        """The values of coefficient p of s* that keep all honest residuals in range."""
        rest, top = c.known[:, p] - (c.a @ column >> 16), 2**c.row.place["published"].nb
        return (-((top + rest) // c.alpha)).max(), ((top - 1 - rest) // c.alpha).min()

    def aim(c, p, above):
        """A column of posts at coefficient p under which only values of the given sign keep the range, or None (step c)."""
        turn = int(np.floor(c.mean[p]))
        for target in c.rng.choice(len(c.alpha), 6):
            for ridge in (1e-4, 1e-2, 1, 100):
                way = np.linalg.solve(c.gram + ridge * c.unit, c.f[target]) * (1 if above else -1)
                way /= abs(way).max()

                def moved(size):
                    column = c.board[:, p].copy()
                    column[c.free] = np.clip(column[c.free] + np.rint(size * way).astype(np.int64), -TOP, TOP - 1)
                    low, high = c.ends(p, column)
                    return column, low, high, low > turn if above else high <= turn
                short, long = 0.0, 2.0 * TOP
                if not moved(long)[3]:
                    continue
                for _ in range(18):
                    short, long = (short, (short + long) / 2) if moved((short + long) / 2)[3] else ((short + long) / 2, long)
                column, low, high, _ = moved(long)
                if low == turn + 1 and 1 - c.below(p, high) < 1e-6 if above else high == turn and c.below(p, low - 1) < 1e-6:
                    return column
        return None

    def prepare(c, count):
        """Up to count coefficients with the value at which the sign turns."""
        c.ready = []
        for p in c.rng.permutation(N1)[:3 * count]:
            both = c.aim(p, False), c.aim(p, True)
            if both[0] is not None and both[1] is not None:
                c.ready.append((p, int(np.floor(c.mean[p])), both))
            if len(c.ready) == count:
                break
        return [(p, turn) for p, turn, _ in c.ready]

    def post(c, coins):
        """The whole board for the given signs, and log2 of the chance that they are right (step d)."""
        board, chance = c.board.copy(), 0
        for (p, turn, both), above in zip(c.ready, coins):
            board[:, p] = both[above]
            chance += np.log2(1 - c.below(p, turn) if above else c.below(p, turn))
        return board, chance


def start(row, seed, power):
    """One key generation up to the cheaters' posts. It gives the honest parties, the cheaters and, for the judge, s*."""
    rng = np.random.default_rng(seed)
    pieces = vectors(rng, (row.P.vp[0] / 256, row.P.vp[1] / 256), len(row.sets)) * np.repeat([1, 4], [N1, N2])
    noises = np.concatenate([vectors(rng, v, 1) for v in row.noise])
    honest = [Party(row, i, pieces, noises) for i in range(row.T, row.N + 1)]
    posts = {n: x for p in honest for n, x in p.post().items()}
    corrupt = set(range(1, row.T))
    theirs = {U: s for U, s in zip(row.sets, pieces) if corrupt - set(U)}
    cheaters = Cheaters(row, theirs, {n: x for n, x in enumerate(noises) if set(row.groups[n]) & corrupt}, posts, power, rng)
    return honest, cheaters, pieces[row.sets.index(tuple(sorted(corrupt)))], posts


def counted(form, posts, cheaters, board):
    """The board as the honest parties take it: their own posts stand, and under the rule a false post does not count."""
    assert all((board[n] == x).all() for n, x in posts.items())
    return cheaters.true if form == "true sums" else board


def lucky(job):
    """One key. For each count: signs laid, a pass with all signs right, a pass with one wrong, and the chance of the first."""
    T, N, seed, power, forms = job
    row = ROW[T, N]
    honest, cheaters, hidden, posts = start(row, [T, N, seed], power)
    places = cheaters.prepare(max(COUNTS))
    signs, out, seen = [int(hidden[p] > turn) for p, turn in places], {}, {}

    def judged(name, board):  # equal inputs give equal verdicts, and the form kept reads no board
        key = name, board.tobytes() if name == "published" else b""
        if key not in seen:
            seen[key] = verdict(row, name, honest, board)
        return seen[key]
    for k in COUNTS:
        right = signs[:k]
        wrong = [s ^ (j == seed % len(right)) for j, s in enumerate(right)]
        for form in forms:
            name = "kept" if form == "kept" else "published"
            passes = [judged(name, counted(form, posts, cheaters, cheaters.post(x)[0])) for x in (right, wrong)]
            out[form, k] = (len(right), *passes, cheaters.post(right)[1])
    return out


def free(job):
    """One run with k fair coins: whether the key arrives, and whether all signs were right."""
    k, seed, form = job
    row = ROW[5, 7]
    honest, cheaters, hidden, posts = start(row, [k, seed], "posted")
    places = cheaters.prepare(k)
    coins = cheaters.rng.integers(0, 2, k)
    board = counted(form, posts, cheaters, cheaters.post(coins)[0])
    return verdict(row, "published", honest, board), len(places) == k and all(int(hidden[p] > turn) == x for (p, turn), x in zip(places, coins))


ROW = {x: Row(*x) for x in ROWS}
if __name__ == "__main__":
    print("T of N | sums | kB at 12 bits | energy of a residual, published over kept | nom kept, published | nb")
    for r in ROW.values():
        print(f"{r.T} of {r.N} | {len(r.groups)} | {len(r.groups) * (N1 + N2) * 12 / 8000:.0f} | {r.shrink:.3f} | {r.place['kept'].nom}, {r.place['published'].nom} | {r.place['kept'].nb}")
    with Pool(4) as pool:
        for power, forms in (("posted", ("published", "true sums", "kept")), ("closed", ("published",))):
            got = {x: pool.map(lucky, [(*x, seed, power, forms) for seed in range(KEYS)]) for x in ROWS}
            for form in forms:
                print(f"{'control' if form != 'published' else 'event'}, power {power}, form {form}, {KEYS} keys a row: signs | passes with all signs right | with one wrong | mean log2 chance of right signs")
                for k in COUNTS:
                    cells = [np.array([key[form, k] for key in got[x]]) for x in ROWS]
                    laid = min(c[:, 0].min() for c in cells)
                    line = " | ".join(f"{sum(int(c[:, j].sum()) for c in cells)} of {KEYS * len(ROWS)} ({', '.join(str(int(c[:, j].sum())) for c in cells)})" for j in (1, 2))
                    print(f"  {k} | {line} | {np.mean([c[:, 3].mean() for c in cells]):.1f}" + f" | as few as {laid:.0f} laid" * int(laid < k))
        print("free runs at 5 of 7, power posted: form, signs | runs | keys that arrive | of these, all signs right | runs with all signs right, of about runs / 2^k")
        for form in ("published", "true sums"):
            for k in (1, 2, 3):
                runs = np.array(pool.map(free, [(k, seed, form) for seed in range(300)]))
                print(f"  {'control, ' * (form != 'published')}{form}, {k} | {len(runs)} | {runs[:, 0].sum()} | {(runs[:, 0] & runs[:, 1]).sum()} | {runs[:, 1].sum()}")
