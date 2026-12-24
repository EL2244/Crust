"""Rime on a ramp with bound sessions: what copies from before round 3 of key generation give after a fall of the good party.

Run: python3 resets-lift-ramp-verdicts.py   (about 15 minutes on four cores, under 2 GB)
This is the attack after Proposition 4 in proofs/resets-lift-ramp.md, section 7. A key is generated at 7 of 10 in the model of _ramp_copies.py.
Parties 0 and 1 are corrupt, parties 2 to 8 are copied before round 3, and party 9 falls after the key stands.
In a replay parties 0 and 1 deal new seeds to the copies, under the salt that has shown. Each seed is the best of 2^15 along a random direction at one complex root,
so that about half of the key checks fail. A verdict then reads the hidden pieces along this direction. The model has no cap on runs of key generation.
Part 1 runs replays in the steps of the specification, with hashed seeds from one pool and the whole key check, for one party and one root.
Its judge tests the direction of the sum of the hidden pieces that this party holds, in the second part.
Part 2 takes the same key to a forgery, with all seven copies and all 128 roots. It runs no protocol steps and hashes no seed: new pieces and noises are real normals
at the roots, the best of 2^15 seeds is drawn from its distribution, anew in each replay, and values that the choice of seeds does not read come from 200 dealings.
Both parts use one reader, which gets verdicts and the values that parties 0, 1 and 9 hold. The judges compare with the true pieces, and run a stock verifier under the first key.
"""
import copy
from math import log2
from multiprocessing import Pool

import numpy as np
from scipy.special import ndtr, ndtri

from _mldsa65 import centre, forges, intt, inverse, ntt, report, solve
from _ramp_copies import *

BAD, COPIED, WHO, ROOT, TRIES, STEPS, DEALINGS, REPLAYS, BATCH = (0, 1, 9), range(2, 9), 2, 40, 15, 2000, 200, 98304, 256
ITEMS = HOLD + TRIO
SD = np.sqrt(128 * np.array([np.repeat(PIECE if len(U) == G else NOISE, [10, 12]) for U in ITEMS])) * SCALE.repeat(2)  # of a real coordinate at a root
dealt = np.array([len(U) == G and U[0] in (0, 1) for U in ITEMS])  # the dealer of a piece is the least party of its set
new = dealt | (np.arange(len(ITEMS)) >= len(HOLD))  # each key of a triple hashes a changed seed
seen = np.array([bool(set(U) & set(BAD)) for U in ITEMS])
hidden = np.flatnonzero(~seen & ~new)
excess = lambda e, a, b: 49 * (e + a) / 128 + 50 * np.sqrt((e * e + b) / 128 - ((e + a) / 128)**2) - ROOM  # from the square at one root and the sums over the others

# The first run, which all parties finish.
rng = np.random.default_rng(1)
w, fresh, log, entries = World(rng), [rng.bytes(32) for _ in range(N)], {}, None
runs = [Run(w, i, fresh[i]) for i in range(N)]
for r in range(1, 9):
    if r == 2:
        dealers = {i: copy.copy(runs[i]) for i in (0, 1)}
    if r == 3:
        stored = {i: copy.copy(runs[i]) for i in COPIED}
    log[r] = entries = [x.take(entries) for x in runs]
views, rho, salt, shown = public(w, log)
pk, kid = record(w, views, rho, salt, shown)
assert w.good(kid, 8, log[8])
truth = np.array([piece(runs[U[0]].seeds[m], salt, m) for m, U in enumerate(HOLD)])  # for the copies of part 2 and for the judges
held = {m: s for i in BAD for m, s in runs[i].seeds.items()}  # the adversary's seeds
fallen = Run(w, 9, fresh[9])  # the fall shows the seed and the bytes of party 9, so the adversary runs its program again
assert fallen.take(None) == log[1][9] and fallen.take(log[1]) == log[2][9]


# The reader. For each signer set it predicts the excess over the room from known values, and the slope of this excess in the hidden part of the rest.
UNSEEN = {i: W[i][:, ~seen]**2 @ SD[~seen]**2 for i in COPIED}
LIFT = {i: W[i][:, dealt].sum(1) for i in COPIED}
USED = {i: np.flatnonzero(LIFT[i] > 0.8 * LIFT[i].max()) for i in COPIED}


def expected(i, E):
    """The mean of a square and of its square, given the square E of the known part."""
    h = UNSEEN[i][USED[i]]
    mean = E + h.sum(1)[:, None]
    return mean, mean**2 + 4 * E * h.mean(1)[:, None] + 2 * (h**2).sum(1)[:, None]


def features(i, x, first, a, b):
    """x is the known second part of the rests at the root, first the square of the known first part, and a, b the expected sums over the other roots."""
    e = np.einsum("sbc,sbc->sb", x, x) + first + UNSEEN[i][USED[i]].sum(1)[:, None].astype(x.dtype)
    g = excess(e, a, b)
    slope, top = (excess(e + 100, a, b) - g) / 100, g.max(0)
    p = np.exp((g - top) / 30000)  # a soft maximum over the sets
    total = p.sum(0)
    p /= total
    return top + 30000 * np.log(total), np.einsum("sb,sbc->bc", 2 * p * slope, x), p.sum(1)


def read(i, fail, u, x, p):
    """A probit fit of the verdicts. It gives the sum of the hidden pieces that i holds, in the second part at the root."""
    M, c = np.column_stack([np.ones(len(u)), u / 1e5, x / 1e5]).astype(np.float64), np.zeros(14)
    for _ in range(8):
        e = M @ c
        pr, ph = np.clip(ndtr(e), 1e-9, 1 - 1e-9), np.exp(-e * e / 2) / (2 * np.pi)**0.5
        c = c + np.linalg.solve((M * (ph * ph / (pr * (1 - pr)))[:, None]).T @ M, M.T @ (ph * (fail - pr) / (pr * (1 - pr))))
    weight = p / p.sum() @ W[i][USED[i]][:, hidden]
    return c[2:] / c[1] / weight[weight != 0].mean()


cosine = lambda a, b: a @ b / np.linalg.norm(a) / np.linalg.norm(b)
target = lambda i: roots(truth[[m for m in hidden if i in HOLD[m]]].sum(0))[:, 10:]


# Part 1.
tried = lambda m, n: H("tried seed", [m, int(n)], 32)
directions = np.random.default_rng(2).standard_normal((STEPS, 12)).astype(np.float32)
basis = np.array([roots(np.ones((11, 1)) * e)[ROOT, -2:] for e in np.eye(256)])


def search(m):
    """The best of 2^TRIES seeds for the piece at place m, for each direction."""
    z = np.array([(piece.__wrapped__(tried(m, n), salt, m)[5:] @ basis).ravel() for n in range(2**TRIES)], np.float32)
    return np.concatenate([(z @ directions[a:a + 250].T).argmax(0) for a in range(0, STEPS, 250)])


def replay(chosen, fall=True):
    """Rounds 2 to 8 on new seeds. Gives the test at which the copy of WHO refuses and the round, and what the reader needs."""
    procs = {i: copy.copy(x) for i, x in {**stored, **({9: fallen} if fall else {})}.items()}
    entries = list(log[2])
    for i, x in dealers.items():
        procs[i] = copy.copy(x)
        procs[i].dealt = {m: chosen.get(m, s) for m, s in x.dealt.items()}
        entries[i] = procs[i].take(log[1])
    for r in range(3, 9):
        try:
            mine = procs[WHO].take(entries)
        except Refused as e:
            verdict = e.args[0]
            break
        verdict = "signs"
        entries = [mine if i == WHO else procs[i].take(entries) if i in procs and r < 8 else log[r][i] for i in range(N)]
    if r < 8:
        return verdict, r
    assert procs[WHO].salt == salt
    at, x = items({**held, **chosen}, salt, WHO, BAD)
    known = roots((W[WHO][USED[WHO]][:, at] @ x.reshape(len(at), -1)).reshape(-1, 11, 256))
    mean, square = expected(WHO, np.delete((known**2).sum(2), ROOT, 1))
    return verdict, r, features(WHO, known[:, ROOT, None, 10:], (known[:, ROOT, :10]**2).sum(1)[:, None], mean.sum(1)[:, None], square.sum(1)[:, None])


# Part 2.
old = np.concatenate([roots(truth), np.zeros((len(TRIO), 128, 22))]).astype(np.float32)
W32 = {i: W[i].astype(np.float32) for i in COPIED}


def dealing(p):
    """For each copy and set: true and known squares at each root, whole and of the first part."""
    d = np.where(new[:, None, None], np.random.default_rng([3, p]).standard_normal(old.shape) * SD[:, None], old).reshape(len(ITEMS), -1)
    out = []
    for i in COPIED:
        k, h = (W[i][0] != 0) & seen, (W[i][0] != 0) & ~seen
        known = (W[i][:, k] @ d[k]).reshape(-1, 128, 22)
        whole = known + (W[i][:, h] @ d[h]).reshape(-1, 128, 22)
        out.append([(whole**2).sum(2), (whole[..., :10]**2).sum(2), (known**2).sum(2), (known[..., :10]**2).sum(2)])
    return np.array(out, np.float32)


def root(j, tries=TRIES, count=REPLAYS):
    """count replays at root j. Gives estimates of the hidden sum from a quarter and from all of them, and figures on WHO. With no search it gives the replays in which a check fails."""
    rng, at = np.random.default_rng([4, j, tries]), np.flatnonzero(new)
    place, aimed, rest = np.cumsum(new) - 1, np.flatnonzero(dealt[at]), np.arange(128) != j
    side = {}
    for n, i in enumerate(COPIED):
        E, E1, Ek, Ek1 = (np.moveaxis(POOL[:, n, q], 0, 1) for q in range(4))
        mean, square = expected(i, Ek[USED[i]][..., rest].reshape(len(USED[i]), -1))
        fold = lambda y: y.reshape(len(USED[i]), DEALINGS, -1).sum(2).astype(np.float32)
        k, h = (np.flatnonzero((W[i][0] != 0) & new & s) for s in (seen, ~seen))
        side[i] = (E[..., rest].sum(2), (E[..., rest]**2).sum(2), E1[..., j], fold(mean), fold(square), Ek1[USED[i]][..., j], W32[i][:, k], place[k], W32[i][:, h], place[h],
                   W32[i][:, seen & ~new] @ old[seen & ~new, j, 10:], W32[i][:, hidden] @ old[hidden, j, 10:])
    fail, u, x, p = np.zeros((7, count), bool), np.zeros((7, count), np.float32), np.zeros((7, count, 12), np.float32), np.zeros((7, len(USED[WHO])))
    for s in range(0, count, BATCH):
        z, a = rng.standard_normal((len(at), BATCH, 12), dtype=np.float32), rng.standard_normal((BATCH, 12), dtype=np.float32)
        a /= np.linalg.norm(a, axis=1)[:, None]
        best = -ndtri(-np.expm1(np.log(rng.random((len(aimed), BATCH))) / 2**tries)).astype(np.float32)
        z[aimed] += (best - np.einsum("ubc,bc->ub", z[aimed], a))[..., None] * a
        z, q = z.reshape(len(at), -1) * SD[at, -1:].astype(np.float32), rng.integers(DEALINGS, size=BATCH)
        for n, i in enumerate(COPIED):
            A1, A2, E1, K1, K2, Ek1, Wk, k, Wh, h, kept, unknown = side[i]
            known = (Wk @ z[k]).reshape(-1, BATCH, 12) + kept[:, None]
            whole = known + (Wh @ z[h]).reshape(-1, BATCH, 12) + unknown[:, None]
            fail[n, s:s + BATCH] = (excess(np.einsum("sbc,sbc->sb", whole, whole) + E1[:, q], A1[:, q], A2[:, q]) > 0).any(0)  # the copy's verdict
            u[n, s:s + BATCH], x[n, s:s + BATCH], share = features(i, known[USED[i]], Ek1[:, q], K1[:, q], K2[:, q])
            p[n] += share
    if tries == 0:
        return fail.any(0).sum()
    hidden_sum = lambda c: sum(read(i, fail[n, :c], u[n, :c], x[n, :c], p[n]) for n, i in enumerate(COPIED)) / G  # each hidden piece has four holders
    return fail.mean(), hidden_sum(count // 4), hidden_sum(count), fail[0].mean(), cosine(read(WHO, fail[0, :STEPS], u[0, :STEPS], x[0, :STEPS], p[0]), target(WHO)[j])


def second_part(sums_at_roots):
    """s2 as real numbers, from the known pieces, the fraction and the hidden sum. The scale of the last is set so that the values lie near integers."""
    f = np.moveaxis(sums_at_roots.reshape(128, 6, 2), 0, 1) @ np.array([1, 1j])
    h = (np.fft.fft(np.concatenate([f, f[:, ::-1].conj()], 1)) / 256 / TWIST).real / 32**0.5
    base = (sum(piece(s, salt, m) for m, s in held.items()) - sums(rho, shown)[0])[5:] / 1024
    return base + h * max(np.arange(0.9, 1.1, 0.002), key=lambda a: np.cos(2 * np.pi * (base + a * h)).sum())


def first_part(guess):
    """s1 from t and rounded values of s2. The 256 values in most doubt are solved for, and one more wrong value is searched."""
    A, t, s2 = expand_a(rho), sums(rho, shown)[1], np.rint(guess).astype(np.int64)
    check = intt(np.array([np.append(solve(A[:5, :, k].T, A[5, :, k])[0], Q - 1) for k in range(256)]).T)  # its product with A is zero
    order = np.argsort(-abs(guess - s2).ravel())
    M = np.concatenate([np.array([np.append(-c[256 - k:], c[:256 - k]) for k in range(256)]).T for c in check], 1)[:, order]
    M = np.column_stack([M, intt((ntt(check) * ntt(t - s2) % Q).sum(0))]) % Q
    for c in range(256):
        r = c + np.flatnonzero(M[c:, c])[0]
        M[[c, r]] = M[[r, c]]
        M[c] = M[c] * inverse(M[c, c]) % Q
        f = np.where(np.arange(256) == c, 0, M[:, c])
        M = (M - f[:, None] * M[c]) % Q
    for k, sign in [(256, 0)] + [(k, sign) for k in range(256, 1536) for sign in (1, -1)]:
        e = centre(M[:, -1] - sign * M[:, k])
        if abs(e).max() < 9:
            s2.ravel()[order[:256]] += e
            s2.ravel()[order[k]] += sign
            y = ntt(t - s2)
            return centre(intt(np.array([solve(A[:5, :, k], y[:5, k])[0] for k in range(256)]).T))


mine = [m for m, U in enumerate(HOLD) if dealt[m] and WHO in U]
print(f"1. replays in steps, for party {WHO} at one root. It holds {sum(WHO in U for U in HOLD)} pieces: {sum(WHO in HOLD[m] for m in hidden)} hidden, and {len(mine)} dealt by parties 0 and 1")
with Pool(4) as pool:
    best = dict(zip(mine, pool.map(search, mine, 1)))
    got = pool.map(replay, [{m: tried(m, best[m][n]) for m in mine} for n in range(STEPS)], 50)
    plain = pool.map(replay, [{m: tried(m, n) for m in mine} for n in range(200)], 50)
    POOL = np.array(pool.map(dealing, range(DEALINGS), 10))
assert all(g[0] in ("signs", "(V7)") and g[1] == 8 for g in got + plain)
fail, u, x, p = np.array([g[0] == "(V7)" for g in got]), *(np.concatenate([g[2][q] for g in got]) for q in (0, 1)), sum(g[2][2] for g in got)
for kind, text, f in (("event", "", fail), ("control", ", shuffled", np.random.default_rng(5).permutation(fail))):
    c = cosine(read(WHO, f, u, x, p), target(WHO)[ROOT])
    report(kind, f"best of 2^{TRIES} seeds for each piece, {STEPS} verdicts{text}: {f.mean():.2f} refuse at (V7); cosine with the sum of its hidden pieces, in the second part, {c:.2f}",
           c > 0.7, ("the direction shows", "nothing shows"))
report("control", f"new seeds with no search, {len(plain)} verdicts: {sum(g[0] == '(V7)' for g in plain)} refuse at (V7)", any(g[0] == "(V7)" for g in plain), ("verdicts differ", "nothing shows"))
stop = replay({m: tried(m, best[m][0]) for m in mine}, fall=False)
report("control", f"no fall: the copy refuses at {stop[0]} in round {stop[1]}", stop[1] == 8, ("a verdict shows", "no verdict"))

print(f"2. replays on normal draws, for all seven copies. Parties 0 and 1 deal {dealt.sum()} pieces, and {len(hidden)} are hidden")
with Pool(4) as pool:
    out = pool.map(root, range(128), 1)
    none = pool.starmap(root, [(j, 0, 4096) for j in range(4)])
cs = np.array([o[4] for o in out])
print(f"   as in part 1: {np.mean([o[3] for o in out]):.2f} of the checks of party {WHO} fail; cosine after {STEPS} verdicts {cs.mean():.2f} in the mean over the roots, with deviation {cs.std():.2f}")
s = truth.sum(0) >> 10
for count, q in ((REPLAYS, 2), (REPLAYS // 4, 1)):
    guess = second_part(np.array([o[q] for o in out]))
    s1 = first_part(guess)
    text = f"{count} replays at each root, 2^{log2(128 * count):.1f} in all: error {(guess - s[5:]).std():.2f} on s2; coefficients of s1 found {0 if s1 is None else (s1 == s[:5]).sum()} of 1280"
    if count == REPLAYS:
        report("event", text, forges(pk, s1, rng), ("forged", "not forged"))
    else:
        print(f"   {text}, which shows a limit of this reader and solver only")
report("control", f"new seeds with no search, 4096 replays at each of four roots: a check fails in {sum(none)} of them", sum(none) > 16, ("over one in 1000", "under one in 1000"))
print(f"   log2 of the pieces drawn in the search: {log2(len(mine)) + TRIES:.1f} for the pool of part 1; {log2(dealt.sum()) + TRIES:.1f} for each replay of part 2, and {log2(dealt.sum() * 128 * REPLAYS) + TRIES:.1f} in all")
