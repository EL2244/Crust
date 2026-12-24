"""How many responses outside whole releases give the key modulo p' (proofs/glaze-counted.md, section 7), on rows 171 and 181.

Run: python3 glaze_counted_fractions.py   (about two minutes)
The last 16 of 25 parties are corrupt. From their shares they take off all that they know, and a response then shows y + c s a/b modulo p', for the first part s of the key and a fraction
a/b that the move and the set fix. It shows c s modulo b under noise, and sets with coprime b give s. Four moves are those of Table 4 in which the key shows and no share is read outright.
The fifth is one pair key of two honest parties that leaks (ideas/test-hidden/glaze-counted.md, Limits).
Real: the modulus, the polynomial of the shares, Lagrange weights, admissible challenges, all coefficients of the first part, and the deviations of key and nonce on the row.
Ideal: parts and nonces are rounded normals, a nonce is independent of the key, masks with cheaters are left out, and each call is answered. The public key is not used.
No key check runs. short_set_rests.py gives the share of rests on T - 1 members that pass it.
"""
from fractions import Fraction
from itertools import permutations
from math import erfc, prod, sqrt

import numpy as np
from numba import njit

from _few import rime
from _glaze_counted import ROWS

ST, ML = rime("_steer"), rime("_mldsa")
ST.FILTER.update({65: 1001, 87: 1507})  # Glaze's tests of admissible challenges
P1, N, T = 2**20 - 3, 25, 17
GOOD, BAD = range(N - T + 1), range(N - T + 1, N)
bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def basis(x, points, at=0): return prod((Fraction(at - y, x - y) for y in points if y != x), start=Fraction(1))
def weight(i, S): return basis(i + 1, [j + 1 for j in S])
def lean(i): return basis(0, [0] + [c + 1 for c in BAD], i + 1)  # the share of party i is this multiple of s, plus shares of cheaters
def mod(f): return f.numerator * pow(f.denominator, -1, P1) % P1
def but(u): return [c for c in BAD if c != u]


# A call lists the honest parties whose responses are summed, each with the list from which it takes its weight.
MOVES = {"a set one short": [[(h, [h] + but(u))] for h in GOOD for u in BAD],
         "a cheater twice": [[(h, [h] + but(u) + [r])] for h in GOOD for u, r in permutations(BAD, 2)],
         "the values of another set": [[(h, [h, l] + but(u)), (l, [h, l] + but(v))] for h, l in permutations(GOOD, 2) for u, v in permutations(BAD, 2)],
         "one label for all calls": [[(h, [h, l] + but(u))] for h, l in permutations(GOOD, 2) for u in BAD]}
MOVES["the pair key of parties 0 and 1 leaks"] = [x for x in MOVES["one label for all calls"] if max(x[0][1][:2]) == 1]  # the same calls on one pair, with no hidden mask
fraction = lambda call: sum(weight(i, S) * lean(i) for i, S in call)


class Key:
    def __init__(k, row, seed):
        k.ps, k.rng, m = ML.SETS[65 if row.fmt.tau == 49 else 87], np.random.default_rng(seed), N - T + 1
        k.dev, n, alpha = row.dev1 / sqrt(T), k.ps.n1, float(row.alpha[0].split()[0])
        k.s = sum(np.rint((row.rho[0] / 1000 * sqrt(alpha) * k.rng.standard_normal(n) + sqrt(8) * m * k.rng.standard_normal(n)) / m).astype(np.int64) for _ in range(N))
        f = [k.s % P1] + [k.rng.integers(0, P1, n) for _ in range(T - 1)]
        k.share = [sum(v * pow(i + 1, d, P1) % P1 for d, v in enumerate(f)) % P1 for i in range(N)]

    def answer(k, call, mask=0):
        """An admissible challenge, and the sum of the honest responses under a mask that the cheaters lack."""
        while not ST.admissible(k.ps, c := ML.sample_in_ball(k.ps, k.rng.bytes(k.ps.ctilde))):
            pass
        y = sum(np.rint(k.dev * k.rng.standard_normal(k.ps.n1)).astype(np.int64) for _ in call)
        return c, (y + ML.times(c, sum(mod(weight(i, S)) * k.share[i] for i, S in call) % P1) + mask) % P1

    def known(k, call):
        """What the 16 shares of the cheaters give of the weighted honest shares."""
        points = [0] + [c + 1 for c in BAD]
        return sum(mod(weight(i, S) * basis(c + 1, points, i + 1)) * k.share[c] % P1 for i, S in call for c in BAD) % P1


@njit(cache=False)
def solve(m, b):
    """The solution modulo the prime power b of 256 of these equations, the first ones first. It fails if a column has no unit."""
    m = m % b
    inverse = np.array([max([y * (x * y % b == 1) for y in range(b)]) for x in range(b)])
    for c in range(256):
        r = c
        while r < len(m) and inverse[m[r, c]] == 0:
            r += 1
        if r == len(m):
            return False, m[0, :256]
        top = m[r] * inverse[m[r, c]] % b
        m[c + 1:r + 1] = m[c:r].copy()
        m[c] = top
        for r in range(c + 1, len(m)):
            if m[r, c]:
                m[r, c:] = (m[r, c:] + (b - m[r, c]) * top[c:]) % b
    x = np.zeros(256, np.int64)
    for c in range(255, -1, -1):
        x[c] = (m[c, 256] - (m[c, c + 1:256] * x[c + 1:]).sum()) % b
    return True, x


def residues(seen, f, dev, rng, masked, test=True):
    """s modulo the denominator of f, or None. It solves the equations that lie nearest to their class, and takes a solution once most other equations agree."""
    b, out = f.denominator, []
    C = np.array([[ML.times(c, e) for e in np.eye(256, dtype=np.int64)] for c, _ in seen]).transpose(0, 2, 1)
    wrong = erfc(P1 / (2 * b * dev) / sqrt(2))
    for at in range(0, len(seen[0][1]), 256):
        z = np.array([x[at:at + 256] for _, x in seen]) * b
        if masked:  # one mask on all calls moves all classes of a coefficient alike
            z = z - np.rint(np.angle(np.exp(2j * np.pi * (z % P1) / P1).sum(0)) * P1 / (2 * np.pi)).astype(np.int64)
        k = (2 * z + P1) // (2 * P1)
        far, eq = abs(z - k * P1), np.dstack([C, -k * P1 * pow(f.numerator, -1, b) % b])
        if masked:
            best = far.argmin(0), np.arange(256)
            eq, far[best] = eq - eq[best], P1
        eq = eq.reshape(-1, 257)[far.ravel().argsort()][:len(far.ravel()) - 256 * masked]
        for n in range(60 if len(eq) > 256 else 1):
            take = np.flatnonzero(rng.random(len(eq)) < (rng.uniform(.4, .95) if n else 1))[:300]  # later tries leave out some equations
            (ok, x), rest = solve(eq[take], b), np.delete(eq, take, 0)
            if ok and (not test or (n == len(rest) == 0 and wrong * len(seen[0][1]) < .01) or len(rest) > 40 and ((rest[:, :256] @ x - rest[:, 256]) % b == 0).mean() > (1 - wrong + 1 / b) / 2):
                out.append(x)
                break
        else:
            return None
    return np.concatenate(out)


def joined(found):
    M = prod(found)
    return (sum(x * (M // b) * pow(M // b, -1, b) for b, x in found.items()) + M // 2) % M - M // 2


def read(key, calls, masked=False, fresh=False):
    """Calls each set again until the residues stand. Gives the counts of calls and the guess. fresh puts a new mask on each call."""
    found, used = {}, []
    for call in calls:
        f, mask, seen, known = fraction(call), key.rng.integers(0, P1, key.ps.n1) * masked, [], key.known(call)
        for n in (4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128) if masked else (1, 2, 3, 4, 6, 8, 12, 16, 24):
            seen += [(c, (z - ML.times(c, known)) % P1) for c, z in (key.answer(call, key.rng.integers(0, P1, key.ps.n1) if fresh else mask) for _ in range(n - len(seen)))]
            if (x := residues(seen, f, key.dev * sqrt(len(call)), key.rng, masked)) is not None:
                found[f.denominator] = x
                used.append(n)
                break
        else:
            return used, None
    return used, joined(found)


def once(key, calls, fresh=False):
    """One response on each set (the next one if the challenge has no inverse), with no test. Gives the number of true coefficients."""
    found = {}
    for call in calls:
        while (f := fraction(call)).denominator not in found:
            c, z = key.answer(call, key.rng.integers(0, P1, key.ps.n1) * fresh)
            if (x := residues([(c, (z - ML.times(c, key.known(call))) % P1)], f, key.dev, key.rng, False, False)) is not None:
                found[f.denominator] = x
    return int((joined(found) == key.s).sum())


least = {name: {} for name in MOVES}
for name, calls in MOVES.items():
    for call in calls:
        f, at = fraction(call), least[name]
        if f.denominator < 30 and (f.denominator not in at or abs(f.numerator) < abs(fraction(at[f.denominator]).numerator)):
            at[f.denominator] = call
check("control: in the lawful set of one honest signer, and in the sum of two, the fraction is 1", fraction([(0, [0, *BAD])]) == fraction([(0, [0, 1] + but(9)), (1, [0, 1] + but(9))]) == 1)
for row in (r for r in ROWS if r.no in (171, 181)):
    key = Key(row, row.no)
    print("row %d: %d coefficients of deviation %.1f, and a nonce of deviation %d" % (row.no, len(key.s), key.s.std(), key.dev))
    two = [[(0, [0] + but(u))] for u in (22, 18)]
    right = once(key, two)
    check("two responses at %s and %s, in sets one short, give %d coefficients" % (*map(fraction, two), right), right < 30)
    for name in MOVES:
        masked = name == "one label for all calls"
        calls = [least[name][b] for b in ((3, 4, 5, 7) if row.fmt.tau % 2 and not masked and 3 in least[name] else (9, 5, 7))]  # modulo 2 a challenge of even weight has no inverse
        runs = [(k, *read(k, calls, masked)) for k in (Key(row, 1000 * row.no + x) for x in range(3))]
        check("%s, at %s: three keys whole, after %s calls" % (name, ", ".join(str(fraction(x)) for x in calls), "; ".join(" + ".join(map(str, u)) for _, u, _ in runs)),
              all(x is not None and (x == k.s).all() for k, _, x in runs))
    calls = [least["a set one short"][b] for b in (3, 5, 7)]
    right = once(key, calls, True)
    check("control: under a new mask on each call three responses give %d coefficients, and 128 calls at -1/5 give no residue" % right,
          right < 60 and read(key, [least["one label for all calls"][5]], True, True)[1] is None)
print("all checks and controls hold" if not bad else "FAILED")
