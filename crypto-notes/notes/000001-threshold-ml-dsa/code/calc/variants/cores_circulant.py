"""Circulant codes for cores and for the secret rounding (proofs/cores-circulant.md): ranks on all sets, chains on bits, and controls.

Run:  python3 cores_circulant.py              (a few minutes)
All parts run on values and bits in the clear, with no parties, messages or checks. Extreme bits set the numbers of all dealers, also of honest ones.
In parts 3 to 5 the cheaters read their own numbers and what a part names as shown.
"""
import subprocess
import sys
import tempfile
from itertools import combinations
from pathlib import Path

import numpy as np

from _circulant import CODES, adders, columns, expand, matrix, ranges, shape
from _cores import Q, column_shows

HERE, rng, bad = Path(__file__).resolve().parent, np.random.default_rng(1), []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def whole(c):
    """The matrix E. Row a M + l is line l of output a, and column b M + j is the number of dealer j in vector b."""
    M = c["M"]
    return np.array([[p[(l - j) % M] for p in r for j in range(M)] for r in expand(c)[0] for l in range(M)], dtype=np.int64)


def kernel(A, m):
    """A nonzero x with x A = 0 modulo the prime m, or None."""
    n = len(A)
    B = np.hstack([A % m, np.eye(n, dtype=np.int64)])
    for i in range(n):
        at = np.flatnonzero(B[i, :A.shape[1]])
        if not len(at):
            return B[i, A.shape[1]:]
        B[i + 1:] = (B[i + 1:] * B[i, at[0]] - np.outer(B[i + 1:, at[0]], B[i])) % m
    return None


def failures(c, m, f=None):
    """Row operations over the integers bring E to [I | G]. Gives the sets, the failures and the first failing set."""
    M, k, E = c["M"], c["k"], whole(c)
    for a in range(1, k):
        E[a * M:(a + 1) * M] -= E[a * M:(a + 1) * M, :a * M] @ E[:a * M]
    assert (E[:, :k * M] == np.eye(k * M)).all()
    G = [E[a * M + l, b * M] % m for a in range(k) for b in range(k, c["t"]) for l in range(M)]
    return tuple(map(int, subprocess.run([EXE, str(m), str(M), str(f or c["f"]), str(k), str(c["t"] - k), *map(str, G)], capture_output=True, text=True).stdout.split()))


outside = lambda c, F: [j for j in range(c["t"] * c["M"]) if j % c["M"] not in F]
members = lambda c, x: {i for i in range(c["M"]) if x >> i & 1}
named = {c["name"]: c for c in CODES}
tmp = tempfile.TemporaryDirectory()
EXE = tmp.name + "/rank"
subprocess.run(["cc", "-O2", "-o", EXE, str(HERE / "_circulant_rank.c"), "-lm"], check=True)

print("1. Codes: additions and numbers for a line, Shows on 22 digits, weights, n_c, ranges at b = 18 | classes of sets, failures modulo q, 2 and 1021, and modulo q with one more cheater")
good = more = True
all_read = lambda c: set(range(c["t"])) <= {x for st in c["steps"] for x in st[:2]}
for c in CODES:
    s, x, y, z, u = shape(c), failures(c, Q), failures(c, 2), failures(c, 1021), failures(c, Q, c["f"] + 1)
    good &= x[1] == z[1] == 0 and (y[1] == 0 or not c["binary"]) and min(min(r) for b in range(13, 21) for r in ranges(c, b)) >= 0 and all(o not in st[:2] for o in c["outs"] for st in c["steps"])
    good &= not c["binary"] or all(st[3:] == [1, 0] for st in c["steps"])
    more &= u[1] > 0
    print("   %-15s %.2f, %.2f, %.1f, %s, %s, %s | %d, %d, %d, %d, %d" % (c["name"], len(c["steps"]) / c["k"], c["t"] / c["k"], sum(map(column_shows, columns(matrix(c), 22))) / c["k"], s["weight"], s["nc"], ranges(c, 18), *x[:2], y[1], z[1], u[1]), flush=True)
check("all codes keep their rank modulo q and 1021, those for the rounding also modulo 2, no range is negative, and no output is read again", good)
check("control: each code loses rank beside one more cheater", more)
check("each vector of each code is read by a step, and the name lists k, t and the steps", all(all_read(c) and c["name"].rstrip("b") == "%d,%d:%d,%d,%d" % (c["M"], c["f"], c["k"], c["t"], len(c["steps"])) for c in CODES))
check("control: one more vector, which no step reads, is seen", not any(all_read(dict(c, t=c["t"] + 1, steps=[[i + (i >= c["t"]), j + (j >= c["t"]), *st] for i, j, *st in c["steps"]])) for c in CODES))
small = [c for c in CODES if c["M"] <= 11]
direct = lambda c, m, f: sum(kernel(whole(c)[:, outside(c, F)], m) is not None for F in combinations(range(c["M"]), f))
check("on the %d codes up to 11 dealers, ranks of the whole matrix on all sets agree" % len(small), all((direct(c, m, f) == 0) == (failures(c, m, f)[1] == 0) for c in small for m in (Q, 2) for f in (c["f"], c["f"] + 1)))


def run(c, words, n):
    """The chain on bits: words[b][i] is digit i of vector b, on dealers x cases. Gives the outputs as integers, Shows and rounds."""
    v, shows = {b: [(d, 0) for d in w] for b, w in enumerate(words)}, 0
    for name, ops in adders(c).items():
        cols, out = [[(np.roll(v[j][p - h][0], e, 0) ^ (s < 0), v[j][p - h][1]) for j, e, s, h in ops if p >= h] for p in range(n)], []
        for p, col in enumerate(cols):
            col.sort(key=lambda x: x[1])
            if p == n - 2 and len(col) > 1:      # one Show of the second symmetric form
                run_, two = col[0][0], 0
                for x, _ in col[1:]:
                    two, run_ = two ^ (x & run_), run_ ^ x
                cols[p + 1].append((two, col[-1][1] + 1)); shows += 1
            while p < n - 2 and len(col) > 1:
                take, col = col[:3], col[3:]
                a, b, z, r = take[0][0], take[1][0], take[2][0] if len(take) > 2 else 0, take[-1][1]
                cols[p + 1].append(((a ^ z) & (b ^ z) ^ z, r + 1)); shows += 1
                col = sorted(col + [(a ^ b ^ z, r)], key=lambda x: x[1])
            total = col[0][0]
            for x, _ in col[1:]:
                total = total ^ x
            out.append((total, col[-1][1]))
        v[name] = out
    return [sum(d.astype(np.int64) << p for p, (d, _) in enumerate(v[o])) for o in c["outs"]], shows / c["k"], max(r for o in c["outs"] for _, r in v[o])


gamma = lambda B: B - (B >> 10)
larger = lambda R: np.minimum(R + R // 1023, (1 << 23) - 1)
digits = lambda I, n: [(I >> p & 1).astype(np.uint8) for p in range(n)]


def lifts(c, b, cases=600):
    """For each output, least and largest lift less its bound, over random and extreme bits with true ties, on a core with J on a grid of nine bits. Extreme cases take the largest J at the lower end and J = 0 at the upper."""
    M, t, k, E, lo, hi = c["M"], c["t"], c["k"], whole(c), [1 << 30] * c["k"], [-1 << 30] * c["k"]
    for a in range(k):
        for end in (0, 1, None):
            B = rng.integers(0, 1 << 23, (t * M, cases))
            if end is not None:      # line 0 of output a: gaps at one end, and its last number moves the index to the end of its arc
                low, up = (1 << 23 - b) - 1, (E[a * M] > 0) == bool(end)
                B = np.where(up[:, None], B | low, B & ~low)
                part = (E[a * M] @ (B >> 23 - b)) - shape(c)["nc"][a] - (B[a * M] >> 23 - b) + (2044 * (1 - end) << b - 7)
                B[a * M] = ((end * ((1 << b) - 1) - part) % (1 << b) << 23 - b) | B[a * M] & low
            xi = gamma(B) % Q
            words = ((-xi % 16) << b) + (B >> 23 - b)
            out, shows, rounds = run(c, [digits(words[i * M:(i + 1) * M], b + 4) for i in range(t)], b + 4)
            J = rng.integers(0, 512, (k * M, cases)) * 4 * (end is None) + 2044 * (end == 0)
            U, x = rng.integers(0, 16, J.shape), (E @ xi + 16 * 4092 * J) % Q
            w1 = ((np.vstack(out) + (J << b - 7) >> b) + U) % 16
            X = (x + Q * ((U - x) % 16)) % (16 * Q)      # q is 1 modulo 16
            n = (X - Q * w1 + 8 * Q) % (16 * Q) - 8 * Q
            for o, (kp, km) in enumerate(ranges(c, b)):
                y = n[o * M:(o + 1) * M]
                lo[o], hi[o] = min(lo[o], int(y.min()) + km + 16), max(hi[o], int(y.max()) - Q - kp)
    return lo, hi, shows, rounds


print("2. Chains on bits against Lemma 3 on cores: room to the lower and the upper bound, each at the output with the most, Shows, rounds")
got = {c["name"]: lifts(c, 18) for c in CODES}
print("  ", "; ".join("%s %d, %d, %.1f, %d" % (n, max(x[0]), min(x[1]), *x[2:]) for n, x in got.items()))
check("all lifts lie in the range of their line, also at b = 15 and 20", all(min(x[0]) >= 0 > max(x[1]) for x in got.values()) and all(min(x[0]) >= 0 > max(x[1]) for c in CODES for x in (lifts(c, 15, 100), lifts(c, 20, 100))))
check("at b = 18 extreme bits come within 16 points of both bounds at each output, so a range that is one cell of 32 shorter fails", all(max(x[0]) < 16 and min(x[1]) > -16 for x in got.values()))
steps = lambda c: (lambda z: [z.append(z[i] + s * (z[j] << h) - ((s < 0) << h)) for i, j, e, s, h in c["steps"]] and [-z[o] for o in c["outs"]])([0] * c["t"])
x = named["25,12:2,5,9"]
room = [int(lo) - a[1] + s[1] for lo, a, s in zip(got[x["name"]][0], ranges(x, 18), ranges(x, 18, steps(x)))]
check(f"control: n_c on the steps is {steps(x)} for the code of section 1, and {shape(x)['nc']} on its adders, so a range from the steps leaves the room {room} below", room[0] >= 0 > room[1] > -32)
check("Shows are those of the count, and all chains take 21 rounds", all(abs(x[2] - sum(map(column_shows, columns(matrix(named[n]), 22))) / named[n]["k"]) < 1e-9 and x[3] == 21 for n, x in got.items()))


def solve(rows, rhs):
    A = np.hstack([rows % Q, rhs[:, None] % Q])
    for i in range(256):
        p = i + np.flatnonzero(A[i:, i])[0]
        A[[i, p]] = A[[p, i]]
        A[i] = A[i] * pow(int(A[i, i]), -1, Q) % Q
        f = A[:, i].copy(); f[i] = 0
        A = (A - np.outer(f, A[i])) % Q
    return (A[:256, -1] + 4) % Q - 4


def opened(c, F, a, rng=rng):
    """Openings psi' = xi' - 16 c s2 on one polynomial, in groups with one order of dealers. The dealers in F take the sum a of the lines of each group for known.
    Gives the true coefficients that they find, and the number of openings."""
    E, n, s2, rows, rhs = whole(c), c["k"] * c["M"], rng.integers(-4, 5, 256), [], []
    mine = [j for j in range(E.shape[1]) if j % c["M"] in F]
    while len(rows) < 300:
        C = np.zeros((256, 256), dtype=np.int64)
        for place, sign in zip(rng.choice(256, 49, replace=False), rng.choice([-1, 1], 49)):
            C[(np.arange(256) + place) % 256, np.arange(256)] = sign * np.where(np.arange(256) + place < 256, 1, -1)
        for g in range(256 // n):
            xi = rng.integers(0, Q, E.shape[1])
            psi = (E @ xi - 16 * (C[g * n:(g + 1) * n] @ s2)) % Q
            rows.append(16 * (a @ C[g * n:(g + 1) * n]) % Q); rhs.append((int((a @ E % Q)[mine] @ xi[mine] % Q) - int(a @ psi % Q)) % Q)
    return int((solve(np.array(rows), np.array(rhs)) == s2).sum()), len(rows) // (256 // n)


print("3. A code of too low rank")
c = named["17,8:2,5,8"]
weak = dict(c, steps=[st if n != 5 else [5, *st[1:]] for n, st in enumerate(c["steps"])])
x = failures(weak, Q)
F = members(c, x[2]); a = kernel(whole(weak)[:, outside(c, F)], Q)
(hit, n), (miss, _) = opened(weak, F, a), opened(c, F, a)
check(f"with one operand changed, the code for 8 among 17 loses rank on {x[1]} of {x[0]} classes, and on none of seven positions. Eight dealers then know a sum of {np.count_nonzero(a)} lines and read {hit} of 256 coefficients of s2 from {n} openings, "
      f"and {miss} on the true code", hit == 256 and miss < 10 and failures(weak, Q, 7)[1] == 0)
x, own = failures(c, Q, 9), np.random.default_rng(4)
F = members(c, x[2]); a = kernel(whole(c)[:, outside(c, F)], Q)
(hit, n), miss = opened(c, F, a, own), [opened(c, F - {j}, a, own)[0] for j in sorted(F)]
check(f"the true code loses rank on {x[1]} of {x[0]} classes of nine positions. If one of eight cheaters holds two positions of such a set, they read {hit} coefficients from {n} openings, and at most {max(miss)} on each eight of these positions", hit == 256 and max(miss) < 10)


def rounding(c, b, F, a, cases=4000, rng=rng):
    """The secret rounding with late inputs. Gives whether all lifts lie in range, and how often the dealers in F guess the parity of the sum of the lifts on the lines of a, from w1 and the public point,
    how often it is odd, and the lifts with the guess."""
    M, t, k, E = c["M"], c["t"], c["k"], whole(c)
    X, D = rng.integers(0, 16 * Q, (t * M, cases)), rng.integers(0, 16 * Q, (k * M, cases))
    delta = D.copy()
    for o in range(1, k):
        delta[o * M:(o + 1) * M] -= E[o * M:(o + 1) * M, :o * M] @ delta[:o * M]
    Y = X.copy(); Y[:k * M] = (X[:k * M] + delta) % (16 * Q)
    B = larger(Y % Q)
    assert (gamma(B) == Y % Q).all()
    out = np.vstack(run(c, [digits((Y[i * M:(i + 1) * M] // Q << b) + (B[i * M:(i + 1) * M] >> 23 - b), b + 4) for i in range(t)], b + 4)[0])
    total = (E @ X + D) % (16 * Q)
    n = (total - Q * (out >> b) + 8 * Q) % (16 * Q) - 8 * Q
    w = np.repeat(shape(c)["weight"], M)[:, None]
    mine = [j for j in range(t * M) if j % M in F]
    guess = ((a @ E % 2)[mine] @ X[mine] + a @ D + a @ (out >> b)) % 2      # the lift n is X - q w1, modulo 16q
    return bool(((n >= -w) & (n < Q + (w - 1) * -(-Q >> b) + w)).all()), float((guess == a @ n % 2).mean()), float((a @ n % 2).mean()), n, guess


print("4. The secret rounding")
check("with late inputs all lifts lie in [-w, q + (w - 1) kappa' + w)", all(rounding(c, b, set(), np.zeros(c["k"] * c["M"], dtype=np.int64), 500)[0] for c in CODES if c["binary"] for b in (15, 18, 19, 20)))


def operand(c, b, r, lower, cases=400):
    """The public point as an operand, lowered or not, on extreme bits: room to both bounds."""
    M, t, E, g, room = c["M"], c["t"], whole(c), np.random.default_rng(5), []
    for a, w in enumerate(shape(c)["weight"]):
        for end in (0, 1):
            B, low, R = g.integers(0, 1 << 23, (t * M, cases)), (1 << 23 - b) - 1, g.integers(0, Q, cases)
            B, F = (B | low if end else B & ~low), larger(R) >> 27 - r << 27 - r
            res, at = (gamma(F), F >> 23 - b) if lower else (R, (R << b) // Q)
            B[a * M] = ((end * ((1 << b) - 1) - (E[a * M] @ (B >> 23 - b) - (B[a * M] >> 23 - b) + at)) % (1 << b) << 23 - b) | B[a * M] & low
            top = g.integers(0, 16, B.shape)
            out = run(c, [digits((top[i * M:(i + 1) * M] << b) + (B[i * M:(i + 1) * M] >> 23 - b), b + 4) for i in range(t)], b + 4)[0][a][0]
            n = (E[a * M] @ (Q * top + gamma(B)) + res - Q * (out + at >> b) + 8 * Q) % (16 * Q) - 8 * Q
            room += [int(n.min()) + w, Q + (w - 1) * -(-Q >> b) + w - 1 - int(n.max())]
    return min(room)


check("with the lowered operand all lifts lie in the same range", all(operand(c, b, r, True) >= 0 for c in CODES if c["binary"] for b in (15, 18, 20) for r in (10, 12)))
x = [sum(operand(c, b, 12, False) < 0 for c in CODES if c["binary"]) for b in (15, 18, 20)]
check("control: an operand that is not lowered leaves it on %d, %d and %d of the 11 codes at b = 15, 18 and 20" % tuple(x), x[0] == x[1] == 11 and x[2] > 0)
odd = named["13,6:2,6,7b"]
even = dict(odd, steps=[st if n != 4 else [*st[:2], 9, *st[3:]] for n, st in enumerate(odd["steps"])])
z = failures(even, 2); F = members(even, z[2]); a = kernel(whole(even)[:, outside(even, F)], 2)
x, y = rounding(even, 15, F, a), rounding(odd, 15, F, a)
check(f"control: with one turn changed, the code for 6 among 13 keeps its rank modulo q and loses it modulo 2 on {z[1]} of {z[0]} classes. At b = 15 six dealers then read the parity of a sum of {a.sum()} lifts from w1 in a share {x[1]:.3f} of the cases "
      f"(it is odd in {x[2]:.3f}), and {y[1]:.3f} on the true code", failures(even, Q)[1] == 0 and x[0] and x[1] == 1 and abs(x[2] - 0.5) < 0.03 and abs(y[1] - 0.5) < 0.03)
got = []
for c in (even, odd):      # the low part shows psi' = n - 16 c s2 modulo q, which has the parity of the lift n unless the line wraps
    own = np.random.default_rng(6)
    *_, n, guess = rounding(c, 15, F, a, 40000, own)
    shift = 16 * sum(own.integers(-4, 5, n.shape) * own.choice([-1, 1], n.shape) for _ in range(49))
    psi = (n - shift) % Q
    wraps, told = a @ ((n - shift - psi) // Q) % 2, (guess + a @ psi) % 2
    got.append((int(wraps.sum()), int((told & wraps).sum()), int((told != wraps).sum())))
check("once psi' has shown, only wraps modulo q are left to read: their number on these lines is odd in %d of 40,000 cases, the dealers name %d of these and err in %d cases; on the true code %d, %d and %d" % (got[0] + got[1]),
      got[0][0] == got[0][1] > 5 and got[0][2] == 0 and abs(got[1][2] - 20000) < 600)

print("5. One group over two blocks, five dealers, two corrupt, b = 6: four lines lie in a block that shows its residues, and the fifth in another")
c, b = named["5,2:1,2,2b"], 6


def neighbour(fifth, rng, groups=12):
    """The fifth line stands at this position, and the cheaters at 0 and 1. For each group: the distance from uniform of the place of the fifth residue in its cell,
    given two tops under fresh dithers, or the upper ten, nine, eight, seven and four digits of the four lines."""
    E, free, far = whole(c)[[i for i in range(4, -1, -1) if i != fifth] + [fifth]], outside(c, {0, 1}), []
    H = E[:4][:, free]
    S = next(S for S in combinations(range(6), 4) if kernel(H[:, S], Q) is None); rest = [j for j in range(6) if j not in S]
    T = H[:, S].astype(float); det = round(np.linalg.det(T))
    inv = np.rint(np.linalg.inv(T) * det).astype(np.int64) * pow(det, -1, Q) % Q
    for _ in range(groups):
        xi = np.repeat(rng.integers(0, Q, (10, 1)), 400000, 1)
        y = H @ xi[free][:, 0]
        xi[np.array(free)[rest], 1:] = rng.integers(0, Q, (2, 399999))
        xi[np.array(free)[list(S)]] = sum(inv[:, [i]] * ((y[i] - H[i, rest] @ xi[np.array(free)[rest]]) % Q) % Q for i in range(4)) % Q
        B = larger(xi)
        I = (E @ (((-xi % 16) << b) + (B >> 23 - b))) % (1 << b + 4)
        quarter = (E[4] @ xi % Q * (4 << b) // Q) % 4      # where the fifth residue lies in its cell
        dithered = ((I[:2] >> b) + rng.integers(0, 16, (2, 400000))) % 16
        far.append([0.5 * np.abs(np.bincount(quarter[same], minlength=4) / same.sum() - 0.25).sum() for same in [(dithered == dithered[:, :1]).all(0)] + [(I[:4] >> i == I[:4, :1] >> i).all(0) for i in (0, 1, 2, 3, 6)]])
    return np.array(far)


far = neighbour(0, rng)
x, y, *z = np.r_[far.mean(0)[:2], neighbour(0, np.random.default_rng(12), 60).mean(0)[1:]]
check(f"the fifth line at the position of a cheater: two tops under fresh dithers, which read nothing else, leave its residue at distance {x:.2f} from uniform in its cell, the noise of the sample", x < 0.03)
check(f"control: if all ten digits are kept, a spoil shows them, and they move it by {y:.2f} in the mean over {len(far)} groups, from {far[:, 1].min():.2f} to {far[:, 1].max():.2f}", y > 0.1)
print("   the upper ten, nine, eight and seven digits, and the four of the top with no dither, in the mean over 60 groups: %.2f, %.2f, %.2f, %.2f and %.2f" % tuple(z))
print("   all ten digits, with the fifth line at the positions 0 to 4:", ", ".join("%.2f" % neighbour(i, np.random.default_rng(7 + i))[:, 1].mean() for i in range(5)))
sys.exit(1 if bad else 0)
