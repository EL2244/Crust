"""What a set of stores above f gives on a ramp key (proofs/rime-wider-stores.md).

Run: python3 rime_wider_stores.py   (five to ten minutes)

Rows are read from code/rime-wider/src/params.rs, and Pingo's two rows from Table 2 of specs/pingo.md. Variances count squared steps of 2^-10.
1. For each row and number of stores: the pieces missed, the bound of Lemma 2, and the lists that Lemma 3 needs, over 2,000 draws of the missing sum (400 where no list is counted).
2. The family of 30,000 holder sets: all sets of 8 to 16 parties, by the number of pieces that they miss.
3. Plays in the ring of ML-DSA-65. Each missing piece is a discrete Gaussian, and the held pieces are one known vector of their summed variance.
   The attack reads the public key, t0, the fraction and this vector. A play counts if it finds the key and a FIPS 204 verifier takes its signature.
   A play of Lemma 3 lists all guesses up to a cut on the surprise, and stops the script if the premise on columns fails.
"""
import hashlib
import importlib
import re
import sys
from math import comb, erfc, log2, sqrt
from pathlib import Path

import numpy as np
from numba import njit

from rime_wider_checks import family, rows

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "rime"))
M = importlib.import_module("_mldsa")

PS, Q, Z, G = M.SETS[65], M.Q, M.ZETAS, 1024
rng = np.random.default_rng(1)
MIX = rng.integers(0, 2**63, 15).astype(np.uint64) * np.uint64(2) + np.uint64(1)
bad = 0


def check(text, holds):
    global bad
    bad += not holds
    print(("ok   " if holds else "FAIL ") + text, flush=True)


def gauss(var, n):
    k = np.arange(-int(14 * sqrt(var)) - 1, int(14 * sqrt(var)) + 2)
    c = np.cumsum(np.exp(-k * k / (2 * var)))
    return k[np.searchsorted(c / c[-1], rng.random(n))]


def residue(x):
    return (x + G // 2) % G - G // 2


def masses(u, var):
    """The chance of each integer part from -8 to 8, given the residues."""
    w = np.exp(-((u[:, None] + G * np.arange(-8, 9))**2 - u[:, None]**2) / (2 * var))
    return w / w.sum(1, keepdims=True)


def lemma2(var):
    return min(1.0, 1.001 * (15 * (256 * erfc(511 / sqrt(2 * var)))**2 + 256 / (Q - 1)))


@njit
def rank(cost, budget, step=0.05):
    """log2 of an upper bound on the number of guesses whose costs sum to the budget or less: each cost is rounded down to a step."""
    count = np.zeros(int(budget / step) + 2)
    count[0] = 1.0
    for row in cost:
        new = np.zeros(len(count))
        for c in row:
            if c <= budget + step:
                b = int(c / step)
                new[b:] += count[:len(count) - b]
        count = new
    return np.log2(count.sum())


def draw(var, draws):
    """For each draw: wrong first guesses, the surprise, that of the larger half, and log2 of the lengths that one list and two lists need."""
    out = []
    for _ in range(draws):
        x = gauss(var, PS.n2)
        u = residue(x)
        at = np.argsort(np.abs(u), kind="stable")[:PS.n1]
        e, w = ((x - u) // G)[at] + 8, masses(u[at], var)
        cost = np.log2(w[:, 8:9] / np.maximum(w, 1e-300))
        true = cost[np.arange(PS.n1), e]
        ranks = [rank(cost[h::n].copy(), true[h::n].sum()) if var < 300**2 else np.nan for h, n in ((0, 1), (0, 2), (1, 2))]
        bits = true - np.log2(w[:, 8])
        out.append(((e != 8).sum(), bits.sum(), max(bits[0::2].sum(), bits[1::2].sum()), ranks[0], max(ranks[1:])))
    return np.array(out).T


def surprise(var):
    wrong, bits, _, one, two = draw(var, 2000 if 150**2 < var < 300**2 else 400)
    return wrong.mean(), np.median(bits), *np.quantile(one, [0.5, 0.9]), *np.quantile(two, [0.5, 0.9])


@njit
def jordan(a, n):
    """Brings the first n columns to the identity modulo q, in place. False if they are dependent."""
    for c in range(n):
        p = c
        while p < n and a[p, c] == 0:
            p += 1
        if p == n:
            return False
        row, inverse, base, e = a[p].copy(), 1, a[p, c], Q - 2
        a[p] = a[c]
        while e:
            if e & 1:
                inverse = inverse * base % Q
            base, e = base * base % Q, e >> 1
        row = row * inverse % Q
        a[c] = row
        for r in range(n):
            x = a[r, c]
            if r != c and x:
                for k in range(c, a.shape[1]):
                    a[r, k] = (a[r, k] + (Q - x) * row[k]) % Q
    return True


def solve(ahat, keep, right):
    """y with A y = right on five of the six rows, root by root, or None."""
    rhat, y = np.stack([M.ntt(right[256 * r:256 * r + 256] % Q, Z) for r in keep]), np.empty((5, 256), np.int64)
    for j in range(256):
        a = np.column_stack([ahat[keep, :, j], rhat[:, j]])
        if not jordan(a, 5):
            return None
        y[:, j] = a[:, 5]
    return M.centred(np.concatenate([M.intt(p, Z) for p in y]))


@njit
def guesses(cost, place, column, start, budget, most):
    """All sets of moves at distinct places with a total cost up to the budget, as a tree: parent, last move, and start less their columns."""
    parent, last, spent = np.empty(most, np.int32), np.empty(most, np.int32), np.empty(most, np.float64)
    value = np.empty((most, len(start)), np.int32)
    parent[0], last[0], spent[0], n, at = -1, -1, 0.0, 1, 0
    value[0] = start
    while at < n:
        for m in range(last[at] + 1, len(cost)):
            if spent[at] + cost[m] > budget or n == most:
                break
            up = at
            while up > 0 and place[last[up]] != place[m]:
                up = parent[up]
            if up == 0:
                parent[n], last[n], spent[n] = at, m, spent[at] + cost[m]
                for k in range(len(start)):
                    value[n, k] = (value[at, k] - column[m, k]) % Q
                n += 1
        at += 1
    return parent[:n], last[:n], value[:n]


class Key:
    """A key, its record and the sum of the pieces that the stores hold."""

    def __init__(self, piece, pieces, missed):
        dev = np.sqrt(np.repeat(piece, [PS.n1, PS.n2]) * float(pieces - missed))
        self.held = np.rint(rng.standard_normal(len(dev)) * dev).astype(np.int64)
        total = self.held + sum(np.concatenate([gauss(piece[0], PS.n1), gauss(piece[1], PS.n2)]) for _ in range(missed))
        self.s, rho = total // G, rng.bytes(32)
        t1, t0 = M.power2round((M.mat_vec(M.expand_a(PS, rho), self.s[:PS.n1], Z) + self.s[PS.n1:]) % Q)
        self.record = (rho, t1, t0, total % G)
        self.missing = (total - self.held)[PS.n1:]

    def within(self, var, lists, bits):
        """Whether the true guess lies within the cut on each list."""
        u = residue(self.missing)
        at = np.argsort(np.abs(u), kind="stable")[:PS.n1]
        s = -np.log2(masses(u[at], var)[np.arange(PS.n1), ((self.missing - u) // G)[at] + 8])
        return all(s[h::lists].sum() <= bits for h in range(lists))


class Stores:
    """The attacker, on the record and the held sum alone."""

    def __init__(self, record, held, var):
        self.rho, self.t1, t0, fraction = record
        self.ahat, self.t, self.var = M.expand_a(PS, self.rho), ((self.t1 << 13) + t0) % Q, var
        self.u = residue(fraction - held)
        self.centre = (held + self.u - fraction) // G
        self.b = (self.t - self.image(self.centre[:PS.n1]) - self.centre[PS.n1:]) % Q

    def image(self, y):
        return M.mat_vec(self.ahat, y, Z)

    def finish(self, keep, e2):
        e1 = solve(self.ahat, keep, self.b - e2)
        if e1 is None:
            return None
        e = np.concatenate([e1, M.centred(self.b - self.image(e1))])
        return self.centre + e if np.abs(e1).max() <= 64 and np.abs(e[PS.n1:]).max() <= 8 else None

    def rounding(self):
        """Lemma 2."""
        found = (self.finish([r for r in range(6) if r != out], 0 * self.b) for out in range(6))
        return next((s for s in found if s is not None), None)

    def equations(self):
        """The 256 equations on e2 alone, solved for its 256 least sure places: e2[free] = right - m e2[sure]."""
        g = np.empty((5, 256), np.int64)
        for j in range(256):
            a = np.column_stack([self.ahat[:5, :, j].T, self.ahat[5, :, j]])
            assert jordan(a, 5)
            g[:, j] = a[:, 5]
        h = np.zeros((256, PS.n2), np.int64)
        for r in range(5):
            p = M.intt(g[r], Z)
            for m in range(256):
                h[:, 256 * r + m] = -np.concatenate([-p[256 - m:], p[:256 - m]]) % Q
        h[:, 1280:] = np.eye(256, dtype=np.int64)
        right = np.array([sum(int(x) * int(y) for x, y in zip(row, self.b)) % Q for row in h])
        order = np.argsort(np.abs(self.u[PS.n1:]), kind="stable")
        sure, free = order[:PS.n1], order[PS.n1:]
        a = np.column_stack([h[:, free], h[:, sure], right])
        assert jordan(a, 256), "dependent columns"
        return sure, free, a[:, 256:-1], a[:, -1]

    def ordered(self, lists, bits):
        """Lemma 3, with one list or two, each of all guesses with a surprise up to 'bits'. Gives the key and the longest list."""
        sure, free, m, right = self.equations()
        w = masses(self.u[PS.n1:][sure], self.var)
        trees = []
        for half in range(lists):
            at = np.arange(half, PS.n1, lists)
            budget = bits + np.log2(w[at, 8]).sum()
            if budget < 0:
                return None, 0
            place, sign = np.tile(at, 16), np.repeat(np.setdiff1d(np.arange(-8, 9), 0), len(at))
            cost = np.log2(w[place, 8] / np.maximum(w[place, 8 + sign], 1e-300))
            o = np.argsort(cost)[:(cost <= budget).sum()]
            place, sign, cost = place[o], sign[o], cost[o]
            column = (m[:15, place] * sign).T * (1 - 2 * half) % Q
            trees.append((place, sign, *guesses(cost, place, column, right[:15] * (1 - half), budget, 1 << bits)))
        if lists == 1:
            pairs = [(n,) for n in np.flatnonzero(np.abs(M.centred(trees[0][4].astype(np.int64))).max(1) <= 8)]
        else:
            cells = lambda t, shift: ((t[4].astype(np.int64) + shift) % Q >> 9).astype(np.uint64) @ MIX  # a hash of the 15 cells
            pairs = (p for l in range(32) for p in zip(*np.intersect1d(*(cells(t, 16 * l) for t in trees), return_indices=True)[1:]))
        for nodes in pairs:
            e2 = np.zeros(PS.n2, np.int64)
            for (place, sign, parent, last, _), n in zip(trees, nodes):
                while n > 0:
                    e2[sure[place[last[n]]]] = sign[last[n]]
                    n = parent[n]
            e2[free] = M.centred(right - m @ e2[sure])
            s = self.finish(list(range(5)), e2) if np.abs(e2).max() <= 8 else None
            if s is not None:
                return s, max(len(t[2]) for t in trees)
        return None, max(len(t[2]) for t in trees)

    def sign(self, s, msg):
        """Lemma 4. Gives the signature and the number of nonces drawn."""
        pk = M.pk_encode(self.rho, self.t1)
        mu = M.message_hash(pk, b"", msg)
        for drawn in range(1, 100):
            y = rng.integers(-2**18, 2**18 + 1, PS.n1)
            w1 = M.decompose(PS, self.image(y))[0]
            ctilde = hashlib.shake_256(mu + M.w1_encode(PS, w1)).digest(PS.ctilde)
            c = M.sample_in_ball(PS, ctilde)
            z = y + M.times(c, s[:PS.n1])
            h = M.decompose(PS, (self.image(z) - M.times(c, self.t1 << 13)) % Q)[0] != w1
            if h.sum() <= PS.omega:
                return pk, M.sig_encode(PS, ctilde, z, h), drawn


def play(piece, pieces, missed, keys, lists=0, bits=0):
    """Keys found, signatures taken, the same on another message, nonces drawn, the longest list, keys within the cut, and plays where found and within differ."""
    out = np.zeros(7, np.int64)
    for _ in range(keys):
        key = Key(piece, pieces, missed)
        stores = Stores(key.record, key.held, missed * piece[1])
        s, n = stores.ordered(lists, bits) if lists else (stores.rounding(), 0)
        within = lists and key.within(missed * piece[1], lists, bits)
        out[4:] = max(out[4], n), out[5] + within, out[6] + (lists and within != (s is not None))
        if s is not None:
            pk, sig, drawn = stores.sign(s, b"not approved")
            out[:4] += (s == key.s).all(), M.stock_verify(PS, pk, b"", b"not approved", sig), M.stock_verify(PS, pk, b"", b"another", sig), drawn
    return out


ramp = {(r["T"], r["N"], r["family"]): r["piece"] for r in rows()}
table = (HERE.parents[2] / "specs" / "pingo.md").read_text().split("**Table 2.**")[1].split("**Table 3.**")[0]
pingo = {(int(t), int(n)): [int(x.replace(",", "")) for x in (a, b)] for n, t, a, b in re.findall(r"\| (\d+) \| (\d+) \| \d \| ([\d,]+); ([\d,]+) \|", table)}
ALL = [("ramp", T, N, ramp[T, N, 0]) for T, N in ((7, 10), (9, 13), (13, 19), (17, 25))] + [("Pingo", T, N, pingo[T, N]) for T, N in ((13, 19), (17, 25))]
FAMILY = ramp[17, 25, 30000]

print("1. Key, T of N | stores | pieces missed | deviation of the second part in steps | bound of Lemma 2 | wrong first guesses |"
      " median surprise in bits | log2 of the length that one list needs: median, 90% point | the same for two lists")
line = lambda head, j, v: print(("   %s | %d | %.1f | %.1e | %.1f | %.0f | %.0f, %.0f | %.0f, %.0f" % (head, j, sqrt(j * v), lemma2(j * v), *surprise(j * v))).replace("nan", "-"), flush=True)
for name, T, N, piece in ALL:
    for k in range(T - 1, T - 5, -1):
        j = comb(N - k, N - T + 1)
        line("%s, %d of %d | %d" % (name, T, N, k), j, piece[1])
        if j * piece[1] > 300**2:
            break
for j in (1, 2, 3):
    line("ramp, the family | see 2", j, FAMILY[1])
wrong, bits, _, one, _ = draw(FAMILY[1], 10000)
print("   one piece missed on the family, 10,000 draws: no wrong first guess in %.3f; log2 of the length of one list at the 99%% and 99.9%% points, and the largest: %.0f, %.0f, %.0f"
      % ((wrong == 0).mean(), *np.quantile(one, [0.99, 0.999, 1])))
check("the bound of Lemma 2 is under 4e-4 for 12 of 19 and 5e-5 for 15 of 25, and under 3e-3 and 1e-4 on Pingo's rows",
      lemma2(ramp[13, 19, 0][1]) < 4e-4 and lemma2(10 * ramp[17, 25, 0][1]) < 5e-5 and lemma2(pingo[13, 19][1]) < 3e-3 and lemma2(10 * pingo[17, 25][1]) < 1e-4)
tail = lambda bounds, m, piece: sum(2 * n * np.exp(-(x * G)**2 / (2.0 * m * v)) for x, n, v in zip(bounds, (PS.n1, PS.n2), piece))
far = max(tail((64, 8), j, p) for j, p in [(1, ramp[13, 19, 0]), (55, ramp[17, 25, 0]), (1, pingo[13, 19]), (55, pingo[17, 25]), (2, FAMILY)])
size = max(tail((4799, 1099), m, p) for m, p in [(comb(N, T - 1), p) for _, T, N, p in ALL] + [(30000, FAMILY)])
check("an integer part above 64 or 8 has chance 2^%.0f at most where a lemma is used, and a key coefficient above 4,800 or 1,100 has 2^%.0f on all rows" % (log2(far), log2(size)),
      far + size < 2.0**-200)
roots = [max(j for j in range(257) if Q**j <= length**256) for length in (256, 2048)]
kernel = [257**1280 * 33**1536 * 2**5000 < Q**(6 * (256 - roots[0])), 257**1280 * 2**8000 < Q**(6 * (256 - roots[1]))]
check("Lemma 1: at most %d and %d roots, and the two counts lie under 2^-5000 and 2^-8000" % tuple(roots), roots == [89, 122] and all(kernel))
check("Lemma 4: 2^18 + 49 * 4,800 lies under gamma1 - beta, and 49 (4,096 + 1,100) is at most gamma2", 2**18 + 49 * 4800 < PS.gamma1 - PS.beta and 49 * (4096 + 1100) <= PS.gamma2)

print("2. The family: parties | sets | least and most pieces missed | sets that miss 0, 1 and 2 | share that misses none, at most one, at most two")
holders = family(25, 17, 30000)
count, ones = np.zeros(1 << 25, np.uint16), np.zeros(1 << 25, np.uint8)
np.add.at(count, holders, 1)
for b in range(25):
    count.reshape(-1, 2, 1 << b)[:, 1, :] += count.reshape(-1, 2, 1 << b)[:, 0, :]
    ones.reshape(-1, 2, 1 << b)[:, 1, :] += 1
for k in range(8, 17):
    x = count[ones == 25 - k]
    print("   %d | %s | %d, %d | %s | %s" % (k, f"{len(x):,}", x.min(), x.max(), ", ".join(f"{(x == a).sum():,}" for a in range(3)), ", ".join("%.4f" % (x <= a).mean() for a in range(3))))
outside = rng.integers(0, 1 << 25, 300)
check("control: the sums over subsets agree with direct counts on 300 sets", all(count[o] == ((holders & ~o) == 0).sum() for o in outside))
del count, ones

print("3. Plays: method | key, stores | keys found | signatures taken; on another message | nonces drawn | longest list | keys within the cut; the share over 2,000 draws")
show = lambda head, keys, r, tail="": print("   %s | %d of %d | %d; %d | %d | %d%s" % (head, r[0], keys, *r[1:5], tail), flush=True)
for name, T, N, piece in ALL[2:]:
    k = {19: 12, 25: 15}[N]
    won, lost = (play(piece, comb(N, T - 1), comb(N - n, N - T + 1), 20) for n in (k, k - 1))
    show("Lemma 2 | %s, %d of %d" % (name, k, N), 20, won)
    show("Lemma 2, control | %s, %d of %d" % (name, k - 1, N), 20, lost)
    check("each key is found and signs, and one store fewer finds none", tuple(won[:3]) == (20, 20, 0) and tuple(lost[:2]) == (0, 0))
for head, piece, pieces, missed, keys, lists in (("the family, one piece missed", FAMILY, 30000, 1, 50, 1), ("45 pieces of the ramp at 17 of 25, a test of the method", ramp[17, 25, 0], comb(25, 16), 45, 30, 1),
                                                 ("the same", ramp[17, 25, 0], comb(25, 16), 45, 30, 2)):
    r = play(piece, pieces, missed, keys, lists, 21)
    show("Lemma 3 (%s), cut at 21 bits | %s" % ("ab"[lists - 1], head), keys, r, " | %d; %.2f" % (r[5], (draw(missed * piece[1], 2000)[lists] <= 21).mean()))
    check("a key is found exactly when it lies within the cut, and it signs", r[6] == 0 and r[0] == r[1] == r[5] > 0 and r[2] == 0)
sys.exit(bad > 0)
