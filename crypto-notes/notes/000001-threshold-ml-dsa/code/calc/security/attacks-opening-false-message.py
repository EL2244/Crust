"""A false claim passes a Merkle opening once all queries fall in a set that the prover chose.

Run: python3 attacks-opening-false-message.py   (about a minute)
Models: the attack behind proofs/merkle-openings.md, on one level, over the field of 2^31 - 1
elements. A table of kappa rows and 2^k columns is committed by a Reed-Solomon code in n leaves under a Merkle tree.
The claim is an inner product of the table with public weights. Each of k rounds folds pairs of columns. The prover
then sends the folded message, a nonce that passes g bits of grinding fixes t leaves, and the verifier tests the
message on these leaves and on the running claim.
  Plain form: the class of that file. A fold is (1 - r) g0 + r g1, and the message has kappa coefficients.
  Built form: Open of specs/aggregate-proof-system.md, section 7, at its last level. A fold is (1 - r) g0 +
  (r + beta Z) g1, the message has kappa + k coefficients, and each round brings five sampled values. Both k = 6 and
  k = 5 run as a last level. At an earlier level the prover commits the bent message and goes on truly for it, which
  the script does not play.
Move 1. The prover commits a true table and states a false claim. It sends the true round messages, so the running
claim stays false by a known amount. To the true message it adds the multiple of a polynomial that makes up this
amount. The polynomial vanishes on a set S of leaves and on the last sampled points, so S has kappa - 1 leaves in the
plain form and kappa + k - 6 in the built one. The prover tries nonces until all queries lie in S, which takes
2^g (n / |S|)^t hash calls in the mean. Controls: one more leaf in S, where the equations for the message have no
solution and nothing goes to the verifier, and a message that misses the sampled values.
Move 2. The words u / (X - a) and 1 / (X - a), with a outside the domain, fold to a codeword for one challenge in
|E|. They are far from the code: where f fits 1 / (X - a), the polynomial (X - a) f - 1 has a root, and it has at
most kappa roots. Control: random words.
Stand-ins: small sizes, one prime field and monomials for the binary fields and the basis of the specification, no
grinding inside the rounds, and a verifier that takes the last inner product whole. SHA-256 makes the tree, the
challenges and the queries.
"""
import hashlib
import itertools
from math import log2

import numpy as np

from _mldsa65 import report, solve

P, SAMPLES = 2**31 - 1, 5


def sha(*parts):
    return hashlib.sha256(b"".join(parts)).digest()


def octets(values):
    return np.asarray(values, dtype=np.int64).tobytes()


def powers(x, count, p=P):
    return np.array([pow(int(x), i, p) for i in range(count)], dtype=np.int64)


def dot(a, b):
    return int((a * b % P).sum() % P)


def vanishing(points):
    """The coefficients of the product of X - x, lowest first."""
    out = np.array([1], dtype=np.int64)
    for x in points:
        out = (np.append(0, out) - x * np.append(out, 0)) % P
    return out


class Tree:
    def __init__(self, rows):
        self.levels = [[sha(b"leaf", octets(row)) for row in rows]]
        while len(self.levels[-1]) > 1:
            low = self.levels[-1]
            self.levels.append([sha(b"node", low[i], low[i + 1]) for i in range(0, len(low), 2)])
        self.root = self.levels[-1][0]

    def path(self, x):
        return [level[(x >> h) ^ 1] for h, level in enumerate(self.levels[:-1])]


def climbs(root, x, row, path):
    node = sha(b"leaf", octets(row))
    for h, other in enumerate(path):
        node = sha(b"node", other, node) if x >> h & 1 else sha(b"node", node, other)
    return node == root


class Rounds:
    """What prover and verifier both compute: the transcript, the running claim and the weights."""

    def __init__(self, shape, weights, claim, root):
        self.kappa, self.k, self.n, self.t, self.g, self.built = shape
        self.size = self.kappa + self.k * self.built
        self.w = np.zeros((self.size, 2**self.k), dtype=np.int64)
        self.w[:self.kappa] = weights
        self.claim, self.state, self.folds = claim, sha(repr(shape).encode(), octets(weights), octets([claim]), root), []

    def absorb(self, values):
        self.state = sha(self.state, octets(values))

    def draw(self, count):
        self.state = sha(self.state, b"draw")
        stream = hashlib.shake_256(self.state).digest(8 * count)
        return [int.from_bytes(stream[8 * i:8 * i + 8], "little") % P for i in range(count)]

    def points(self):
        flat = self.draw(2 * SAMPLES) if self.built else []
        return list(zip(flat[0::2], flat[1::2]))

    def fold(self, c0, c2, e0, e1, points, halves):
        """One round. Returns the challenges and the sampled values of the folded columns."""
        self.absorb([c0, c2, e0, e1])
        r, beta = self.draw(2)
        beta *= self.built
        c1 = self.claim - 2 * c0 - c2
        self.claim = (c0 + r * (c1 + r * c2) + beta * ((1 - r) * e0 + r * e1)) % P
        half = self.w.shape[1] // 2
        self.w = ((1 - r) % P * self.w[:, :half] + r * self.w[:, half:]) % P
        self.folds.append((r, beta))
        return r, beta, [((1 - r) * a + (r + beta * z) * b) % P for (z, _), (a, b) in zip(points, halves)]

    def merge(self, points, values):
        """Adds the sampled values to the claim under fresh factors."""
        for (z, y), v, eta in zip(points, values, self.draw(len(points))):
            self.claim = (self.claim + eta * v) % P
            self.w = (self.w + eta * (powers(z, self.size)[:, None] * powers(y, self.w.shape[1])[None, :] % P)) % P

    def queries(self, nonce):
        """The leaves that a nonce fixes, or None if it fails the grinding. One hash call."""
        word = int.from_bytes(sha(self.state, octets([nonce])), "little")
        if word % 2**self.g:
            return None
        return [(word >> (32 + 16 * i)) % self.n for i in range(self.t)]


def verify(shape, weights, claim, proof):
    v = Rounds(shape, weights, claim, proof["root"])
    points = v.points()
    v.absorb(proof["halves"][0])
    for i in range(v.k):
        values = v.fold(*proof["rounds"][i], points, proof["halves"][i])[2]
        old = points
        if i < v.k - 1:
            points = v.points()
            v.absorb(proof["halves"][i + 1])
            v.merge(old, values)
    message = proof["message"]
    v.absorb(message)
    leaves = v.queries(proof["nonce"])
    if len(message) != v.size or leaves is None or any(len(h) != SAMPLES * v.built for h in proof["halves"]):
        return "grinding"
    v.absorb([proof["nonce"]])
    v.merge(old, values)
    for x in leaves:
        row, path = proof["rows"][x]
        if not climbs(proof["root"], x, row, path):
            return "path"
        for r, beta in v.folds:
            row = ((1 - r) % P * row[:len(row) // 2] + (r + beta * (x + 1)) % P * row[len(row) // 2:]) % P
        if row[0] != dot(message, powers(x + 1, v.size)):
            return "leaf"
    return "accepted" if dot(v.w[:, 0], message) == v.claim else "claim"


def prove(shape, weights, table, claim, fit=None, meet=True):
    """The prover. With fit it bends the message to the claim and keeps it true on the first fit leaves.
    Returns the proof and the count of hash calls for the nonce, or None if no such message exists."""
    kappa, k, n = shape[:3]
    code = np.stack([powers(x + 1, kappa) for x in range(n)])          # leaf x holds the values at x + 1
    rows = np.stack([(code * table[:, j] % P).sum(1) % P for j in range(2**k)], 1)
    tree = Tree(rows)
    p = Rounds(shape, weights, claim, tree.root)
    g = np.zeros_like(p.w)
    g[:kappa] = table

    def halves(points):
        at = lambda cols, z, y: dot((cols * powers(z, p.size)[:, None] % P).sum(0) % P, powers(y, cols.shape[1]))
        return [(at(g[:, :g.shape[1] // 2], z, y), at(g[:, g.shape[1] // 2:], z, y)) for z, y in points]

    points = p.points()
    proof = dict(root=tree.root, halves=[halves(points)], rounds=[])
    p.absorb(proof["halves"][0])
    for i in range(k):
        half = g.shape[1] // 2
        g0, g1, wa, wb = g[:, :half], g[:, half:], p.w[:, :half], p.w[:, half:]
        up = np.roll(g1, 1, 0) * p.built                               # Z g1: the top row of g1 is zero
        proof["rounds"].append((dot(g0, wa), dot((g1 - g0) % P, (wb - wa) % P), dot(up, wa), dot(up, wb)))
        r, beta, values = p.fold(*proof["rounds"][-1], points, proof["halves"][-1])
        g, old = ((1 - r) % P * g0 % P + r * g1 % P + beta * up % P) % P, points
        if i < k - 1:
            points = p.points()
            proof["halves"].append(halves(points))
            p.absorb(proof["halves"][-1])
            p.merge(old, values)
    message = g[:, 0]
    if fit is not None:
        roots = [x + 1 for x in range(fit)] + [z for z, _ in old] * meet
        lack = (p.claim - dot(p.w[:, 0], message)) % P
        if len(roots) >= p.size:  # the claim and the roots give more equations than the message has unknowns
            system = np.stack([p.w[:, 0]] + [powers(x, p.size) for x in roots])
            return None if not solve(system, np.append(lack, np.zeros(len(roots), dtype=np.int64)), P)[1] else "solved"
        extra = np.append(vanishing(roots), np.zeros(p.size - len(roots) - 1, dtype=np.int64))
        message = (message + lack * pow(dot(p.w[:, 0], extra), -1, P) % P * extra) % P
    p.absorb(message)
    for nonce in itertools.count():
        leaves = p.queries(nonce)
        if leaves is not None and (fit is None or max(leaves) < fit):
            proof.update(message=message, nonce=nonce, rows={x: (rows[x], tree.path(x)) for x in leaves})
            return proof, nonce + 1


def case(shape, seed):
    rng = np.random.default_rng(seed)
    weights, table = rng.integers(0, P, (2, shape[0], 2**shape[1]))
    return weights, table, dot(weights, table)


RUNS = 200
for shape in ((16, 3, 64, 3, 2, 0), (32, 3, 256, 2, 4, 0), (16, 6, 64, 3, 2, 1), (16, 5, 64, 3, 2, 1), (32, 5, 256, 2, 4, 1)):
    kappa, k, n, t, g, built = shape
    fit = kappa + k - 6 if built else kappa - 1
    name = f"{'built' if built else 'plain'}, kappa {kappa}, k {k}, n {n}, t {t}, g {g}"
    weights, table, claim = case(shape, 0)
    assert verify(shape, weights, claim, prove(shape, weights, table, claim)[0]) == "accepted"
    assert verify(shape, weights, claim + 1, prove(shape, weights, table, claim + 1)[0]) == "claim"
    calls, passed = 0, 0
    for seed in range(RUNS):
        weights, table, claim = case(shape, seed)
        proof, tried = prove(shape, weights, table, (claim + 1) % P, fit)
        calls, passed = calls + tried, passed + (verify(shape, weights, (claim + 1) % P, proof) == "accepted")
    text = f"move 1, {name}: {fit} leaves, {calls / RUNS:.0f} calls in the mean of {RUNS} runs, {2**g * (n / fit)**t:.0f} by the rule"
    report("event", text, passed == RUNS, ("false claims accepted", "refused"))
    report("control", f"move 1, {name}: {fit + 1} leaves", prove(shape, weights, table, claim + 1, fit + 1), ("solved", "no message fits"))
    if built:
        verdict = verify(shape, weights, claim + 1, prove(shape, weights, table, claim + 1, fit + SAMPLES, False)[0])
        report("control", f"move 1, {name}: {fit + SAMPLES} leaves and no sampled value", verdict == "accepted", ("accepted", f"refused at the {verdict}"))
for rows, k, leaves, t in ((14, 6, 25, 21), (9, 5, 24, 16)):  # the two levels of system 24
    print(f"scaled  | 2^{rows} rows, k {k}, 2^{leaves} leaves, t {t}: a nonce that passes puts all queries in S with chance 2^-{t * log2(2**leaves / (2**rows + k - 6)):.1f}")

for p, n, kappa in ((257, 16, 4), (769, 128, 16)):
    xs, rng = np.arange(1, n + 1), np.random.default_rng(p)
    for kind in ("event", "control"):
        pole = np.array([pow(int(x) - (n + 5), -1, p) for x in xs])
        g0, g1 = (7 * pole % p, pole) if kind == "event" else rng.integers(0, p, (2, n))
        for twist in (0, 1):
            size = kappa + twist
            code = np.stack([powers(x, n, p) for x in xs])
            rest = np.stack([solve(code, np.eye(n, dtype=np.int64)[i], p)[0][size:] for i in range(n)], 1)  # zero on codewords
            a, b, c = rest @ g0 % p, rest @ g1 % p, rest @ (xs * g1 % p) % p
            r = np.arange(p)[:, None]
            hits = sum(int((~(((1 - r) * a + r * b + beta * c) % p).any(1)).sum()) for beta in range(p if twist else 1))
            total = p**(1 + twist)
            text = f"move 2, field of {p}, {n} leaves, fold {'with' if twist else 'without'} Z: {hits} of {total} challenges give a codeword"
            report(kind, text, hits * p == total, ("one in |E|", "none" if hits == 0 else "another share"))
        if kind == "event":
            drawn = [rng.choice(n, kappa + 1, replace=False) for _ in range(200)]
            sets = drawn if n > 16 else [list(s) for s in itertools.combinations(range(n), kappa + 1)]
            fits = sum(solve(code[s][:, :kappa], pole[s], p)[1] for s in sets)
            print(f"distance | field of {p}: 1 / (X - a) fits a codeword on {fits} of {len(sets)} {'drawn' if n > 16 else 'possible'} sets of {kappa + 1} leaves")
            assert fits == 0
