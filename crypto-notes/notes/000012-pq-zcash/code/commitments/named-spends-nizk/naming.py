"""Theorem 1 and Proposition 7, with ideal signatures.

A literal is a pair (variable, value), true when the variable has that value.
Part 1 walks from a real proof to a simulated one and tests every move.
Part 2 takes the pattern of an unsatisfiable formula. No choice of signers
fills it, but vectors do, and we check them in exact arithmetic.
"""

from fractions import Fraction
import itertools
import random

import numpy as np


def planted_formula(rng, n, m, offset, solution):
    """m clauses of 3 literals on variables offset..offset+n-1, all satisfied by solution."""
    clauses = []
    while len(clauses) < m:
        clause = [(offset + v, rng.random() < 0.5) for v in rng.sample(range(n), 3)]
        if any(solution[v - offset] == b for v, b in clause):
            clauses.append(clause)
    return clauses


class Proof:
    """An assignment, and for each clause the true literal at which it points."""

    def __init__(self, clauses, assignment, pointers):
        self.clauses, self.value, self.points = clauses, assignment, pointers
        self.moves = 0

    def true(self, literal):
        return self.value[literal[0]] == literal[1]

    def flip(self, variable, value):
        if self.value[variable] != value:
            assert all(v != variable for v, _ in self.points), "a clause points at it"
            self.value[variable] = value
            self.moves += 1

    def repoint(self, j, literal):
        assert literal in self.clauses[j] and self.true(literal) and self.true(self.points[j])
        self.points[j] = literal
        self.moves += 1


def walk(rng, n, m):
    """The walk of Theorem 1. Returns its number of moves."""
    witness = [rng.random() < 0.5 for _ in range(n)]
    trapdoor = [rng.random() < 0.5 for _ in range(n)]
    phi = planted_formula(rng, n, m, 0, witness)
    psi = planted_formula(rng, n, m, n, trapdoor)
    s = 2 * n
    clauses = [c + [(s, True)] for c in phi] + [c + [(s, False)] for c in psi]
    pointers = [next(l for l in c if witness[l[0]] == l[1]) for c in phi] + [(s, False)] * m
    proof = Proof(clauses, witness + [False] * n + [False], pointers)
    for v in range(n):
        proof.flip(n + v, trapdoor[v])
    for j, c in enumerate(psi):
        proof.repoint(m + j, next(l for l in c if proof.true(l)))
    proof.flip(s, True)
    for j in range(m):
        proof.repoint(j, (s, True))
    for v in range(n):
        proof.flip(v, False)
    assert proof.value[:n] == [False] * n and proof.points[:m] == [(s, True)] * m
    return proof.moves


def false_pattern():
    """All 8 clauses on 3 variables, on both sides of the selector (variable 6)."""

    def every_clause(offset):
        return [[(offset + i, b[i]) for i in range(3)] for b in itertools.product((0, 1), repeat=3)]

    clauses = [c + [(6, 1)] for c in every_clause(0)] + [c + [(6, 0)] for c in every_clause(3)]
    key = lambda v, b: 2 * v + b
    rings = [[key(v, 0), key(v, 1)] for v in range(7)] + [[key(*l) for l in c] for c in clauses]
    lists = [(7 + j, v) for j, c in enumerate(clauses) for v, _ in c]
    return rings, lists


def signers_exist(rings, lists):
    """Can each signature take a signer from its ring, other than those of its list?"""
    for spent in itertools.product(*rings[:7]):
        barred = lambda i: {spent[v] for j, v in lists if j == i}
        if all(set(rings[i]) - barred(i) for i in range(7, len(rings))):
            return True
    return False


def round_down(vectors, bits=24):
    """Rational vectors, each coordinate rounded toward zero, so that lengths do not grow."""
    return [[Fraction(int(x * 2**bits), 2**bits) for x in row] for row in vectors]


def find_vectors(rings, lists, simplex, target, steps=60000):
    """Gradient descent on the violated constraints <u, e_b> <= -target and <u, u'> <= -target."""
    u = np.random.default_rng(0).normal(size=(len(rings), simplex.shape[1]))
    u /= np.linalg.norm(u, axis=1, keepdims=True)
    outside = np.ones((len(rings), len(simplex)))
    listed = np.zeros((len(rings), len(rings)))
    for i, ring in enumerate(rings):
        outside[i, ring] = 0
    for i, j in lists:
        listed[i, j] = listed[j, i] = 1
    for _ in range(steps):
        gradient = (np.maximum(u @ simplex.T + target, 0) * outside) @ simplex
        gradient += (np.maximum(u @ u.T + target, 0) * listed) @ u
        u -= 0.3 * gradient
        u /= np.linalg.norm(u, axis=1, keepdims=True)
    return u * (1 - 1e-9)


def main():
    rng = random.Random(3)
    n, m, runs = 6, 14, 300
    moves = [walk(rng, n, m) for _ in range(runs)]
    print(f"Theorem 1: {runs} walks, all moves legal, at most {max(moves)} moves," f" bound {2 * n + 1 + 2 * m}")

    rings, lists = false_pattern()
    k = 14
    print(f"false pattern: {k} keys, {len(rings)} signatures, signers exist:", signers_exist(rings, lists))

    c = 1 / (k - Fraction(1, 2))
    theta = Fraction(1, k - 1) - c
    simplex = np.eye(k) - 1 / k
    simplex = np.hstack([simplex / np.linalg.norm(simplex[0]), np.zeros((k, len(rings)))])
    e = round_down(simplex * (1 - 1e-9))
    u = round_down(find_vectors(rings, lists, np.array(e, dtype=float), float(c + theta / 4)))
    dot = lambda x, y: sum(a * b for a, b in zip(x, y))
    assert all(dot(x, x) <= 1 for x in e + u)
    assert all(dot(x, y) <= -c - theta / 2 for x, y in itertools.combinations(e, 2))
    rule2 = max(dot(u[i], e[b]) for i, ring in enumerate(rings) for b in range(k) if b not in ring)
    rule3 = max(dot(u[i], u[j]) for i, j in lists)
    print(f"c = {c} = {float(c):.5f}, theta = {theta}")
    print(f"largest product under rule 2: {float(rule2):.4f}, under rule 3: {float(rule3):.4f}")
    print("rules 2 and 3 hold exactly:", rule2 <= -c and rule3 <= -c)


if __name__ == "__main__":
    main()
