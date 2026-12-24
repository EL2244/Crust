"""Proposition 4(b): two outer proofs made with the same randomness show both witnesses.

Toy sizes, with a uniform (hiding) key A_Z and SHA-256 in place of the hash H. The attack
reads only what the two proofs publish.
"""

import hashlib
import random

rows, a = 2, 8  # n + 1 and log2 q
q = 1 << a
m = 3 * rows * a
N, L = 7, 16  # nodes and repetitions
ENTRIES = [(j, k) for j in range(N) for k in range(N)]


def random_cycle(rng):
    order = list(range(N))
    rng.shuffle(order)
    return {(order[i], order[(i + 1) % N]) for i in range(N)}


def commit(A, bit, rho):
    cell = [sum(x * y for x, y in zip(row, rho)) % q for row in A]
    cell[-1] = (cell[-1] + bit * q // 2) % q
    return tuple(cell)


def prove(A, cycle, seed):
    """The commitments of each repetition, and its challenge with the cycle M or the permutation.

    The openings are left out, since the attack does not read them; so the graph is not needed.
    """
    coins = random.Random(seed)
    commitments, secrets = [], []
    for _ in range(L):
        phi = list(range(N))
        coins.shuffle(phi)
        M = {(phi[j], phi[k]) for j, k in cycle}
        commitments.append({e: commit(A, e in M, [coins.getrandbits(1) for _ in range(m)]) for e in ENTRIES})
        secrets.append((M, phi))
    digest = int(hashlib.sha256(repr(commitments).encode()).hexdigest(), 16)
    challenges = [(digest >> i) & 1 for i in range(L)]
    return commitments, [(c, secrets[i][c]) for i, c in enumerate(challenges)]


def attack(proof0, proof1):
    """Both cycles, from a repetition in which the two challenges differ."""
    for i in range(L):
        if proof0[1][i][0] != proof1[1][i][0]:
            opened, other = (proof0, proof1) if proof0[1][i][0] == 0 else (proof1, proof0)
            M, phi = opened[1][i][1], other[1][i][1]
            # Equal coins cancel, so two commitments differ exactly where the matrices do.
            M_other = {e for e in ENTRIES if (e in M) != (opened[0][i][e] != other[0][i][e])}
            inverse = {v: j for j, v in enumerate(phi)}
            return {frozenset((inverse[j], inverse[k]) for j, k in X) for X in (M, M_other)}
    return None


def trial(seed):
    rng = random.Random(seed)
    A = [[rng.randrange(q) for _ in range(m)] for _ in range(rows)]
    w0, w1 = random_cycle(rng), random_cycle(rng)
    coins = rng.getrandbits(64)
    return attack(prove(A, w0, coins), prove(A, w1, coins)) == {frozenset(w0), frozenset(w1)}


print(f"both witnesses recovered: {sum(trial(i) for i in range(50))} of 50")
