#!/usr/bin/env python3
"""Block sizes of the commitment, the term delta of Theorem 2, and the queries covered (Section H)."""

import os, sys
from math import pi, e, log, log2, sqrt, ceil, comb

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'shared'))
from lattice_size import lwe_block, sis_block_l2, sis_block_linf, delta
from wallet_shape import p, d, EXT, H1, H2, TAU_C, EPS0, NONCE, WORK, SHAPES, shape

f, OP_NORM = 2, 17  # slots of the ring, operator norm of a challenge
MU0 = 2**-133.3  # from challenges.py
PROOFS = 2**35  # honest proofs in a ledger
# one block of h; this and the times below are from proof/wallet_proof_times.out
HASH_MS = 426e-6
ERRORS = 2**-20, 0.5, 1  # the values of b in the table

# name, target LWE block size, rank n, extra rows t, rows of the tree's hash, ms to write and check a proof
SETS = (('Smaller set', 624, 35, 9, 37, 2.1 + 75.2 + 13.5), ('Larger set', 863, 45, 11, 53, 3.1 + 86.0 + 17.4))
# ranks of the two digest levels (digest_levels.py) and bits of filler
KEYS = {'Smaller set': (8, 3, 74000), 'Larger set': (10, 4, 88000)}


def point_count(t, beta):
    """The best J and its log2 delta of Section F, at gamma = 1 and e^-u = 2^-64."""
    N, u = t * d, 64 * log(2)
    lam = sqrt(2 / sqrt(3)) * p ** (1 - 1 / f)
    rho = 2 * sqrt(N + 2 * sqrt(N * u) + 2 * u) + 1
    B = 8 * sqrt(TAU_C) * beta
    most = int(sqrt(2) * rho * sqrt(2 * pi / N) * B / (lam * sqrt(log(4 * N) / pi)))

    def log_delta(J):
        r = sqrt(2) * rho * (1 + 1 / J) * B
        count = 1 + N / 2 * log2(2 * pi * e * r * r / N)
        return (d / f - N) * log2(p) + log2(comb(d // 2 * (J + 1), d // 2)) + count

    J = min(range(1, most + 1), key=log_delta)
    return J, log_delta(J)


def conditions(a, b, k, g):
    """Whether the conditions on mu and on epsilon of Theorem 1 hold, and its run count t*."""
    tau = b / (2560 * k * a)
    kappa = 16 * log(2 * sqrt(768 / b)) * sqrt(a / b) + 2
    kappa2 = log(2 * sqrt(2560 * k / b)) / (2 ** (g + 3) * tau) + 2
    return MU0 / 2**g <= tau, 16 * kappa**2 * EPS0 / 2**g <= 1, 1 + 4 * (2 * k - 1) * kappa2 + kappa


def dual_advantage(dim, sigma, block):
    """log2 advantage of the dual distinguisher: the bias of one short vector, times the root of a sieve's output."""
    length = 2 ** (2 * sqrt(dim * log2(p) * log2(delta(block))))
    return min(0, -2 * pi**2 * (length * sigma / p) ** 2 / log(2) + 0.2075 * block / 2)


def hash_bound(first, second, bits):
    """The value taken for gap_h and CR_h, from the times of the two stages."""
    return (3 * first**3 + 68 * second**2) / 2**bits


def weight(q):
    return 4 * (q + 1) * (q + 4)


def largest(ok):
    """The largest log2 q, in steps of 0.1, at which ok(q) holds."""
    return max((x / 10 for x in range(900) if ok(2 ** (x / 10))), default=None)


def whole(x):
    return 'none' if x is None else str(int(x))


for name, block, n, t, tree, ms in SETS:
    tall, low, digest = (
        shape(*SHAPES[name + ', collapsing']),
        shape(*SHAPES[name + ', binding only']),
        SHAPES[name + ', collapsing'][-1],
    )
    k, beta, cost = tall['k'], tall['beta'], 2 ** (0.265 * block)
    assert tall['rows'] == n + t
    proof = 2 ** ceil(log2(ms / HASH_MS))
    ledger = proof * PROOFS
    sigma = p * sqrt(log(2)) / (2 * pi * beta)
    loss = max(2**19.6, 256 * t * (k * f) ** 2)  # b over the least advantage in Corollary 4
    print(name)
    # The best number of samples is below three times the dimension, so the search stops there.
    print(
        '  views: Module-LWE rank %d, block size %d; with one less, %d'
        % (n, *(lwe_block(r * d, 3 * r * d, p, 1) for r in (n, n - 1)))
    )
    print(
        '  response: rank %d, log2 sigma %.1f, block size %d'
        % (n + t, log2(sigma), lwe_block((n + t) * d, 3 * (n + t) * d, p, sigma))
    )
    print(
        '  binding only: %d rows, Module-SIS block size %d; with one less, %d'
        % (
            low['rows'],
            *(
                sis_block_l2(r * d, (r + low['m']) * d, p, 8 * OP_NORM * low['beta'])
                for r in (low['rows'], low['rows'] - 1)
            ),
        )
    )
    print(
        '  tree hash: %d rows on %d bits, SIS block size %d in the maximum norm'
        % (tree, 72 * tree, sis_block_linf(tree, 72 * tree, p, 1))
    )
    J, log_delta = point_count(t, beta)
    print(
        '  %d extra rows: J %d, log2 delta %.1f; with one less, %.1f; c1 %.1f'
        % (t, J, log_delta, point_count(t - 1, beta)[1], log2(loss))
    )
    print('  Corollary 4 is vacuous below log2 b = %.1f' % log2(256 * (k * f) ** 2 * (2**-64 + 2**log_delta / 2)))

    for b in ERRORS[:2]:
        reach = int(log2(cost * b / loss) / 0.265)
        print(
            '  at log2 b = %d the model allows log2 advantage %.1f at block size %d, where the dual attack on views has %.0f'
            % (log2(b), log2(b / loss), reach, dual_advantage(n * d, 1, reach))
        )

    print('  log2 of the time of an honest proof %.1f, taken as %d' % (log2(ms / HASH_MS), log2(proof)))
    print('  log2 of the queries covered, at b = 2^-20; 1/2; 1, and the limits from time, mu and epsilon')
    need, capacity, table = 0, 0, {}
    for label, g, honest, power in (
        ('one proof', WORK, proof, 1),
        ('ledger', WORK, ledger, 1),
        ('one proof', 0, proof, 1),
        ('ledger', 0, ledger, 1),
        ('ledger, squared advantage', WORK, ledger, 2),
    ):
        row = []
        for b in ERRORS:
            time = lambda q: conditions(weight(q), b, k, g)[2] * (q + honest)
            limits = (
                largest(lambda q: time(q) * (loss / b) ** power <= cost),
                largest(lambda q: conditions(weight(q), b, k, g)[0]),
                largest(lambda q: conditions(weight(q), b, k, g)[1]),
            )
            row.append(limits)
            if None not in limits:
                # bits of h at which hash_bound <= 2^-22 b, and bits of capacity at which 16.1 T'^3 / 2^c is as small
                q = 2 ** int(min(limits))
                need = max(need, log2(hash_bound(q + honest, time(q), 0) * 2**22 / b))
                capacity = max(capacity, log2(16.1 * time(q) ** 3 * 2**22 / b))
        table[label, g] = [None if None in r else int(min(r)) for r in row]
        print(
            '    g = %d, %s: %s   (%s)'
            % (g, label, '; '.join(map(whole, table[label, g])), '; '.join('/'.join(map(str, r)) for r in row))
        )
    print(
        '  least digest for these entries %d bytes, chosen %d; least capacity %d bits'
        % (ceil(need / 8), digest, ceil(capacity))
    )

    b = ERRORS[0]
    bound = cost * b / loss / (conditions(weight(2**30), b, k, WORK)[2] / 2**60)
    print(
        '  at g = 12, b = 2^-20: log2 q^2 T at most %.1f; T = 2^60 leaves log2 q = %d'
        % (log2(bound), (log2(bound) - 60) // 2)
    )
    print(
        '  honest queries: log2 %.1f for a proof, %.1f for a ledger; %d proofs use up the ledger entry at b = 2^-20'
        % (log2(tall['queries']), log2(tall['queries'] * PROOFS), 2 ** table['ledger', WORK][0] / tall['queries'] + 1)
    )

    # Memory: the compressed oracle's cells, and the entries at g = 12, b = 1/2 if the total time is squared
    runs = lambda q: conditions(weight(q), 0.5, k, WORK)[2]
    q = 2 ** table['one proof', WORK][1]
    print(
        '  at g = 12, b = 1/2: log2 t* q %.1f for one proof; log2 of a sieve\'s list %.1f'
        % (log2(runs(q) * q), 0.2075 * block)
    )
    for rate in 0.265, 0.292:
        print(
            '    time squared, cost 2^(%.3f b): one proof %s, ledger %s'
            % (
                rate,
                *(
                    largest(lambda q: (runs(q) * (q + h)) ** 2 * loss / 0.5 <= 2 ** (rate * block))
                    for h in (proof, ledger)
                ),
            )
        )
    margin = lwe_block(n * d, 3 * n * d, p, 1) - block
    print('  margin of the instance for views: %d in block size, %.1f bits' % (margin, 0.265 * margin))

    # Keys: a residue takes half an AES block and is kept with probability p / 2^36. Each stream has its own key.
    rank1, rank2, filler = KEYS[name]
    residues = [
        (n + t) * H1 * H2 * d,
        (n + t + EXT + SHAPES[name + ', collapsing'][4]) * tall['cols'] * d,
        *(rank1 * ceil(tall['messages'][r] / (6 * d)) * d for r in (0, 3)),
        rank2 * ceil(26000 / d) * d,
        tree * 72 * tree,
        2 * filler,
    ]
    blocks = [x / 2 * 2**36 / p for x in residues]
    print(
        '  key streams: log2 of the longest in blocks %.1f; log2 of the sum of N^2 / 2^129 %.1f'
        % (log2(max(blocks)), log2(sum(x * x for x in blocks)) - 129)
    )

    # Lemma 14, at the ledger's entry for b = 1/2 and the best power of two theta
    q, tries = 2 ** table['ledger', WORK][1], PROOFS * 2**WORK
    distance = min(
        tries * (sqrt(2 * q * th) + q * th + 4 / 3 * hash_bound(q + ledger, 2 / sqrt(th) + 2, 8 * digest))
        for th in (2.0**-i for i in range(1, 8 * NONCE))
    )
    print('  Lemma 14: log2 tries %d, log2 q %d, log2 distance %.1f' % (log2(tries), log2(q), log2(distance)))

    def rerunning(q, honest, b=2**-20):
        """Corollary 5 at the least admissible P, for every power of two s in [b/2, 1]."""
        for s in (2**-i for i in range(22)):
            mu_ok, eps_ok, runs = conditions(1.12 * weight(q) / s, 1, k, WORK)
            ratio = (runs + ceil(1.05 * 2**16 / s)) * loss * 2.01 * log(2 / b) * s / b
            hash_ok = hash_bound(
                ceil(1.05 * 2**16 / s) * (q + honest), runs * (q + honest), 8 * digest
            ) <= 2**-22 * b / (2.01 * log(2 / b) * s)
            if not (mu_ok and eps_ok and hash_ok and ratio * (q + honest) <= cost):
                return False
        return True

    print(
        '  Corollary 5 at g = 12, b = 2^-20: one proof %s, ledger %s'
        % tuple(largest(lambda q: rerunning(q, h)) for h in (proof, ledger))
    )

# A block proof with round error 2^-128 and 32-byte digests: P <= 6 q^2 eps + 6.02 q^3 2^-256 + 2 q 2^-256
print(
    'Block proof: log2 q = '
    + '; '.join(str(largest(lambda q: 6 * q * q * 2**-128 + (6.02 * q**3 + 2 * q) * 2**-256 <= b)) for b in ERRORS)
)
print('A residue from 128 bits: log2 of p / 2^128 = %.1f' % (log2(p) - 128))
