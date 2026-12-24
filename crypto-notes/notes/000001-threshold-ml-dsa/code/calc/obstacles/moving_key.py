"""Checks for proofs/moving-key.md on small cases.

Run: python3 moving_key.py

Section 2: one NTT coordinate, where the key and the nonce are elements of F_q. The key is read if the functional
Phi(0) lies in the span of what the adversary sees. Section 6: a search over all local maps of a tiny field.
"""
import itertools
import random

Q = 8380417
random.seed(1)


def in_span(rows, target, q):
    rows, target, rank = [r[:] for r in rows], target[:], 0
    for col in range(len(target)):
        pivot = next((i for i in range(rank, len(rows)) if rows[i][col] % q), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        inverse = pow(rows[rank][col], -1, q)
        rows[rank] = [v * inverse % q for v in rows[rank]]
        for other in rows[rank + 1:] + [target]:
            factor = other[col]
            other[:] = [(u - factor * v) % q for u, v in zip(other, rows[rank])]
        rank += 1
    return not any(target)


def key_read(d, known, first, second, c, c2):
    """The points in known show Phi and Y, those in first show c Phi + Y, those in second show c2 Phi + Y."""
    power = lambda j: [pow(j, e, Q) for e in range(d + 1)]
    zero = [0] * (d + 1)
    rows = [power(j) + zero for j in known] + [zero + power(j) for j in known]
    rows += [[c * v % Q for v in power(j)] + power(j) for j in first]
    rows += [[c2 * v % Q for v in power(j)] + power(j) for j in second]
    return in_span(rows, [1] + [0] * (2 * d + 1), Q)


cases = reads = wrong = control = 0
for f in range(1, 5):
    for x in range(f + 1):
        m, d = 3 * f + 1 - x, 2 * f - x
        for k in range(d + 1):
            rest = list(range(k + 1, m + 1))
            for a in range(len(rest) + 1):
                for both in range(min(a, 2) + 1):  # holders that answer under both challenges
                    first, second = rest[:a], rest[a - both:]
                    c, c2 = random.sample(range(1, Q), 2)
                    read = key_read(d, range(1, k + 1), first, second, c, c2)
                    cases, reads = cases + 1, reads + read
                    wrong += read != (min(len(first), len(second)) + k >= d + 1)
            control += key_read(d, range(1, k + 1), rest, rest, 5, 5)
print(f"two challenges, N = 4 to 13: {cases} cases, key read in {reads}, departures from the rule b + k >= d + 1: {wrong}")
print(f"control, one challenge: key read in {control} cases")
for x, a, b in ((0, 9, 8), (1, 8, 8), (0, 9, 9)):
    first, second = range(9, 9 + a), range(26 - x - b, 26 - x)
    print(f"N = 25, 8 corrupt, {x} keys missing, answers {a} and {b}: key read {key_read(16 - x, range(1, 9), first, second, 3, 7)}")

# Section 6 at f = 1, M = q = 7 and three parties. The outputs fit a line if phi1 - 2 phi2 + phi3 = 0. Constants are free,
# so put phi1(0) = phi2(0) = 0. The lines (y, r) = (0, r) and (1, r - 1/3) agree at point 3, move party 2 by 1/3 and party 1
# by 2/3. So phi1 fixes phi2, and then phi3.
P = 7
half, third = pow(2, -1, P), pow(3, -1, P)
for values in (2, 3):
    fits = affine = 0
    for tail in itertools.product(range(P), repeat=P - 1):
        phi1, phi2, v = (0,) + tail, {0: 0}, 0
        for _ in range(P - 1):
            r = v * half % P
            phi2[(v + third) % P] = (phi2[v] + (phi1[(r + 2 * third) % P] - phi1[r]) * half) % P
            v = (v + third) % P
        phi3 = {3 * r % P: (2 * phi2[2 * r % P] - phi1[r]) % P for r in range(P)}
        if all((phi1[(y + r) % P] - 2 * phi2[(y + 2 * r) % P] + phi3[(y + 3 * r) % P]) % P == 0
               for y in range(values) for r in range(P)):
            fits += 1
            affine += all(phi1[u] == phi1[1] * u % P for u in range(P))
    print(f"local maps modulo 7, y in {values} values{' (control)' if values < 3 else ''}: {fits} fit a line, {affine} of them affine")
