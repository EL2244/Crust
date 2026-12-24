"""Gyre's signing: if nothing ties its record to the share, a task with another committee or a lower degree gives the key.

Run: python3 attacks-foreign-task.py

A record holds a purpose (the list of a committee, T and f) and a link key for each party, signed with this purpose. Section
B.1 of specs/gyre.md ties the record of a task to the stored share by three tests. Stored: it is the record that the party
stores with the share. Signed: each link key is signed with the purpose of this record. Own seed: the party's entry is the key of
the link seed in its share. The task names the true sharing and another record. It is either made up from the true entries, or
the true record of a second committee that the honest members have joined on seeds of its own. Each line keeps
no test, one, all but the first or all. A move needs the first test and one other left out.
The attack: the honest members send their shares of psi = xi + 8 c s1 modulo q (step 2 of A.7), where xi is shared among the
members at the degree of the task. The attacker holds these shares, and the points of s1 and xi at corrupt parties. It takes any
linear combination of them that gives 8 c s1, and divides. If no combination gives it, these values do not fix s1.
Real: q, the five ring elements of s1, the challenge and the sharings. Ideal: signatures, and xi, a uniform sharing at the degree
of the task. The rest of the batch is left out. Party x is the attacker's own and holds no share of s1.
"""
import numpy as np

from _mldsa65 import L, N, Q, centre, inverse, intt, ntt, sample_in_ball, shake256


def value(poly, x):
    return sum(c * pow(x, e, Q) % Q for e, c in enumerate(poly)) % Q


def combination(rows, goal):
    """Weights w with sum_k w_k rows[k] = goal modulo Q, or None."""
    M, at = [list(col) + [g] for col, g in zip(zip(*rows), goal)], []
    for c in range(len(rows)):
        r = next((r for r in range(len(at), len(M)) if M[r][c]), None)
        if r is None:
            continue
        k = len(at)
        M[k], M[r] = M[r], M[k]
        M[k] = [x * pow(M[k][c], -1, Q) % Q for x in M[k]]
        M = [row if i == k else [(x - row[c] * y) % Q for x, y in zip(row, M[k])] for i, row in enumerate(M)]
        at.append(c)
    if any(row[-1] for row in M[len(at):]):
        return None
    return [M[at.index(c)][-1] if c in at else 0 for c in range(len(rows))]


SIGNED, TESTS = set(), ("stored", "signed", "own seed")


def record(purpose, seeds):
    """Each party signs the key of its seed with the purpose."""
    keys = {name: shake256(seeds[name], 32) for name in purpose[0]}
    SIGNED.update((name, key, purpose) for name, key in keys.items())
    return purpose, keys


def joins(name, seed, stored, task, members, tests):
    """The tests of an honest member. The place of a name in the list is its point."""
    (names, T, f), keys = task
    return (set(members) <= set(names) and f >= 1 and 2 * f + 1 <= T <= len(members) <= T + f
            and ("stored" not in tests or task == stored)
            and ("signed" not in tests or all((j, key, task[0]) in SIGNED for j, key in keys.items()))
            and ("own seed" not in tests or keys[name] == shake256(seed, 32)))


def play(first, second, made_up, members, corrupt, tests, rng):
    seeds, other = ({name: rng.bytes(64) for name in "abcdex"} for _ in range(2))
    stored = record(first, seeds)
    task = stored if second == first else record(second, other)
    if made_up:  # the entries of honest parties come from the true record, where they are signed with the first purpose
        task = second, {j: key if j in corrupt else stored[1][j] for j, key in task[1].items()}
    f, g = first[2], second[2]
    old, new = ({name: k + 1 for k, name in enumerate(purpose[0])} for purpose in (first, second))
    s1 = rng.integers(-4, 5, (L, N))
    key = [ntt(s1)] + [rng.integers(0, Q, (L, N)) for _ in range(f)]
    xi = [rng.integers(0, Q, (L, N)) for _ in range(g + 1)]
    c8 = 8 * ntt(sample_in_ball(rng.bytes(48))) % Q
    sent = {i: (value(xi, new[i]) + c8 * value(key, old[i])) % Q
            for i in members if i not in corrupt and joins(i, seeds[i], stored, task, members, tests)}
    # The attacker. The unknowns are the coefficients of 8 c s1(X) and then those of xi(X).
    powers = lambda x, n: [pow(x, e, Q) for e in range(n + 1)]
    known = [(powers(old[j], f) + [0] * (g + 1), c8 * value(key, old[j]) % Q) for j in corrupt if j in old]
    known += [([0] * (f + 1) + powers(new[j], g), value(xi, new[j])) for j in corrupt if j in members]
    known += [(powers(old[i], f) + powers(new[i], g), v) for i, v in sent.items()]
    w = combination([row for row, _ in known], [1] + [0] * (f + g + 1))
    found = None if w is None else centre(intt(sum(a * v % Q for a, (_, v) in zip(w, known)) % Q * inverse(c8) % Q))
    return f"{len(sent)} send, " + ("s1 is read" if np.array_equal(found, s1) else "s1 stays hidden")


rng = np.random.default_rng(4)
four, five = ("abcd", 3, 1), ("abcde", 5, 2)
for first, second, members, corrupt in (
    (four, four, "abcd", "dx"), (four, ("abxd", 3, 1), "abxd", "dx"), (four, ("abcdx", 3, 1), "abcx", "dx"),
    (five, five, "abcde", "de"), (five, ("abcde", 3, 1), "ade", "de"), (five, ("abcde", 3, 1), "abcd", "de"),
):
    print("stored list {}, T = {}, f = {}; task with list {}, T = {}, f = {}; members {}; corrupt {}".format(*first, *second, members, corrupt))
    for made_up in (False,) if first == second else (True, False):
        kind = "the stored record" if first == second else "a record made up" if made_up else "a second committee"
        print(f"  {kind}. " + "; ".join(f"{name}: {play(first, second, made_up, members, corrupt, tests, rng)}" for name, tests in
                                        (("no test", ()), *((x, (x,)) for x in TESTS), ("all but stored", TESTS[1:]), ("all", TESTS))))
