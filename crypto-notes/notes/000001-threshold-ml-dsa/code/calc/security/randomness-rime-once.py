#!/usr/bin/env python3
"""One token of one-round Rime that answers more than once, on the Python reference at full size.
Run: python3 randomness-rime-once.py      (it imports code/rime/reference)

A response on attempt j is z = n_j + sum over a of d_(j,a) p_a + c_j s. The nonce n_j and the columns p_a belong to the token, and the
digits d and the challenge c to the request. So each response is one linear equation at each root of X^256 + 1 modulo q. Two answers
on one attempt cancel n_j, and m + 1 such differences fix the m columns and s. The solve ignores that all unknowns are short,
so its counts bound the need from above.
The application approves each message. The adversary reads messages and the states of corrupt parties. A copy is a copy of the
signer's objects, and a repeat is a second Offer on the same bytes, which the coordinator meets with the same salt.
A key counts if it signs a message that nobody approved, for the verifier of the package cryptography."""
from multiprocessing import Pool

from _rime_once import *


def last_unknown(rows):
    """rows holds (attempt, digits, challenge, response). Gives the s that m + 1 differences fix, or None if there are too few."""
    first, A, R = {}, [], []
    for k, d, c, z in rows:
        left, right = fips.ntt(np.array([*d, c]) % q).T, fips.ntt(z).T
        if k in first:
            A.append(left - first[k][0])
            R.append(right - first[k][1])
        first.setdefault(k, (left, right))
    n = len(rows[0][1]) + 1 if rows else 1
    if len(A) < n:
        return None
    M = np.concatenate([np.stack(A, 1), np.stack(R, 1)], 2) % q  # root, equation, unknown or right side
    for col in range(n):
        best = col + np.argmax(M[:, col:, col] != 0, 1)
        roots = np.arange(256)
        M[roots, col], M[roots, best] = M[roots, best].copy(), M[roots, col].copy()
        if not M[:, col, col].all():
            return None
        M[:, col] = M[:, col] * np.array([pow(int(x), -1, q) for x in M[:, col, col]])[:, None] % q
        M[:, col + 1:] = (M[:, col + 1:] - M[:, col + 1:, col:col + 1] * M[:, col:col + 1]) % q
    return fips.ntt_inverse(M[:, n - 1, n:].T).flatten()


def again(xs, saved, hit, event, old, name, use):
    """The batch of a further use. Parties that are not hit commit anew."""
    form = old.P.form
    for i in hit:
        if event == "repeat":
            xs[i].offer(fresh(f"{name}/offer/{i}", 48))
            xs[i].commit(old.m[i].hd + old.m[i].salt + core.set_code(old.S), fresh(f"{name}/next/{i}/{use}", 48))
        elif event == "copy":
            xs[i] = copy.deepcopy(saved[i])
    return ahead(xs, f"{name}/{use}", old, hit if event != "none" else ())


def play(job):
    """Uses until the solve gives a key that signs alone. case is A (T - 1 corrupt), B (all hit) or good (one hit, nobody corrupt)."""
    byte, T, N, case, event, n, most = job
    key, name = born(byte, T, N), f"once/{byte}/{T}/{N}/{case}/{event}/{n}"
    S, P = tuple(range(1, T + 1)), key.P
    hit, corrupt = S if case == "B" else (1,), {i: key.shares[i] for i in S[1:] if case == "A"}
    xs, rows = signers(key, S), []
    old = ahead(xs, name, bind=False)
    saved = copy.deepcopy(xs)
    for use in range(1, most + 1):
        co = again(xs, saved, hit, "copy" if use == 1 else event, old, name, use)
        z = {i: responses(P, xs[i].sign(b, yes)) for i, b in requests(co, b"message %d" % use, f"{name}/{use}").items() if case != "A" or i == 1}
        if case == "A":
            got = {k: unmasked(corrupt, 1, S, co.lb, k, x) for k, x in z[1].items()}
        else:  # the masks cancel in the sum over all signers
            got = {k: sum(x[k] for x in z.values()) % q for k in z[1] if all(k in x for x in z.values())}
        rows += [(k, co.content.u[k], co.picks[k].c, x) for k, x in got.items()]
        s = last_unknown(rows)
        if s is not None and signs_alone(key.g, (s + rest(key, corrupt, S)) % q):
            assert (core.centred((s + rest(key, corrupt, S)) % q) == secret(key)[:P.n1]).all()
            return str(use)
    return "none in %d, on %d responses" % (most, len(rows))


ROWS = [(STAMPED, 2, 3, "A", "copy", 5, 12), (STAMPED, 2, 3, "A", "repeat", 2, 12), (STAMPED, 3, 5, "A", "copy", 5, 12), (PLAIN, 2, 3, "A", "copy", 3, 14), (PLAIN, 3, 5, "A", "copy", 2, 12),
        (STAMPED, 2, 3, "B", "copy", 3, 16), (STAMPED, 3, 5, "B", "copy", 2, 16),
        (STAMPED, 2, 3, "A", "none", 1, 9), (STAMPED, 3, 5, "A", "none", 1, 6), (STAMPED, 2, 3, "B", "none", 1, 11), (STAMPED, 2, 3, "good", "copy", 1, 11)]
WORDS = {"A": "T - 1 corrupt, party 1 hit", "B": "nobody corrupt, all hit", "good": "nobody corrupt, party 1 hit, party 2 good"}
jobs = [(*row[:5], n, row[6]) for row in ROWS for n in range(row[5])]
with Pool() as pool:
    done = dict(zip(jobs, pool.map(play, jobs, 1)))
print("form | T of N | attempts K, columns m | case | event | uses until the key, for each token")
for byte, T, N, case, event, count, most in ROWS:
    P = born(byte, T, N).P
    print(FORM[byte], f"| {T} of {N} | {P.K}, {len(P.bases)} | {WORDS[case]} | {event.replace('none', 'control, a new token each time')} |", ", ".join(done[byte, T, N, case, event, n, most] for n in range(count)))
