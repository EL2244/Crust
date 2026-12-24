#!/usr/bin/env python3
"""A signer of Rime whose nonces return, beside one good signer: the sums of both responses give its share slowly.
Run: python3 randomness-rime-reused-sums.py      (about six minutes on four cores; it needs a C compiler)

The rule that is dropped is that fresh bytes do not repeat (specs/rime.md, section 10). In plain sessions the source of party 1
repeats, so a repeated salt brings its nonces back. Party 2 is good, and T - 2 parties are corrupt. Part 1 runs the reference on
bytes. Part 2 runs the model of _rime_model.py on keys of the reference. There the coordinator regresses the second parts
of the sums on the challenges, with a constant for each nonce, rounds and solves. The control has fresh nonces at party 1."""
from itertools import combinations

from _rime_model import *

print("1. On the reference, 2 of 3, nobody corrupt, six sessions on two salts in turn")
print("sources that repeat | pairs of sessions with equal cells of party 1, on one salt and on two | sums, largest gap to the second parts | pairs of sums on one salt and attempt, and keys by division")
key, S = born(1, 2, 3), (1, 2)
for hit in ((1,), (), (1, 2)):
    signers, seen, gaps = {i: Logged(key.shares[i]) for i in S}, [], []
    for s in range(6):
        handles = {i: x.offer(fresh(f"offer/{i}/{0 if i in hit else s}", 48)) for i, x in signers.items()}
        co, replies, _ = session(signers, b"message %d" % s, f"plain/{s}", handles=handles, salts={i: fresh(f"salt/{s % 2}") for i in S})
        z = [responses(key.P, v) for v in replies.values()]
        seen.append((s % 2, (co.m[1].sw - co.m[1].pad) % 1024, {k: (co.picks[k].c, (z[0][k] + z[1][k]) % q) for k in z[0].keys() & z[1].keys()}))
        gaps += [o - signers[1].nonces[k][1280:] - signers[2].nonces[k][1280:] - core.times(co.picks[k].c, secret(key)[1280:]) for k, o in view_of_sum(co, replies).items()]
    equal = [sum((a[1] == b[1]).all() for a, b in combinations(seen, 2) if (a[0] == b[0]) == same) for same in (True, False)]
    pairs = [divide(a[2][k][1] - b[2][k][1], a[2][k][0] - b[2][k][0]) for a, b in combinations(seen, 2) if a[0] == b[0] for k in a[2].keys() & b[2].keys()]
    print({(1,): "party 1", (): "none (control)", (1, 2): "both (the division must work)"}[hit], f"| {equal[0]} of 6, {equal[1]} of 9 | {len(gaps)}, {np.abs(gaps).max()} |",
          f"{len(pairs)}, {sum(x is not None and signs_alone(key.g, x) for x in pairs)}")

print("\n2. One set of K nonces. The rule asks for (V + R) / (49 (step / 2 / %.2f)^2) sums, at K / M^2 in a session, with the step 1/2 if N > T." % RIGHT)
key, S = born(1, 3, 5), (1, 2, 3)
shares, w = [integer_share(key, i, S) for i in (1, 2)], printed(key.P)
assert same_exponent(key.P, shares[0], w)
for name, (Y, E), sessions in (("reused nonces", drawn(1, 75, w), 64000), ("control, fresh nonces", (None, None), 32000)):
    more = reused(5, sessions, 75, shares, w, 1, Y, E)
    x, m = shares[0][1280:] / 4, more[6].sum()
    print(f"printed row 3 of 5, {name}: after {m} sums the estimate is {by_sums(*more[4:])[1280:] @ x / (x @ x):.2f} +-",
          f"{w.L * sqrt((w.V * (1 if Y is not None else 2) + w.R) / 49 / m / (x @ x)):.2f} times the share", flush=True)
print("narrow row | sums, as a share of the rule | error in steps | by the rule | share at the surest 1,280 places | on five polynomials")
for T, N, factor, shares_of_rule, control in ((5, 5, 8, (1 / 3, 1 / 3, 1 / 3), 2 / 3), (5, 5, 12, (1 / 8,), 0), (2, 3, 8, (0.3, 0.3), 0)):
    key, S = born(1, T, N), tuple(range(1, T + 1))
    shares = [integer_share(key, i, S) for i in (1, 2)]
    w, K, grid = narrow(printed(key.P), factor, *shares), key.P.K, 0.5 if N > T else 1
    rule, (Y, E), total = need(w.V + w.R, grid), drawn(T, K, w), None
    for step, part in enumerate(shares_of_rule):
        more = reused(100 * factor + 10 * T + step, int(rule * part * w.M**2 / K), K, shares, w, 1, Y, E)
        total = [a + b for a, b in zip(total, more)] if total else more
        error, found, _ = share_of(key, S[2:], 1, S, by_sums(*total[4:]))
        m = total[6].sum()
        print(f"{T} of {N}, widths / {factor}, M = {w.M:.1f} | {m}, {m / rule:.2f} | {error:.3f} | {sqrt((w.V + w.R) / 49 / m) / grid:.3f} |", words(found), flush=True)
    if control:
        more = reused(7, int(rule * control * w.M**2 / K), K, shares, w, 1, None, None)
        error, found, _ = share_of(key, S[2:], 1, S, by_sums(*more[4:]))
        print(f"control, fresh nonces | {more[6].sum()}, {more[6].sum() / rule:.2f} | {error:.3f} | |", words(found), flush=True)
print("sessions on the printed rows by the rule:", ", ".join(f"{bits(need(w.V + CELL, 0.5 if P.N > P.T else 1) / (P.K / w.M**2))} at {P.T} of {P.N}"
      for P in (suites.params(suites.suite_of(1), T, N) for T, N in ((2, 3), (3, 5), (5, 5))) for w in [printed(P)]))
