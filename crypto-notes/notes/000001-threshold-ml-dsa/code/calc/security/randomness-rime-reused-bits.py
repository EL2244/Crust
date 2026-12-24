#!/usr/bin/env python3
"""A signer of Rime whose nonces return: its accept bits give its share, and the shares of signers that are hit in turn add up.
Run: python3 randomness-rime-reused-bits.py      (about six minutes on four cores; it needs a C compiler)

The rule that is dropped is that fresh bytes do not repeat (specs/rime.md, section 10). In plain sessions the source of one party
repeats, so each salt of the coordinator brings its own set of K nonces back. An accept bit reads the product of nonce and share.
The mean of the sums from some sessions with a good signer gives the nonces, and the other sessions need no live co-signer.
Part 1 runs the reference on bytes. Part 2 runs the model of _rime_model.py on keys of the reference, on one printed row and on
narrow rows, with T - 2 corrupt parties. Its control has fresh nonces. Part 3 is a count by the formula that part 2 checks."""
from _rime_model import *

print("1. On the reference, 2 of 3, nobody corrupt. After one session with party 2, party 1 is shown the recorded digest and seed of party 2.")
key, S = born(1, 2, 3), (1, 2)
for repeats in (True, False):
    signers = {i: Logged(key.shares[i]) for i in S}
    handles = {i: x.offer(fresh(f"offer/{i}/0", 48)) for i, x in signers.items()}
    co, replies, _ = session(signers, b"message", "first", handles=handles, salts={1: bytes(32), 2: fresh("salt")})
    first, flags, same = signers[1].nonces, [], 0
    for s in range(1, 5):
        m = co.m[1]
        m.hd = signers[1].offer(fresh(f"offer/1/{0 if repeats else s}", 48))
        m.cm = signers[1].commit(m.hd + bytes(32), fresh(f"next/{s}", 48))[:64]
        flags.append(frozenset(alone(signers[1], co, b"other %d" % s)))
        same += all((y == first[k]).all() for k, y in signers[1].nonces.items() if k in first)
    print(f"the source of party 1 {'repeats' if repeats else 'is fresh (control)'}: {sum(map(bool, flags))} of 4 sessions give set flags, in {len(set(flags))} patterns, on the first nonces in {same}")

print("\n2. The share of the hit party. Then the roles of parties 1 and 2 change.")
print("row | hit party | salts | sessions with the good signer | without | error in steps | by formula | share at the surest 1,280 places | on five polynomials")
for T, N, factor, salts, uses, steps, runs in ((5, 5, 1, 8, 512, (28000, 28000), "12"), (2, 3, 8, 128, 640, (8000, 8000, 8000), "12"), (2, 3, 12, 128, 2400, (8000,), "1"),
                                               (5, 5, 8, 4, 1600, (4000,), "1c"), (3, 5, 8, 32, 2400, (10000, 10000), "1"), (3, 5, 8, 1, 32000, (160000,), "1")):
    key, S = born(1, T, N), tuple(range(1, T + 1))
    K, got = key.P.K, {}
    for run in runs:
        i, j = (2, 1) if run == "2" else (1, 2)
        shares = [integer_share(key, i, S), integer_share(key, j, S)]
        w = narrow(printed(key.P), factor, *shares) if factor > 1 else printed(key.P)
        Y, E = drawn(10 * T + i, salts * K, w) if run != "c" else (None, None)
        total = reused(1000 + 10 * T + i, uses, salts * K, shares, w, 1, Y, E)
        beside, n, nonces = total[0], total[6].mean(), total[5] / total[6][:, None] / w.L
        for step, tests in enumerate(steps):
            more = reused(2000 + 100 * T + 10 * i + step, tests, salts * K, shares, w, 0, Y, E)
            total = [a + b for a, b in zip(total[:4], more)]
            estimate, formula = by_flags(w, shift(shares[0], w), nonces, (1 / n, (w.R + (w.V + w.R) / n) / w.V), *total)
            error, found, grid = share_of(key, S[2:], i, S, estimate)
            print(f"{T} of {N},", f"widths / {factor}" if factor > 1 else "printed", f"(M = {w.M:.1f}) |", "control, fresh nonces" if run == "c" else i,
                  f"| {salts} | {beside * salts} | {(total[0] - beside) * salts} | {error:.3f} | {formula / grid:.3f} |", words(found), flush=True)
            if found[0] is not None:
                got[i] = found[0]
    if runs == "12":
        whole = len(got) == 2 and signs_alone(key.g, (got[1] + got[2]) * pow(key.P.L, -1, q) + (rest(key, S[2:], S) if T > 2 else 0))
        print(f"  both shares, with those of {T - 2} corrupt parties, sign for a stock verifier:", whole)

print("\n3. Sessions on the printed rows until the error by formula is %.3f steps, as powers of 2" % (0.5 / RIGHT))
print("T of N | salts | sessions with the good signer | all sessions | sums alone | least error of this estimate from bits on one salt")
for T, N, salts, good in ((2, 3, 2**8, 2**16), (3, 5, 2**7, 2**15), (5, 5, 2**3, 2**12)):
    key, S = born(1, T, N), tuple(range(1, T + 1))
    w, K, grid = printed(key.P), key.P.K, 0.5 if N > T else 1
    p, b2 = 1 / w.M, shift(integer_share(key, 1, S), w)
    kept = lambda sums: 1 / (1 + (CELL + (w.V + CELL) / sums) / w.V)
    room = (grid / 2 / RIGHT)**2 * 256 * (salts * K - 11) * kept(good / salts * p * p) / w.V - b2 / 49 * (1 - kept(good / salts * p * p))
    floor = sqrt(b2 / 49 * (1 - kept(2**64)) * w.V / (256 * (K - 11) * kept(2**64))) / grid
    print(f"{T} of {N} | {log2(salts):.0f} | {log2(good):.0f} | {log2(salts * (1 - p) / (p * 49 / 256) / room):.1f} | {log2(need(w.V + CELL, grid) / (K * p * p)):.1f} | {floor:.2f}")
