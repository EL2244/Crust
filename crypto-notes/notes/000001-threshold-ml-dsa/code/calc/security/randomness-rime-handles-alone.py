#!/usr/bin/env python3
"""Bound sessions of Rime with handles and no tags: copies of one signer give accept bits, and these give its share.
Run: python3 randomness-rime-handles-alone.py      (about five minutes on four cores; it needs a C compiler)

The test on tags (V18) of specs/rime.md, section 8, is dropped. Party 1 is copied after Commit, party 2 is good and binds each list
once, and T - 2 parties are corrupt. So a nonce of party 1 shows in one sum at most, and its copies then test it on further challenges.
Part 1 runs the reference on bytes, and its control keeps (V18). Part 2 runs the model of _rime_model.py on a key of the reference,
on the printed row and on narrow ones. Its control runs each test on a fresh nonce. Part 3 is a count by the formula that part 2 checks."""
import copy

from _rime_model import *

print("1. On the reference, 2 of 3, nobody corrupt. Four copies of party 1 are shown the recorded values of party 2 on other messages.")
key, S = born(1 + suites.BOUND, 2, 3), (1, 2)
for tested in (False, True):
    signers = {i: Logged(key.shares[i]) for i in S}
    co = sign.Session(key.g, {i: x.offer(fresh(f"offer/{i}", 48)) for i, x in signers.items()})
    co.take_commitments({i: signers[i].commit(b, fresh(f"next/{i}", 48)) for i, b in co.commit_requests({i: fresh(f"salt/{i}") for i in S}).items()})
    saved = copy.copy(signers[1].states[co.m[1].hd])
    asks = co.sign_requests({i: signers[i].reveal(b, yes) for i, b in co.reveal_requests(b"", b"message").items()})
    for i in S:
        signers[i].sign(asks[i])
    flags, refusals = [], set()
    with changed("require", lambda f, holds, why, *a: f(holds or why == "tag" and not tested, why, *a)):
        for s in range(4):
            signers[1].states[saved.hd] = copy.copy(saved)
            try:
                flags.append(frozenset(alone(signers[1], co, b"other %d" % s, asks[1][-32:])))
            except Abort as e:
                refusals.add(str(e))
    print("control, with (V18):" if tested else "(V18) dropped:", f"{len(flags)} of 4 give flags, in {len(set(flags))} patterns; refused at:", ", ".join(refusals) or "none")

print("\n2. 5 of 5, three corrupt")
print("row | nonces that showed in a sum | bits on each | error | by formula | share at the surest 1,280 places | on five polynomials")
key, S = born(1, 5, 5), (1, 2, 3, 4, 5)
shares = [integer_share(key, i, S) for i in (1, 2)]
x16 = small(*shares)
for factor, count, tests, same in ((1, 3200, 80000, 1), (8, 2400, 6000, 1), (8, 4800, 6000, 1), (12, 2400, 6000, 1), (8, 2400, 6000, 0)):
    w = narrow(printed(key.P), factor, *shares) if factor > 1 else printed(key.P)

    def some(k):
        out = [np.zeros((count // PARTS, 2816), np.int32), np.zeros((count // PARTS, 256), np.int64), np.zeros((count // PARTS, 256), np.int64), np.zeros(count // PARTS, np.int64)]
        lib.once(C.c_uint64(5000 + 100 * factor + count + k), C.c_long(count // PARTS), C.c_long(tests), same, at(x16), C.byref(w), *map(at, out))
        return out
    shown, every, flagged, flags = map(np.concatenate, zip(*pool.map(some, range(PARTS))))
    estimate, formula = by_flags(w, shift(shares[0], w), shown / w.L, (1, 1 + 2 * w.R / w.V), tests, every, flagged, flags)
    error, found, _ = share_of(key, S[2:], 1, S, estimate)
    print(f"widths / {factor}" if factor > 1 else "printed", f"(M = {w.M:.1f}){'' if same else ', control, fresh nonces'} | {count} | {tests} | {error:.3f} | {formula:.3f} |", words(found), flush=True)

print("\n3. Sessions on the printed rows until the error by formula is %.3f steps, as powers of 2. A session with the good signer shows K / M^2 nonces." % (0.5 / RIGHT))
print("T of N | sessions with the good signer | copies of each | sessions of copies")
for T, N in ((2, 3), (3, 5), (5, 5)):
    key, S = born(1, T, N), tuple(range(1, T + 1))
    w, K, grid = printed(key.P), key.P.K, 0.5 if N > T else 1
    p, kept = 1 / w.M, 1 / (2 + 2 * CELL / w.V)
    floor = shift(integer_share(key, 1, S), w) / 49 * (1 - kept)
    tokens, copies = 2 * floor * w.V / (256 * kept * (grid / 2 / RIGHT)**2) / (K * p * p), (1 - p) / (p * 49 / 256) / floor
    print(f"{T} of {N} | {log2(tokens):.1f} | {log2(copies):.1f} | {log2(tokens * copies):.1f}")
