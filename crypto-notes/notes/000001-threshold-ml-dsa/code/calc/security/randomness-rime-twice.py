#!/usr/bin/env python3
"""One nonce of Rime under two challenges: how often both tests pass, and what the responses then show.
Run: python3 randomness-rime-twice.py      (about five minutes on four cores; it needs a C compiler)

The rule that is dropped is that no state is copied (specs/rime.md, section 10). In part 1 all signers of the reference
are restored to their states after Commit, and an honest coordinator runs the session again on other messages. A reader
divides the difference of two signatures by the difference of their challenges. In the control each message gets new
commitments. Part 2 runs the model of _rime_model.py on the printed rows. Part 3 is a count by formulas, on the means of part 2."""
import copy
from itertools import combinations
from multiprocessing import get_context

from _rime_model import *


def restored(job):
    """For each message: flags of signer 1, the attempts with all flags, the signature of each that combines, and the published one."""
    T, N, token, messages, again = job
    key, out = born(1, T, N), []
    g, S = key.g, range(1, T + 1)
    for m in range(messages):
        if m == 0 or not again:
            name = f"{T}/{token}/{m}"
            signers = {i: sign.Signer(key.shares[i]) for i in S}
            first = sign.Session(g, {i: x.offer(fresh(f"{name}/offer/{i}", 48)) for i, x in signers.items()})
            asks = first.commit_requests({i: fresh(f"{name}/salt/{i}") for i in S})
            first.take_commitments({i: signers[i].commit(b, fresh(f"{name}/next/{i}", 48)) for i, b in asks.items()})
            saved = {i: x.states for i, x in signers.items()}
        co = copy.copy(first)
        for i in S:
            signers[i].states = {hd: copy.copy(state) for hd, state in saved[i].items()}
        opened = {i: signers[i].reveal(b, yes) for i, b in co.reveal_requests(b"", b"message %d" % m).items()}
        replies = {i: signers[i].sign(b) for i, b in co.sign_requests(opened).items()}
        z = [responses(key.P, v) for v in replies.values()]
        every = {k for k in z[0] if all(k in x for x in z)}
        fit = {k: sig for k in sorted(every) for sig in [core.combine(g, co.picks[k], (co.picks[k].offset + sum(x[k] for x in z)) % q)] if sig}
        out.append((set(z[0]), every, fit, co.finish(replies), sum(map(bool, co.picks))))
    return out


def from_two(key, a, b):
    """s1 from two signatures and nothing else, if their nonces are equal."""
    z, c = ([2**19 - core.unpack(x[48:3248], 20) for x in (a, b)], [fips.sample_in_ball(65, x[:48]) for x in (a, b)])
    s1 = divide(z[0] - z[1], c[0] - c[1])
    return s1 is not None and (core.centred(s1) == secret(key)[:1280]).all() and signs_alone(key.g, s1)


def mean(tokens, f):
    """The mean over pairs of messages, with the error from the spread among tokens."""
    x = [np.mean([bool(f(a, b)) for a, b in combinations(t, 2)]) for t in tokens]
    return f"{np.mean(x):.3f} +- {np.std(x, ddof=1) / sqrt(len(x)):.3f}"


print("1. All signers restored after Commit. Each line gives the chance by formula from the row, and its share among pairs of messages.")
with get_context("fork").Pool(4) as workers:
    for T, N, tokens, messages in ((2, 3, 48, 8), (3, 5, 16, 7)):
        key = born(1, T, N)
        K, p = key.P.K, 1 / printed(key.P).M
        runs = workers.map(restored, [(T, N, t, messages, True) for t in range(tokens)], 1)
        control = workers.map(restored, [(T, N, -t, 3, False) for t in range(1, 5)], 1)
        each = [x for t in runs for x in t]
        picked, fit = sum(x[4] for x in each) / len(each) / K, sum(len(x[2]) for x in each) / sum(len(x[1]) for x in each)
        print(f"{T} of {N}: K = {K}, 1 / M = {p:.3f}, {tokens} sets of commitments with {messages} messages each; {picked:.3f} of attempts have a pick, {fit:.2f} of full sums combine")
        print(f"  some attempt passes twice at one signer: {1 - (1 - p**2)**K:.5f} | {mean(runs, lambda a, b: a[0] & b[0])}")
        print(f"  some attempt passes twice at all signers: {1 - (1 - p**(2 * T))**K:.2f}, or {1 - (1 - (picked * p**T)**2)**K:.2f} with picks counted | {mean(runs, lambda a, b: a[1] & b[1])}")
        x = picked * fit * p**T
        print(f"  both published signatures lie on one attempt: {p**T / (2 - p**T):.2f}, or {x / (2 - x):.3f} with picks and Combine counted | {mean(runs, lambda a, b: a[2] and b[2] and min(a[2]) == min(b[2]))}")
        print(f"  a reader of both gets s1 and signs | {mean(runs, lambda a, b: a[3] and b[3] and from_two(key, a[3], b[3]))}")
        for name, sessions in (("restored", runs[0] if N == 3 else None), ("control, new commitments for each message", [x for t in control for x in t])):
            pairs = [(a[2][k], b[2][k]) for t in ([sessions] if sessions else runs) for a, b in combinations(t, 2) for k in a[2].keys() & b[2].keys()]
            print(f"  pairs of signatures on attempts of one number, {name}: {len(pairs)}, and the reader signs after {sum(bool(from_two(key, *x)) for x in pairs)}", flush=True)

print("\n2. One nonce meets c and c'. Means on the second part, as multiples of the shifts v = c s and v' = c' s, each beside its formula.")
print("T of N | response to c on v', both pass: -1 | the same on v: 0 | on v', c' refused: 1 / (M - 1) | nonce on v, flag set: -1 | flag clear: 1 / (M - 1) | rate of two passes times M^2: 1 | the same at c' = c: e^(b^2)")
for T, N, count in ((2, 3, 3200000), (3, 5, 2400000), (5, 5, 2400000)):
    key, S = born(1, T, N), tuple(range(1, T + 1))
    w, x = printed(key.P), integer_share(key, 1, S)
    assert same_exponent(key.P, x, w)
    f = slopes(T, count, x, w)
    print(f"{T} of {N} (1 / (M - 1) = {1 / (w.M - 1):.2f}) |", " | ".join(f"{f[k].slope:.2f} +- {f[k].error:.2f}" for k in (6, 8, 7, 9, 10)), f"| {f[6].rate * w.M**2:.3f} | {f[16].rate * w.M**2:.3f}, {exp(shift(x, w)):.3f}", flush=True)

print("\n3. One token used in two sessions beside one good signer and T - 2 corrupt ones, 3 of 5. With b^2 for the squared shift in deviations, an attempt")
print("shows 2 b^2 / 3 nat if both sums show, b^2 / 4 if one shows after two passes, and b^2 / (4 (M - 1)^2) after a pass and a refusal.")
print("The rounding to cells is left out, and b^2 is a mean over four keys.")
print("suite | whole share: b^2, nat | the part that the corrupt signer lacks: b^2, nat | narrowing of its second part by 1,000 tokens")
for byte, name in ((5, "5, Gaussian pieces"), (1, "1, stock pieces")):
    keys, S = [born(byte, 3, 5, f"key/{n}") for n in range(4)], (1, 2, 3)
    w, K = printed(keys[0].P), keys[0].P.K
    x = [integer_share(key, 1, S) for key in keys]
    hidden = [y - core.scale(key.P, known_part(key, (3,), 1, S)[0]) for key, y in zip(keys, x)]
    p, prior = 1 / w.M, np.mean([np.var(y[1280:] / 4 / w.L) for y in hidden])
    weight = K * (p**4 * 2 / 3 + p**2 * 2 * p * (1 - p) / 4 + 2 * p * (1 - p) * p / 4 / (w.M - 1)**2)
    print(name, "|", " | ".join(f"{b2:.4f}, {weight * b2:.3f}" for b2 in (np.mean([shift(y, w) for y in ys]) for ys in (x, hidden))),
          f"| {100 * (1 - (1 + 1000 * 2 * weight * 49 / w.V * prior)**-0.5):.1f}%")
