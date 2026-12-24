#!/usr/bin/env python3
"""Rime with a slip at all signers: published signatures alone give s1.
Run: python3 randomness-rime-signatures.py      (about six minutes on four cores; it needs a C compiler)

One step is changed at both signers of 2 of 3, against section 9 of specs/rime.md: Accept always passes, or Sample is too narrow.
A reader has the public key and the signatures. It sums z against the conjugates of the challenges, rounds, tests the result on
the size of 2^13 t1 - A s1 and signs. Parts 1 and 2 run the model of _rime_model.py on a key of the reference, where z is the sum of
the first parts of the responses, with no Combine. Part 3 runs the reference on bytes, at widths where the bounds of Combine do not act.
Part 4 is a count by the rule that part 2 checks. The control is the same move against the specified signers."""
from multiprocessing import get_context

from _rime_model import *


class Narrow(sign.Signer):
    """Nonces have the variances 32 V and V for a small V. Accept is as specified."""
    def nonce(self, s, k): return super().nonce(s, k, self.V and (32 * self.V, self.V))


def published(job):
    """Signatures of honest sessions with three attempts, each accepted by a stock verifier."""
    V, first, count = job
    key, out = born(1 + suites.FEWER, 2, 3, fewer=3), []
    signers = {i: Narrow(key.shares[i]) for i in (1, 2)}
    for s in range(first, first + count):
        for x in signers.values():
            x.V, x.states = V, {}
        co, replies, _ = session(signers, b"message %d" % s, f"{V}/{s}")
        sig = co.finish(replies)
        if sig and verifies(key.g, b"message %d" % s, sig):
            out.append(sig)
    return out


def wins(key, estimate):
    s1, t1 = np.rint(estimate).astype(np.int64), core.unpack(key.g.pk[32:], 10)
    fits = np.abs(core.centred((t1 * 2**13 - fips.times_a(fips.expand_a(65, key.g.pk[:32]), s1 % q)) % q)).max() < 2**13
    return fits and (s1 == secret(key)[:1280]).all() and signs_alone(key.g, s1)


with get_context("fork").Pool(4) as workers:
    SIGNATURES = {V: sum(workers.map(published, [(V, first, 40) for first in range(0, count, 40)], 1), []) for V, count in ((4, 480), (8, 960), (0, 520))}

print("1. Mean of z as a multiple of c s1, on the printed row")
key, S = born(1, 2, 3), (1, 2)
shares, w = [integer_share(key, i, S) for i in S], printed(key.P)
assert same_exponent(key.P, shares[0], w)
f = sums(30, 2400000, shares, w)
print("no test | variance 25% low | control:", " | ".join(f"{f[k][0]:.2f} +- {f[k][1]:.2f}" for k in (1, 3, 0)), flush=True)

print("\n2. The whole attack on rows whose first part is narrow, with kappa = 2. The rule asks for 32 T V / (49 bias^2 (0.5 / %.2f)^2) signatures." % RIGHT)
print("row | slip | signatures, as a share of the rule | error | by the rule | s1 and a forgery for a stock verifier")
for factor, name, rule, fraction, steps in ((80, "no test", NO_TEST, 0, 6), (56, "no test", NO_TEST, 0, 6), (80, "variance 50% low", TRUE_TEST, 0.5, 6), (80, "control", TRUE_TEST, 0, 1)):
    w = narrow(printed(key.P), factor, *shares, kappa=2, first_alone=True)
    variance, bias = 64 * w.V * (1 - fraction), fraction or 1
    wanted, total, count = need(variance, 1, bias), 0, 0
    for step in range(steps):
        more = joint(100 * factor + 10 * rule + step + 50 * (steps == 1), int(wanted * (0.25 if steps > 1 else 2)), shares, low(w, fraction), rule, 1)
        total, count = total + more[0], count + more[1]
        estimate = rescaled(total[:1280] / (49 * count * w.L * bias))
        won = wins(key, estimate) or steps == 1 and wins(key, rescaled(total[:1280] / (49 * count * w.L * 0.5)))  # the control tries both biases
        print(f"first part / {factor}, M = {w.M:.1f} | {name} | {count}, {count / wanted:.2f} | {np.std(estimate - secret(key)[:1280]):.3f} | {sqrt(variance / 49 / count) / bias:.3f} |", "yes" if won else "no", flush=True)
        if won:
            break

print("\n3. On the reference, with three attempts a session. Sample draws at a small V, so the variance is low by nearly all of it and the bias is 1.")
key = born(1 + suites.FEWER, 2, 3, fewer=3)
for V, sigs in SIGNATURES.items():
    total, gram, found = np.zeros(1280), np.zeros(256), None
    for m, sig in enumerate(sigs, 1):
        c = core.conj(fips.sample_in_ball(65, sig[:48]))
        total, gram = total + core.times(c, 2**19 - core.unpack(sig[48:3248], 20)), gram + core.times(c, core.conj(c))
        if m % 10 == 0 and not found and wins(key, fold(unfold(total.reshape(5, 256)) / unfold(gram)).flatten()):
            found = m
    print(f"V = {V}, where the rule asks for {need(64 * V):.0f}:" if V else "control, the V of the row:", f"{len(sigs)} signatures,", f"s1 and a forgery after {found}" if found else "no win")

print("\n4. Signatures on the printed rows by the rule, as powers of 2, at one signature a session")
for name, bias in (("no test", 1), ("variance 1% low", 0.01)):
    print(name + ":", ", ".join(f"{log2(need(32 * T * printed(suites.params(suites.suite_of(1), T, N)).V, 1, bias)):.1f} at {T} of {N}" for T, N in ((2, 3), (3, 5), (5, 5))))
