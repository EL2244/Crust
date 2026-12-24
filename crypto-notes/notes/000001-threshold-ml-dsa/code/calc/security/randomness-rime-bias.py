#!/usr/bin/env python3
"""Responses of one signer of Rime with a bias: a test that always passes, a sampler that is too narrow, a coin drawn twice.
Run: python3 randomness-rime-bias.py      (about seven minutes on four cores; it needs a C compiler)

Each line changes one step of an honest signer, against sections 8 and 9 of specs/rime.md, beside T - 1 corrupt signers. They sum the
second parts of its responses against the conjugates of the challenges, round, solve for s1 and sign. Parts 1 and 3 run the model of
_rime_model.py on keys of the reference, and part 2 is a count by the rule that part 3 checks. For a second try only the mean is run.
attacks-rime-accept-factor.py checks what the adversary forms from messages. A coin is
drawn twice by a signer that tries again and hides it, or by two copies that read fresh bytes for their coins and both reply.
The control is the same move against the specified signer."""
from _rime_model import *

print("1. Mean of the second part of a response as a multiple of c s, on the printed rows, below its formula")
print("T of N | no test | variance 10% low | 25% low | a second try | two copies, both pass | one passes | control")
for T, N, count in ((2, 3, 2400000), (3, 5, 1920000), (5, 5, 1920000)):
    key, S = born(1, T, N), tuple(range(1, T + 1))
    w, x = printed(key.P), integer_share(key, 1, S)
    assert same_exponent(key.P, x, w)
    f = slopes(40 + T, count, x, w)
    print(f"{T} of {N}, formula | 1 | 0.10 | 0.25 | 1 / (2 M - 1) = {1 / (2 * w.M - 1):.2f} | -1 | 1 / (M - 1) = {1 / (w.M - 1):.2f} | 0")
    print(f"{T} of {N}, model |", " | ".join(f"{f[k].slope:.2f} +- {f[k].error:.2f}" for k in (1, 4, 5, 3, 16, 17, 0)), flush=True)

print("\n2. The rule: m = (V + 2^26 / 12) / (49 bias^2 (0.5 / %.2f)^2) responses. Sessions, as powers of 2, for p = 1 / M." % RIGHT)
rows = [(P, printed(P)) for P in (suites.params(suites.suite_of(1), T, N) for T, N in ((2, 3), (3, 5), (5, 5)))]
print("case | squared bias, summed over a session | 2 of 3 | 3 of 5 | 5 of 5")
for name, words_, f in (("the test always passes", "K", lambda p: 1), ("variance 1% low", "0.01^2 K p", lambda p: 1e-4 * p),
                        ("a second try", "K p^3 / (2 - p)", lambda p: p**3 / (2 - p)), ("two copies", "K p^2 (1 + p) / (1 - p)", lambda p: p * p * (1 + p) / (1 - p))):
    print(name, "|", words_, "|", " | ".join(f"{log2(need(w.V + CELL) / (P.K * f(1 / w.M))):.1f}" for P, w in rows))
print("least fraction by which a variance is read as low within 2^64 sessions | |", " | ".join(bits(sqrt(need(w.V + CELL) / (P.K / w.M) / 2**64)) for P, w in rows))

print("\n3. The whole attack. A win is the hidden s1 itself and a forgery for a stock verifier.")
print("row | slip | responses, as a share of the rule | error | by the rule | win at the surest 1,280 places | on five polynomials | control")
yes_no = lambda wins: " | ".join("yes" if v else "no" for v in wins)
for T, N, factor, fraction, shares_of_rule in ((5, 5, 1, 0, (0.25, 0.3)), (3, 5, 8, 0, (0.25,) * 5), (3, 5, 16, 0, (0.25,) * 4), (5, 5, 8, 0.5, (0.25,) * 3), (5, 5, 8, 0.25, (1 / 16,))):
    key, S = born(1, T, N), tuple(range(1, T + 1))
    x = integer_share(key, 1, S)
    w = narrow(printed(key.P), factor, x) if factor > 1 else printed(key.P)
    variance, bias = w.V * (1 - fraction) + w.R, fraction or 1
    rule, total, count, checked = need(variance, 1, bias), 0, 0, factor > 8
    for step, part in enumerate(shares_of_rule):
        more = lone(100 * factor + 10 * T + step, int(rule * part * (w.M if fraction else 1)), x, low(w, fraction), [TRUE_TEST] if fraction else [NO_TEST, TRUE_TEST])
        total, count = total + more[0], count + more[1]
        error, wins = recover(key, S[1:], 1, S, total[0][1280:] / (49 * count[0] * bias))
        control = ""
        if wins[0] and not checked:  # on the printed row the same attempts, and else as many responses
            other, checked = (total[1:], count[1:]) if factor == 1 else lone(900 + T, int(count[0] * w.M), x, w, [TRUE_TEST]), True
            control = "win" if any(recover(key, S[1:], 1, S, other[0][0][1280:] / (49 * other[1][0] * bias))[1]) else f"no win after {other[1][0]}"
        print(f"{T} of {N},", f"widths / {factor}" if factor > 1 else "printed", "|", f"variance {fraction:.0%} low" if fraction else "no test", f"| {count[0]}, {count[0] / rule:.2f} |",
              f"{error:.3f} | {sqrt(variance / 49 / count[0]) / bias:.3f} |", yes_no(wins), "|", control, flush=True)
key, S = born(1, 5, 5), (1, 2, 3, 4, 5)
x = integer_share(key, 1, S)
w = narrow(printed(key.P), 8, x)
total, count = lone(77, 9600000, x, w, [TWO_COPIES] * 3)
weights = np.array([-1, count[0] / (count[2] - count[0])])  # -1 and 1 / (M - 1), with M from the rates that show
error, wins = recover(key, S[1:], 1, S, (weights @ total[:2])[1280:] / (49 * weights**2 @ count[:2]))
print(f"5 of 5, widths / 8 | two copies | {count[0]} and {count[1]}, {weights**2 @ count[:2] / need(w.V + w.R):.2f} | {error:.3f} | {sqrt((w.V + w.R) / (49 * weights**2 @ count[:2])):.3f} |",
      yes_no(wins), "|", "win" if any(recover(key, S[1:], 1, S, total[2][1280:] / (49 * count[2]))[1]) else f"no win after {count[2]}")
