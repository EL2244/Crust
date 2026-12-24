#!/usr/bin/env python3
"""Numbers and identities that the notes on aggregation print, recomputed.

Run: python3 code/calc/aggregate/notes.py
It serves ideas/aggregate/proving-mldsa.md, ideas/aggregate/outer-proof.md, ideas/aggregate/unregistered-keys.md, ideas/aggregate/merging.md and their proofs. Each check has a
control that changes one thing and must fail. It needs Python 3.8 or later, reads benchmarks/rows/moraine-two-layer.jsonl and takes about a minute.
"""
from fractions import Fraction
from math import comb, exp, lgamma, log, log2
import json, pathlib, sys

Q, Q2 = 8380417, 8257537
P = Q * Q2
STEP = P // 1655
GAMMA2 = (Q - 1) // 32
failed = []


def check(name, good, control):
    """A check passes if the claim holds and its control does not."""
    print(f"{name}: {'holds' if good else 'FAILS'}; control {'fails, as it must' if not control else 'PASSES'}")
    if not good or control:
        failed.append(name)


# Ranges by weights
def spans(weights, top):
    """Whether the subset sums of the weights are exactly 0 to top."""
    reach = 1
    for w in weights:
        reach |= reach << w
    return reach == (1 << (top + 1)) - 1


powers = [1 << i for i in range(19)]
check("twenty weights span 0 to 2 * 524091", spans(powers + [523895], 2 * 524091), spans(powers + [523896], 2 * 524091))


# UseHint from seven bits
def use_hint(h, w):
    """FIPS 204, Algorithms 36 and 40, at gamma_2 = (q - 1) / 32."""
    low = w % (2 * GAMMA2)
    if low > GAMMA2:
        low -= 2 * GAMMA2
    if w - low == Q - 1:
        high, low = 0, low - 1
    else:
        high = (w - low) // (2 * GAMMA2)
    if h == 0:
        return high
    return (high + 1) % 16 if low > 0 else (high - 1) % 16


def short_form(h, w, shift):
    a = (32 * w - shift) % Q % 32
    j, e = divmod(31 - a, 2)
    return (j + (e ^ h)) % 16


check("UseHint = j + (e xor h) mod 16 on all 2q inputs",
      all(use_hint(h, w) == short_form(h, w, 1) for w in range(Q) for h in (0, 1)),
      all(use_hint(0, w) == short_form(0, w, 0) for w in range(Q)))
corner = [w for w in range(Q) if (32 * w - 1) % Q // 32 >= GAMMA2]
check("the upper part a' reaches gamma_2 at w = 0 alone", corner == [0],
      [w for w in range(Q) if 32 * w % Q // 32 >= GAMMA2] == [0])


# Five products of chi in two
def times(x, y):
    """The product of two sums of variables over GF(2), as a set of monomials."""
    out = set()
    for a in x:
        for b in y:
            out ^= {tuple(sorted((a, b)))}
    return out


row = {tuple(sorted((i, (i + 1) % 5))) for i in range(5)}
two = times({2, 4}, {0, 3}) ^ times({1, 2}, {0, 1})
check("five products of neighbours from two products and a square", two ^ {(1, 1)} == row, two == row)

# Sizes
print("rows of a registered key:", (73 + 36) * 256 * 4, "bytes")
print("one ring pair of degree 4096 at 46 bits:", 2 * 4096 * 46 // 8, "bytes")
print("loss of a guessed position, W = 1008:", round(log2(1008), 2), "bits")
print("Keccak permutations of ExpandA at five a polynomial:", 30 * 5)

# Our times are read from the rows of two-layer Moraine for the module digest and distinct messages, on 8 threads and without set-up.
# 10,923 signers take four inner proofs, their checks and the outer proof. Zhang and Zhang's times are for 32,768 signatures on 16 cores.
ROWS = pathlib.Path(__file__).resolve().parents[3] / "benchmarks" / "rows" / "moraine-two-layer.jsonl"
STORED = {r["id"]: r["value"] / (1e3 if r["unit"] == "ms" else 1) for r in map(json.loads, ROWS.read_text().splitlines())}
KEYS = {683: 1024, 4032: 4032, 10923: 16128}
stored = lambda what, t, form="": STORED[f"moraine-two-layer#{what}-t{t}-n{KEYS[t]}-f{t - 1}-form-module-threads8-messages-each{form}"]
whole = 4 * (stored("wall-prove-inner", 10923) + stored("wall-check-inner", 10923)) + stored("wall-aggregate", 10923, "-set-small")
ours, theirs, theirs87 = 10923 / (whole * 8), 32768 / (2.68 * 16), 32768 / (4.13 * 16)
each = stored("verify-bytes", 10923, "-set-small") / 10923
print(f"all proofs for 10,923 signers on one machine: {whole:.1f} s")
print(f"signatures a core-second: {ours:.0f} for both layers, {theirs:.0f} for Zhang and Zhang, ratio {theirs / ours:.1f};",
      f"bytes a signature {each:.1f} and 49.2, ratio {49.2 / each:.1f}")
small, fast = (683 / (stored("prove-time", 683, form) * 8) for form in ("-set-small", "-set-fast"))
print(f"the same ratio at 683 signers: {theirs / small:.0f}, and {theirs / fast:.0f} with the fast parameters; at ML-DSA-87 (4.13 s, {theirs87:.0f} a core-second): {theirs87 / ours:.1f}")
alone = {t: t / (proofs * stored("wall-prove-inner", t) * 8) for t, proofs in ((683, 1), (4032, 1), (10923, 4))}
print("the inner proof alone, a core-second, and the ratio of Zhang and Zhang to it:",
      "; ".join(f"{rate:.0f} and {theirs / rate:.1f} at {t:,}" for t, rate in alone.items()))


# ExpandA with 280 draws a polynomial
def overrun(draws):
    reject = Fraction(2**23 - Q, 2**23)
    one = sum(comb(draws, k) * reject**k * (1 - reject) ** (draws - k) for k in range(draws - 255, draws + 1))
    x = 30 * one
    return log2(x.numerator) - log2(x.denominator)


print(f"a key overruns 280 draws in some polynomial: 2^{overrun(280):.3f} (298 draws: 2^{overrun(298):.2f})")

# The ring digest: digit bounds, and what rounding drops
BOUNDS = [1654] * 5 + [1022] * 5 + [255]
DROP, DROP2 = 25590, 67084670


def sure_width(keys, error=6):
    return keys * 256 * error * sum(BOUNDS) + 4096 * DROP + DROP2


most = max(n for n in range(1, 5000) if sure_width(n) < STEP)
check(f"the ring digest decodes with certainty up to {most} positions", most == 1988,
      max(n for n in range(1, 5000) if sure_width(n, 7) < STEP) == 1988)


# The tree: a tail bound on the width, over all sets of addresses
def log_mgf(s):
    """ln E exp(s |e|) for e from CBD_6."""
    return log(sum(comb(12, 6 + v) / 4096 * exp(s * abs(v)) for v in range(-6, 7)))


def error_share(keys, fail_bits):
    """The least W with Pr[some set of that many addresses passes W in some part] <= 2^-fail_bits, by Chernoff."""
    union = log(11) + keys * 64 * log(2) - lgamma(keys + 1) + fail_bits * log(2)
    bound = lambda s: (union + 256 * keys * sum(log_mgf(s * b) for b in BOUNDS)) / s
    lo, hi = 1e-6, 1e-3
    for _ in range(200):
        a, b = lo + (hi - lo) / 3, hi - (hi - lo) / 3
        lo, hi = (lo, b) if bound(a) < bound(b) else (a, hi)
    return bound(lo)


NORM = 2671
tail = Fraction(sum(comb(4096, k) for k in range(NORM + 1, 4097)), 2**4096)
print(f"the secret's 1-norm passes {NORM} with chance 2^{log2(tail.numerator) - log2(tail.denominator):.1f}")


def tree_width(keys, inner):
    return error_share(keys, 277) + inner * (NORM * DROP + DROP2)


print(f"width at 4,096 signers and one inner proof: {tree_width(4096, 1) / STEP:.3f} of the step")
print(f"width at 6,048 signers and 64 inner proofs: {tree_width(6048, 64) / STEP:.3f} of the step")
first = min(n for n in range(6048, 7000) if tree_width(n, 64) >= STEP)
check(f"the tree's width stays under the step at 6,048 and first fails at {first}",
      tree_width(6048, 64) < STEP and first == 6158, tree_width(6158, 64) < STEP)

# A middle statement's digest
print("ring digest in a middle statement:", (4096 * (18 + 26) + 2816 * 26) // 8, "bytes")

# Planting in every table. A slack of 1,040 bits keeps the loss under 2^-128 for layers times calls up to 2^256.
slack = lambda samples: 13 * samples - 2 * 4096 * log2(P)
check(f"29,100 samples leave {int(slack(29100))} bits of slack in the leftover hash lemma", slack(29100) > 1040,
      slack(29000) > 1040)

print("PASS" if not failed else "FAIL: " + ", ".join(failed))
sys.exit(1 if failed else 0)
