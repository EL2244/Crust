#!/usr/bin/env python3
"""Evaluate the published unforgeability bounds of SHRINCS and FAEST v3 (Appendix J).

Each assumption is priced at exhaustive search with q queries: q/2^128 classically and
4q^2/2^128 with Grover's algorithm. Statistical terms are as printed in the papers, with q
queries in total. "Bits" is log2 of the q at which the bound reaches 1 (0 if it always does).
Many keys are handled by a union bound. The reductions' own running time is not counted.

Kudinov's analysis of SHRINCS (18 November 2026) prices its assumptions at upper
bounds for ideal functions instead. The last part reproduces its figures.

The rows for the theorems of note 000006 call that note's own scripts, with its values for the
assumptions. They allow q queries to each oracle and charge the reductions' cipher calls.
"""

import os
import sys
import tempfile
from math import ceil, exp, expm1, lgamma, log, log1p, log2, sqrt
from unittest.mock import patch

NOTE_000006 = os.environ.get("NOTE_000006", "../../../000006-faest")
sys.path.insert(0, NOTE_000006 + "/faest-v3-security/python/bounds")
sys.path.insert(0, "../faest")
import parameters, qrom, rom, specification
from crt import gate_count, tree_moduli, write

N = 2.0**128


def search(q, quantum):
    """The chance of finding a 128-bit secret in q queries."""
    return (4 * q * q if quantum else q) / N


def bits(bound):
    """log2 of the q at which bound(q) reaches 1."""
    lo, hi = 0.0, 130.0
    for _ in range(50):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if bound(2.0**mid) < 1 else (lo, mid)
    return lo


def covered(sigs, h, k, a):
    """Probability that a random digest selects only revealed FORS secrets."""
    load = sigs / 2.0**h
    return sum(
        exp(-load + r * log(load) - lgamma(r + 1) + k * log(-expm1(r * log1p(-(2.0**-a)))))
        for r in range(1, int(2 * load) + 150)
    )


# How often each assumption occurs in Theorems 4.3 and 4.2 of Kudinov's analysis.
STATELESS = {"PRF": 2, "UD": 16, "TCR": 8, "PRE": 1, "DSPR": 1}
STATEFUL = {"UD": 16, "TCR": 4, "PRE": 1, "TCR-EXCL": 1}  # one TCR term is S-TCR(+C)
# Its Table 6: coefficients of q/2^128 (classical), and of q^2/2^128 and q/2^64 (quantum).
GENERIC = {
    "PRF": (1, 0, 2),
    "UD": (1, 4, 0),
    "TCR": (4, 32, 4),
    "PRE": (2, 12, 0),
    "DSPR": (2, 32, 0),
    "TCR-EXCL": (2, 8, 2),
}
H, K, A = 45, 10, 13


def shrincs(sigs, quantum):
    """Theorem 4.3, priced at exhaustive search."""
    terms = sum(STATELESS.values()) + covered(sigs, H, K, A) * N
    return lambda q: terms * search(q, quantum)


def kudinov(stateless=True, one_time_keys=0):
    """Theorems 4.1 to 4.3 with Kudinov's Tables 6 and 7, omitting the forgery's verification
    and the small constants that are added to q."""
    terms = [*STATELESS.items()] * stateless + [*STATEFUL.items()] * (one_time_keys > 0)
    classical, square, linear = (sum(n * GENERIC[t][i] for t, n in terms) for i in range(3))

    def at(sigs, quantum):
        gamma = covered(sigs, H, K, A) * stateless

        def bound(q):
            if not quantum:  # the last term is the "pull part" at 2^40 signatures
                return (
                    (classical + 2 * (one_time_keys > 0)) * q / N + gamma * q + stateless * q * q / 2**256.98
                )
            sl, sf = (p * q + p * (p - 1) / 2 for p in (sigs * stateless, one_time_keys))
            return (
                (square / N + 16 * gamma) * q * q
                + linear * q / sqrt(N)
                + 32 * (sl + sf) / N
                + 4 * sqrt(sf / N)
            )

        return bound

    return at


def leaves(tau, grind):
    """Seeds in a FAEST signature with tau repetitions and 'grind' bits of proof of work."""
    k, larger = divmod(128 - grind, tau)
    return (tau + larger) * 2**k


def path(tau, grind, em):
    """PRP terms from below the root to one hidden leaf and its expansion (Lemma 10.24)."""
    return ceil(log2(leaves(tau, grind))) - 1 + (1 if em else 2)


def per_signature(tau, grind, em=False):
    """Theorem 10.42: the PRF, the root twice, and tau + 1 paths, all doubled."""
    return 2 * (3 + (tau + 1) * path(tau, grind, em))


DEGREE = 7


def param_set(tau, grind, em):
    """The same parameters in the form of note 000006's scripts. These bounds do not depend on T_open."""
    return parameters.ParamSet("EM" * em, 128, 640 if em else 960, tau, grind, 128, gate_count(tau, grind))


def faest(tau, grind, em=False, repaired=False, charged=False, by_iv=False, tree=True, prf=True):
    """FAEST v3 specification: Theorems 10.30 and 10.42 (classical); Lemmas 10.49 and 10.50
    and Theorem 10.53, bracketed as in Corollary 10.54 (quantum). Printed terms with a denominator
    of 2^448 or more, constant multiples of 2^-128 and constants added to query counts are dropped,
    and so are the signer's queries in the classical bound for a key without a witness.

    repaired=True applies the repairs in section 10 of note 000006's proof paper. Classically, it
    also counts the reduction's key tests.
    charged=True adds the AES calls that simulate the signatures to each search, as classical calls.
    by_iv=True replaces Lemma 10.52 as in item I8 of that paper.
    tree=False drops the steps that replace seeds, and prf=False the step that replaces H3's output.
    """
    GATES, signer = gate_count(tau, grind), param_set(tau, grind, em).W

    def at(sigs, quantum):
        def bound(q):
            prp, rounds = search(q, quantum) + charged * sigs * signer / N, DEGREE + (0 if em else tau)
            # Almost-injectivity, priced as collision search (Remark 10.14).
            inject = ((q**3 if quantum else q * q) / N**2 + leaves(tau, grind) / N) * em
            if quantum:
                total = q + (tau + 4) * sigs  # Corollary 10.54 counts the simulator's queries
                sound = 10 * (tau + 1) * total**3 / N**2 + 10 * rounds * total**2 / N + inject
                program = (
                    2 * sigs * q * q / N
                    + 24 * GATES * sqrt(q + GATES * sigs)
                    + 3 * sigs * sqrt(128 * GATES * q)
                ) / N
                if by_iv:
                    program += 3 * sigs * sqrt((q + sigs) / N)
                else:
                    program += 6 * sigs * sqrt((path(tau, grind, em) + 1) * prp + 3 * sqrt(q) / N + q / N**2)
            else:
                sound = 2 * q * q / N**2 + rounds * q / N + q * inject
                program = (260 * sigs * q + q * q + (2 * tau + 3) * sigs**2) / N**2 + 16 * q / N
            program += 2 * sigs / N + 512 * GATES * sigs**2 / N**2
            key_only = 4 * (sound + 4 / 3 * prp)  # 3/4 of the keys are valid
            if repaired and quantum:
                key_only *= 2.01 * 130  # isolating one valid key
                program += 20 * (q + sigs + 3) ** 3 / N**2  # two messages with one hash
                program += 20 * sigs * (q + 2) ** 2 / N**3 / 2**64  # a repeated second challenge
            elif repaired:  # up to six key tests per query (Lemma 4.6) replace the term for hitting H5
                key_only += 4 * 4 / 3 * 6 * prp
                program -= 16 * q / N
            return 2 * key_only + sigs * (tree * (per_signature(tau, grind, em) - 2) + prf * 2) * prp + program

        return bound

    return at


def note_000006(tau, grind, em=False, hiding="A2", messages="repeated", test_cost=1):
    """Corollary 4.11 and Theorems 7.2 and 7.10 of the proof paper.

    hiding is "PRP" (single-key security), "A2" (multi-key security) or "A2*" (the hidden part of a
    tree is pseudorandom; classical only). messages is "repeated", the standard game, or "distinct",
    where the attacker never asks twice for one message, both for randomized signing, or else
    "deterministic" or "secret" for a stored secret. test_cost charges each test of a key as that
    many evaluations of the one-way function. These two matter only to the quantum bound.
    """
    p = param_set(tau, grind, em)

    def at(sigs, quantum):
        sigs = parameters.mpf(sigs)
        if quantum:
            return lambda q: qrom.bound(p, parameters.mpf(q), sigs, messages, prp=hiding == "PRP", test_cost=test_cost)
        return lambda q: rom.bound(p, parameters.mpf(q), sigs, "A0", hiding)

    return at


CASES = [(1, 2.0**20), (1, 2.0**40), (2.0**27, 2.0**8)]  # (keys, signatures per key)


def level(scheme, keys, sigs, quantum):
    bound = scheme(sigs, quantum)
    return bits(lambda q: keys * bound(q))


def row(name, scheme):
    print(
        f"{name:44}"
        + "".join(f"{level(scheme, *c, False):9.1f} /{level(scheme, *c, True):5.1f}" for c in CASES)
    )


print(
    f"{'Bits, classical / quantum':44}"
    + "".join(f"{s:>16}" for s in ("2^20 sigs", "2^40 sigs", "2^27 x 2^8"))
)
row("Stateless SHRINCS", shrincs)
row("Stateless SHRINCS, with Kudinov's prices", kudinov())
row("Both modes, with Kudinov's prices", kudinov(True, 2**8))
SETS = {
    "FAEST-128s": (11, 7),
    "FAEST-128f": (17, 8),
    "FAEST-EM-128s": (11, 7, True),
    "FAEST-EM-128f": (17, 8, True),
}
for repaired in (False, True):
    if repaired:
        print("\nWith the repairs of note 000006")
    for name, p in SETS.items():
        row(name, faest(*p, repaired=repaired))

print("\nVariants of the specification's bound for FAEST-128s")
row("The simulated signer's AES calls counted", faest(11, 7, charged=True))
row("Lemma 10.52 replaced as in item I8", faest(11, 7, by_iv=True))
row("The same, with the repairs", faest(11, 7, repaired=True, by_iv=True))
row("The same, without the steps for seeds", faest(11, 7, repaired=True, by_iv=True, tree=False))
row("The same, without the step for H3 instead", faest(11, 7, repaired=True, by_iv=True, prf=False))
most = max(s for s in range(65) if faest(11, 7, charged=True)(2.0**s, True)(1) < 1)
print(f"With those calls counted, the quantum bound is above 1 beyond 2^{most} signatures.")

for hiding, messages, title in (
    ("PRP", "repeated", "single-key security of AES"),
    ("A2", "repeated", "multi-key security of AES"),
    ("A2", "distinct", "multi-key security of AES, if no message is signed twice"),
):
    print("\nThe theorems of note 000006, from", title)
    for name, p in SETS.items():
        row(name, note_000006(*p, hiding=hiding, messages=messages))
print("\nClassically, from the hiding of a whole tree (its assumption A2*)")
for name, p in SETS.items():
    print(f"{name:44}" + "".join(f"{level(note_000006(*p, hiding='A2*'), *c, False):16.1f}" for c in CASES))

print("\nVariants of note 000006's bounds for FAEST-128s")
row("Deterministic, single-key security", note_000006(11, 7, hiding="PRP", messages="deterministic"))
row("Deterministic, multi-key security", note_000006(11, 7, messages="deterministic"))
secret = note_000006(11, 7, messages="secret")
row("A stored secret", secret)
row("A secret from the key's seed", lambda s, b: lambda q: secret(s, b)(q) + b * 8 * q * q / N)
ROWS = ("PRP", "repeated"), ("A2", "repeated"), ("A2", "distinct")
for hiding, messages in ROWS:
    row(f"2^10 per key test, {hiding}, {messages}", note_000006(11, 7, False, hiding, messages, 1024))
for hiding, messages in ROWS:
    scheme = note_000006(11, 7, False, hiding, messages)
    assert all(0.2 < level(scheme, k, s, True) - level(scheme, 2 * k, s, True) < 0.51 for k, s in CASES)
print("Read where the bound reaches 1/2, the quantum entries are up to half a bit lower.")
p, sigs = param_set(11, 7, False), parameters.mpf(2) ** 40
calls = (sigs + 1) * p.W
assert 2.01 * 130 * qrom.a1_ideal(p, calls, 0, sigs, 1, False, 0) > 1
print(f"The signer's 2^{log2(calls):.1f} AES calls at 2^40 signatures, counted as quantum, leave no entry.")
print(f"The classical bound at q = 2^40, from multi-key security: 2^{log2(rom.bound(p, sigs, sigs, 'A0', 'A2')):.1f}")
last = note_000006(11, 7, messages="distinct")(sigs, True)
q = 2 ** bits(last)
with patch.object(qrom, "a1_ideal", lambda *_: 0):
    print(f"The pseudorandom public key makes up {1 - float(last(q)):.0%} of the bound for distinct messages.")

print("\nThe hashes that build a whole SHRINCS key's few-time keys, without and with PRF calls")
for per_leaf in (2, 3):
    calls = 2.0**H * K * 2**A * per_leaf
    classical, quantum = (shrincs(2.0**40, b)(calls) for b in (False, True))
    print(f"  2^{log2(calls):.1f}: the bound is 2^{log2(classical):.1f} if classical, 2^{log2(quantum):.1f} if quantum")
    assert quantum > 1 and kudinov()(2.0**40, True)(calls) > 1

print("\nAll the FAEST sets that compare.py searches, after 2^40 signatures: least and greatest")
searched = [(t, g) for t in range(8, 27) for g in range(1, 24) if tree_moduli(t, g)]
with tempfile.TemporaryDirectory() as tmp:
    for p in searched:  # solving for the multiplication tables verifies them
        write(*p, tmp)
for em in (False, True):
    for tau, grind in searched:  # the side conditions of both proofs
        p = param_set(tau, grind, em)
        assert (tau + 1) * 2 ** max(p.d) < 2**31 and p.L + tau < 2**31 and p.ell + 6 <= 2**12
        assert all((2 if em else 3) * 2**d != 2 * tau for d in p.d)
        assert specification.rho_cma_exponent(p, 2**64) < log(2)
    for name, scheme in ("specification", faest), ("note 000006, multi-key", note_000006):
        found = [[level(scheme(*p, em), 1, 2.0**40, b) for p in searched] for b in (False, True)]
        print(
            f"  {'FAEST-EM' if em else 'FAEST'}, {len(searched)} sets, {name}: "
            + " / ".join(f"{min(x):.1f} to {max(x):.1f}" for x in found)
        )

print("\nFAEST-128s at 1 and 2^32 signatures, for comparison with Table 7 of note 000006's proof paper")
p = param_set(11, 7, False)
for repaired in (False, True):
    ours = [level(faest(11, 7, repaired=repaired), 1, s, b) for s in (1, 2.0**32) for b in (False, True)]
    table = [
        bits(lambda q: specification.qrom(p, q, s, repaired=repaired) if b else specification.rom(p, q, s))
        for s in (1, 2.0**32)
        for b in (False, True)
    ]
    print(
        f"  {'repaired' if repaired else 'as printed'}, classical / quantum: "
        "%.1f / %.1f and %.1f / %.1f" % tuple(ours) + "; at that table's prices %.1f / %.1f and %.1f / %.1f" % tuple(table)
    )
    assert abs(ours[2] - table[2]) < 0.05 and abs(table[3] - ours[3] - 1) < 0.1

print("\nFAEST's loss per signature")
for name, p in SETS.items():
    print(f"  {name}: {per_signature(*p)}")

print("\nKudinov's Table 5, which rounds down")
for name, scheme, published in (
    ("stateless", kudinov(), (122.23, 58.5)),
    ("stateful", kudinov(False, 2**20), (122.75, 59.2)),
    ("both modes", kudinov(True, 2**20), (121.47, 58.0)),
):
    ours = [level(scheme, 1, 2.0**40, quantum) for quantum in (False, True)]
    print(f"  {name}: {ours[0]:.3f} / {ours[1]:.2f}, published {published[0]} / {published[1]}")
    assert 0 <= ours[0] - published[0] < 0.01 and 0 <= ours[1] - published[1] < 0.1
