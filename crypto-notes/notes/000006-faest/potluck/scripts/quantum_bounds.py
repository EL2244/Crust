#!/usr/bin/env python3
"""Recomputes the quantum figures of the paper: tab:qrom and tab:qrom-tight, and the limit that the MPC's streams set.

It also checks numerical side conditions of Appendices C.3, D and E. The figures use the heuristic
cost model of app:qrom-concrete, in which generic search is the best attack on each assumption.
"""
import json
from dataclasses import dataclass
from math import comb, exp, log, log2, sqrt

from common import LEVELS, LOG_SESSIONS, POTLUCK, SETS, blocks, check_row, committee_streams, lean_blocks, marked_keys


@dataclass(frozen=True)
class CostModel:
    """The conventions of app:qrom-concrete. The tables use the defaults."""

    signer_is_quantum: bool = False  # Count the signer's classical work as quantum calls.
    quantum_memory: bool = True  # Reductions look up their tables of sessions for free.
    prove_calls: int = 0  # Cipher calls charged per query for running Prove.
    free_oracles: bool = True  # Otherwise functions of bounded independence cost q + N calls per query.


def generic_advantage(s, model, quantum_calls, classical_calls):
    if model.signer_is_quantum:
        return 64 * (quantum_calls + classical_calls) ** 2 / 2.0**s.lam
    return (64 * quantum_calls**2 + 8 * classical_calls) / 2.0**s.lam


def advantages(s, model, q, sessions, deterministic=False):
    """The advantage of our reduction against public keys, and that of each of the others."""
    key_test = 1 if s.even_mansour or s.lam == 128 else 2  # Cipher calls to test one key.
    m = 1 + s.lam // 64  # The largest number of sessions with one IV.
    classical = (sessions + 1) * (s.tree_calls + 8) + 2 * m * key_test * s.n_mult
    lookups = (0 if model.quantum_memory else sessions) + (0 if model.free_oracles else q + sessions)
    quantum = q * (1 + (2 * key_test if deterministic else 0) + lookups)
    extra = q * ((2 * m + 2) * key_test + model.prove_calls)
    return generic_advantage(s, model, quantum + extra, classical), generic_advantage(s, model, quantum, classical)


def epsilon(s, model, q, qs, qp, tree, prp_term=True, deterministic=False):
    """The quantity epsilon of thm:qrom-full, for qs signatures and qp presignatures.

    The tree's term is derived from AES as a PRP ("prp"), assumed directly ("assumed") or left out (None).
    """
    sessions, n = qs + qp, 2.0**s.lam
    public_key, other = advantages(s, model, q, sessions, deterministic)
    injectivity = other if s.even_mansour else 0
    first = 44 * s.lam * (public_key + injectivity + 16 * s.tau * ((q + 3 * s.tau) ** 2 + sessions) / n)
    tree_advantage = {"prp": 1.01 * s.nu * sessions * other, "assumed": other, None: 0}[tree]
    presignatures = 17 * s.nu * qp * other if prp_term else 0
    return first + 2 * tree_advantage + presignatures + 12 * qs / 2.0**64 * sqrt((q + sessions) * 32 / n)


def birthday_term(s, qp):
    return 20 * (log2(qp) + 3) ** 2 * s.nu * qp / 2.0**119


def epsilon_pre(s, model, q, qp):
    """The term for presignatures in thm:qrom-tight, for qp a power of two."""
    return 20 * (log2(qp) + 3) ** 2 * advantages(s, model, q, qp)[1] + birthday_term(s, qp)


# Each bound below is for q queries and n signatures and presignatures in all.


def specification(s, model, q, n):
    """Corollary 10.54 of the specification. Its small terms and classical work are dropped, in its favour."""
    size, depth = 2.0**s.lam, (s.leaves - 1).bit_length()
    advantage = generic_advantage(s, model, q, 0)
    valid_keys = 0 if s.lam == 192 and not s.even_mansour else 3 / 4
    queries = q + (s.tau + 4) * n + 3 * s.tau + 26
    search = 10 * (s.tau + 1) * queries**3 / size**2 + 10 * queries**2 * (s.tau + (0 if s.even_mansour else 7)) / size
    key_only = (search + advantage * (2 if s.even_mansour else 1)) / (1 - valid_keys)
    return 2 * key_only + 6 * n * sqrt((depth + 1) * advantage) + 2 * n * (1 + s.tau * depth) * advantage


def one_message(s, model, q, n):
    return 2 * epsilon(s, model, q, n, 0, "prp") + 8 * q**2 * n / 2.0**s.lam


def distinct_messages(s, model, q, n):
    return 2 * epsilon(s, model, q, n, 0, "assumed") + 8 * q**2 / 2.0**s.lam


def deterministic_signing(s, model, q, n):
    return (q + 2) * epsilon(s, model, q, n, 0, "assumed", deterministic=True)


def presigning(s, model, q, n):
    return epsilon(s, model, q, 0, n, "prp")


def presigning_and_one_signature(s, model, q, n):
    return (q + 2) * epsilon(s, model, q, 1, n - 1, "prp", deterministic=True)


def tight_presigning(s, model, q, n):
    return epsilon(s, model, q, 0, n, None, prp_term=False) + epsilon_pre(s, model, q, n)


def tight_presigning_and_one_signature(s, model, q, n):
    rest = epsilon(s, model, q, 1, n - 1, "assumed", prp_term=False, deterministic=True)
    return 2 * (q + 2) * rest + epsilon_pre(s, model, q, n)


def reach(bound):
    """The largest r for which bound(2^r) is below 1/2, or -1 if there is none."""
    r = -1
    while bound(2.0 ** (r + 1)) < 0.5:
        r += 1
    return r


def row(bound, model=CostModel()):
    """For each level and number of sessions, the reach of the bound for the worst parameter set."""
    worst = [
        min(reach(lambda q: bound(s, model, q, 2**e)) for s in SETS if s.lam == lam)
        for lam in LEVELS
        for e in LOG_SESSIONS
    ]
    return ["--" if r < 0 else str(r) for r in worst]


def rank(vectors):
    """The rank over F_2 of integers read as bit vectors."""
    basis = []
    for v in vectors:
        for b in basis:
            v = min(v, v ^ b)
        if v:
            basis.append(v)
    return len(basis)


def check_side_conditions():
    for s in SETS:
        assert marked_keys(s)[0] < s.nu

        # W_tree is injective, for the tables generated from the specification.
        tables = POTLUCK.parent / "lean" / "tables" / f"t_{s.lam}_{s.tau}_{s.w_grind}.json"
        assert rank(int(x, 16) for x in json.loads(tables.read_text())["Wt"]) == s.n_delta

        assert 4 * s.lam - 10 * s.n_delta <= -5 * s.lam and s.leaves.bit_length() <= 16
        assert 2 * (1 + 2**-10) * 3.3 * (s.lam + 1) * 4.002 <= 44 * s.lam
        assert 81 + 5 * s.tau <= 15 * s.tau and 8.5 * s.tau + 64 <= 15 * s.tau and 2 * s.tau + 8 <= 3 * s.tau
        assert s.tau + 0.6 * s.lam <= s.lam - 34 and s.tau >= 11

    # The constants at the end of the proof of thm:qrom-full.
    assert 1 / 2 + 4 / 8.2 + 4 / 400 <= 1 and 8.2 * 2.02 <= 17 and 8.2 * sqrt(2) <= 12 and 1 / (1 - 0.7501) <= 4.002
    # The constants at the end of the proof of thm:qrom-tight.
    assert 1 + 1.1 * 3.001 <= 4.31 and 11 + 1.1 * 2.001 <= 14 and 28 * 16 <= 2**9
    assert 1 / 1.9 + 1 / 2.12 <= 1 and 2.12 * 9 * 9 + 1.9 <= 20 * 9 and 2.12 * 67**2 * 2**9 < 2**23


def print_remarks():
    """The figures in the text around the two tables, and the constants of the proofs that are not checked above."""
    model = CostModel()
    variants = {
        "thm:qrom, with its constant 20": lambda s, m, q, n: (
            epsilon(s, m, q, 0, n, None, prp_term=False) + 20 * s.nu * n * advantages(s, m, q, n)[1]),
        "thm:qrom-full, tree assumed": lambda s, m, q, n: epsilon(s, m, q, 0, n, "assumed"),
        "the same, with one deterministic signature": lambda s, m, q, n: (
            (q + 2) * epsilon(s, m, q, 1, n - 1, "assumed", deterministic=True)),
        "thm:qrom-tight, without the loss of Games 4 to 6": epsilon_pre,
        "thm:qrom-tight, with the loss of prop:round2": lambda s, m, q, n: (n + 1) * tight_presigning(s, m, q, n),
    }
    print("Presignatures, under variants of the bounds")
    for name, bound in variants.items():
        print(f"  {name:<52}" + "".join(f"{c:>7}" for c in row(bound)))
    bound = variants["thm:qrom, with its constant 20"]
    ends = {s.name: next(e for e in range(65) if reach(lambda q: bound(s, model, q, 2**e)) < 0) for s in SETS if s.lam == 128}
    print("thm:qrom is not below 1/2 from these numbers of presignatures on:", ", ".join(f"{k} 2^{e}" for k, e in ends.items()))
    # The time of a test with functions of bounded independence exceeds key search at the entries marked (*).
    for starred in (tight_presigning, tight_presigning_and_one_signature):
        columns = ((lam, e) for lam in LEVELS for e in LOG_SESSIONS)
        assert all(2 ** int(r) * (2 ** int(r) + 2**e) > 2 ** (lam // 2) for (lam, e), r in zip(columns, row(starred)))
    # The additive terms of the values for the tree in Lean's Tight statements, at 2^64 presignatures: the heuristic
    # value, and the companion paper's value at lambda = 128 and at the other levels.
    last = [log2(20 * (64 + 3) ** 2) - e for e in (45, 23, 38)]
    assert all(-0.1 < x - y <= 0 for x, y in zip(last, (-28.5, -6.5, -21.5)))
    print("The additive terms of the values for the tree contribute", ", ".join(f"2^{x:.2f}" for x in last))
    entries = zip(((lam, 2**e) for lam in LEVELS for e in LOG_SESSIONS), row(tight_presigning))
    share = max(epsilon_pre(s, model, 2.0 ** int(r), n) / tight_presigning(s, model, 2.0 ** int(r), n)
                for (lam, n), r in entries for s in SETS if s.lam == lam)
    print(f"At the entries for thm:qrom-tight, epsilon_pre is at most {share:.3f} of the bound.")

    # Isolating a key (Game 5): theta exp(-theta) increases on (1/2, 1].
    assert exp(-1 / 2) / 2 > 1 / 3.3
    isolation = max(2 * (1 + 2**-10) * 3.3 * (s.lam + 1) * 4.002 / s.lam for s in SETS)
    print(f"With a random function, isolating a key costs a factor {isolation:.2f} lambda.")

    # The first leaf is node L - 1. Two roots give it one commitment if their paths share a key, or by chance.
    keys = max(s.leaves.bit_length() for s in SETS)
    work = max(2 * ((s.leaves.bit_length() - 1) * blocks(2 * s.lam) + blocks(4 * s.lam)) for s in SETS)
    print(f"The path to the first leaf has at most {keys} keys, and two paths take at most {work} blocks.")
    assert 1.01 * keys <= 17 and work <= 256 and keys + 1 <= 2**5

    assert 17 + 2 * 1.01 <= 20 and 8 * 2.02 <= 17  # thm:qrom and prop:q-blackbox
    assert all((s.tau + 1) * ((s.tau + 3) * 2**64 + 2 ** (s.lam // 2) + s.tau) <= 2**s.lam for s in SETS)  # delta
    assert 65 - 2**12 * (1 - 2**-14) / log(2) < -4000 and 1 / (1 - 2**-14) <= 1.001  # the searches of the tests
    assert 2 * 4.31 <= 9 and 2.12 * 9 <= 19.1 and 19.1 * 9 + 1.9 <= 20 * 9  # thm:qrom-tight
    assert 8 * 4.006 <= 33 and 32 * 31 / 2 <= 2 ** (128 - 119)  # prop:tree-qicm


def print_protocol_terms():
    """The terms that the MPC and direct signing add, at lambda = 128 with 2^32 runs."""
    runs, per_run, size = 2**32 + 1, 2**21, 2.0**128
    # Three parties: the reduction for one hidden stream computes the three streams of every run and its tree.
    others = runs * (3 * per_run + next(s for s in SETS if s.name == "EM-128f").tree_calls)
    assert others < 2**55 and runs * 8 * 2**55 / size < 2**-37.9 and runs * 64 * (runs * per_run) ** 2 / size > 1
    streams = reach(lambda p: runs * (64 * p**2 + 8 * others) / size)
    print(f"With 2^32 presignatures, the MPC's streams limit the bound to 2^{streams} calls (app:mpc-e2e).")
    larger = [reach(lambda p: m * runs * (64 * p**2 + 8 * m * runs * per_run) / size) for m in (55, 861)]
    print("  For 3-of-5 and 11-of-21 the limits are 2^{} and 2^{} (app:mpc-shamir).".format(*larger))

    def adaptive(t, n, seeded=False, per_run=per_run):
        """The sum over the guesses. Each loses the number of streams that its set does not hold."""
        hidden = [committee_streams(n, h, seeded) for h in range(n, n - t, -1)]
        total = sum(comb(n, f) * m for f, m in enumerate(hidden))
        return lambda p: total * runs * (64 * p**2 + 8 * hidden[0] * runs * per_run) / size

    print(f"  Against adaptive corruptions they are 2^{reach(adaptive(3, 5, True))} and 2^{reach(adaptive(11, 21))}.")
    floors = [f"{adaptive(t, n)(0):.3f} for {t}-of-{n}" for t, n in ((11, 21), (12, 23), (7, 32), (4, 63))]
    print("  Without quantum calls the sum is", ", ".join(floors))

    def static(n, seeded, corrupt, per_run):
        """The term for n members: the reduction loses the hidden streams and computes all of them."""
        hidden, every = (committee_streams(n, h, seeded) for h in (n - corrupt, n))
        return lambda p: hidden * runs * (64 * p**2 + 8 * every * runs * per_run) / size

    print("  At the lengths of the listings in Lean, the limit and the term without quantum calls:")
    for sets, length in lean_blocks().items():
        terms = {f"{n} {'seeded' if seeded else 'dealt'}, {corrupt} corrupt": static(n, seeded, corrupt, length)
                 for n, seeded, corrupt in ((15, True, 0), (19, True, 0), (20, True, 0), (21, True, 0), (21, True, 1), (21, True, 10), (63, False, 0))}
        terms |= {f"{t}-of-{n} {'seeded' if seeded else 'dealt'}, adaptive": adaptive(t, n, seeded, length)
                  for seeded, committees in ((True, ((7, 13), (7, 15), (9, 17))), (False, ((9, 17), (10, 19), (11, 21))))
                  for t, n in committees}
        for name, term in terms.items():
            print(f"    {sets} sets, {name:<28}{reach(term):>4}  2^{log2(term(0)):.2f}")
    assert max(10 * (2**50 + 3) ** 3, (3 * runs + 3) * 64 * 2 ** (2 * 50)) / size**2 < 2**-100
    assert 10 * (2**44 + 3) ** 3 / size**2 < 200 / size < 10 * 2 ** (3 * 45) / size**2  # the collision term of thm:shamir
    direct = reach(lambda p: 2**32 * 64 * p**2 / size)
    print(f"With 2^32 runs of direct signing, the PRF term limits the bound to 2^{direct} calls (app:unmodified).")


ROWS_QROM = [
    (r"FAEST, randomised~\cite[Cor.~10.54]{faest-v3}", "FAEST, randomised (the specification's bound)", specification),
    (r"\FP, randomised, $\qrep=\qs$", "FAEST', randomised, one message", one_message),
    (r"\FP, randomised, $\qrep=1$ ($*$)", "FAEST', randomised, distinct messages", distinct_messages),
    (r"\FP, deterministic ($*$)", "FAEST', deterministic", deterministic_signing),
    (r"\FP, presignatures only", "presignatures only", presigning),
    (r"\FP, presignatures and one deterministic signature", "with one deterministic signature",
     presigning_and_one_signature),
]
ROWS_TIGHT = [
    (r"Presignatures only, \cref{thm:qrom-full}", "presignatures only, thm:qrom-full", presigning),
    (r"Presignatures only, \cref{thm:qrom-tight} ($*$)", "presignatures only, thm:qrom-tight", tight_presigning),
    (r"With one deterministic signature, \cref{thm:qrom-full}", "with one deterministic signature, thm:qrom-full",
     presigning_and_one_signature),
    (r"With one deterministic signature, \cref{thm:qrom-tight} ($*$)", "with one deterministic signature, thm:qrom-tight",
     tight_presigning_and_one_signature),
]
OTHER_MODELS = {
    "the signer's work is quantum": CostModel(signer_is_quantum=True),
    "no quantum access to memory": CostModel(quantum_memory=False),
    "2^14 calls for Prove": CostModel(prove_calls=2**14),
    "q + N calls for the oracles": CostModel(free_oracles=False),
}


def main():
    check_side_conditions()
    print("Entries are log2 of the number of queries. The columns are lambda = 128, 192 and 256,")
    print("each with 2^20, 2^32 and 2^64 signatures and presignatures.")
    for heading, tex_file, table in (("tab:qrom", "app-qrom.tex", ROWS_QROM), ("tab:qrom-tight", "app-qrom-tight.tex", ROWS_TIGHT)):
        print(heading)
        for tex_label, title, bound in table:
            check_row(tex_file, tex_label, title, row(bound))
    print("Presignatures only, under other conventions")
    for theorem, bound in (("thm:qrom-full", presigning), ("thm:qrom-tight", tight_presigning)):
        for name, model in OTHER_MODELS.items():
            print(f"  {theorem + ', ' + name:<52}" + "".join(f"{c:>7}" for c in row(bound, model)))
    birthday = (log2(max(birthday_term(s, 2**e) for s in SETS)) for e in LOG_SESSIONS)
    print("For 2^20, 2^32 and 2^64 presignatures, the birthday term is up to", ", ".join(f"2^{b:.1f}" for b in birthday))
    print_protocol_terms()
    print_remarks()
    print("The side conditions hold, and tab:qrom and tab:qrom-tight match the paper.")


if __name__ == "__main__":
    main()
