"""Evaluate Theorem P of the sealed-cell design at the counts of C.9, in model M.

The first table gives log2 of the queries at which a part of the advantage
2(col + delta) reaches 1. The quantum column is part (e) of the theorem.
"""
from contextlib import redirect_stdout
from io import StringIO
from math import exp, inf, log2, sqrt
from pathlib import Path
from runpy import run_path

from integrity_bits import SHAPES, Setting, authority, col
from signature_bits import bits

# The standard-parts design's bound on an abandoned attempt.
with redirect_stdout(StringIO()):
    terms = run_path(str(Path(__file__).resolve().parent.parent / "standard-parts-design/privacy_terms.py"))

p = 2.0**-256                        # also mu, in model M
n, qm, ns, B, q, l, PN, U = (2.0**e for e in (40, 40, 45, 47, 74, 76, 88, 40))
Pd, ATTEMPTS = 2 * n * n, 8
nK, delta, sigma = 8 * U, 2.0**-174.8, 2.0**-249      # D.1
# The seven terms K: steps 1, 3 (e_coin), 6, 7 (with the two PRF terms) and 8.
K = [ns, 4 * n, 3 * n, 2 * n, 9 * n, 9 * n, 2 * n]
KQ = K[:3] + [4 * n] + K[4:]         # Lemma CK doubles the count of step 7(ii)


def show(name, *values):
    print(f"{name:60}" + "".join(f"{v:9.2f}" for v in values))


def leaves(shape):
    d, t = SHAPES[shape][0]
    return t << d


def eps_proofs(count, N):
    """The statistical cost of C.2, with delta = delta' = p."""
    return sqrt(2 * count * ATTEMPTS * (1 + N) * p)


print(f"{'log2 of the queries at which a part reaches 1':60}{'classic':>9}{'quantum':>9}")
root_sum = sum(sqrt(v * p) for v in KQ)
show("guessing hidden keys, seven terms K", -log2(2 * sum(K) * p), -log2(4 * root_sum))
show("  quantum, at depth 2^40", -2 * log2(4 * root_sum) - 40)
show("  PRF at 128 bits over 9n keys: one term, the advantage", 128 - log2(9 * n), 128 - log2(4 * 9 * n))
show("enrollment", -log2(2 * U * p), -log2(8 * U * p) / 2)
show("collisions, four terms", -log2(4 * p / 2) / 2, bits(lambda T: 4 * col(T, inf, l, p)))
# Wrapped ML-KEM. Classically Theorem A of D.1, with e_f twice (a key for each class) and
# n payments to one key; against quantum queries Theorem QM of delivery-kem-quantum.
guess_plain = 13 * (nK + n) + U + 4              # Lemma M', the tags, the seeds
guess_padded = 2 * nK * n * (2 * 3 + 1) + U + 4   # Lemma 3 of D.2, with PRF = p per query
show("KEM: guessing secrets", -log2(2 * guess_plain * p),
     -log2(4 * sqrt(p) * (sqrt(nK) + 6.32 * sqrt(n))))
show("  padded", -log2(2 * guess_padded * p))
show("KEM: decryption failures", -log2(4 * nK * delta), -log2(8 * nK * delta) / 2)
show("KEM: two openings, plain", -log2(4 * sigma) / 2)
form_s = 2 * 18                                   # Lemma 2(b) of D.2, twice
show("  in form S (quantum: cubic, as D.2 expects)", -log2((4 + 2 * form_s) * sigma) / 2, -log2(4 * sigma) / 3)
I3 = authority(Setting(honest=l / n))            # the hosts' l calls are the honest work
show("spend authority", bits(lambda T: I3(T, None)), bits(lambda T: I3(T, inf)))

print("\nlog2 of the work-independent terms of (a), doubled")
C = sum(sqrt(v * n * 2.0**-257) for v in (9, 10, 3, 9))
N = max(leaves(s) for s in ("P", "Au", "A"))
for name, v in (
        ("two equal diversifiers", Pd * 2.0**-128),
        ("an altered memo passes", qm * 2.0**-128),
        (f"the proofs, at most 2^{log2(N):.1f} leaves each", eps_proofs(4 * n, N)),
        ("collisions among the challenger's calls, two terms col", 2 * l * l * p / 2),
        ("the commitments, on average over the map", C),
        ("  for a fixed map, outside a share 7 x 2^-40 of the maps", C * 2.0**20),
        ("keys that meet, in the terms K", len(K) * 2 * B * (B + l) * p),
        ("the challenger's own calls, in the terms K", l * sum(K) * p),
        ("the term in g'", (PN + 3 * q + 1) * (16 * p + 2.0**-235)),
        ("the term n^2 2^-247", n * n * 2.0**-247),
        ("at mu = 2^-128, the two terms K(2n; mu)", 2 * (l * 2 * n + 2 * B * (B + l)) * 2.0**-128),
        ("enrollment", 2 * ns * U * p),
        ("KEM: decryption failures at the challenger's l calls", 2 * (l + n) * nK * delta),
        ("KEM: guesses at those calls", l * guess_plain * p),
        ("  padded", l * guess_padded * p),
        ("KEM: two openings at those calls", 2 * (l + 8 * n)**2 * sigma),
        ("  the term of form S", form_s * l * l * sigma),
        ("KEM: q fil, at fil = 2^-238", q * 2.0**-238)):
    show("  " + name, log2(2 * v))
show("  log2 of the share 7 x 2^-40", log2(7) - 40)
show("epsilon for one proof: P, Au, rel and top", *(log2(eps_proofs(1, leaves(s))) for s in ("P", "Au", "A")))

T1 = 2.0**64
print("\nlog2 of the terms of (e) at 2^64 online queries")
closes, cols = 2 * len(K) * B * sqrt(4 * T1 * p), 4 * col(T1, inf, l, p)
enr, guess = 2 * (2 * T1 + 3 * ns)**2 * U * p, 4 * T1 * root_sum
fixed = closes + cols + enr + 2 * Pd * 2.0**-128
for name, v in (("closes, in the seven terms K", closes), ("four terms col", cols), ("enrollment", enr),
                ("with the diversifiers", fixed), ("with guessed keys", fixed + guess),
                ("KEM: decryption failures", 2 * (2 * T1 * sqrt(nK * delta) + sqrt((2 * n + l) * nK * delta + q * p))**2)):
    show("  " + name, log2(v))

print("\nlog2 of ab, P_sig and P_obj, given complete circuits and folds")
# rows, k_0, later levels' k, log length of the last row, no region, pinned
hiding = {"P": (25, 5, [3], 8, 0, True), "Au, rel, top": (52, 6, [5], 9, 0, True)}
attempt = max(terms["lg"](terms["attempt_fails"](*s)[1]) for s in hiding.values())
give_up = log2(34 * exp(-128))                     # B.12: 34 ground steps, 2^(g+7) tries each
show("  one attempt to prove is abandoned; all eight are", attempt, ATTEMPTS * attempt)
show("  2 n_s ab, for provers; for a signer that gives up", log2(2 * ns) + ATTEMPTS * attempt, log2(2 * ns) + give_up)
keys, runs = 15 * U, 4 * ns
# Equal spend keys or digests; equal upgrade words; a word equal to a digest; equal caps in two runs.
show("  2 P_sig", log2(2 * (2 * keys**2 / 2 + keys**2 / 2 + keys**2 + runs**2 / 2) * p))
show("  2 P_obj: each object sends a fresh key of at least 35 words", log2(ns * ns) - 64 * 35)
