# Evaluates the bound 2(col + delta) of Theorem P at the counts of C.7,
# and the masses in part (d) of Lemma X (Appendix D).
from collections import Counter
from math import log2, sqrt

p = 2.0**-256                       # also mu, the heaviest output of a hash
n, U, Bc, q, l, PN, N = (2.0**e for e in (40, 30, 47, 74, 76, 88, 20))
ns, nA, qm, Pd = 8 * n, 32 * n, n, 2 * n * n
K = [ns, 3 * n, 2 * n, 2 * n, 9 * n, 9 * n]   # the last two stand for 2 PRF
KQ = K[:2] + [4 * n] + K[3:]        # Lemma CK doubles the count of step 7(ii)


def show(name, *values):
    print(f"{name:58}" + "".join(f"{v:10.1f}" for v in values))


print("log2 of the queries at which a term reaches 1 (classical, quantum)")
quantum = -log2(2 * sum(2 * sqrt(v * p) for v in KQ))
show("guessing a hidden key", -log2(2 * sum(K) * p), quantum)
show("  quantum, at depth 2^40 and 2^62", 2 * quantum - 40, 2 * quantum - 62)
quantum_eK, quantum_enr = -log2(16 * sqrt(U * p)), -log2(8 * U * p) / 2
show("e_K, by the lemma on readings of PRF+ (B.1)", -log2(4 * U * p), quantum_eK)
show("enr", -log2(2 * U * p), quantum_enr)
show("collisions", -log2(4 * p / 2) / 2)
show("PRF at 128 bits over 9n keys: one term, whole bound", 128 - log2(9 * n), 128 - log2(4 * 9 * n))

print("log2 of the terms that need no work, doubled")
rp = nA * (sqrt(l * 2.0**-384) + l * 2.0**-385)
for name, v in [
    ("two equal diversifiers", Pd * 2.0**-128),
    ("a filler passes a tag, g = 4", q * 4 * 2.0**-128),
    ("an altered memo passes", qm * 2.0**-128),
    ("epsilon of Theorem Z", sqrt(2 * nA * N * p)),
    ("collisions among the challenger's calls", l * l * p),
    ("the terms C", sum(sqrt(v * n * 2.0**-257) for v in (9, 10, 3, 9))),
    ("keys that meet, in the terms K", len(K) * 2 * Bc * (Bc + l) * p),
    ("the challenger's own calls, in the terms K", l * sum(K) * p),
    ("a zero challenge", nA * 2.0**-192),
    ("the term in g'", (PN + 3 * q + 1) * (32 * p + 2.0**-235)),
    ("reprogramming, classical", nA * l * 2.0**-384),
    ("reprogramming, quantum", rp),
    ("the challenger's own calls, in PRF at 128 bits", 2 * l * 9 * n * 2.0**-128),
]:
    show(name, log2(2 * v))

# The failure term of Theorem A' (Appendix D) at q = 0: 2 n_C n_K delta', with 2^36 keys.
show("ML-KEM's failure term, at rates 2^-169 and 2^-95", *(log2(2 * 2 * n * 2.0**36) + d for d in (-169, -95)))
show("log2 of 4 (T + l)^2 at T = 0, the size in part (e)", log2(4 * l * l))

print("log2 of the quantum bound at T = T_1 = 2^64, without collisions or the KEM")
closes = 2 * (len(K) * Bc * sqrt(4 * 2.0**64 * p) + Pd * 2.0**-128)
guesses = sum(2.0**(64 - bits) for bits in (quantum, quantum_eK)) + 2 * (2 * 2.0**64 + 3 * ns)**2 * U * p
show("the closes and the diversifiers", log2(closes))
show("with the guessing terms, at unlimited depth", log2(closes + guesses))

print("The salts of one proof, 64 bytes a leaf: leaves, and megabytes")
for name, leaves in (("P", 35 << 12), ("A, r = 3", 46 << 13)):      # shapes.py, level 0
    print(f"{name:58}{leaves:10}{64 * leaves / 1e6:10.1f}")

print("Lemma X: log2 of the largest mass of the sampler, and of Disj")
Q = 3329


def most(d):    # the most preimages of one value of Compress_d
    return max(Counter(((x << (d + 1)) + Q) // (2 * Q) % (1 << d) for x in range(Q)).values())


for name, k, du, dv in (("1024", 4, 11, 5), ("768", 3, 10, 4), ("512", 2, 10, 4)):
    mass = 256 * (k * log2(most(du) / Q) + log2(most(dv) / Q))
    show(f"ML-KEM-{name} (at most {most(du)} and {most(dv)} preimages)", mass, mass + 256)
