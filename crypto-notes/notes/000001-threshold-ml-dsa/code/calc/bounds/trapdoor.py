"""Figures of the lower bounds on inner proofs (the hidden trapdoor) and on middle layers.

Run: python3 trapdoor.py            prints each figure and asserts it
     python3 trapdoor.py --controls also changes one constant at a time and shows that an assertion then fails
"""
import itertools
import math
import sys

BASE = dict(
    q=8380417,            # the modulus
    gamma1=2 ** 19,       # a nonce's coefficients lie in (-gamma1, gamma1]
    coefficients=5 * 256,  # of a nonce
    signature=8 * 3309,   # bits of an ML-DSA-65 signature
    log_error=-19,        # all errors of part (i) together
    log_attempts=10,      # a call of the signer gives up after at most 2^log_attempts attempts
    attempts=814,         # the least limit that FIPS 204 allows
    mean_attempts=5.1,    # FIPS 204, Table 1
    log_factor=40,        # log2 of the factor lost by the extractor in the example with a fixed set-up
    inner_bytes=819905,   # the inner proof of two-layer Moraine for 683 signers, with its statement
    inner_signers=683,
    proof_bytes=735800,   # the same, apart from its statement
    log_loss=64,          # log2 of the reduction's loss J in the example for middle layers
    log_forgery=-60,      # strong unforgeability in the example with a lost factor
    share=0.96,           # share of its signatures' bits that a short inner proof has
    log_queries=33,       # queries of the outer prover, and those among them at hidden points
    log_hidden=14,
    largest_book=4,       # the small cases take up to this many guesses
    entropy_term=1,       # 1 keeps the term h2 in the count; 0 drops it
)


def h2(p):
    return 0.0 if p <= 0 or p >= 1 else -p * math.log2(p) - (1 - p) * math.log2(1 - p)


def least_bits(kappa, zeta, keep=1):
    """The count: bits of an inner proof for each private signer, at min-entropy kappa and miss chance zeta."""
    return (1 - zeta) * kappa - keep * h2(min(zeta, 0.5))


def small_cases(keep, largest):
    """Every codebook of M guesses for u uniform symbols of an alphabet of size a, with the best prover for it.
    Returns the number of cases and the number in which the count exceeds log2 M."""
    cases = broken = 0
    for a, u in ((2, 1), (2, 2), (2, 3), (2, 4), (3, 1), (3, 2), (4, 1), (4, 2)):
        points = list(itertools.product(range(a), repeat=u))
        for m in range(1, min(len(points), largest) + 1):
            for book in itertools.combinations(points, m):
                misses = sum(min(sum(x != y for x, y in zip(p, c)) for c in book) for p in points)
                zeta = misses / (u * len(points))
                cases += 1
                broken += u * least_bits(math.log2(a), zeta, keep) > math.log2(m) + 1e-9
    return cases, broken


def figures(c):
    nonce = c["coefficients"] * round(math.log2(2 * c["gamma1"]))
    kappa = nonce - c["log_attempts"]
    sig = c["signature"]
    bits = least_bits(kappa, 2.0 ** c["log_error"], c["entropy_term"])
    inner = 8 * c["inner_bytes"]
    proof = 8 * c["proof_bytes"]
    middle = proof - sig - c["log_loss"] - 2
    cases, broken = small_cases(c["entropy_term"], c["largest_book"])
    runs = c["log_factor"] + 14
    lossy = least_bits(kappa - runs, (2.0 ** -runs + 2 * 2.0 ** c["log_forgery"]) * 2.0 ** c["log_factor"])
    slope = math.ceil(1e4 * sig / kappa) / 1e4
    places = (2 ** c["log_hidden"] + 1) * math.log2(2 ** c["log_queries"] + 1)
    # (name, value as printed, value that the text prints)
    return [
        ("a nonce is fixed by its residue: 2 gamma1 < q", str(2 * c["gamma1"] < c["q"]), "True"),
        ("bits of a nonce", f"{nonce}", "25600"),
        ("bits of a signature", f"{sig}", "26472"),
        ("min-entropy of a signature, bits", f"{kappa}", "25590"),
        ("bits of a signature that are not entropy", f"{sig - kappa}", "882"),
        ("least bits for each private signer", f"{bits:.2f}", "25589.95"),
        ("the same in bytes", f"{bits / 8:.1f}", "3198.7"),
        ("share of a signature, %, rounded down", f"{math.floor(1000 * bits / sig) / 10:.1f}", "96.6"),
        ("log2 of the chance that a call gives up at the standard's rate",
         f"{c['attempts'] * math.log2(1 - 1 / c['mean_attempts']):.0f}", "-256"),
        ("retrieval is short below, bits a signer", f"{nonce - c['log_attempts']}", "25590"),
        ("slope of the miss chance in the share of bits, rounded up", f"{math.ceil(1e4 * sig / kappa) / 1e4:.4f}", "1.0345"),
        ("room left by 0.9999 for errors of 2^-20 and one bit, bits",
         f"{(1e-4 - 2.0 ** -20) * kappa - 1:.1f}", "1.5"),
        ("least miss chance at 96% of the bits", f"{math.floor(1e4 * (0.9999 - slope * c['share'])) / 1e4:.4f}", "0.0067"),
        ("bits a signer lost to an extractor's factor, with 2^14 / factor test runs",
         f"{kappa - lossy:.0f}", "56"),
        ("the inner proof's share of its signatures, %", f"{100 * inner / (sig * c['inner_signers']):.0f}", "36"),
        ("least sum of errors and distance of set-ups there",
         f"{math.floor(100 * (1 - (inner / c['inner_signers'] + 1) / kappa)) / 100:.2f}", "0.62"),
        ("places of hidden points as a share of the entropy there, %",
         f"{100 * places / (c['inner_signers'] * kappa):.0f}", "3"),
        ("least chance that the verifier looks inside there",
         f"{math.floor(100 * (1 - (inner + places + c['inner_signers']) / (c['inner_signers'] * kappa))) / 100:.2f}", "0.59"),
        ("least bytes of a middle statement over that proof", f"{middle // 8}", "732482"),
        ("the same as a share of the proof, %", f"{100 * middle / proof:.1f}", "99.5"),
        ("small cases of the count", f"{cases}", "5489"),
        ("small cases in which the count fails", f"{broken}", "0"),
    ]


CONTROLS = [
    ("a signature of 3,293 bytes", dict(signature=8 * 3293)),
    ("a factor of 2^50", dict(log_factor=50)),
    ("forgers at 2^-50", dict(log_forgery=-50)),
    ("a share of 90%", dict(share=0.9)),
    ("1,000 signers", dict(inner_signers=1000)),
    ("2^18 hidden points", dict(log_hidden=18)),
    ("books of three", dict(largest_book=3)),
    ("400 attempts", dict(attempts=400)),
    ("nonce range 2^23", dict(gamma1=2 ** 22)),
    ("errors 2^-10", dict(log_error=-10)),
    ("2^14 attempts", dict(log_attempts=14)),
    ("loss 2^128", dict(log_loss=128)),
    ("the count with no entropy term", dict(entropy_term=0)),
]


def main():
    rows = figures(BASE)
    for name, value, _ in rows:
        print(f"{name}: {value}")
    wrong = [name for name, value, want in rows if value != want]
    assert not wrong, wrong
    if "--controls" in sys.argv:
        for name, change in CONTROLS:
            wrong = [n for n, value, want in figures(dict(BASE, **change)) if value != want]
            print(f"control, {name}: {len(wrong)} figures fail")
            assert wrong, name


if __name__ == "__main__":
    main()
