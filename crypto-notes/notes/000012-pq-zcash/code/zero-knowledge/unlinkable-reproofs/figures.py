# Bounds, amounts of randomness ("coins") and verifier costs for coset leaves, the tree generator and re-proofs.
# The prototype has the two-slot shape with 576-bit salts; the other rows of the first table belong to Appendix G.
from math import log2, sqrt, ceil

L = lambda x: round(x, 1)
eps = lambda Q, R, N, s, l: 0.5 * (1 + log2(Q * R * N) + s - l)
N2, N1 = 56 * 2**12, 56 * 2**11
print("WI and unlinkability, log2 eps with R(N+1):")
for nm, N, s, l in (
    ("two-slot", N2, 256, 576),
    ("wrap", N1, 256, 576),
    ("two-slot", N2, 256, 512),
    ("384-bit", 121 * 2**13, 384, 704),
):
    print(nm, s, l, [(R, q, L(eps(2**q, R, N + 1, s, l))) for R in (1, 4) for q in (0, 40)])
print(
    "lower bound 1/4 sqrt(Q n delta), l=576: n=N",
    L(-2 + 0.5 * (log2(N2) - 320)),
    "n=56",
    L(-2 + 0.5 * (log2(56) - 320)),
    "gap to upper bound bits",
    L(log2(4 * sqrt(2))),
)
print(
    "least salt for 2^-128 at Q=2^40,R=1: sufficient",
    ceil(256 + 256 + 1 + 40 + log2(N2 + 1)),
    "necessary (n=N)",
    ceil(256 + 256 - 4 + 40 + log2(N2)),
    "(n=56)",
    ceil(256 + 256 - 4 + 40 + log2(56)),
)
print("l=sigma, n=56: 1-adv = 2^", L(56 * log2(1 - 2.718281828**-1)), "; entropy n*sigma bytes", 56 * 32)
print("salts MB", N2 * 72 / 1e6, N1 * 72 / 1e6)
xi = 832
t = 56  # label bits, opened leaves
print(
    "generator seed, binary: bytes",
    12 * 2 * t * xi // 8 + 11 * (3 * 13 - 1) * 8,
    "; shown sibling digests",
    t * 12 * 32,
)
print(
    "generator added log2 at R=4:",
    L(eps(1, 4, N2, 512, xi)),
    L(eps(2**40, 4, N2, 512, xi)),
    "total",
    L(1 + eps(1, 4, N2 + 1, 256, 576)),
    L(1 + eps(2**40, 4, N2 + 1, 256, 576)),
)
print("generator seed, arity 8 (prototype tree):", 4 * 8 * t * xi // 8 + 3 * (8 * 13 - 1 + 7 * 13) * 8)
# From the prototypes: bytes of true coins of one attempt with independent salts (prototype/checks.out), and of the largest object (counts.out)
oth = 17016472 - N2 * 72
c = oth + 191024
print("other coins MB", round(oth / 1e6, 2), "all coins MB", round(c / 1e6, 2))
lam = 111816 * 8
io = 2 * lam + 1.5e3 * 8  # an input is two objects and, at most, 1.5 kB of private data
print(
    "weak sources: input, result, entropy kB",
    round(io / 8e3),
    round(lam / 8e3),
    round((lam + io + 304) / 8e3),
    "added",
    L(0.5 * (1 + 2 - 304)),
    "public MB with the generator",
    round((2 * c + (lam + io + 304) / 8) / 1e6, 1),
)
# Simulation trapdoor (Theorem 12, Appendix E): the probability that the public string has no second preimage, and generic collision exponents
print(
    "trapdoor branch: 2^(sigma-Lambda) at 512, 768:",
    256 - 512,
    256 - 768,
    "; collision, classical and quantum",
    128,
    L(256 / 3),
)
print(
    "verifier over 32-byte salts (t=56,a=54,e=9): bytes", 56 * 40 + (54 + 9 - 1) * 8 + 32, "products", 54 * 9 + 56 * 9
)
print(
    "leaf chain takes 12 words, then 8 per call: tag+salt+leaf",
    -(-(4 + 9 + 54 - 12) // 8) + 1,
    "calls, salt in the key slot",
    -(-(4 + 54 - 12) // 8) + 1,
    "; key",
    -(-62 // 8),
    "nonce 1; rate",
    N2 / (480 * 32),
)
print(
    "hedged draws: R Q^2 2^-256 at Q=2^40, R=4:",
    82 - 256,
    "; exact log2 eps",
    round(eps(1, 4, N2, 256, 576), 3),
    round(1 + eps(1, 4, N2 + 1, 256, 576), 3),
)
# Corollary C.2 at 52 rows and 48 openings: 55 words sealed whole, or a 4-word digest of 52 of them and the last 3. The verifier multiplies three packed words at once.
print(
    "digest first: key and shift words",
    7 + 9 - 1 + 7,
    "against",
    55 + 9 - 1,
    "; bytes saved",
    8 * (63 - 22),
    "calls saved",
    -(-63 // 8) + (-22 // 8),
    "; calls per leaf",
    -(-(52 - 12) // 8) + 1 + -(-(4 + 9 + 7 - 12) // 8) + 1,
    "; prover products per leaf",
    7 * 9,
    "against",
    55 * 9,
    "; verifier products",
    48 * 27,
    "against",
    55 * 9 + 48 * 9,
)
# P2 shape of search_p2.out: 2^13 blocks, 8 positions each, a zone of 512 positions, 81 rows, 5-word field elements, 11-word salts, 3885 verifier calls
print(
    "P2: salts MB",
    round(121 * 2**13 * 88 / 1e6, 1),
    "all coins MB",
    round((121 * 2**13 * 88 + 2**16 * 40 + 512 * 81 * 8) / 1e6, 1),
    "; calls",
    2**13 - 64 - 1,
    "left beside two verifiers",
    2**13 - 64 - 1 - 2 * 3885,
)
# Ligero instance at 128 bits: N=16 l. Assumed: 32-byte field elements, a hash call of 300 products that absorbs four elements or makes one tree node.
for l_, m_ in ((2**17, 2**13), (2**18, 2**13), (2**18, 2**14)):
    N = 16 * l_
    t_ = 1
    while True:
        k2 = 3 * l_ + 2 * t_ - 2
        e = (N - k2) // 3
        if t_ * log2(1 - (e + 1) / N) <= -128:
            break
        t_ += 1
    h = 300 / 4
    a = 2 * m_ + 2
    es = 3
    child = (
        h * (a + es + 2 * m_ + 4 * l_ + 3 * t_)
        + t_ * (h * (a + es) + a * es + 4 * h * log2(N) + (4 * l_ + 3 * t_) + 3 * m_ + 3 * l_ + 600)
        + t_ * (3 * m_ + l_)
        + (t_ * (a + es) + 4 * l_) / 2
    )
    print(
        "instance: l,m",
        log2(l_),
        log2(m_),
        "t",
        t_,
        "gates per child 2^",
        L(log2(child)),
        "two children fit in ml:",
        2 * child < l_ * m_,
        "proof MB",
        round(32 * (t_ * (a + es + log2(N)) + 4 * l_ + 3 * t_ + a + es) / 1e6),
    )
# Section 7: a tape of 692,456 bytes (prototype/checks.out) whose entropy falls short by a fraction gamma adds sqrt(2 Q R n gamma ln 2)
n = 8 * 692456
g = 0.5 * log2(2 * 4 * n * 0.6931471805599453)
print(
    "flawed source: tape bits",
    n,
    "added log2 at gamma=1, Q=1, R=4:",
    round(g, 2),
    "; at gamma=2^-32:",
    round(g - 16, 2),
    "; equal to 2^-148.5 at log2 gamma",
    round(2 * (-148.5 - g)),
)
print("Halevi-Micali salt bits for a leaf of 54 words:", 4 * 256 + 54 * 64 + 4)
# Appendix C: one guess is tested against Q=2^40 seeds of 256 bits
print(
    "seed search at Q=2^40: steps",
    256 - 40,
    (256 - 40) // 2,
    "; log2 success at 2^128 classical, 2^64 quantum",
    40 + 128 - 256,
    40 + 2 * 64 - 256,
)
print("pads: largest nu+n_l+k", (159 - (63 + 16 + 4 + 28 + 1)) // 2)
# Appendix G: the other hiding shapes of shapes.sh, and sums of times in the padded-message variant's bench.out
for nm, N, M in (
    ("two slots, size", 46 * 2**13, N2),
    ("two slots, 148 bits", 54 * 2**13, N2),
    ("one slot, size", 47 * 2**12, N1),
):
    print(
        nm,
        "salts MB",
        round(72 * N / 1e6, 1),
        "log2 eps at R=4, Q=1",
        L(eps(1, 4, N + 1, 256, 576)),
        "above the main shape by",
        round(eps(1, 4, N + 1, 256, 576) - eps(1, 4, M + 1, 256, 576), 2),
    )
print("re-proof and final step, ms:", 380 + 376, 414 + 376, 219 + 343)
# search_p2.out and search_p1.out against counts.out
print(
    "P2: cost over the two-slot shape",
    round(2502 / 247, 1),
    "; seconds at 7.9 MB/s",
    round((121 * 2**13 * 88 + 2**16 * 40 + 512 * 81 * 8) / 7.9e6, 1),
    "; P1 as built: calls beyond two verifiers",
    3763 - 2 * 1805,
    "bytes beyond the proof",
    109128 - 108136,
)
