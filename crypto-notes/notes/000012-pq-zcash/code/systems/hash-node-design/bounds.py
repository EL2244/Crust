"""Evaluate the bounds of Appendix B of notes/systems/hash-node-design.md.

A figure in bits is log2 of the work T at which a bound reaches 1 (or the
target named), rounded down. Hashes are ideal oracles and the heuristic steps
lose nothing. The lemmas on oracles come from the cell design's scripts.
"""
from contextlib import redirect_stdout
from io import StringIO
from math import ceil, floor, inf, log2, sqrt
from pathlib import Path
from runpy import run_path

SYSTEMS = Path(__file__).resolve().parents[1]
with redirect_stdout(StringIO()):
    TRANSFER = run_path(str(SYSTEMS / "cell-transfer-bounds/bits.py"))
    STANDARD = run_path(str(SYSTEMS / "cell-standard-blake3-mode/figures.py"))

# Shape strings: blocks, rows, lanes, hiding, salt, -, dimension, then for each
# level (folds, tree depth, queries, grinding), and the pin after the slash.
SHAPES = {
    "C_S": "12,52,1,1,8,1,304,6,13,43,21,5,13,15,15/70,550,4",
    "C_L": "12,52,1,1,8,1,320,6,13,44,20,5,13,15,16/73,562,4",
    "RF_S": "12,52,1,1,8,1,304,6,12,51,20,5,12,16,19/63,491,4",
    "B": "12,54,1,0,0,1,512,6,13,49,19,5,13,16,17/105,874,4",
    "W": "17,106,1,0,0,1,864,7,11,222,17,4,10,88,14,4,9,31,14/90,1132,5",
    "D": "14,106,1,0,0,1,640,7,12,63,17,5,11,21,16/99,935,5",
    "A": "12,52,1,1,8,1,400,6,14,40,19,5,13,16,12/87,709,4",
    "S": "11,52,1,0,0,1,464,6,14,36,19,4,13,16,15/95,805,4",
}


def levels(name):
    """(rows of words, tree depth, queries) for each level of a shape."""
    v = [int(x) for x in SHAPES[name].split("/")[0].split(",")]
    first = v[1] + 3 * v[3]                       # a hiding shape adds one row over F
    return [(3 << v[i] if i > 7 else first, v[i + 1], v[i + 2]) for i in range(7, len(v), 4)]


def round_lemma(name):
    """N, c and m of the round lemma in Section 5 of cell-standard-blake3-mode."""
    return STANDARD["round_lemma"]([(d, t) for _, d, t in levels(name)])


def extraction(name):
    """Lookups and word multiplications in one extraction (Section B.5)."""
    total = 0
    for rows, d, t in levels(name):
        n = t << d
        lg = ceil(log2(n))
        fft = 2**lg * lg / 2
        total += 2 * n                 # read the tree from the table
        total += 3 * rows * n          # fold the rows at every point
        total += 3 * fft               # encode the folded row, which lies in F
        total += 2**lg * lg**2         # the polynomial that vanishes off the agreement set
        total += 3 * rows * fft        # interpolate each row on that set
    return total + 3 * 2**28           # three evaluations of Mx


def bits(f, D, target=1):
    lo, hi = 0.0, 300.0
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if f(2.0**mid, D) < target else (lo, mid)
    return floor(10 * lo + 1e-9) / 10


# ---------------------------------------------------------------- Theorem T

C_PROOF, M_PROOF = (max(round_lemma(s)[i] for s in SHAPES) for i in (1, 2))
C_FOLD = STANDARD["C_FOLD"] + 2 * 25     # two more classes, for the commitment to the pads
SYNC, WALLET, TOP = 56, 185, 255         # ranks below SYNC keep one item; aggregation from WALLET on
ANY, D40, D62 = inf, 2.0**40, 2.0**62


def budget(event, cells, wallet, top, tx_wallet, tx_tower):
    """The number of items at a rank, and T_c* of Theorem T."""
    items = 16 * 2.0**cells if event in ("supply", "burn") else 24
    return items, (2.0**(28 + cells) + SYNC * tx_wallet
                   + items * ((wallet - SYNC) * tx_wallet + (top + 1 - wallet) * tx_tower))


def devices(T, D, R, sig, seed):
    """Lemma V of cell-transfer-bounds."""
    e1 = 2.0**(30 - seed)
    rest = sig + R * e1 + 2.0**(64 - seed)
    return T * e1 + rest if D is None else (2 * sqrt(min(D, T) * T * e1) + sqrt(rest))**2


def theorem_T(event="supply", by_length=True, cells=40, wallet=WALLET, top=TOP, extra=0):
    """The bound of Theorem T for one event, as a function of (T, D), with extra honest work."""
    items, Tc = budget(event, cells, wallet, top, 2.0**32, 2.0**34)
    Tc += extra
    R, kappa = Tc + 2.0**80, STANDARD["kappa"]
    m, mf, omega = (2, 1, 2) if by_length else (M_PROOF, 16, 32)

    def f(T, D):
        D = None if D is None else D + top + 1
        total = ((top + 1) * kappa(T, D, Tc, 2.0**-132, m, C_PROOF)
                 + kappa(T, D, Tc + 2**17, 191 * 2.0**-192, mf, C_FOLD) + STANDARD["col"](T, D, R))
        if event in ("supply", "single spend"):
            return total
        sig = STANDARD["signature"](T, D, Tc + 2 * items * 330, 2.0**66, omega, 13, 2.0**84)
        return total + devices(T, D, R, sig, 256)
    return f


def burn_wide(by_length, **widths):
    """The quantum bound on burning a note at the widths of P2, for any depth."""
    P = dict(TRANSFER["P2"], **widths)
    items, Tc = budget("burn", 40, WALLET, TOP, 2.0**35, 2.0**37)
    R, p, kap = Tc + 2.0**P["core"], 2.0**-P["proof"], TRANSFER["kap"]
    m, mf = (2, 1) if by_length else (M_PROOF, 16)

    def f(T, D):
        sig = TRANSFER["signature"](T, T, Tc + 2 * items * 2**10, TRANSFER["one_way"](T, T, Tc, P), P)
        return ((TOP + 1) * kap(T, T, Tc, 2.0**-P["eps"], m * p, 13 * 2**P["pos_merge"] / m)
                + kap(T, T, Tc + 2**17, 191 * 2.0**-P["field"], mf * p, C_FOLD / mf)
                + TRANSFER["col"](T, T, R, 2.0**-P["other"]) + devices(T, T, R, sig, P["seed"]))
    return f


def cell(by_length, cells=40):
    return STANDARD["bound"]("supply", 12, by_length, cells)


def show(label, values):
    print(f"  {label:46}" + "".join(f"{v:10.1f}" for v in values))


print("Shapes: log2 of N in the round lemma, and of the work of one extraction")
for s in SHAPES:
    show(s, (log2(round_lemma(s)[0]), log2(extraction(s))))
    assert extraction(s) <= (2**34 if s in "WDAS" else 2**32)
print(f"  digests named by the longest root: {M_PROOF}")

print("\nB.5, supply integrity: hash-node by queries, by length; cell by queries, by length")
columns = lambda cells: (theorem_T(by_length=False, cells=cells), theorem_T(cells=cells),
                         cell(False, cells), cell(True, cells))
for label, cells, D, target in (("classical", 40, None, 1), ("quantum", 40, ANY, 1),
                                ("quantum, D = 2^40", 40, D40, 1),
                                ("quantum, 2^48 cells", 48, ANY, 1),
                                ("classical, to reach 2^-20", 40, None, 2.0**-20),
                                ("quantum, to reach 2^-20", 40, ANY, 2.0**-20),
                                ("classical, to reach 1/2", 40, None, 0.5),
                                ("quantum, to reach 1/2", 40, ANY, 0.5)):
    show(label, [bits(f, D, target) for f in columns(cells)])
show("log2 of the classical bound at T = 0", [log2(f(0, None)) for f in columns(40)])
show("log2 of the quantum bound at T = 0", [log2(f(0, ANY)) for f in columns(40)])

print("\nOther events and profiles, by length: classical, quantum, D = 2^40")
for label, f in (("supply", theorem_T()), ("burn", theorem_T("burn")),
                 ("spend authority", theorem_T("authority")),
                 ("single spend", theorem_T("single spend")),
                 ("supply, half the ranks above sync", theorem_T(wallet=121, top=155)),
                 ("the same, 2^48 cells", theorem_T(wallet=121, top=155, cells=48)),
                 ("supply, clocked profile", theorem_T(wallet=199, top=339)),
                 ("supply, ML-DSA circuits", theorem_T(wallet=211, top=281))):
    show(label, [bits(f, D) for D in (None, ANY, D40)])

print("\nB.7, burn at the widths of P2, quantum: by queries, by length")
for eps in (264, 270, 276):
    show(f"round error 2^-{eps}",
         [bits(burn_wide(by, eps=eps), ANY) for by in (False, True)])
show("round error 2^-270, 408-bit proof digests",
     [bits(burn_wide(by, eps=270, proof=408), ANY) for by in (False, True)])

# --------------------------------------------------------------- Theorem P0

p = 2.0**-256


def epsilon(q, leaves, attempts=8):
    return sqrt(2 * q * attempts * (1 + leaves) * p)


print("\nB.6, Theorem P0: log2 of the distance to D*, eps, eps(2^40); MB of randomness")
for s in ("C_S", "C_L", "RF_S", "A"):
    _, d, t = levels(s)[0]
    N = t << d
    words = 8 * N + 64 * 208 + 3 * 2**14 + 128     # salts, masked blocks, the mask row, keys
    show(f"{s}, N = {t} * 2^{d}",
         (log2(epsilon(1, N) / 2), log2(epsilon(1, N)), log2(epsilon(2.0**40, N)), 8 * words / 1e6))

# ---------------------------------------------------------------- Theorem P

n = q_m = 2.0**40
U, B, n_s, q, l, P_N, P_d, J = (2.0**e for e in (30, 47, 47, 74, 76, 98, 81, 13))
LOADS = [4, 1, 3, 2, 1, 6, 4, 1]   # steps 1, 3, 6, 7(ii), 7(iii), 7(iv), 7(v), 8, in units of n
ab, delta_MK = 2.0**-184, 2.0**-174.8
S = p


def guess(T, D, factor=2):
    if D is None:
        return factor * T * sum(LOADS) * n * p
    return factor * sum(2 * sqrt(min(D, T) * T * v * n * p) for v in LOADS)


def g_prime(mu):
    return 8 * (mu + sqrt(mu * S)) + 2.0**-235


def C(N):
    return sqrt(N * 2.0**-257)


authority = theorem_T("authority", extra=l)   # the challenger's calls are the honest work
print("\nBP.7: classical, quantum")
show("hash terms of part (a)", [bits(guess, D) for D in (None, ANY)])
show("  quantum, D = 2^40 and 2^62", [bits(guess, D) for D in (D40, D62)])
show("  with the factor 6 of part (b)", [bits(lambda T, D: guess(T, D, 6), D) for D in (None, ANY)])
show("  the same, D = 2^40 and 2^62", [bits(lambda T, D: guess(T, D, 6), D) for D in (D40, D62)])
show("collisions, four terms", [bits(lambda T, D: 4 * STANDARD["col"](T, D, l), D) for D in (None, ANY)])
show("aborts, before the factor 2", [-log2(ab), -log2(ab) / 2])
show("2 Adv_T in part (b)", [bits(lambda T, D: 2 * authority(T, D), D) for D in (None, ANY)])
keys_MK = 8 * (U + n)
show("MK, 2 e_F: failures; two openings", [-log2(2 * keys_MK * delta_MK), -log2(2 * 2.0**-249) / 2])

print("\nBP.7: log2 of the terms that need no work, doubled")
leaves_A = levels("A")[0][2] << levels("A")[0][1]
commitments = sum(C(N) for N in (2 * n, 14 * n, n, 2 * n, 4 * n * J))
for label, v in (("two equal diversifiers", P_d * 2.0**-128), ("memo tags", q_m * 2.0**-128),
                 ("MK failures", (l + 3 * n) * keys_MK * delta_MK),
                 ("simulated proofs", epsilon(n, leaves_A)), ("commitments", commitments),
                 ("commitments, one fixed alpha", commitments * 2**20),
                 ("tests of unsent serials, P_N g'", P_N * g_prime(p)),
                 ("the challenger's aborts", n_s * ab),
                 ("keys that meet", (len(LOADS) + 1) * 2 * B * (B + l) * p),
                 ("aborts, T1 = 2^64 classical", 2.0**64 * ab),
                 ("closes, T1 = 2^64 quantum", len(LOADS) * B * sqrt(4 * 2.0**64 * p)),
                 ("P_N g' at mu = 2^-128", P_N * g_prime(2.0**-128)),
                 ("K(2n; mu) at mu = 2^-128, T = 0",
                  (l * 2 * n + 2 * B * (B + l)) * 2.0**-128)):
    show(label, [log2(2 * v)])

# ------------------------------------------------------- Smaller figures

print("\nBM.2: log2 of the chance that SampleInBall needs more than 128 position bytes")
state = {0: 1.0}                      # accepted positions so far, for tau = 60
for _ in range(128):
    nxt = {}
    for a, w in state.items():
        ok = (197 + a) / 256 if a < 60 else 0.0
        nxt[a + 1] = nxt.get(a + 1, 0) + w * ok
        nxt[a] = nxt.get(a, 0) + w * (1 - ok)
    state = nxt
show("ML-DSA-87", [log2(sum(w for a, w in state.items() if a < 60))])
