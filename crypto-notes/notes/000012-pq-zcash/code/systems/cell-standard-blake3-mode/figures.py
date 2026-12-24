"""Call counts, hiding distances and bit counts for the cell design in the standard BLAKE3 mode.

A count of bits is log2 of the work T at which a bound reaches 1, rounded down.
Every heuristic step is taken to lose nothing, and one-wayness has its generic value.
"""
import re
from math import exp, floor, inf, log2, sqrt
from pathlib import Path

p, EPS = 2.0**-256, 2.0**-132      # one digest value; the error of one round of a proof
DEPTHS = (None, inf, 2.0**40, 2.0**62)      # None is a classical attacker

# Section 4 of cell-transfer-bounds: honest work per cell, one extraction, the core's calls.
HONEST, TX_WALLET, TX_MERGE, CORE = 2.0**28, 2.0**31, 2.0**34, 2.0**80
SCAN = 2.0**14.5                   # one wallet scanning one cell (work.out there)
SEEDS = KEYS = 2.0**30
BUILDS = KINDS = 2.0**10           # values of (set, build digest) per key; kinds of build
PER_KEY, LISTED = 2.0**64, 2.0**26  # runs per key; public keys
STEPS = 1023                       # the most steps in a transcript


# ---- Sections 2 and 6

def kh(nbytes):
    """Compressions in one keyed_hash of at most 1,024 bytes."""
    return -(-nbytes // 64)


def relation(path, mask=96):
    """Calls in a cell without its two signature checks (Section 6)."""
    com = kh(32 + mask)
    ow = pk = lk = kh(64) + com
    cm = kh(112) + com
    nf = 3 * kh(33) + kh(mask) + com        # the mask takes one call per output block
    pol, leaf, key_path, msg, trapdoor = 1, 1, 5, 1, 1
    action = pol + ow + pk + cm + leaf + nf + path + key_path + msg + cm
    return 2 * action + 2 * lk + kh(320) + trapdoor


# ---- the constants of the layout

def shapes():
    """(hiding, [(depth, queries) per tree]) for each shape in the prototype's counts.out."""
    text = (Path(__file__).resolve().parents[2] / "shared/cell-prototype/counts.out").read_text()
    out = []
    for s, seeds in re.findall(r"^([\d,]+)/(\d+),[\d,]+@\d+ ", text, re.M):
        a = [int(x) for x in s.split(",")]
        queries = [-(-(a[i + 3] + a[i + 1] * a[i + 2]) // 64) + 3 for i in range(7, len(a), 4)]
        assert max(2 * int(seeds), *queries) <= 4 + 31 * 8      # a round draws on 32 output blocks
        out.append((a[3] == 1, [(a[i + 1], a[i + 2]) for i in range(7, len(a), 4)]))
    return out


def round_lemma(trees):
    """N and c of the round lemma, and the most digests of one class that an input names."""
    heights = range(max(d for d, _ in trees))
    positions = [sum(t << (d - i) for d, t in trees if i < d) for i in heights]
    N = sum(m * min(2**i, m) for i, m in enumerate(positions)) + len(trees)**2 + STEPS
    return N, 13 * N + 12 * (len(positions) + 1 + STEPS), 2 * max(t for _, t in trees)


def fold_names(k):
    """(children named, 64-byte blocks) for each step that absorbs the data of k children.

    Child i has its state at words 8i to 8i + 3 and its id and level at word 8i + 4.
    The step that holds that word names the child."""
    words = 11 * k
    steps = [[0, -(-(4 + min(124, words - s)) // 8)] for s in range(0, words, 124)]
    for i in range(k):
        assert (8 * i) // 124 == (8 * i + 3) // 124       # no state straddles two steps
        steps[(8 * i + 4) // 124][0] += 1
    return steps


WALLET = [round_lemma(t) for hiding, t in shapes() if hiding]
MERGE = [round_lemma(t) for hiding, t in shapes() if not hiding]
C_WALLET, M_WALLET = max(x[1] for x in WALLET), max(x[2] for x in WALLET)
C_MERGE, M_MERGE = max(x[1] for x in MERGE), max(x[2] for x in MERGE)
FOLD_STEPS = [s for k in (1, 2, 8, 16, 64) for s in fold_names(k)]
M_FOLD = max(n for n, _ in FOLD_STEPS)
assert all(n <= blocks for n, blocks in FOLD_STEPS)
E_FOLD, FV_PRICE = 191 * 2.0**-192, 2.0**17
C_FOLD = (1 + STEPS) * (13 * 64**2 + 12) + (len(fold_names(64)) + 57) * 25


# ---- the bounds

def kappa(T, D, Tc, e, m, c):
    """Lemma D and Lemma (two budgets, m names) in B.11 of sealed-cell-design."""
    Tb = T + Tc
    if D is None:
        return Tb * e + m * Tb**2 * p / 2
    q = m * Tb * p
    eta, w, om = sqrt(Tc * e), Tc * sqrt(q), Tc * q + 2 * sqrt(q * Tc * T)
    u = min(T * (sqrt(6 * e) + sqrt(6 * q)), sqrt(min(D, T) * T) * (sqrt(6 * e) + sqrt(c * Tb * p)))
    return (u + min(sqrt((4 * eta + 2 * w) * u) + 3.45 * (eta + w),
                    2 * sqrt(eta * u) + 4.24 * eta + sqrt(om)))**2


def rise(a, d):
    """(a + d)^1.5 - a^1.5, without cancellation."""
    b = a + d
    return d * (b + sqrt(a * b) + a) / (sqrt(b) + sqrt(a)) if d else 0


def col(T, D, Tc):
    """Lemma 3C of tower-quantum-theorem: collisions, and preimages of zero."""
    Tb = T + Tc
    if D is None:
        return Tb * p + Tb**2 * p / 2
    e = sqrt(Tc * (p + Tb * p))
    u = min(T * sqrt(6 * p) + 2 / 3 * sqrt(6 * p) * rise(Tc, T),
            sqrt(min(D, T) * T * (6 * p + 12 * Tb * p)))
    return (u + 2.06 * sqrt(e * u) + 4.74 * e)**2


# The signature's layout at 24 queries (B.12 of sealed-cell-design).
LEAVES, NODES = 1536, (768, 384, 192, 96, 48)
TREE_POS, N_POS = LEAVES + sum(NODES) + 1, LEAVES + sum(NODES) + 38
S = LEAVES**2 + sum(m * m for m in NODES) + 38
M_LINK = 1538 + sum(m * m + 2 * m for m in NODES) + 114
P_Z, SIGMA0, P_STAR = 2.0**-360, 2.0**-365, 769 * p


def sequential(T, eps, pp):
    """Theorem 1 of one-layer-fold-quantum."""
    d = eps + T * pp
    return ((1 + d) * sqrt(8) / (3 * pp) * rise(eps, T * pp) + sqrt(T * d / (1 - d)))**2 if d < 1 else inf


def ks_star(T, D, Tc):
    """Lemma F* of B.12, at price 1."""
    Tb, e2 = T + Tc, 2 * EPS + 4 * EPS**2
    cl = min(sequential(Tb, 0, p), 6 * Tb * p * (sqrt(D * T) + sqrt(Tc))**2)
    r = min(Tc * sqrt(3 * P_STAR * Tb),
            sqrt(3 * M_LINK * Tc * Tb * p) + Tb * sqrt(45 * N_POS * Tc * P_STAR * (EPS + 769 * Tb * P_STAR))
            + 4 * P_STAR * Tc * sqrt(Tb))
    link = 3 * p * (1 + sqrt(6 * Tb * p))**2
    a = sqrt(e2 * Tc) + min(T * sqrt(e2) + sqrt(4 * P_STAR / 3) * Tb**1.5,
                            T * sqrt(e2) + T * sqrt(3 * P_STAR * Tb) + r,
                            sqrt(e2 * D * T) + sqrt(link * M_LINK * D * Tb * min(Tb / 2, T)) + r)
    return min(sequential(Tb, EPS, 32 * p), cl + a**2)


def signature(T, D, Tc, runs, omega, time=11, extra=0):
    """Theorem S. Terms below e^-256 are left out. The inverter takes time * T, and extra classical units."""
    Tb, N, UB = T + Tc, KEYS * KINDS * PER_KEY, KEYS * BUILDS
    ec, hn = p * (1 + sqrt(UB))**2, LEAVES * N * p
    bad = (runs * PER_KEY * 2.0**-257 + Tc * ec + UB**2 * p + LISTED * (KEYS + UB) * p
           + (Tc + runs) * runs * SIGMA0 + sum(NODES) * S * N**3 * p * p + S * N * p)
    selections = exp(TREE_POS * N**2 * p / 2)
    eo = 2 * KEYS * p                                   # Lemma O(ii) of preimage-proof-signature.md
    rest = (2 * Tc + 2**17 * (runs + N_POS) + 2**10 * UB + 2**22 + extra + 1) * eo + 2 * KEYS**2 * p
    if D is None:
        return (time * T * eo + rest + selections * (Tb * EPS + omega * Tb**2 * p / 2)
                + Tb * hn + T * (ec + runs * SIGMA0) + bad)
    D = min(D, T)
    ow = (2 * sqrt(min(7 * D + 1, time * T) * time * T * eo) + sqrt(rest))**2
    delta = 2 * sqrt(D * T * ec) + 2 * sqrt(T * runs * P_Z)
    return (delta + sqrt(ow + selections * ks_star(T, D, Tc)
                         + (2 * sqrt(D * T) + sqrt(Tc))**2 * hn + 2 * Tc * p + bad))**2


def terms(T, D, L, n, cells, by_blocks, sharp=False, honest=HONEST):
    """The terms of Theorem E, for an event that names n leaves."""
    Tc = honest * cells + n * (TX_WALLET + L * TX_MERGE)
    R = Tc + CORE
    Dk, Db = (None, None) if D is None else (D + L, D + L + 1)
    mw, mm, mf, omega = (2, 2, 1, 2) if by_blocks else (M_WALLET, M_MERGE, M_FOLD, 32)
    if sharp:                       # Theorem C(b) of standard-parts-design: w/4 + 1/3 for w/2
        mw, mm = mw / 2 + 2 / 3, mm / 2 + 2 / 3
    K = kappa(T, Dk, Tc, EPS, mw, C_WALLET) + L * kappa(T, Dk, Tc, EPS, mm, C_MERGE)
    fold = kappa(T, Db, Tc + FV_PRICE, E_FOLD, mf, C_FOLD) if L else 0
    e1 = SEEDS * p                  # Lemma V of cell-transfer-bounds
    rest = signature(T, Db, Tc + 2 * n * 330, 2.0**66, omega, 13, 2.0**84) + R * e1 + 2.0**64 * p
    forge = T * e1 + rest if D is None else (2 * sqrt(min(Db, T) * T * e1) + sqrt(rest))**2
    return dict(K=K, FOLD=fold, COL=col(T, Db, R), Forge=forge)


def bound(event, L=12, by_blocks=False, log_cells=40, sharp=False, honest=HONEST):
    cells = 2.0**log_cells
    n, used = {"supply": (cells, "K FOLD COL"), "recorded twice": (1, "K FOLD COL"),
               "authority": (2**11, "K FOLD COL Forge"), "burn": (cells, "K FOLD COL Forge")
               }.get(event, (cells, event))

    def f(T, D):
        t = terms(T, D, L, n, cells, by_blocks, sharp, honest)
        return sum(t[x] for x in used.split())
    return f


def bits(f, D, target=1):
    lo, hi = 0.0, 300.0
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if f(2.0**mid, D) < target else (lo, mid)
    return floor(10 * lo - 1e-6) / 10


def row(label, f, target=1, columns=DEPTHS):
    print(f"{label:44}" + "".join(f"{bits(f, D, target):9.1f}" for D in columns))


if __name__ == "__main__":
    print("Calls per cell, for note paths of 48 / 57 levels")
    print("  relation:", relation(48), "/", relation(57))
    print("  with two signature checks of 330:", relation(48) + 660, "/", relation(57) + 660)
    print("  relation with 160-byte masks:", relation(48, 160), "/", relation(57, 160))

    print("\nLemma C: log2 of the distance, averaged over a")
    for mask in (96, 160):
        for log_r in (0, 40):
            print(f"  {mask}-byte masks, r = 2^{log_r}:", (log_r + 512 - 8 * mask - 1) / 2)

    n0 = max(t[0][1] << t[0][0] for hiding, t in shapes() if hiding)
    print(f"\nWitness indistinguishability: n0 = {n0}, log2 kappa = {log2(n0 * p):.1f},"
          f" log2 of 2 sqrt(2 n kappa) at n = 2^40 = {log2(2 * sqrt(2 * 2.0**40 * n0 * p)):.1f}")

    print("\nRaw paths: bytes at full depth, with the header and the length prefix")
    for c in (2, 5, 8):
        d = 85 - c
        size = 96 * d + 96 + 2 + (d + 1) // 2 + 2
        print(f"  c = {c}: {size}, so {65536 // size // 2} cells under the cap of 65,536")

    print("\nThe round lemma on the prototype's shapes: (depth, queries) per tree, log2 N, log2 c, m")
    for hiding, t in shapes():
        N, c, m = round_lemma(t)
        print(f"  {'wallet' if hiding else 'merge ':7}{str(t):36}{log2(N):6.1f}{log2(c):6.1f}{m:5}")
    print("The fold: (children named, blocks) per absorbing step")
    for k in (1, 2, 8, 16, 64):
        print(f"  k = {k}:", *map(tuple, fold_names(k)))
    print(f"  m = {M_FOLD}, log2 c = {log2(C_FOLD):.1f}, log2 e = {log2(E_FOLD):.1f}")

    head = " " * 44 + "".join(f"{x:>9}" for x in ("classic", "quantum", "D=2^40", "D=2^62"))
    for target in (1, 0.5):
        print(f"\nTheorem E, 2^40 cells, the bound reaches {target}\n" + head)
        for by_blocks in (False, True):
            print("  by blocks" if by_blocks else "  at price 1")
            for L in (12, 0):
                for event in ("supply", "recorded twice", "authority", "burn"):
                    name = "COL" if (L, event) == (0, "recorded twice") else event
                    row(f"    L = {L}, {event}", bound(name, L, by_blocks), target)

    print("\nSupply, L = 12, the bound reaches 2^-20")
    for by_blocks in (False, True):
        row("  by blocks" if by_blocks else "  at price 1", bound("supply", 12, by_blocks), 2.0**-20)
    print("\nSingle terms, L = 12, all cells named")
    for by_blocks in (False, True):
        for term in ("K", "FOLD", "COL", "Forge"):
            row(f"  {term}, " + ("by blocks" if by_blocks else "at price 1"), bound(term, 12, by_blocks))
    print("\nL = 12, 2^48 cells")
    for by_blocks in (False, True):
        for event in ("supply", "burn"):
            row(f"  {event}, " + ("by blocks" if by_blocks else "at price 1"), bound(event, 12, by_blocks, 48))
    print("\nClassical, at price 1, with Theorem C(b) of standard-parts-design in K")
    for L in (12, 0):
        for event in ("supply", "authority"):
            row(f"  L = {L}, {event}", bound(event, L, sharp=True), columns=(None,))
    print("\nlog2 of the quantum bound at T = 0, L = 12: at price 1, by blocks")
    for event in ("supply", "recorded twice", "authority", "burn"):
        print(f"  {event:42}" + "".join(f"{log2(bound(event, 12, b)(0, inf)):9.1f}" for b in (False, True)))
    print("log2 of the classical bound at T = 0, L = 12: at price 1, by blocks")
    for event in ("supply", "recorded twice", "authority", "burn"):
        print(f"  {event:42}" + "".join(f"{log2(bound(event, 12, b)(0, None)):9.1f}" for b in (False, True)))

    print("\nL = 12, with 2^30 wallets scanning every cell\n" + head)
    scanned = HONEST + SEEDS * SCAN
    for by_blocks in (False, True):
        print("  by blocks" if by_blocks else "  at price 1")
        for event in ("supply", "recorded twice", "authority", "burn"):
            row(f"    {event}", bound(event, 12, by_blocks, honest=scanned))
    print("  log2 of the bound at T = 0, at price 1: classical, quantum")
    for event in ("supply", "recorded twice", "authority", "burn"):
        print(f"    {event:40}" + "".join(f"{log2(bound(event, honest=scanned)(0, D)):9.1f}" for D in (None, inf)))

    print("\nTheorem S alone: 2^30 keys, 2^64 runs each, T_c = 2^52\n" + head)
    for omega in (32, 2):
        row(f"  omega = {omega}", lambda T, D: signature(T, D, 2.0**52, 2.0**94, omega))
    print(f"  log2 at T = 0, one verification: {log2(signature(0, inf, 330, 2.0**94, 32)):.1f};"
          f" T_c = 2^52: {log2(signature(0, inf, 2.0**52, 2.0**94, 32)):.1f}")

    n, U, B, l, mu = 2.0**40, 2.0**30, 2.0**46, 2.0**76, 2.0**-128
    print("\nTheorem 5 if mu were 2^-128, with its factor of two: bits, and log2 of the constant part")
    print(f"  K'(2n): {-log2(2 * 2 * n * mu):.0f}, {log2(2 * (2 * B * (B + l) + 2 * n * l) * mu):.0f}")
    print(f"  circ: {-log2(2 * U * mu):.0f}, {log2(2 * U * l * mu):.0f}")
    print(f"  guesses at n hidden keys, n sqrt(Q p): {256 - 2 * log2(n):.0f}")

    keys, q = 2 * (9 + 5 + 8) * n, 2.0**74
    print("\nTheorem 5 if PRF had advantage T / 2^128 for one key, with its factor of two")
    print(f"  log2 of the keys: {log2(keys):.1f}, bits: {floor(128 - log2(keys))},"
          f" log2 of the constant part: {log2(keys * l) - 128:.1f}")
    print(f"  log2 of the work of U wallets scanning n cells: {log2(U * n * SCAN):.1f},"
          f" and of the term it gives: {log2(keys * U * n * SCAN) - 128:.1f}")
    print(f"  log2 of the term for tried dummies: {log2(2 * 2 * q * 4) - 128:.0f}")

    print("\nTheorem 5(b), classical: theft and five collision terms, the bound reaches 1/2")
    for by_blocks in (False, True):
        f = bound("authority", 12, by_blocks)
        row("  by blocks" if by_blocks else "  at price 1",
            lambda T, D: f(T + l, D) + 5 * (T + 2.0**76)**2 * p / 2, 0.5, (None,))
