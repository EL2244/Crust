"""The figures of Sections 4 to 6: machine classes, recording, all events."""
import sys
from math import ceil, factorial, log2, sqrt

sys.dont_write_bytecode = True
from bounds import (CLASSES, COLUMNS, N_WALLET, P1, P2, PARTS, bits,
                    classical_load, col, down, growth, kap, tower)

K_V, L_V, REQUESTS = 2.0**13, 2.0**77, 2.0**64


def c_N(P, level):
    return 13 * (P["N"] if level else N_WALLET) + 12 * CLASSES


def fold(T, D, Tc, P):
    return kap(T, D, Tc + 2**14, 63 / P["field"], max(P["p"], P["pa"]), 2.0**22)


def collision(T, D, Tc, P):
    return col(T, D, Tc + P["ell"], P["pa"], 2 * P["pa"])


def hit(T, D, Tc, P):
    return col(T, D, Tc + P["ell"], 182 * P["pa"], 364 * P["pa"])


def device(T, D, Tc, P):
    """Theorem 1 of notes/signing/device-authority-quantum.md, for the 640-call signature (P1 only).

    2^-80 covers its terms for accidents, such as two equal keys.
    """
    e1, e2, e3 = 2.0**-226, 2.0**-216, 2**-127.99
    f = ((Tc + P["ell"] + L_V) * (e1 + e2) + (Tc + L_V) * (e2 + e3)
         + REQUESTS * 2.0**-128 + 2.0**-80)
    return (2 * sqrt(min(D, T) * T) * (sqrt(e1) + sqrt(e2) + sqrt(e3))
            + sqrt(f)) ** 2


EVENTS = {"supply": [collision], "authority": [collision, device],
          "burning": [collision, device, hit]}


def bottom(event, T, D, Tc, P, levels):
    """Theorem (bottom game)."""
    return sum(t(T, D, Tc, P) for t in EVENTS[event] + [fold] * (levels > 1))


def class_x(event, T, D, P, levels):
    return tower(T, D, P, levels) + bottom(
        event, T, (D or T) + levels, classical_load(P, levels), P, levels)


def growing(event, Ts, T_last, P):
    """No depth limit; step j has work Ts[j], and the bottom game T_last."""
    levels = len(Ts)
    Tc = classical_load(P, levels)
    K = sum(kap(T, T + 3 * j, Tc, P["eps"], P["p"], c_N(P, levels - 1 - j))
            for j, T in enumerate(Ts))
    return K + bottom(event, T_last, T_last + 3 * levels, Tc, P, levels)


def split(T, D, P, levels):
    """K under IH-split."""
    Tc, D, cN = classical_load(P, levels), (D or T) + levels - 1, c_N(P, 1)
    eps, p = P["eps"], P["p"]
    u = min(T * sqrt(6 * eps) + 2 / 3 * sqrt(6 * p) * growth(T, Tc),
            sqrt(D * T) * (sqrt(6 * eps) + sqrt(cN * (T + Tc) * p)))
    return (u + sqrt(levels) * (sqrt(kap(T, D, Tc, eps, p, cN)) - u)) ** 2


def address(n):
    """Bits of a call's input: 12 words for BLAKE3 or 20 for BLAKE2b, and the tweak."""
    return 64 * (12 if n == 256 else 20) + 58


def lemma6(mu, n):
    """Gates per query, those spent on hashing, and the bits of a bucket."""
    a, r = address(n), 3 * mu + 28
    B = next(b for b in range(1, 999) if factorial(b) >= 2 ** (2 * mu + 27))
    k = r - mu
    W = k + a + n + 1
    assert 6 * 2**mu * sqrt(1 / factorial(B) + 2.5 * 2.0 ** (mu - r)) < 2**-10
    hashing = 2 * a * r + 2 * B * (r * r + 4 * r)
    rest = B * (20 * k + 8 * W + 40) + 3 * mu + 2 * a + 11 * n + k + 64
    return hashing + rest, hashing, B * W


def in_gates(machine, T, levels, g=2**15, n=256):
    """K and the last machine's work, for QRAM or plain gates at P1."""
    K = 0
    for j in range(levels):
        Tc = classical_load(P1, j) + PARTS * K_V
        K += kap(T, T, Tc, P1["eps"], P1["p"], c_N(P1, levels - 1 - j))
        if K >= 1:
            break
        R = T + Tc
        if machine == "QRAM":
            gates = lemma6(ceil(log2(R)), n)[0] + address(n) + n + 58
            K, T = K + 2**-10, (1 + gates / g) * R
        else:
            T += (11 * address(n) + n + 20) * (R + 1) ** 2 / g
    return K, T


def gate_bound(machine, event, T, levels):
    K, T = in_gates(machine, T, levels)
    return K + bottom(event, T, T, classical_load(P1, levels), P1, levels)


def up(x):
    return ceil(10 * x) / 10


def row(name, values):
    print(f"  {name:22}" + "".join(f"{x:7.1f}" for x in values))


if __name__ == "__main__":
    print("Columns: " + "; ".join(name for name, _, _ in COLUMNS))
    row("log2 Tc*, 15 levels", [log2(classical_load(P, 15)) for _, P, _ in COLUMNS])
    print("Each term alone, class X, 15 levels")
    row("K", [down(bits(lambda T: tower(T, D, P, 15))) for _, P, D in COLUMNS])
    for name, term, count in [("FOLD", fold, 5), ("COL", collision, 5),
                              ("Hit", hit, 5), ("Adv_DEV", device, 3)]:
        row(name, [down(bits(lambda T: term(T, (D or T) + 15, classical_load(P, 15), P)))
                   for _, P, D in COLUMNS[:count]])
    T, Tc = 2.0**127, classical_load(P2, 15)
    print(f"  At P2 and T = 2^127: K = {tower(T, None, P2, 15):.2f},"
          f" FOLD = {fold(T, T, Tc, P2):.2f}, COL = {collision(T, T, Tc, P2):.2f}")
    print("End to end, class X")
    for event in EVENTS:
        for levels in (15, 11, 1):
            row(f"{event}, {levels} level(s)",
                [down(bits(lambda T: class_x(event, T, D, P, levels)))
                 for _, P, D in COLUMNS[:5 if event == "supply" else 3]])
    print("Bits that K gains under IH-split, 15 levels")
    row("", [bits(lambda T: split(T, D, P, 15)) - bits(lambda T: tower(T, D, P, 15))
             for _, P, D in COLUMNS])

    print("\nBits lost, rounded up, if each of 15 counterparts needs lambda times the work")
    for lam in (1.1, 2):
        for event, name, P in [("supply", "P1", P1), ("supply", "P2", P2),
                               ("authority", "P1", P1)]:
            slack = bits(lambda T: growing(
                event, [lam ** (j + 1) * T for j in range(15)], lam**15 * T, P))
            row(f"{lam}, {event}, {name}",
                [up(bits(lambda T: class_x(event, T, None, P, 15)) - slack)])

    print("\nClass AM")
    gates = {n: 4 * address(n) + 7 * n + 90 for n in (256, 392, 360)}
    print("  gates per call, by digest width:", gates)
    print("  gates per free call:", {n: 4 * address(n) + 8 * n + 58 for n in gates})
    for e in (14, 15, 16):
        c = gates[256] / 2**e
        row(f"supply, P1, g = 2^{e}", [down(bits(lambda T: growing(
            "supply", [(1 + c) ** j * T for j in range(15)], (1 + c) ** 15 * T, P1)))])

    print("\nLemma 6: gates per query")
    for mu, n in [(64, 256), (72, 256), (76, 256), (128, 392)]:
        s, hashing, _ = lemma6(mu, n)
        print(f"  mu = {mu:3}, n = {n}: {s / 1e6:4.1f} million = 2^{log2(s):.1f},"
              f" {(s - hashing) / 1e6:.1f} million apart from hashing")
    # A keyed hash in place of the polynomial: a chain over the address, computed and uncomputed.
    print("  calls for a keyed hash of an address at P1:", 2 * ceil(address(256) / 512))

    print("\nQRAM and plain gates at P1, g = 2^15")
    for machine in ("QRAM", "plain"):
        print(f"  {machine}: an idle attacker becomes"
              f" 2^{log2(in_gates(machine, 0, 1)[1]):.1f} after one level")
        for event in ("supply", "authority"):
            for levels in (1, 2):
                bound = lambda T: gate_bound(machine, event, T, levels)
                print(f"    {event}, {levels} level(s):",
                      "vacuous" if bound(0) >= 1 else down(bits(bound)))

    print("\nWhat the caps allow (log2)")
    century = log2(100 * 365.25 * 86400)
    print(f"  calls per request {77 - 64}, verifications of 640 calls per request {2**13 / 640:.1f} (not a log),"
          f" mining calls per second for a century {83 - century:.1f},"
          f" scan calls per key and part {71 - 30 - 40}")

    s, _, bucket = lemma6(76, 256)
    f = 1 + (s + address(256) + 256 + 58 + 30 * bucket) / 2**15
    T = f * (2**62.7 + 2.0**75)
    print("\nX with T = 2^62.7 and Tc = 2^75 inside QRAM, rounded up")
    print(f"  f = 2^{up(log2(f))}, work 2^{up(log2(T))},"
          f" COL = 2^{up(log2(collision(T, T, 2.0**75, P1)))}")

    print("\nlog2 of the bound on supply integrity at small T, rounded up: class X, P1, 15 and 1 levels")
    for t in (None, 0, 16, 32, 48, 56):
        T = 0.0 if t is None else 2.0**t
        row("T = 0" if t is None else f"T = 2^{t}",
            [up(log2(class_x("supply", T, None, P1, k))) for k in (15, 1)])
    row("authority, T = 0", [up(log2(class_x("authority", 0.0, None, P1, k))) for k in (15, 1)])
    print(f"  the terms 6 T^2 eps of 15 levels at T = 2^32: {log2(15 * 6 * 2.0**64 * P1['eps']):.1f}")

    def sharp(T, D, Tc, eps, p, cN):
        """Lemma 3 with min(2, 6 alpha) for the factor 2 in omega."""
        q, e = (T + Tc) * p, sqrt(Tc * eps)
        u = min(T * sqrt(6 * eps) + 2 / 3 * sqrt(6 * p) * growth(T, Tc),
                sqrt(D * T) * (sqrt(6 * eps) + sqrt(cN * q)))
        alpha = float("inf")
        for _ in range(300):  # decreases to the largest fixed point
            alpha = (u + 2 * sqrt(e * u) + 4.24 * e
                     + sqrt(Tc * q + min(2, 6 * alpha) * sqrt(q * Tc * T)))
        return min(alpha**2, kap(T, D, Tc, eps, p, cN))

    def sharp_supply(T, D, levels):
        Tc, D = classical_load(P1, levels), (D or T) + levels
        K = sum(sharp(T, D - 1, Tc, P1["eps"], P1["p"], c_N(P1, j)) for j in range(levels))
        fo = sharp(T, D, Tc + 2**14, 63 / P1["field"], P1["p"], 2.0**22) if levels > 1 else 0
        return K + fo + collision(T, D, Tc, P1)

    print("The same with the sharper cross term of Section 4")
    for t in (32, 48, 56):
        row(f"T = 2^{t}", [up(log2(sharp_supply(2.0**t, None, k))) for k in (15, 1)])
    print("  its bits at P1: any depth, depth 2^40, depth 2^62")
    for k in (15, 11, 1):
        row(f"supply, {k} level(s)",
            [down(bits(lambda T: sharp_supply(T, D, k))) for _, _, D in COLUMNS[:3]])

    print("\nBits lost, rounded up, to a union bound over 2 events (supply) or 4 (authority)")
    for event, count in (("supply", 2), ("authority", 4)):
        for k in (15, 11, 1):
            row(f"{event}, {k} level(s)",
                [up(round(bits(lambda T: class_x(event, T, D, P, k))
                          - bits(lambda T: count * class_x(event, T, D, P, k)), 2))
                 for _, P, D in COLUMNS[:5 if event == "supply" else 3]])

    print("\nBits lost at lambda = 2, rounded up: T only; T and Tc; T, Tc and D; T and Tc, with IM")

    def scaled(T, D, P, tc, d, im):
        """Theorem 4 at each level, after a counterpart that doubles T and scales Tc and D."""
        Tc, K = classical_load(P, 0), 0
        for j in range(15):
            T, Tc, D = 2 * T, Tc * tc, D and D * d
            K += kap(T, (D or T) + 15, Tc + PARTS * K_V, P["eps"], P["p"], c_N(P, 14 - j))
            Tc += PARTS * P["tX"]
        return K + bottom("supply", im * T, (D or im * T) + 15, im * Tc, P, 15)

    for name, P, D in COLUMNS:
        base = bits(lambda T: class_x("supply", T, D, P, 15))
        row(name, [up(base - bits(lambda T: scaled(T, D, P, *c)))
                   for c in [(1, 1, 1), (2, 1, 1), (2, 2, 1), (2, 1, 2)]])
    Tc = classical_load(P1, 0)
    for _ in range(15):
        Tc = 2 * Tc + PARTS * P1["tX"]
    print(f"  the last classical load at P1 if Tc doubles too: 2^{log2(Tc):.1f}")

    def qram(e, mu=72, n=256):
        """Lemma 6 with error 2^-e: gates per query, the table's qubits, the work and the bound."""
        a, r = address(n), 3 * mu + 2 * e + 8
        B = next(b for b in range(1, 999) if factorial(b) >= 2 ** (2 * mu + 2 * e + 7))
        k = r - mu
        W = k + a + n + 1
        s = (2 * a * r + 2 * B * (r * r + 4 * r) + B * (20 * k + 8 * W + 40)
             + 3 * mu + 2 * a + 11 * n + k + 64)
        R = classical_load(P1, 0) + PARTS * K_V
        T = (1 + (s + a + n + 58) / 2**15) * R
        K = kap(0, 0, R, P1["eps"], P1["p"], c_N(P1, 0)) + 2.0**-e
        return s, 2**mu * B * W, T, K + collision(T, T, classical_load(P1, 1), P1)

    assert qram(10)[0] == lemma6(72, 256)[0]
    print("\nQRAM, one level, idle attacker, simulation error 2^-e: million gates per query,")
    print("log2 of the table's qubits, of the work, and of the bound (rounded up)")
    best = min(range(10, 65), key=lambda e: qram(e)[3])
    for e in (10, best, 64):
        s, qubits, T, bound = qram(e)
        row(f"e = {e}" + (" (least bound)" if e == best else ""),
            [s / 1e6, log2(qubits), log2(T), up(log2(bound))])
