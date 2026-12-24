"""Figures in proofs on block sessions and the band opening, and in the pages on adaptive attacks, that no other script prints.

Run: python3 attacks_majority.py
Each line names a page and a result, prints the value and ends in ok or FAIL against the figure of the page. Logarithms are to base 2.
Prices and losses are read from margins/tables.out and variants/block_lift_falls.out. Other inputs are stated with their source. It needs mpmath.
"""
import re
import sys
from pathlib import Path

from mpmath import binomial, exp, log, mp, mpf, sqrt

mp.dps = 120
CALC = Path(__file__).resolve().parent.parent
q = 8380417
P = 240 * q * 2**13 + 1
two = mpf(2)
good = []


def lg(x): return float(log(x, 2))


def check(text, ok):
    good.append(bool(ok))
    print(f"  {text}: {'ok' if ok else 'FAIL'}")


def prices(name):
    """The numbers in a row of margins/tables.out."""
    row = next(x for x in (CALC / "margins/tables.out").read_text().splitlines() if x.startswith("| " + name) and re.search(r"\| \d+\.\d \| \d+\.\d \| \d+\.\d \|", x))
    return [float(c) for c in row.split("|") if re.fullmatch(r" \d+\.\d ", c)]


print("security/adaptive-attacks-majority.md, groups under 2f keys")
check(f"a relation stays below 8 * 129^2 = {8 * 129**2:,}, and P = 2^{lg(P):.1f}", 8 * 129**2 < P)


def differences(u, v, f):
    """Nonzero d with entries up to 8 in size and d[h+2] = (u + v) d[h+1] - u v d[h] for h < f."""
    found = 0
    for a in range(-8, 9):
        for b in range(-8, 9):
            x, y = a, b
            for _ in range(f):
                x, y = y, (u + v) * y - u * v * x
                if abs(y) > 8:
                    break
            else:
                found += (a, b) != (0, 0)
    return found


pairs = [(u, v) for u in range(3, 129) for v in range(2, u)]
left = sum(differences(u, v, 3) for u, v in pairs)
check(f"two unread dealers, f = 3 (a larger f adds relations): {left} nonzero differences over {len(pairs):,} pairs of indices", left == 0)
check(f"control, f = 2 with dealers 3 and 2: {differences(3, 2, 2)} nonzero differences", differences(3, 2, 2) > 0)

print("security/adaptive-attacks-unaided.md, Theorem A")


def first_term(T, N, Q, lam=64):
    """b for the first term 2^-b, as in security/adaptive-moulin-unaided-counts.py."""
    g = next(g for g in range(T, N + 1) if Q * binomial(g, T) / binomial(N, T) >= log(binomial(N, g)) + lam * log(2))
    return lg(binomial(N, T - 1) / binomial(g - 1, T - 1))


for k, table, work, adv in ((40, 33.7, 82, -35), (60, 52.0, 120, -53)):
    T, N = 67, 100
    b = first_term(T, N, two**k)
    w = lg(N * log(2 * T)) + b + lg(mpf(T - 1) / N) + k  # reruns, times the share of Q sessions that T - 1 histories hold
    check(f"67 of 100, Q = 2^{k}: first term 2^-{b:.2f}, work of 2^{w:.2f} sessions, advantage under 2^{-b - 1:.2f}",
          round(b, 1) == table and round(w) == work and round(-b - 1) == adv)
sx = sqrt(mpf(472433829120))


def kernel(T, g1=6, g2=24, e1=10731, e2=1544):
    """The two bounds of the same script, on the large set (specs/moulin-signing.md: 41 to 128 signers)."""
    return 524093 + 14 * sqrt((sx / (2 * g1)) ** 2 + T * e1**2), 724481 + 261888 + 256 * (T + 3) + 14 * sqrt((sx / (2 * g2)) ** 2 + T * e2**2)


check("control, 80 signers return the bounds of that script: %d, %d" % kernel(80), tuple(map(int, kernel(80))) == (2088910, 1286130))
b1, b2 = kernel(128)
check(f"128 signers: {int(b1):,} = {float(b1 / q):.4f} q and {int(b2):,} = {float(b2 / q):.4f} q, under 0.29 q",
      round(float(b1 / q), 3) == 0.287 and round(float(b2 / q), 2) == 0.16 and b1 < 0.29 * q)

print("proofs/band-opening.md, calls of H by the reduction of Theorem 4, over 2^64 attempts")
L, g1, g2, beta = 814, 2**19, (q - 1) // 32, 196
calls = lambda draws: 2 * draws + 3  # two a draw, and at most three for the fit and the digest
cap, lean = 300 * L + 128, 208 * L * L + 128
check(f"cap of {cap:,} draws an attempt: 2^{lg(calls(cap)) + 64:.2f}", cap == 244328 and lg(calls(cap)) + 64 < 83)
check(f"cap of Lean's coin: 2^{lg(calls(lean)) + 64:.2f}", round(lg(calls(lean)) + 64) == 92)
a = (mpf(2 * (g1 - beta) - 1) / 2**20) ** 1280 * (mpf(16 * (2 * (g2 - beta) - 1)) / q) ** 1536
until = lambda i: (1 - (1 - a) ** i) / a  # mean draws up to the first pass, among i
ends = (1 - (1 - a) ** L + until(L) / L) / 2
coin = (until(L) + sum(until(i) for i in range(L)) / L) / 2 / ends
same = 2 * (coin + 1)  # p' = a, as Lemma 3 gives up to 2^-200
check(f"mean at a_s = a_0 = {float(a):.6f}: {float(1 / ends):.2f} rounds, {float(coin):.2f} draws, one view, so 2^{lg(same + 1) + 64:.2f} to 2^{lg(same + 3) + 64:.2f}",
      abs(lg(same + 1) + 64 - 68.6) < 0.1 and abs(lg(same + 3) + 64 - 68.6) < 0.1 and round(float(a), 6) == 0.195355)

print("proofs/block-sessions.md, Theorem A' at Q_c = 2^22 + 1, Q_h = 2^180 and order 2^14")
# order, kappa_0, kappa_1, kappa_2: Table 1 of proofs/signs-on-lines.md
ROWS = {1680: (197 / two**54, 395 / two**65, 59 / two**188), 672: (45 / two**55, 275 / two**67, 29 / two**192),
        1424: (305 / two**54, 459 / two**65, 119 / two**187), 480: (217 / two**57, 185 / two**67, 57 / two**192)}


def signing(order, blocks, Qs, core, ratio=-178, al=2**14, Qc=two**22 + 1, Qh=two**180):
    """Factor of rj, then factor, power, added term and value at the advantage core, as in variants/block_join_bound.py."""
    k0, k1, k2 = ROWS[order]
    C, pw, open_ = exp((blocks * k0 + Qs * k1) / order), 1 - mpf(1) / order, exp(Qs * two**-87.4)
    F = exp(Qc * (al - 1) * two**-43.5 + Qc * two**-88.5)
    at = lambda x: F * (two**-200 + open_ * (C * ((1 + two**ratio) * (x + two**-254) + Qh * Qh * two**-513) ** pw + blocks * k2)) ** (1 - mpf(1) / al)
    return C, F * (open_ * C * (1 + two**ratio)) ** (1 - mpf(1) / al), pw * (1 - mpf(1) / al), at(0), at(core)


for order, gain in ((1680, 0.3), (1424, 0.9)):
    _, f, pw, zero, at = signing(order, two**52, two**60, two**-128)
    d = lg(at) - lg(f) + 128 * float(pw)
    check(f"order {order:,}, 2^52 blocks: the added term gives {d:.2f} bit of the loss at 2^-128", round(d, 1) == gain)
for order, want in ((672, (1.02, 0.9984, -135.1, -127.7)), (480, (1.03, 0.9978, -134.1, -127.6))):
    _, f, pw, zero, at = signing(order, two**52, two**60, two**-128)
    check(f"order {order}, 2^52 blocks, Q_s = 2^60: {float(f):.4f} Core^{float(pw):.6f} + 2^{lg(zero):.2f}, and 2^-128 becomes 2^{lg(at):.2f}",
          f <= want[0] and pw >= want[1] and lg(zero) <= want[2] and want[3] - 0.1 < lg(at) <= want[3])
ratio = ((1 + two**-240) / (1 - two**-240)) ** (two**64) - 1  # Lemma 10 of proofs/moulin-signing.md
check(f"Lemma A6 at Q_s = 2^64, the ratio of masses: 1 + 2^{lg(ratio):.2f}", ratio < two**-174)
finite = (8450 * two**64 + 1313 * two**50) * two**-400  # Game 7 there, counted as in moulin/proof_bounds.py
check(f"Lemma A6 at Q_s = 2^64, finite draws: 2^{lg(finite):.2f}", finite < two**-322)
for order, want in ((672, (1.216, -131, 1.23, 0.9984, -130.9)), (480, (1.339, -130, 1.35, 0.9978, -129.9))):
    C, f, pw, zero, _ = signing(order, two**56, two**64, 0, ratio=-174)
    e = lg(two**56 * ROWS[order][2])
    check(f"order {order}, 2^56 blocks, Q_s = 2^64: rj has {float(C):.4f} and 2^{e:.2f}, the bound is {float(f):.4f} Core^{float(pw):.6f} + 2^{lg(zero):.2f}",
          C <= want[0] and e <= want[1] and f <= want[2] and pw >= want[3] and lg(zero) <= want[4])

print("proofs/block-sessions.md, work in row 3 (rank 64, degree 256, 64 pieces, 728 pairs, 164 bits)")
products = 4 * 728 * 64 * (64 * 64 + 64)  # four forms a pair, each a matrix on a vector and an inner product in each piece
gates = 256**2 * 164**2 * 9  # schoolbook twice, at nine gates for a pair of bits
check(f"products of elements in a block 2^{lg(products):.2f}, gates for one 2^{lg(gates):.2f}", products < 2**30 and gates < 2**34)
*_, core, _, rough, gate, sieve = prices("ML-DSA-65, MLWE")
plateau = lg(mpf("1.35")) + 0.9978 * (128 - gate)
check(f"plateau of the core at 2^128 gates, after the weakest factor and power: 2^{plateau:.1f}", plateau < -75)
engine, escrow, trap = (prices("Unaided Moulin's " + n)[1:] for n in ("engine", "escrow", "trapdoor rows"))
# losses: variants/block_join_bound.out, where the cap on ciphertexts is 2^38
rest = [128 + 72.1 - engine[2], 128 + 94 - escrow[2], 128 + 36 - trap[2], 128 + 38 - prices("ML-KEM-1024, MLWE")[-2]]
check("plateaus of engine, escrow, trapdoors and ML-KEM-1024 (2^38 ciphertexts): " + ", ".join(f"2^{x:.1f}" for x in rest), max(rest) < plateau)
expanded = 4 * 643 * 16384 * 64 * 20.5 / 1e9  # four times the size in variants/engine_sizes.py
check(f"four expansions of the matrices: {expanded:.1f} GB", expanded >= 55)

print("proofs/block-sessions-lifts.md, the escrow under adaptive corruption")
losses = sorted({float(x) for x in re.findall(r"escrow (\d+\.\d+);", (CALC / "variants/block_lift_falls.out").read_text())})
least = min(x - y for x, y in zip(escrow, (core, rough, gate, sieve))) - losses[-1]
check(f"least margin over ML-DSA-65 in the four models, linear rule: {least:.1f}", least >= 25)
doubled = lambda price, loss: price - 2 * loss - gate
gyre = doubled(prices("Gyre's masks | 1,280")[3], 66.4)  # security/margins.md, the linear rule
check(f"control, Gyre's masks with the loss doubled: {gyre:.1f}", round(gyre, 1) == -48.9)
under = [doubled(escrow[2], x) for x in losses]
check(f"losses {losses[0]} and {losses[1]} doubled, in gates: {under[0]:.1f} and {under[1]:.1f}", [round(x) for x in under] == [-59, -63])

sys.exit(0 if all(good) else 1)
