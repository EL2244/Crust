"""Pingo: a signer whose kept inverse of kappa is zero shows its rest in releases, and on stock pieces the key.

Run: python3 attacks-pingo-wrong-inverse.py   (about six minutes on four cores)
Models limit 2 in section 7 of proofs/pingo-fixed.md on stock pieces at 5 of 5, in the active set 0, 1, 2 with parties 1 and 2 corrupt.
Keys, nonces, scores, coins and the window have their true sizes, in floating point and at the roots of X^256 + 1. No equation
of a proof reads inv, so all calls open, as experiments/attacks-pingo plays it on the crate. Ideal parts: scores are not rounded,
and the rounding of cells is a normal draw. The attacker sees the nonce of party 0 plus c times the one piece that it lacks.
With inv zero the nonce is narrow along the rest at each root. The least axis of 10,000 releases gives the direction, and the
slope on c along it gives the scale. The rule for the error is the deviation along this axis over the root of 49 n. Counts
are for least squares and rounding, so they bound from above what an attack needs. Control: the same moves on the true inv.
"""
from itertools import combinations
from multiprocessing import Pool

from _mldsa65 import report
from _pingo_releases import *

ROW, LEVEL = row_of("stock", 5, 3), 1.73
POOL, TURN = challenges(np.random.default_rng(1), 10000)
V = np.repeat(KEYS["widths"](ROW)[0], [L, K])[:, None].astype(np.float32)
WIDE = np.sqrt(V + np.repeat([0, CELL], [L, K])[:, None]).astype(np.float32)


def releases(job):
    """The sum of z z* at each root, or the sums of least squares on c of z along an axis."""
    x, kappa, phi, hidden, fault, axis, count, seed = job
    rng, B = np.random.default_rng(seed), ROW[7] / 10**4
    x, kappa, phi, hidden = x.astype(np.complex64), kappa.astype(np.float32), phi.astype(np.float32), hidden.astype(np.complex64)
    out = [0, 0]
    for _ in range(count // 500):
        more = rng.normal(0, B, (8000, 3))
        total = rng.exponential(size=8000) - more.sum(1) - 3 * B * B / 2
        t = more[(LEVEL <= total) & (total < LEVEL + 6)][:500, 0]
        c = POOL[rng.integers(len(POOL), size=500)] * TURN[rng.integers(N, size=500)]
        g, kc, n0 = white(rng, 500), kappa * c, white(rng, 500, 11) * np.sqrt(V)
        pad = np.sqrt(B * B - inner(kc, kc))
        g -= kc * ((inner(kc, g) + pad * rng.normal(size=500) - t) / B**2)[:, None].astype(np.float32)
        z = n0 + x * ((0 if fault else g / kappa) - phi * (x.conj() * n0 / V).sum(1))[:, None] + c[:, None] * hidden
        z[:, L:] += white(rng, 500, K) * np.float32(CELL**0.5)
        z /= WIDE
        if axis is None:
            out[0] += np.einsum("mir,mjr->rij", z, z.conj())
        else:
            out[0] += (c.conj() * (axis.conj() * z).sum(1)).sum(0)
            out[1] += (abs(c)**2).sum(0)
    return out


def run(values, fault, axis, count, number):
    with Pool(4) as pool:
        done = pool.map(releases, [(*values, fault, axis, 2500, [number, j]) for j in range(count // 2500)])
    return [sum(d[0] for d in done), sum(d[1] for d in done)]


if __name__ == "__main__":
    rng = np.random.default_rng(2)
    while True:
        piece = {U: rng.integers(-4, 5, (11, N)) for U in combinations(range(5), 2)}
        share = lambda i, held=piece: sum(s / len({0, 1, 2} - set(U)) for U, s in held.items() if i not in U)
        shapes = [shape(ROW, share(i)) for i in range(3)]
        if all(s[3] for s in shapes):
            break
    public, hidden = Public(rng, sum(piece.values()).astype(float)), piece[1, 2]
    held = {U: s for U, s in piece.items() if U != (1, 2)}  # all other pieces have a corrupt holder
    values, known = (*shapes[0][:3], roots(hidden)), roots(share(0, held)) / WIDE
    rest = shapes[0][0] / WIDE
    narrow = 1 - (abs(rest)**2).sum(0) / shapes[0][1]**2
    rule = np.sqrt((narrow * (abs(rest[L:] * WIDE[L:])**2).mean(0) / (abs(rest)**2).sum(0)).mean() / TAU)
    print(f"the second part of the hidden piece has the deviation {hidden[L:].std():.2f}; the rule is {rule:.0f} over the root of n")
    for fault in (True, False):
        axis = np.linalg.eigh(run(values, fault, None, 10000, 0)[0])[1][:, :, 0].T.astype(np.complex64)
        cosine = np.median(abs((axis.conj() * rest).sum(0)) / np.linalg.norm(rest, axis=0))
        print(f"inv {'zero' if fault else 'true'}: the least axis of 10000 releases has the median cosine {cosine:.3f} with the rest")
        top = below = n = 0
        for j, count in enumerate((62500, 187500, 250000, 500000)):
            more = run(values, fault, axis, count, j + 1)
            top, below, n = top + more[0], below + more[1], n + count
            found = back((axis * ((axis.conj() * known).sum(0) + top / below) - known) * WIDE)[L:]
            fit = np.corrcoef(found.ravel(), hidden[L:].ravel())[0, 1]
            text = f"{n} more, error {(found - hidden[L:]).std():.2f}, by the rule {rule / n**0.5:.2f}" if fault else f"{n} more, correlation {fit:.2f} with the piece"
            if fault or j == 3:
                got = public.breaks(rng, sum(held.values())[L:] + found, 1.0)
            if fault and j < 3:
                print(f"        | {text} | {'forged' if got else 'no forgery'}", flush=True)
        report("event" if fault else "control", text, got, ("forged", "no forgery"))
