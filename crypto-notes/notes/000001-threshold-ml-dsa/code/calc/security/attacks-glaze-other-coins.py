"""Glaze: the lack of an attempt on coins of another row (specs/glaze.md, section 11; proofs/glaze.md, the lack before Lemma 5).

Run: python3 attacks-glaze-other-coins.py
Coins with a chain of n bits lack the terms K >= n of the exponential. The part of the lack that follows is the mass of these terms,
plus the honest scores and the least scores that the cheaters can prove, below Lambda + W. The script forms this mass for signers at
8 of 12, on their own chain, on that of 8 of 8 and on the one between, as an inversion integral through the saddle point, with the
functions of variants/glaze_z.py. Beside it stand the bound delta' that the proof takes for it, and the part from the terms K < 0,
which no chain moves. These are losses in the bound and no play. The value far, which also differs between rows, is left out.
Checks: a tilted convolution on a grid, and for normal scores alone the closed sum of normal tails.
code/experiments/attacks-glaze/variants/loads-coins.toml shows that such coins sign when (V1) does not test chain and far, and
attacks-glaze-bent-tests.py takes the key at a chain of 4.
"""
from pathlib import Path
import sys

EXPLORE = Path(__file__).resolve().parent.parent / "variants"
sys.path.insert(0, str(EXPLORE))
source, __file__ = (EXPLORE / "glaze_z.py").read_text(), str(EXPLORE / "glaze_z.py")
exec(source[:source.index("c_sup, gap, rho = comb_constants()")])
ROW = {r[:2]: r for r in rows()}
B, LEVEL, CHAINS = b_on_scale(ROW[8, 12][4]), ROW[8, 12][5] / 100, range(ROW[8, 8][6], ROW[8, 12][6] + 1)


def integral(n, h):
    """log2 of the mass, for h honest signers among eight, and the saddle point."""
    v = h * (B * B + R1 * R1)
    scores = lambda s: s * v / 2 + s * s * v / 2 + (8 - h) * (s * (MARGIN + B * B / 2) + np.log(mgf_y(s, B, LOW, HIGH, BETA)))
    terms = lambda s: np.log(np.exp(-np.outer(s, EPS)).mean(axis=1) / 2 / (1 - np.exp(-(1 + s) * LN2))) - n * (1 + s) * LN2
    whole = lambda s: scores(s) + s * (LEVEL + W) + terms(s) - np.log(s)
    grid = np.linspace(1, 60, 119).astype(complex)
    start, least = float(grid[np.argmin(whole(grid).real)].real), whole(grid).real.min()
    w = np.linspace(0, 14 / (B * math.sqrt(8)), 561)
    f = np.exp(whole(start + 1j * w) - least).real
    return (math.log((f.sum() - f[0] / 2 - f[-1] / 2) * (w[1] - w[0]) / math.pi) + least) / LN2, start


def summed(n, h, least, weights):
    """The same as a sum over the points of E and the given values of the cheaters' least total, with logarithms of their masses."""
    v = h * (B * B + R1 * R1)
    each = [logsumexp(weights + log_ndtr((LEVEL + W - k * LN2 - e - least + v / 2) / math.sqrt(v))) - (k + 8) * LN2
            for k in range(n, n + 4) for e in EPS]
    return logsumexp(each) / LN2


def convolved(n, h, tilt, step=2e-4):
    """One cheater lowers its score by the radius times beta B u, at the upper end of its shell if u > 0 and at the lower end if not."""
    x = np.arange(-3, 3, step)
    ends = np.where(x > 0, HIGH[:, None], LOW[:, None]) * BETA * B
    density = (CHANCE[:, None] * np.exp(LOG_CU + 127 * np.log(np.maximum(1 - (x / ends) ** 2, 1e-300))) / ends).sum(0)
    tilted = density * np.exp(tilt * x) * step
    f = np.fft.irfft(np.fft.rfft(tilted / tilted.sum(), 2 ** 19) ** (8 - h))
    y = (8 - h) * x[0] + step * np.arange(len(f))
    keep = np.flatnonzero(f > 1e-12 * f.max())[::5]
    return summed(n, h, -y[keep] - (8 - h) * (MARGIN + B * B / 2), np.log(5 * f[keep]) + (8 - h) * math.log(tilted.sum()) - tilt * y[keep])


low, moments, ok = math.log2(e_delta(B, LEVEL, 8, 1)[0]), log_mgf_real(GRID, B), True
print("8 of 12, one honest signer: from the terms K < 0, 2^%.1f an attempt" % low)
for n in CHAINS:
    (one, saddle_point), five = integral(n, 1), integral(n, 5)[0]
    check = convolved(n, 1, saddle_point)
    ok = ok and abs(check - one) < 0.02
    print("chain %d: from the terms K >= n, 2^%.1f at one honest signer (convolution 2^%.1f, bound 2^%.1f) and 2^%.1f at five; both parts at one, over 2^72 attempts, 2^%.1f"
          % (n, one, check, far_tails(B, LEVEL, n, 8, 1, moments)[0] / LN2, five, 72 + math.log2(2 ** one + 2 ** low)))
normal, closed = integral(CHAINS[0], 8)[0], summed(CHAINS[0], 8, np.zeros(1), np.zeros(1))
ok = ok and abs(normal - closed) < 0.02
print("eight normal scores on chain %d: integral 2^%.2f, closed sum 2^%.2f" % (CHAINS[0], normal, closed))
print("checks hold") if ok else sys.exit("A CHECK FAILS")
