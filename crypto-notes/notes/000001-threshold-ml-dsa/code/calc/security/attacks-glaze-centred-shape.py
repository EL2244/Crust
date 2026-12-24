"""Glaze with a centred row: releases show the line of the rest once the nonce is shaped by other numbers than it is drawn at
(proofs/glaze-centred.md, section 5, Tables 4 and 4a; specs/glaze-centred.md, section 3).

Run: python3 attacks-glaze-centred-shape.py   (about eight minutes on four cores)
One honest signer at N = T, beside T - 1 corrupt ones. Each case runs on one key, the first from a fixed seed that passes its rows.
Real: rows, pieces, KeyCheck in integers (specs/reference), score, chain, comb and window, the integer nonce, its image modulo q,
cells and the response. Ideal: dealt coins, no proofs, honest scores of the corrupt signers, a random admissible challenge in place
of hash and steering, rounded normal values for the samplers, and a standard normal latent, drawn after its score. Floats throughout.
The coalition holds all pair keys and sees each pad open. From challenge, cells and response it forms nonce plus c times share
on all polynomials, and sums the second moments at each root. It estimates the line by column l and by the least eigenvector.
The judge gives the share of the rest, in the norm of the row's deviations, that lies off the estimated lines, and the lean: the part
of the shift c x that the mean response keeps. The share for the column leaves polynomial l out. A line at random leaves 0.95 on
ML-DSA-65, and 0.96 or 0.97 on ML-DSA-87.
Part 1 drops (B6): kappa, its inverse, phi and the divisors of w come from one row, and draw, score and window from another. The
rows marked * stand in no table. Rows 20* and 28* are rows 20 and 28 with dev0 = dev2 and another B, level and chain, and 28* has
another m0 too. Row 28** has the deviations of row 28.
Part 2: a build that misses the third variance at one place, or in w and phi.
In code/experiments/attacks-glaze the variant centred-other-row plays part 1 on the crate, on rows 17 and 112, and the variants
centred-narrow-w, -first-draw, -narrow-phi and -one-draw play the single places of part 2 on row 17. There the signers sign.
"""
import hashlib
import importlib
from _glaze_signer import COMB, LN2, N, P, Q, UNIT, Path, Pool, back, centre, gaussian, inner, log, np, ntt, roots, sys, times

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "specs" / "reference"))
spec = importlib.import_module("glaze_centred")

ROW = dict(spec.ROW)  # format, signers, dev1, dev2, dev0, B, level, chain, block, bits
ROW["20*"] = (65, 17, 125000, 26500, 26500, 1115, 4363, 19, 0, 11)
ROW["28*"] = (87, 17, 105000, 22500, 22500, 590, 2348, 14, 0, 11)
ROW["28**"] = (87, 17, 105000, 22500, 40000, 720, 2866, 15, 0, 11)
WIDTHS, BATCH = {65: (7.2, 1.475), 87: (1.0, 0.663)}, 500


class Numbers:
    def __init__(self, row):
        r = self.r = ROW[row]
        self.k, self.l, self.tau, self.spread = *spec.FM[r[0]][:3], spec.FM[r[0]][6] / 100
        each = lambda one, zero, two: np.array([one] * self.l + [zero] + [two] * (self.k - 1), float)[:, None]
        v1, v2, v0 = (top / den - 256 for top, den in spec.variances(r))
        self.wide, self.narrow, self.shown = each(v1, v0, v2), each(v1, v2, v2), each(*(r[j] / r[1]**0.5 for j in (2, 4, 3)))
        self.S = 9**6 * 6 / ((702 * r[5] + 99999) // 100000 * log(2))
        self.B, self.cell = int(self.S * r[5] / 10000) / self.S, (Q - 1) >> r[9]
        self.level, self.window = round(r[6] / 1000 / UNIT), round(3.5 / UNIT)


def deal(rows):
    """The matrix and the honest piece, which passes the check at each of these rows."""
    n, rng = Numbers(rows[0]), np.random.default_rng(7)
    words = lambda r, s: np.frombuffer(hashlib.shake_128(bytes(32) + bytes([s, r])).digest(1008), np.uint8).astype(np.int64).reshape(-1, 3)
    entry = lambda b: (v := b[:, 0] | b[:, 1] << 8 | (b[:, 2] & 127) << 16)[v < Q][:N]
    A = np.array([[entry(words(r, s)) for s in range(n.l)] for r in range(n.k)])
    while True:
        x = np.array([gaussian(rng, WIDTHS[n.r[0]][j >= n.l], N) for j in range(n.l + n.k)])
        checks = [spec.key_check(ROW[r], x.tolist()) for r in rows]
        if all(verdict == "pass" for _, verdict in checks):
            return A, x, np.array(checks[0][0], float)


def challenges(rng, n, count):
    c = np.zeros((7 * count, N))
    np.put_along_axis(c, rng.random(c.shape).argpartition(n.tau, 1)[:, :n.tau], rng.choice([-1, 1], (len(c), n.tau)), 1)
    return c[((abs(roots(c))**2 - n.tau)**2).mean(1) <= n.spread**2][:count]


def passing_scores(rng, n, count):
    """The scores of the honest signer on attempts that pass the joint test."""
    out, t = [], n.r[1]
    while sum(map(len, out)) < count:
        own, others = rng.normal(-n.B**2 / 2, n.B, 20000), rng.normal(-(t - 1) * n.B**2 / 2, n.B * (t - 1)**0.5, 20000)
        ones = rng.geometric(0.5, 20000) - 1
        total = (ones * LN2 + COMB[rng.integers(128, size=20000)] + np.rint((own + others) / UNIT).astype(np.int64)) % P
        out.append(own[(ones < n.r[7]) & (n.level <= total) & (total < n.level + n.window)])
    return np.concatenate(out)[:count]


class Signer:
    def __init__(self, tested, pool, fault):
        self.A, self.x, kappa = deal([tested, pool])
        t, self.n, self.fault, self.at = Numbers(tested), Numbers(pool), fault, roots(self.x)
        self.scoring, self.shaping = roots(kappa).real / self.n.S, roots(kappa).real / t.S
        under = 1 - (abs(self.at)**2 / (t.narrow if "phi" in fault else t.wide)).sum(0) / self.shaping**2
        self.negative, self.phi = (under < 0).sum(), 1 / self.shaping**2 / (1 + np.sqrt(np.maximum(under, 0)))
        self.divisors = t.narrow if fault in ("w", "w and phi") else t.wide

    def releases(self, rng, count):
        """Challenge, cells and response of released attempts, and the count of refusals at Score."""
        n, l = self.n, self.n.l
        c = challenges(rng, n, count)
        kc = self.scoring * roots(c)
        fits = inner(kc, kc) <= n.B**2
        c, kc = c[fits], kc[fits]
        theta, g, last = passing_scores(rng, n, len(c)), roots(rng.standard_normal(c.shape)), rng.standard_normal(len(c))
        along = inner(kc, g) + np.sqrt(n.B**2 - inner(kc, kc)) * last
        g += kc * ((-theta - n.B**2 / 2 - along) / n.B**2)[:, None]
        first = np.rint(rng.standard_normal((len(c), l + n.k, N)) * np.sqrt(n.narrow))
        n0 = first.copy()
        if self.fault != "one draw":
            n0[:, l] = np.rint(rng.standard_normal(c.shape) * np.sqrt(n.wide[l]))
        w = (self.at.conj() * roots(first if self.fault == "first draw" else n0) / self.divisors).sum(1)
        y = np.rint(n0 + back(self.at * (g / self.shaping - self.phi * w)[:, None]) + 16 * rng.standard_normal(n0.shape)).astype(np.int64)
        cells = np.minimum((times(self.A, y[:, :l]) + y[:, l:]) % Q // n.cell, (Q - 2) // n.cell)
        z = y[:, :l] + np.rint(back(self.at[:l] * roots(c)[:, None])).astype(np.int64)
        return c.astype(np.int64), cells, z % Q, (~fits).sum()


def seen(n, A, image, c, cells, z):
    """What the coalition forms from public values: t less the images of its own pieces is the image of the honest piece."""
    wider = np.concatenate([A, Q - ntt(image)[:, None]], 1)
    second = cells * n.cell + n.cell // 2 - times(wider, np.concatenate([z, c[:, None]], 1))
    return roots(np.concatenate([centre(z), centre(second)], 1).astype(float)) / n.shown


def work(seed):
    me = ME
    c, cells, z, refused = me.releases(np.random.default_rng(seed), BATCH)
    view = seen(me.n, me.A, IMAGE, c, cells, z)
    rows, shift = np.ascontiguousarray(view.transpose(2, 1, 0)), me.at / me.n.shown * roots(c)[:, None]
    return rows @ rows.conj().transpose(0, 2, 1), len(c), refused, inner(view, shift).sum(), inner(shift, shift).sum()


def off(line, true):
    return np.sqrt(1 - (abs((line.conj() * true).sum(0))**2 / (abs(line)**2).sum(0)).sum() / (abs(true)**2).sum())


def play(text, tested, pool, fault="", counts=(1500, 10000, 100000)):
    global ME, IMAGE
    me = ME = Signer(tested, pool, fault)
    l, true = me.n.l, me.at / me.n.shown
    IMAGE = (times(me.A, me.x[None, :l])[0] + me.x[l:]) % Q
    total, shares, others = [0] * 5, [], [j for j in range(len(true)) if j != l]
    for start, end in zip((0, *counts), counts):
        with Pool(4) as workers:
            for part in workers.imap(work, range(start // BATCH, end // BATCH)):
                total = [a + b for a, b in zip(total, part)]
        least = np.linalg.eigh(total[0])[1][..., 0].T
        shares.append((off(total[0][:, others, l].T, true[others]), off(least, true)))
    second, count, refused, along, size = total
    moved = np.sqrt(np.diagonal(second, 0, 1, 2).real.mean(0) / N / count) - 1
    column, least = (", ".join(f"{s:.2f}" for s in way) for way in zip(*shares))
    print(f"{text}: column {column}; eigenvector {least}; lean {along / size:+.2f} +- {size**-0.5:.2f};"
          f" deviations move by {moved.min():+.1%} to {moved.max():+.1%}; refused at Score {refused}"
          + (f"; no root at {me.negative} of 128 places, read as zero" if "phi" in fault else ""), flush=True)
    return min(shares[-1]), along / size**0.5


FEW = (1500, 10000)
print("share off the line after 1,500, 10,000 and 100,000 releases")
for tested, pool in (("20*", 20), (20, "20*"), ("28*", 28), (28, "28*")):
    assert play(f"tested at row {tested}, pool at row {pool}", tested, pool)[0] < 0.25
for row in (20, 28):
    for fault, text in (("w", "var2 on polynomial l in w"), ("first draw", "w from the first draw"), ("phi", "var2 in the Gamma behind phi"),
                        ("w and phi", "var2 in w and in the Gamma behind phi"), ("one draw", "no second draw")):
        assert play(f"row {row}, {text}", row, row, fault)[0] < 0.65
    assert play(f"control, row {row} as specified", row, row)[0] > 0.93
print("pairs of rows that one list can hold, after 1,500 and 10,000 releases")
for tested, pool in ((112, 17), (17, 112), (122, 28), (28, 122)):
    assert play(f"tested at row {tested}, pool at row {pool}", tested, pool, counts=FEW)[0] < 0.4
for row in (17, 112):
    assert play(f"control, row {row} as specified", row, row, counts=FEW)[0] > 0.93
print("equal variances and another m0, after 200,000 releases; the lean should be 1 - 4/6")
assert play("tested at row 28** (m0 = 6), pool at row 28 (m0 = 4)", "28**", 28, counts=(200000,))[1] > 4
assert abs(play("control, row 28 as specified", 28, 28, counts=(200000,))[1]) < 3
