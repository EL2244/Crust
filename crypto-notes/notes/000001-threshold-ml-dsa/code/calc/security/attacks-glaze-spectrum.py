"""Glaze at 8 of 8: two leaks of the length of kappa c, which is a linear form in the values of kappa^2 at the roots.

Run: python3 attacks-glaze-spectrum.py   (about two minutes on four cores)
Keys, kappa and challenges are those of _glaze_signer.py. Neither play needs a release. The values of c c* at the roots add up to
a constant, so a play finds kappa^2 up to a shift and a factor, and the judge prints the correlation over the 128 roots.
Part 1 (proofs/resets-glaze-requests.md, rule R7). The score holds the root of b^2 - |kappa c|^2, which the reference code forms
with 80 bits after the point. A build finds it by Newton's steps in integers from the start b, until a step no longer lowers the
value, and the count of steps shows. Whether it takes two values depends on the key and on the bits that the build keeps, so 24
keys run at three precisions. Logistic regression on the counts gives the form. At 64 bits the count hardly moves.
Control: a fixed count of steps.
Part 2 (ideas/test-hidden/glaze.md, the pad). The score has no pad, so its deviation is |kappa c|, and the sum v stays hidden. The seven
cheaters list false scores in attempts that are never called, so that the lower edge of the window lies about one deviation
under the honest mean, where the deviation is B or, with no pad, about 0.84 B on this row. They see which attempts pass. Least squares on these verdicts gives the form. The latent is a standard normal vector,
so each attempt draws its product with kappa c as one normal value. Control: the padded score. A further line has too few verdicts.
"""
from scipy import optimize
from _glaze_signer import *

FORMS = abs(LIST_AT)**2 - TAU
fits = lambda found, key: np.corrcoef(found, roots(key.kappa).real**2)[0, 1] if found.any() else 0.0
lengths = lambda key: (np.rint(back(roots(key.kappa) * LIST_AT))**2).sum(1).astype(np.int64)


def steps(room, start, bits, fixed):
    x, n, room = start << bits, 1, room << 2 * bits
    while (y := (x + room // x) // 2) < x or n < fixed:
        x, n = min(x, y), n + 1
    assert x * x <= room < (x + 1)**2
    return n


def logistic(forms, more):
    """The form that parts the two counts, under a weak normal prior."""
    if more.all() or not more.any():
        return np.zeros(128)
    x, y = np.concatenate([forms / 44, np.ones((len(forms), 1))], 1), np.where(more, 1.0, -1.0)
    cost = lambda w: (np.logaddexp(0, -y * (x @ w)).sum() + 0.005 * w @ w, 0.01 * w - x.T @ (y * special.expit(-y * (x @ w))))
    return optimize.minimize(cost, np.zeros(129), jac=True, method="L-BFGS-B").x[:128]


def newton(seed):
    """The correlations from 2,000 and 8,000 counts at each precision, and with fixed steps."""
    key, out = Key(seed), []
    for bits, fixed in ((64, 0), (80, 0), (96, 0), (96, 12)):
        count = np.array([steps(key.num.b**2 - int(x), key.num.b, bits, fixed) for x in lengths(key)[:8000]])
        out.append([fits(logistic(FORMS[:n], count[:n] > count.min()), key) for n in (2000, 8000)])
    return out


with Pool(4) as pool:
    found = np.array(pool.map(newton, range(24)))
for text, x in zip(("64 bits", "80 bits", "96 bits", "fixed steps"), found.transpose(1, 2, 0)):
    line = f"{text}: keys of 24 with a correlation over 0.9 from 2000 counts {(x[0] > 0.9).sum()}, from 8000 counts {(x[1] > 0.9).sum()}; largest {abs(x).max():.2f}"
    if text == "64 bits":
        print(" " * 10 + line)
    elif text == "fixed steps":
        report("control", line, abs(x).max() > 0.3, ("shows", "nothing shows"))
    else:
        report("event", line, (x[0] > 0.9).any(), ("shows on some keys", "does not show"))


@numba.njit
def _verdicts(seed, count, deviation, edge, chain):
    np.random.seed(seed)
    passed, tried = np.zeros(len(deviation)), np.zeros(len(deviation))
    for _ in range(count):
        i, ones = np.random.randint(len(deviation)), np.random.geometric(0.5) - 1
        v = deviation[i] * (np.random.standard_normal() - deviation[i] / 2) + (ones * LN2 + COMB[np.random.randint(128)]) * UNIT
        tried[i] += 1
        passed[i] += ones < chain and edge <= v < edge + 3.5
    return passed, tried


KEY = Key(5)
BARE = np.sqrt(lengths(KEY)) / KEY.num.S


def verdicts(part):
    seed, count, padded = part
    deviation = np.full(len(BARE), KEY.num.B) if padded else BARE
    return _verdicts(seed, count, deviation, -(KEY.num.B if padded else 0.84 * KEY.num.B), KEY.num.chain)


for kind, bits, padded in (("control", 24, False), ("event", 28, False), ("event", 30, False), ("control", 30, True)):
    passed, tried = summed(verdicts, [(s, 2**bits // 16, padded) for s in range(16)])
    rate = passed / tried
    found = -np.linalg.lstsq(FORMS * np.sqrt(tried)[:, None], (rate - rate.mean()) * np.sqrt(tried), rcond=1e-6)[0]
    mean, spread = BARE.mean(), (BARE**2).std()
    signal = 2**bits * (np.exp(-0.5) / (8 * np.pi)**0.5 / mean * spread)**2 / rate.mean() / (1 - rate.mean()) / 127
    text = f"{'the padded score' if padded else 'no pad'}{', too few' * (bits < 28)}, 2^{bits} verdicts, {rate.mean():.4f} pass: correlation {fits(found, KEY):.2f}"
    report(kind, text + ("" if padded else f", {(signal / (1 + signal))**0.5:.2f} by the rule"), fits(found, KEY) > 0.7, ("over 0.7", "under 0.7"))
