"""Design of specs/glaze-pooled-pick.md in floating point on spectra, the integer program beside it, and splitting, for pick_keys_check.py."""
import importlib
import inspect
import sys
from pathlib import Path
from types import SimpleNamespace

from _pick_keys_tail import *

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "specs" / "reference"))
REF = importlib.import_module("glaze_pooled")
COS, TWIST = np.cos(np.pi * np.outer(2 * np.arange(128) + 1, np.arange(128)) / 256), np.exp(1j * np.pi * np.arange(256) / 256)
CAUSES = ("mean", "spread", "top", "floor", "sizes", "least")


def ratios(row, mean, tau):
    """For rows of 128 targets, one ratio for each test. A test fails if its ratio passes 1."""
    dev, top = row.caps; t = np.maximum(tau, row.floor(mean) - 1); goal = 128 * (mean - 82.); s = np.sort(t, 1)
    fill = (goal - (s.sum(1)[:, None] - np.cumsum(s, 1))) / np.arange(1, 129)      # the level is the least of these, one for each count of raised values
    f = np.maximum(t, fill.min(1)[:, None]); g = np.rint(f @ COS[:, 1:] / 128); made = mean + 2 * g @ COS[:, 1:].T
    k = np.rint(np.sqrt(np.maximum(made, 0) * 2. ** 29) @ COS / 128); unit = sqrt(mean * 2. ** 29)
    return np.stack([t.sum(1) / goal, np.sqrt(2 * (g * g).sum(1) / (round(dev * dev * 400) * mean ** 2 // 400)), made.max(1) / (top * mean), 0.03 * mean / np.maximum(made.min(1), 1e-9),
                     (2 * abs(k).sum(1) - k[:, 0]) / (5 * unit), 0.9 * unit / k[:, 0]], 1)


def whole(row, mean, rest, scale):
    """The verdict of the integer program on a scaled rest, with the caps of the row."""
    text, names = inspect.getsource(REF.design), dict(vars(REF))
    if row.caps != (0.4, 5.4):
        text = text.replace("4 * M0**2 // 25", "%d * M0**2 // 400" % round(row.caps[0] ** 2 * 400)).replace("54 * M0", "%d * M0" % round(10 * row.caps[1])).replace("54 * m ", "%d * m " % round(10 * row.caps[1]))
    exec(text, names)
    r = SimpleNamespace(T=row.T, dev1=row.dev[0], dev2=row.dev[1], l=row.shape[0], reserve=row.reserve, mean=mean)
    return abs(rest).max() < 2 ** 21 and all(names["design"](r, rest, scale)[2:])


def targets(row, rest, scale):
    """The targets at the roots, in the order of the specification, of scaled rests with l + k polynomials each."""
    x = np.fft.ifft(rest * TWIST, axis=-1)[..., :128] * 256 / scale
    return (abs(x) ** 2 * np.repeat(row.unit / 256, row.shape)[:, None]).sum(-2)


def vector(row, parts, scale, rng):
    """A scaled rest whose three parts have about these targets, in random directions."""
    out = []
    for n, u, p in zip(row.shape, row.unit, parts):
        z = rng.standard_normal((n, 128)) + 1j * rng.standard_normal((n, 128)); z *= np.sqrt(p * 256 / u / (abs(z) ** 2).sum(0))
        out.append((np.fft.fft(np.concatenate([z, z[:, ::-1].conj()], 1), axis=1) / 256 / TWIST).real)
    return np.rint(np.vstack(out) * scale).astype(np.int64)


def split(row, score, goal, stop, seed, count=1500, sweeps=10):
    """log2 of the chance that score(targets) passes goal, by levels of one tenth, or -stop if it lies under; and the last sample, by parts."""
    rng, sh, w = np.random.default_rng(seed), np.array(row.shape, float)[:, None, None], (row.unit * row.var)[:, None, None]
    g = rng.standard_gamma(sh, (3, count, 128)); v = score((w * g).sum(0)); bits, step = 0., 0.5
    while bits < stop:
        level = np.quantile(v, 0.9)
        if level >= goal:
            return log2((v > goal).mean()) - bits, w * g, v
        pick = rng.choice(np.flatnonzero(v > level), count); g, v, bits = g[:, pick], v[pick], bits + log2(10)
        for _ in range(sweeps):
            along = np.sqrt(2 * (1 - step * step) * g) + step * rng.standard_normal(g.shape)
            new = along * along / 2 + step * step * rng.standard_gamma(sh - 0.5, g.shape); t = score((w * new).sum(0)); keep = t > level
            g[:, keep], v[keep] = new[:, keep], t[keep]; step = min(0.9, step * np.exp(keep.mean() - 0.4))
    return -stop, w * g, v
