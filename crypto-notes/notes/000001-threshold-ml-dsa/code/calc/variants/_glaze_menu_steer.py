"""Wider steering as a lever on the rows of _glaze_menu.py.

steered(r, offsets, moves, spread=None, fixed=0) gives the row r (a Sized or a Menu) under 2^offsets offsets, 2^moves points, a filter at this spread and fixed coefficients.
Refit it with fit(r) or settle(r) of _glaze_menu.py. offsets is 14 (the rule of J), 18, 20, 22, or 24 on ML-DSA-65, and moves is 10, 12, 14 or 16.
The rates are those of _glaze_menu_steer_passes.json, which _glaze_menu_steer_measure.py made; python3 _glaze_menu_steer.py FORMAT:FILE,FILE ... writes it again.
"""
import json

from _glaze_menu import *

STORE = os.path.join(HERE, "_glaze_menu_steer_passes.json")
SHAPES = {14: (32, 1), 18: (32, 16), 20: (32, 64), 22: (64, 128), 24: (128, 256)}  # centrings and stored vectors
LOTS, CENTRED, FIRST = (0.208, 0.104, 0.052, 0.02, 0.01), (40000, 50000, 60000, 70000), (95000, 110000, 120000, 130000, 140000)
data = functools.cache(lambda: json.load(open(STORE)))


@functools.cache
def spreads(tau, fixed, count=400000):
    """Sorted values of the spread of uniform challenges with tau terms, less the fixed ones."""
    rng, out = np.random.default_rng(tau + fixed), []
    twist = np.exp(1j * np.pi * np.arange(256) / 256)
    for _ in range(count // 20000):
        at = np.argsort(rng.random((20000, 256 - fixed)), 1)[:, :tau - fixed] + fixed
        c = np.zeros((20000, 256))
        np.put_along_axis(c, at, rng.choice((-1.0, 1.0), at.shape), 1)
        out.append(np.sqrt(((np.abs(np.fft.fft(c * twist)) ** 2 - (tau - fixed)) ** 2).mean(1)))
    return np.sort(np.concatenate(out))


def share(tau, spread, fixed=0):
    """The share of challenges that hold the fixed coefficients and pass the filter."""
    x = spreads(tau, fixed)
    return np.searchsorted(x, spread, "right") / len(x) * math.prod((tau - i) / (512 - 2 * i) for i in range(fixed))


@functools.cache
def fitted(name, offsets, moves):
    d = data()[name]
    x, y = np.repeat(d["second"], 4), np.tile(CENTRED, len(d["second"]))
    first, out = np.array(d["first"][str(offsets)]) / 1e5, []
    for t in d["fail"]["%d,%d" % (offsets, moves)]:
        z = -ndtri(np.clip((255 * np.array(t) / 1e5 + first) / 256, 3e-6, 1)).ravel()
        w = 1 / (1 + 20 * np.maximum(z - 3, 0) ** 2)
        out.append(np.linalg.lstsq(joined._basis(x, y) * w[:, None], z * w, rcond=None)[0])
    q, box = np.array(d["quarters"]["%d,%d" % (offsets, moves)], float) + 0.3, d["box"][str(offsets)]
    inside = lambda s: (1 - 2 * float(ndtr(-(2 ** 19 - BETAS[name]) / s))) ** 256
    extra = max(optimize.brentq(lambda e: inside(math.hypot(s, e)) - b / 1e5, 0, 9e4) for s, b in zip(FIRST[2:], box[2:]))
    return np.array(out), np.log(q / q.mean(1, keepdims=True)), extra


def rate(r):
    _, offsets, moves, part = r.opt.rule
    c, q, extra = fitted(r.fmt.name, offsets, moves)
    z = c @ joined._basis(r.dev2, r.dev0)
    second, inside = data()[r.fmt.name]["second"], lambda s: (1 - 2 * float(ndtr(-(2 ** 19 - BETAS[r.fmt.name]) / s))) ** 256
    s = np.exp([np.interp(r.dev2, second[2:], q[2:, j]) for j in range(4)])
    return float(ndtr(np.interp(log(part), np.log(LOTS[::-1]), z[::-1]))), s / s.mean(), (inside(math.hypot(r.dev1, max(extra, 41400))), inside(r.dev1) ** (r.fmt.l - 1))


def steered(r, offsets, moves, spread=None, fixed=0):
    base = {"65": F65, "87": F87}[r.fmt.name]
    fmt = base._replace(tau=base.tau - fixed, spread=spread or base.spread)
    rule = ("wide", offsets, moves, round(share(base.tau, fmt.spread, fixed), 4))
    RATES[rule] = rate
    return lift(r, rule=rule)._replace(fmt=fmt)


if __name__ == "__main__":
    out = {}
    for word in sys.argv[1:]:
        name, files = word.split(":")
        d = out[name] = dict(second=list(range(*{"65": (25000, 39001), "87": (21000, 34001)}[name], 2000)), trials={}, fail={}, first={}, quarters={}, box={})
        runs = [np.load(f) for f in files.split(",")]
        for sizes in ((14, 18, 20, 22), (24,)):
            mine = [x for x in runs if x["fail"].shape[1] == len(sizes)]
            if mine:
                fail, score, first, box = (np.concatenate([x[k] for x in mine]) for k in ("fail", "score", "first", "box"))
                count = lambda v: np.rint(1e5 * v).astype(int).tolist()
                for j, o in enumerate(sizes):
                    d["trials"][o], d["first"][o], d["box"][o] = len(fail), count(first[:, j, 0, ::2].mean(0)), count(box[:, j].mean(0))
                    for k, m in enumerate((10, 12, 14, 16)):
                        d["fail"]["%d,%d" % (o, m)] = count(fail[:, j, k, :, ::2].mean(0))
                        order = np.array_split(np.argsort(score[:, j, k, 0]), 4)
                        d["quarters"]["%d,%d" % (o, m)] = count(np.array([fail[a, j, k, 0, ::2, 1].mean(0) for a in order]).T)
    text = json.dumps(out, separators=(",", ":"))
    open(STORE, "w").write(re.sub(r'("[0-9,a-z]+":)', r"\n\1", text) + "\n")
