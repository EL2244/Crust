"""The last part of glaze_finished_toy.py: the parties of the toy modulo Glaze's prime, at 17 of 25, with nonces, scores and responses for a stock ML-DSA-87 verifier.
The key is dealt on seeds for groups of four at the widths (0.7, 0.45). B and the level are fitted to narrower nonces, since there is no centred row."""
from itertools import combinations
from math import lcm, log, sqrt

from _few import rime
from _glaze_finished_toy import *
from _glaze_joined import COMBS, UNIT
from _glaze_joined import P as BIG
from _group_keys import BITS, GRID, KEYS
from glaze_finished_toy import World

_steer, _mldsa = rime("_steer"), rime("_mldsa")
Q, ZETAS, TWIST = _mldsa.Q, _mldsa.ZETAS, np.exp(1j * np.pi * np.arange(256) / 256)
fft, ifft = (lambda x: np.fft.fft(x * TWIST.conj())), (lambda x: (np.fft.ifft(x) * TWIST).real)
PS, RHO, KEY, DEV, LN2 = _mldsa.SETS[87], np.repeat([0.7, 0.45], [1792, 2048]), KEYS[17, 25, 4], (100000, 19000), 3 * 2 ** 37
_steer.FILTER.update({87: 1507})
draw = lambda *a: np.random.default_rng(list(flow(32, *a)))


class Real(Forms):
    p, n, t, chain = BIG, 25, 17, 12

    def __init__(n, seed):
        super().__init__(seed)
        n.rows, n.salt = {"big": (21, 1, "coin"), "least": (17, 1, "coin")}, n.rng.bytes(32)
        n.level(2.0)
        step = KEY.m * 2 ** GRID
        n.secret_key = sum((n.copy((i,), (i,)) + np.rint(n.rng.standard_normal(3840) * step * sqrt(8)).astype(np.int64) + step // 2) // step for i in range(25))
        coef = [n.secret_key[:1792] % Q] + [n.rng.integers(0, Q, 1792) for _ in range(16)]
        n.share = [sum(c * pow(i + 1, e, Q) % Q for e, c in enumerate(coef)) % Q for i in range(25)]
        rho = n.rng.bytes(32)
        n.a = _mldsa.expand_a(PS, rho)
        n.t1, t0 = _mldsa.power2round((_mldsa.mat_vec(n.a, n.secret_key[:1792], ZETAS) + n.secret_key[1792:]) % Q)
        n.pk, n.steer = _mldsa.pk_encode(rho, n.t1), _steer.Key(PS, n.a, t0, DEV[1], flips=6)

    def level(n, x): n.low, n.width, n.far = round(x / UNIT), round(3.5 / UNIT), round((2.0 + 1.75) / UNIT) + BIG // 2
    def new(n, v, hidden=True): return v % n.p
    def stream(n, key, count, *label): return draw(key, label).integers(0, BIG, count).astype(object)
    def show(n, x): return x
    def fits(n, x, j, b, k, score): return score == n.said[j, x["entries"][x["r"]["set"].index(j)]["com"], b, k]

    def coin(n):
        k = next((i for i in range(n.chain) if n.rng.integers(2) == 0), None)
        return (n.far if k is None else k * LN2) + COMBS[128][n.rng.integers(128)]

    def copy(n, z, x): return np.rint(draw("copy", n.salt, z, x).standard_normal(3840) * RHO * sqrt(KEY.alpha[len(z)]) * 2 ** GRID).astype(np.int64)

    def rest(n, i, s):
        d, over = lcm(*range(1, 10)), lcm(*KEY.kappa.values())
        total, unit = sum(int(w * 2 ** BITS * d * over) * n.copy(z, x) for (z, x), w in KEY.rest(i, tuple(s), KEY.weights(len(s))).items()), 2 ** (BITS + GRID) * over
        return ((total + unit // 2) // unit) / d


class Holder(Signer):
    def nonces(s, x, b):
        """Commit: four latents and nonces for the block, and their cells."""
        n, size = s.net, len(x["r"]["set"])
        var = np.repeat([DEV[0] ** 2 / size - 256, DEV[1] ** 2 / size - 4092 ** 2 / 12 - 256], [7, 8])[:, None]
        if "x" not in x:
            x["x"] = fft(n.rest(s.i, x["r"]["set"]).reshape(15, 256))
            gamma = (abs(x["x"]) ** 2 / var).sum(0)
            x["kappa"] = np.sqrt(gamma / 0.9)
            x["phi"] = (1 - np.sqrt(1 - gamma / x["kappa"] ** 2)) / gamma
            assert 60 * (x["kappa"] ** 2).mean() + 54.9 * (x["kappa"] ** 2).std() <= n.big_b[size] ** 2
        y = x["blocks"][b]
        y["g"], n0 = n.rng.standard_normal((4, 257)), n.rng.standard_normal((4, 15, 256)) * np.sqrt(var)
        pull = fft(y["g"][:, :256]) / x["kappa"] - x["phi"] * (x["x"].conj() * fft(n0) / var).sum(1)
        y["y"] = np.rint(n0 + ifft(x["x"] * pull[:, None]) + 16 * n.rng.standard_normal(n0.shape)).astype(np.int64).reshape(4, -1)
        return [(_mldsa.mat_vec(n.a, u[:1792], ZETAS) + u[1792:]) % Q // 4092 for u in y["y"]]

    def theta(s, x, b, k, challenges):
        n, y = s.net, x["blocks"][b]
        big, kc = n.big_b[len(x["r"]["set"])], ifft(x["kappa"] * fft(challenges[k]))
        y.setdefault("c", {})[k] = challenges[k]
        score = round((-(kc @ y["g"][k, :256] + sqrt(big ** 2 - kc @ kc) * y["g"][k, 256]) - big ** 2 / 2) / UNIT) % BIG
        n.said[s.i, x["entry"]["com"], b, k] = score
        return score

    def respond(s, x, b, k, label):
        members, y = x["r"]["set"], x["blocks"][b]
        share = lagrange(Q, [j + 1 for j in members], 0, s.i + 1) * s.net.share[s.i] % Q
        mask = sum((1 if j > s.i else -1) * draw("mask", s.key[j], label).integers(0, Q, 1792) for j in members if j != s.i)
        return (y["y"][k, :1792] + _mldsa.times(y["c"][k], share) + mask) % Q


def stock(check):
    print("Signatures at 17 of 25, on one pool of 25 makers for each form")
    n = Real(5)
    n.said, n.big_b, w = {}, {21: 0.047, 17: 0.085}, World(n, (), Holder)
    for form, row, size, level, sets in (("plain", "big", 21, 1.6, 4), ("voted", "least", 17, 2.0, 2)):
        w.pool(form, (row,), quartets=40)
        n.level(level)
        free, count = iter(range(40)), dict(blocks=0, calls=0, signed=0, verified=0, forged=0, short=0)
        for _ in range(sets):
            members, message = sorted(n.rng.choice(25, size, replace=False).tolist()), n.rng.bytes(16)
            voters = members + [i for i in range(25) if i not in members][:max(0, 21 - size)]
            r = w.ask(row, members, [[g] for g in range(40)])
            head, picks, sig = w.listed(r), {}, None

            def challenges(r, nm, b):
                cells = sum(np.array(w.ps[i].nonces(w.ps[i].lists[nm], b)) for i in members)
                picks[b] = [_steer.steer(n.steer, _mldsa.message_hash(n.pk, b"", message), (x * 4092 + size * 2046) % Q) for x in cells]
                return [x[3] for x in picks[b]]
            w.challenges = challenges
            while not sig:
                b = next(free)
                count["blocks"] += 1
                if w.block(r, head, b, "any", votes=w.votes(r, b, voters) if form == "voted" else None, message=message):
                    offset, w1, ctilde, c = picks[b][w.k]
                    make = lambda z: _steer.combine(PS, n.a, n.t1, w1, ctilde, c, (offset + sum(z)) % Q)
                    count["calls"] += 1
                    count["short"] += bool(make(w.answers[1:]))
                    sig = make(w.answers)
            count["signed"] += 1
            count["verified"] += _mldsa.stock_verify(PS, n.pk, b"", message, sig)
            count["forged"] += _mldsa.stock_verify(PS, n.pk, b"", message + b"x", sig)
        check("%s form, %d random sets of %d: %s; refusals %d" % (form, sets, size, count, len(n.refused)), count["verified"] == sets and count["forged"] == count["short"] == 0 and not n.refused)
