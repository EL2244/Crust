"""Keys, nonces, scores and signatures at full size for glaze_sized_inputs.py, in floating point, under the seed 01 ... 01 of the matrix."""
from itertools import combinations
from math import lcm, log

import _glaze_key_rows as keys
from _sized_steer import ML, Q, RHO, Rule, admissible
from _sized_world import H, flow, np, num
from _counted_world import ST

P1, UNIT, STEP = 2**20 - 3, 2**12, 2**21 * log(2) / (3 * 2**37)
TWIST = np.exp(1j * np.pi * np.arange(256) / 256)
fft, ifft = (lambda x: np.fft.fft(x * TWIST.conj())), (lambda x: (np.fft.ifft(x) * TWIST).real)
SPREAD, SMOOTH = {65: 44.76, 87: 54.9}, {65: 1183, 87: 941}


class Real:
    def __init__(a, net, r, sets):
        a.net, a.r, a.sets, a.ps, a.taken, a.picks, a.deals = net, r, sets, ML.SETS[r["fmt"]], [], {}, 0
        a.size, a.n1, T = a.ps.n2, a.ps.n1, r["size"]
        cut = 4092**2 / 12 + 256
        a.var = np.repeat([r["dev"][0]**2 / T - 256, r["dev"][2]**2 / T - cut, r["dev"][1]**2 / T - cut], [a.ps.l, 1, a.ps.k - 1])[:, None]
        a.omega, a.t = max(1200**2 / a.var[-1, 0], 32 * SMOOTH[r["fmt"]]**2 / a.var[0, 0]), STEP * r["m1"]
        a.rho, a.const = np.repeat(r["rho"], [a.n1, a.size]), 128.5 * log(1 + a.t) - r["B"]**2 / (2 * (1 + a.t))

    def rng(a, *x): return np.random.default_rng(num(*x))

    def draw(a, rng, count, v):
        out = []
        for rho, n in zip(a.r["rho"], (a.n1, a.size)):
            k = np.arange(-int(14 * rho * v**.5) - 2, int(14 * rho * v**.5) + 3)
            p = np.exp(-k * k / (2 * v * rho * rho))
            out.append(rng.choice(k, (count, n), p=p / p.sum()))
        return np.concatenate(out, 1)

    def deal(a, rng):
        """The key and, for each listed set and member, the share times the scale and the rest."""
        t, n = a.r["T"], a.r["N"]
        scale, out = lcm(*range(1, n - t + 2)), {}
        if t == n:
            x = a.draw(rng, n, 1)
            return x.sum(0), 1, {(i, a.sets[0]): (x[i], x[i] * 1.0) for i in range(n)}
        alpha, noise = keys.read(keys.ROWS[t, n])
        if keys.recentred(t, n):      # a stand-in: rests at the variance of the row, and a key as wide as the dealer's noise
            key, v = a.draw(rng, 1, 100)[0], keys.rest(t, n, alpha, noise, signers=t)
            for S in a.sets:
                x = np.rint(scale * v**.5 * a.rho * rng.standard_normal((t, len(a.rho)))).astype(np.int64)
                known = np.rint(scale * 3 * a.rho * rng.standard_normal(x.shape)).astype(np.int64)
                known[0] += scale * key - (x + known).sum(0)
                out.update({(i, S): (u + k, u / scale) for i, u, k in zip(S, x, known)})
            return key, scale, out
        us, (_, kinds, w) = [set(u) for u in combinations(range(n), t - 1)], keys.fit(t, n, alpha, noise)
        pieces = a.draw(rng, len(us), float(alpha))
        groups = [[set(x) for x in combinations(range(n), g)] for g in range(1, len(noise) + 1)]
        seen = [np.array([[not u & x for u in us] for x in gs]) @ pieces + a.draw(rng, len(gs), float(v)) for gs, v in zip(groups, noise)]
        for S in a.sets:
            share = np.array([[scale // len(set(S) - u) if i not in u else 0 for u in us] for i in S]) @ pieces
            cut = sum(np.array([[w[kinds.index((len(x), len(x & set(S)) - 1))] if i in x else 0 for x in gs] for i in S]) @ e for gs, e in zip(groups, seen))
            out.update({(i, S): (u, (u - np.rint(v * scale)) / scale) for i, u, v in zip(S, share, cut)})
        return pieces.sum(0), scale, out

    def check(a, rest):
        x = fft(rest.reshape(-1, 256))
        gamma = (abs(x)**2 / a.var).sum(0)
        kappa = np.sqrt((1 + a.t) * gamma / (1 - a.omega))
        bound = lambda v: a.ps.tau * v.mean() + SPREAD[a.ps.name] * v.std()
        return (x, gamma, kappa) if bound(kappa**2) <= a.r["B"]**2 and (1 + a.t) * bound(gamma) <= a.r["B"]**2 - a.r["D0"]**2 else None

    def make(a, seed, rows):
        while True:
            a.deals += 1
            key, scale, out = a.deal(a.rng("deal", seed, a.deals))
            out = {at: (a.check(rest), share[:a.n1] % P1 * pow(scale, -1, P1) % P1) for at, (share, rest) in out.items()}
            if all(x[0] for x in out.values()):
                break
        t1, t0 = ML.power2round((ML.mat_vec(ML.expand_a(a.ps, RHO), key[:a.n1] % Q, ML.ZETAS) + key[a.n1:]) % Q)
        a.t1, a.rule, a.out = t1, Rule(a.ps, t0, a.r["dev"][1], a.r["size"]), out
        return ML.pk_encode(RHO, t1), list(range(a.r["N"]))

    def tested(a, pub, body, i, S, r): return a.out[i, tuple(S)]
    def coin(a, x): return int(-UNIT * log((x % 2**53 + 1) / 2**53))
    def latent(a, at): return a.rng("latent", at).standard_normal(257)
    def fit(a, r, ct): return len(ct) == a.ps.ctilde and admissible(a.ps, ML.sample_in_ball(a.ps, ct))
    def digest(a, pub, msg): return ML.message_hash(pub, b"", msg)

    def score(a, kappa, at, ct):
        g, k = a.latent(at), ifft(kappa[2] * fft(ML.sample_in_ball(a.ps, ct)))
        return int(np.rint(UNIT * (a.const - k @ g[:256] - np.sqrt(a.r["B"]**2 - k @ k) * g[256] - a.t / 2 * g @ g)))

    def nonce(a, pub, kappa, at, coins, honest):
        (x, gamma, kappa), r = kappa, a.rng("nonce", coins)
        n0 = r.standard_normal(x.shape) * np.sqrt(a.var)
        pull = (1 + a.t) * fft(a.latent(at)[:256]) / kappa - (1 - np.sqrt(a.omega)) / gamma * (x.conj() * fft(n0) / a.var).sum(0)
        y = np.rint(n0 + ifft(x * pull) + 16 * r.standard_normal(n0.shape)).astype(np.int64).ravel()
        return y[:a.n1], (ML.mat_vec(a.rule.ahat, y[:a.n1] % Q, ML.ZETAS) + y[a.n1:]) % Q // 4092 % 2048

    def steer(a, pub, r, mu, x):
        at = H("pick", mu, x)      # the rule is a function of public values, so one run of it serves all parties of the toy
        if at not in a.picks:
            a.picks[at] = a.rule.steer(mu, x)
        return a.picks[at]

    def pad(a, key, label): return a.rng("mask", key, label).integers(0, P1, a.n1)
    def respond(a, y, ct, share, masks): return (y + ML.times(ML.sample_in_ball(a.ps, ct), share) + masks) % P1

    def combine(a, pub, r, pick, z, msg):
        _, ct, shift, w1 = pick
        z = (sum(z) + shift + P1 // 2) % P1 - P1 // 2
        sig = ST.combine(a.ps, a.rule.ahat, a.t1, w1, ct, ML.sample_in_ball(a.ps, ct), z % Q)
        if sig:
            a.taken.append(ML.stock_verify(a.ps, pub, b"", msg, sig) and not ML.stock_verify(a.ps, pub, b"", msg + b"x", sig))
        return bool(sig)
