"""A model of Serac (proofs/serac.md) at full size, under a stock verifier.

Run:  python3 moulin_cores_toy.py   (about three minutes)

The table, the shares modulo 2^17, the dithers, the move of u to the prime P, the kit with its cells and the window are real, and floats
stand for exact Gaussians. 2,000 pieces stand for the sets of f. The adder runs in the clear, pads are uniform terms with the true sum,
and tags, blinds and locks are left out. Part 1 signs, compares each verdict of a kit with the test of Lemma 3, and compares the simulator's
pair (w1, psi') with the real one at each release. Part 2 reads what f cheaters see of a response, under the test of Lemma 3 in floats,
with no kit, cell or D, and four controls leak. Part 3 repeats the noise of a signer, on a model of two openings and on the steps of one honest
signer (proofs/cores.md, section 3). There batches are ideal, and public constants and the terms of Top, Mask and Check, which the move does not read, are left out.
"""
import hashlib
import importlib
import sys
from math import exp, log2
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "rime"))
globals().update({k: v for k, v in vars(importlib.import_module("_mldsa")).items() if not k.startswith("_")})      # FIPS 204 on vectors
S = {"__name__": "table"}
exec((Path(__file__).resolve().parent / "moulin_cores_table.py").read_text().split('print("1. The key test')[0], S)
ps, q, G1, G2, P, mpf, mexp = SETS[65], Q, 2**19, 261888, S["P"], S["mpf"], S["mexp"]
BITS, HIDDEN, LEVEL, CAPS, GMAX, SETS_, r, b, ST = 60, 1.7, {k: 9.05 * 843 / (3 * k * q / 2**17) for k in (320, 480)}, (9125, 10212485), 1700, 2000, 11, 19, 3
MASS = S["table"](BITS)[0]
KEEP, TO = S["alias"](MASS, BITS)[:2]
LAST, NONE, TO = np.array([max(x - 1, 0) for x in KEEP], np.uint64), np.array([x == 0 for x in KEEP]), np.array(TO)
TW = np.exp(1j * np.pi * np.arange(256) / 256)
star = lambda x, s: np.rint((np.fft.ifft((np.fft.fft(x.reshape(-1, 256) * TW) * np.fft.fft(s.reshape(-1, 256) * TW).conj()).sum(0)) * TW.conj()).real).astype(np.int64)


def draw(rng, shape):
    """Five bits name a cell, BITS more keep it or take its alias, and one gives the sign."""
    j, x = rng.integers(0, 32, shape), rng.integers(0, 2**BITS - 1, shape, dtype=np.uint64, endpoint=True)
    return np.where((x <= LAST[j]) & ~NONE[j], j, TO[j]) * (1 - 2 * rng.integers(0, 2, shape))


def key(rng):
    while True:
        s = rng.integers(-4, 5, 1280); g = star(s, s)
        if g[0] <= CAPS[0] and (g[1:128]**2).sum() <= CAPS[1]: return s, g


def coin_tables(u):
    out = []
    for g in range(10):
        w = [mexp(-u * j * 16**g) for j in range(16)]
        n = [int(x / sum(w) * 2**51 + 0.5) for x in w]; n[0] += 2**51 - sum(n)
        out.append(S["alias"](n, 47)[:2])
    return out, int(mexp(-u * 2**40) * 2**47 + 0.5)


def run(T, f, k, count, seed):
    rng, h, step = np.random.default_rng(seed), max(T - f, 1), k * q / 2**17
    V1, V2, L, g = (HIDDEN * step**2 + 32 * 1183**2) / h, 1200**2 / h, 2**17 / (9 * step), 330 * 2**16 // k
    level = int(np.ceil(LEVEL[k] / L * 2**41)); tables, cap = coin_tables(mpf(2**17) / (9 * mpf(k) * q / 2**17) / 2**41)
    s1, gam = key(rng); rho = rng.bytes(32); A = expand_a(ps, rho); mv = lambda v: mat_vec(A, v % q, ZETAS)
    s2 = rng.integers(-4, 5, 1536); t = (mv(s1) + s2) % q; t1, t0 = power2round(t); pk = pk_encode(rho, t1)
    Lo, Up, M2 = (f + 1) * 2**(23 - b) - (q >> b), f + 1 + 16, 16 * 196      # the cut lies in [-Up, Lo); the margin on 16 c s2
    cen, inv16, om, n = (Lo - Up) // 32, pow(16, -1, q), (q - 1) >> r, 1536 // ST
    crt = lambda xq, x16: xq + q * ((x16 - xq) % 16)

    def core(m):
        xi = rng.integers(0, q, (f + 1, m)); bits = np.minimum(xi + xi // 1023, 2**23 - 1)
        return xi.sum(0) % q, ((((-xi) % 16) << b) + (bits >> (23 - b))).sum(0) % 2**(b + 4) >> (b - 5)

    def nonce():      # x, additive shares of k x modulo 2^17, and u modulo P through the pieces of its mask
        x = draw(rng, 1280); a = rng.integers(0, 2**17, (T, 1280)); a[-1] = (k * x - a[:-1].sum(0)) % 2**17
        m = rng.integers(0, 2**17, (SETS_, 256)); e = (star(x, s1) - m.sum(0)) % 2**17
        near = lambda v: (P >> 17) * v + (v + 2**16 >> 17)      # P v / 2^17, rounded, as P = 1 modulo 2^17
        return x, a, (near(m).sum(0) + near(e)) % P

    def kit():      # the mask modulo P, the cell of its position plus the coin, and the coin
        m = [int(v) for v in rng.integers(0, P, SETS_)]; E = 0
        for i, (keep, to) in enumerate(tables):
            j = int(rng.integers(16)); E += (j if rng.integers(2**47) < keep[j] else to[j]) << 4 * i
        if rng.integers(2**47) < cap: E = 2**40 + E % 2**29
        return sum(m) % P, (sum((v << 41) // P for v in m) + E) % 2**41 >> 35, E
    xi, top = core(1536); x, a, U = nonce()
    st = dict(att=0, blocks=0, low=0, passed=0, ok=0, wrong=0, hints=0, gap=0.0, off=0, turned=0)
    for i in range(count):
        msg = b"m%d" % i; mu = message_hash(pk, b"", msg)
        while True:
            st["att"] += 1
            y = np.rint(q * a / 2**17 + rng.normal(0, V1**.5, a.shape)).astype(np.int64).sum(0)
            yp, u = np.rint(rng.normal(0, V2**.5, (T, 1536))).astype(np.int64).sum(0), rng.integers(0, 16, (f + 1, 1536)).sum(0)
            d = rng.integers(0, q, (T, 1536)); d[-1] = (mv(y) + yp + (u - xi) * inv16 + G2 + cen - d[:-1].sum(0)) % q
            if (d == q - 1).any(): st["blocks"] += ST; xi, top = core(1536); continue
            J = ((d // om).sum(0) + T // 2 + 2 >> 2 << 2) % 2**r; e = centred(d.sum(0) - J * om); xq = (xi + 16 * J * om) % q
            w1 = (((top + (J >> 2)) >> 5) + u) % 16
            ct = hashlib.shake_256(mu + w1_encode(ps, w1)).digest(48); c = sample_in_ball(ps, ct); cc = star(c, c)
            if (cc[1:128]**2).sum() > GMAX: continue
            psi = (xq - 16 * times(c, s2)) % q; good, j = True, 0
            while good and j < ST:
                p = psi[j * n:(j + 1) * n]; good = p.min() >= Lo + M2 and p.max() < q - Up - M2; j += 1
            st["blocks"] += j; xi[:j * n], top[:j * n] = core(j * n)
            if not good: continue
            st["low"] += 1
            nu = times(c, s1); Tt = (int(c @ U) + g * int(cc @ gam)) % P
            theta = -(2 * step * (x @ nu) + nu @ nu) / (18 * step**2); assert cc @ gam == nu @ nu
            st["gap"] = max(st["gap"], abs(((Tt + P // 2) % P - P // 2) * L / P + theta))
            mask, cell, E = kit(); D = (Tt + mask) % P
            ok = (cell + (-((D << 41) + level * P) // (P << 35))) % 64 < 33      # the first admitted cell is the ceiling
            room = E * L / 2**41 - LEVEL[k] - (-(D / P + LEVEL[k] / L)) % (1 / 64) * L      # the coin less the level and the gap omega of Lemma 3
            st["off"] += ok != (room + theta >= 0) and abs(room + theta) > 2**-17; st["turned"] += ok != (room - theta >= 0)
            z = centred(y + nu); x, a, U = nonce()
            if not ok: continue
            st["passed"] += 1
            X = crt((16 * (mv(z) - times(c, t) + yp - e + G2 + cen) + u) % q, u % 16)      # the simulator reads z, y', e, u, c and t only
            st["wrong"] += int(((X // q != w1) | (X % q != psi)).sum())
            hh = decompose(ps, (mv(z) - times(c, t1 << 13)) % q)[0] != w1
            if abs(z).max() >= G1 - 196 or hh.sum() > 55: continue
            st["ok"] += stock_verify(ps, pk, b"", msg, sig_encode(ps, ct, z, hh)); st["hints"] += int(hh.sum())
            break
    want = exp(-LEVEL[k]) * (1 - exp(-L / 64)) / (L / 64)
    print("%d sign beside %d: %d of %d verify; attempts %.2f, cores %.2f, nonces %.2f | test %.3f (model %.3f), format %.3f, hints %.1f | false lifts %d in %d releases; T and theta differ by 2^%.1f nat at most; of %d verdicts %d miss the test of Lemma 3, and %d miss it with the sign of theta turned" % (
        T, f, st["ok"], count, st["att"] / count, st["blocks"] / ST / count, st["low"] / count, st["passed"] / st["low"], want, count / st["passed"], st["hints"] / count, st["wrong"], st["passed"], log2(st["gap"]), st["low"], st["off"], st["turned"]))
    return st["ok"] == count and st["wrong"] == 0 and abs(st["passed"] / st["low"] - want) < 0.06 and st["gap"] < 2**-30 and st["off"] == 0 < st["turned"]


def lone(count, k=320):
    """What twelve cheaters see of a response under the ideal test: its lean along the shift, in deviations."""
    rng, step = np.random.default_rng(8), k * q / 2**17
    L, s1 = 2**17 / (9 * step), key(rng)[0]
    pool = sorted((times(c, s1) / step for c in (sample_in_ball(ps, rng.bytes(48)) for _ in range(200)) if (star(c, c)[1:128]**2).sum() <= GMAX), key=lambda v: v @ v)
    nu = np.array([pool[-1], pool[len(pool) // 2], pool[0]]); size = np.sqrt((nu**2).sum(1))
    t = np.concatenate([draw(rng, (2000, 1280)).astype(np.float32) @ nu.T.astype(np.float32) for _ in range(count // 2000)])
    theta = -(t + size**2 / 2) / 9
    def test(th):
        E = np.minimum(rng.exponential(size=count), L / 2)
        return (E + th - LEVEL[k] - rng.random(count) * L / 64) % L < 33 * L / 64
    noise, wide = rng.normal(0, HIDDEN**.5, count), (9 + HIDDEN)**.5
    first, second = test(theta[:, 0]), test(theta[:, 1])
    lean = (t[:, 0] / size[0] + noise + size[0]) / wide
    kept = (t[:, 0] / size[0] + noise + nu[0] @ nu[1] / size[0]) / wide
    res = {"test": lean[first], "no test": lean, "a nonce kept after a pass": kept[first & second]}
    res = {n: (v.mean(), v.std() / len(v)**.5) for n, v in res.items()}
    print("lean along the shift, in deviations:", "; ".join("%s %.4f +- %.4f" % (n, *v) for n, v in res.items()))
    xs = np.arange(-31, 32); p = np.array([MASS[abs(v)] / (1 + (v != 0)) / 2.0**(BITS + 5) for v in xs])
    rate = [np.log1p((p * (np.cosh(np.outer(v, xs) / 9) - 1)).sum(1)).sum() for v in nu[::2]]
    print("ln of the pass rate over p0 for a long and a short shift (%.0f, %.0f): %.1e, %.1e, and with no term in Gamma %.2e, %.2e" % (*size[::2] * step, *(rate - size[::2]**2 / 18), *rate))
    F = lambda x: np.where(x < L / 2, 1 - np.exp(-np.clip(x, 0, L / 2)), 1 - exp(-L / 2) * (1 - np.clip((x / L - .5) * 2**12, 0, 1)))      # the coin of kit() lies below x
    admit = lambda th, level, cells=33: sum(F(edge + cells * L / 64) - F(edge) for edge in (level + (i + .5) * L / 4096 - th for i in range(64))) / 64      # over the gap to the next cell
    false, true, far = ([admit(theta[:, i], *x) for i in (0, 2)] for x in ((0,), (LEVEL[k],), (0, 48)))
    print("a verdict on a false D that moves the level to 0 passes with %.3f and %.3f +- %.4f, on the true D with %.3f and %.3f, and with no upper edge in reach with %.4f and %.4f" % (
        false[0].mean(), false[1].mean(), false[0].std() / count**.5, true[0].mean(), true[1].mean(), far[0].mean(), far[1].mean()))
    return [abs(res["test"][0]) < 3 * res["test"][1] and abs(rate[0] - size[0]**2 / 18) < 1e-12, res["no test"][0] > 4 * res["no test"][1], res["a nonce kept after a pass"][0] < -4 * res["a nonce kept after a pass"][1],
            rate[0] - rate[1] > 1e-5, false[1].mean() - false[0].mean() > 20 * false[0].std() / count**.5, abs(true[1].mean() - true[0].mean()) < 1e-4]


def repeated(chunks, each=8192):
    """A model of two attempts on one nonce and two new cores, beside f cheaters. Their low parts differ by (c' - c) s2 and the hidden parts of two cells if the noise repeats, and by a uniform value if not."""
    rng, om = np.random.default_rng(9), (q - 1) >> r
    s2, top, low = rng.integers(-4, 5, 256), np.zeros((2, 256), complex), np.zeros(256)
    def ball():
        c = np.zeros((each, 256))
        np.put_along_axis(c, np.argpartition(rng.random((each, 256), np.float32), 49)[:, :49], 1. - 2 * rng.integers(0, 2, (each, 49)), 1)
        return np.fft.fft(c * TW)
    pool = ball()
    for _ in range(chunks):
        hat = pool - pool[rng.permutation(each)]; low += (abs(hat)**2).sum(0)
        for i, noise in enumerate((rng.integers(0, om, hat.shape) - rng.integers(0, om, hat.shape), rng.integers(0, q, hat.shape) - q // 2)):
            top[i] += (hat.conj() * (hat * np.fft.fft(s2 * TW) + np.fft.fft(noise * TW))).sum(0)
    out = [int((np.rint((np.fft.ifft(x / low) * TW.conj()).real) == s2).sum()) for x in top]
    print("coefficients of s2 from %d pairs of openings, on a model: %d of 256 with repeated noise, %d with fresh noise" % (chunks * each, *out))
    return [out[0] > 250 and out[1] < 30]


class Honest:
    """The one honest signer among 13, with its weighted points of k x, s2 and a core. Each of its pads has a cheater at the other end, so a step also gives its pad."""

    def __init__(s, rng, A, a, s2, mu, fresh, k=320, f=12):
        s.rng, s.A, s.a, s.s2, s.mu, s.fresh, s.W, s.xi, s.c, s.stage = rng, A, a, s2, mu, fresh, None, None, None, None
        s.V = HIDDEN * (k * q / 2**17)**2 + 32 * 1183**2, 1200**2
        s.window = (f + 1) * 2**(23 - b) - (q >> b) + 16 * 196, q - (f + 1 + 16) - 16 * 196

    def enter(s, new):
        """A batch of one attempt on the nonce, with a new core or the carried one. Gives cells and pad, or None for a void, which drops the core."""
        if new: s.xi = s.rng.integers(0, q, 1536)
        assert s.xi is not None
        if s.fresh or s.W is None:
            y, yp = np.rint(q * s.a / 2**17 + s.rng.normal(0, s.V[0]**.5, 1280)).astype(np.int64), np.rint(s.rng.normal(0, s.V[1]**.5, 1536)).astype(np.int64)
            s.W = (mat_vec(s.A, y % q, ZETAS) + yp) % q
        u, pad = s.rng.integers(0, 16, 1536), s.rng.integers(0, q, 1536)
        d = (s.W + (u - s.xi) * pow(16, -1, q) + pad) % q
        if (d == q - 1).any():
            s.xi = None
            return None
        s.stage = 0
        return d // ((q - 1) >> r), pad

    def close(s): s.xi, s.stage = s.xi if s.stage == 0 else None, None      # here a core serves again only if no block has opened

    def top(s, w1):
        s.c = sample_in_ball(ps, hashlib.shake_256(s.mu + w1_encode(ps, w1)).digest(48))
        return (star(s.c, s.c)[1:128]**2).sum() <= GMAX or s.close()

    def low(s, reply=None):
        """The next stage, if the reported values of the last one lie in the window."""
        if s.stage is None or s.stage == ST or s.stage and not (s.window[0] <= reply.min() and reply.max() < s.window[1]): return s.close()
        at, pad = slice(s.stage * 1536 // ST, (s.stage + 1) * 1536 // ST), s.rng.integers(0, q, 1536 // ST)
        s.stage += 1
        return (s.xi[at] - 16 * (times(s.c, s.s2)[at] % q) + pad) % q, pad


def first_part(A, v):
    """s1 with A s1 = v on the first five rows, slot by slot."""
    m = np.concatenate([A[:5], np.array([ntt(x, ZETAS) for x in v.reshape(6, 256)[:5]])[:, None]], 1)
    for i in range(5):
        m[i] = m[i] * np.array([pow(int(x), -1, q) for x in m[i, i]]) % q
        for j in set(range(5)) - {i}: m[j] = (m[j] - m[j, i] * m[i]) % q
    return centred(np.concatenate([intt(x, ZETAS) for x in m[:, 5]]))


def carried(fresh, seed, n=1024, most=30, k=320):
    """Twelve cheaters carry one nonce and one core through n batches and close each attempt. If W repeats, each cell cuts the range of 16 W - xi at a new point.
    Then the core opens on false replies, which gives 16 (W - c s2) up to a short error. The last stage spends a kit and calls Check. A false Check would drop the nonce, so the coordinator
    closes the attempt in place of this reply. Gives the attempts and openings until the key shows, or None."""
    rng, om = np.random.default_rng(seed), (q - 1) >> r
    s1, rho, s2 = key(rng)[0], rng.bytes(32), rng.integers(-4, 5, 1536)
    A = expand_a(ps, rho); t = (mat_vec(A, s1 % q, ZETAS) + s2) % q
    mu = message_hash(pk_encode(rho, power2round(t)[0]), b"", b"approved")
    ours = rng.integers(0, q, 1536)      # the sum of the weighted points of s2 that the cheaters hold
    h = Honest(np.random.default_rng(seed + 1), A, (k * draw(rng, 1280) - rng.integers(0, 2**17, 1280)) % 2**17, (s2 - ours) % q, mu, fresh)
    attempts, cs, seen = 0, [], []
    while len(cs) < most:
        starts = []
        while len(starts) < n:
            got = h.enter(not starts); attempts += 1
            starts = starts + [16 * (got[0] * om - got[1]) % q] if got else []
            if len(starts) < n: h.close()
        gaps = centred(np.array(starts) - starts[0])
        mid = starts[0] + (gaps.max(0) - 15 + gaps.min(0) + 16 * (om - 1)) // 2
        while True:      # a false top whose challenge is admitted
            w1 = rng.integers(0, 16, 1536); c = sample_in_ball(ps, hashlib.shake_256(mu + w1_encode(ps, w1)).digest(48))
            if (star(c, c)[1:128]**2).sum() <= GMAX: break
        assert h.top(w1)
        parts = [h.low(np.full(1536 // ST, q // 2)) for _ in range(ST)]
        h.close()
        cs.append(np.fft.fft(c * TW)); seen.append((np.concatenate([x - pad for x, pad in parts]) + mid - 16 * (times(c, ours) % q)) % q)
        if len(cs) > 2:
            y, e = np.fft.fft(centred(np.array(seen) - seen[0]).reshape(-1, 6, 256) * TW), (np.array(cs) - np.mean(cs, 0))[:, None]
            two = np.rint((np.fft.ifft(-(e.conj() * y).sum(0) / (16 * (abs(e)**2).sum(0))) * TW.conj()).real).astype(np.int64).ravel()
            one = first_part(A, (t - two) % q)
            if abs(one).max() <= 4:
                two = centred(t - mat_vec(A, one % q, ZETAS))
                return (attempts, len(cs)) if (one == s1).all() and (two == s2).all() else None      # only this comparison reads the key
    return None


def shown():
    out = [carried(False, seed) for seed in range(20, 220, 10)], [carried(True, seed) for seed in (20, 30, 40)]
    got = np.array([x for x in out[0] if x])
    print("13 sign beside 12, one nonce, each core carried through 1,024 batches: with repeated noise s1 and s2 show in %d of 20 runs, after %d to %d attempts (median %d) and %d to %d openings; with fresh noise in %d of 3, after 30 openings" % (
        len(got), got[:, 0].min(), got[:, 0].max(), np.median(got[:, 0]), got[:, 1].min(), got[:, 1].max(), sum(map(bool, out[1]))))
    return [all(out[0]) and not any(out[1])]


results = [run(13, 12, 320, 300, 1), run(17, 8, 480, 300, 2)] + lone(600000) + repeated(128) + shown()
print("the first runs hold and the controls leak:", all(results))
sys.exit(0 if all(results) else 1)
