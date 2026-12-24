#!/usr/bin/env python3
"""Checks of the rows of Rime on a ramp that code/rime-wider runs (proofs/rime-wider.md, sections 5.7, 5.8 and 7): the
hidden sum's variance for every corrupt set, the rate of failed key checks, the sampler and its term Lambda_s, and the
bytes of key generation.

Run: python3 rime_wider_checks.py   (about five minutes)

The rows are read from code/rime-wider/src/params.rs. Variances of pieces and noises count squared steps of 2^-10.

1. The hidden sum. With all holder sets its variance is Lemma 3's formula, in exact fractions. For the family, a walk
   over all corrupt sets counts the hidden pieces H and, for each honest pair, the hidden pieces that both hold. By the
   Cauchy-Schwarz inequality 1^T Theta^-1 1 >= H^2 / 1^T Theta 1, and where this bound is under 1.002 the variance is
   computed from the matrix. Control: at the variances before the factor 1.011 the least variance is under 1.
2. The key check. A rest has independent Gaussian coefficients, of variance r1 in the first part and r2 in the second.
   At the 128 pairs of conjugate roots of X^256 + 1 the weighed sum a of r r* takes independent values
   s = 256 (r1 G5 + 32 r2 G6), for gamma variables G5 and G6 of shapes 5 and 6, and the check reads
   49 a_0 + 2 sqrt(1250 (a_1^2 + .. + a_127^2)) = 49 mean(s) + 50 deviation(s). It fails above 32 B^2 (V - V0). The
   chance is found by importance sampling while all s lie within 12 deviations, plus a Chernoff bound on the rest, on a
   grid of levels, and the union bound over all N C(N - 1, T - 1) rests bounds the chance that key generation fails. In
   the family the rests differ, and sums over subsets give the variance of each. Controls: those sums against direct
   counts, and plain sampling of whole rests in the ring, which agrees with the model and not with it at 1% more variance.
3. Sample at each variance of the rows, against the bound 2^-92.43, and Lambda_s at 2^64 sessions.
4. The bytes that a party sends in key generation, from the lengths of its eight signed messages.
"""
import hashlib
import importlib
import re
import sys
from fractions import Fraction
from math import comb, log, log10, sqrt
from multiprocessing import Pool
from pathlib import Path

import numba
import numpy as np
from scipy import interpolate, optimize, stats

from _rime_wider_groups import rows as group_rows

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "rime"))
divergence = importlib.import_module("_divergence").divergence

HARD = (Fraction(704, 100) ** 2 * 2**20, Fraction(1403, 1000) ** 2 * 2**20)  # a hard key's variances, in squared steps
V0 = 2 * 1183**2


def rows():
    text = (HERE.parents[1] / "rime-wider" / "src" / "params.rs").read_text()
    body = text[text.index("const RAMP:"):]
    body = body[body.index("= [") + 3:body.index("\n];")]
    out = []
    for r in re.findall(r"\[([^\]]*)\]", body):
        x = [int(v.replace("_", "")) for v in r.split(",") if v.strip()]
        out.append(dict(T=x[0], N=x[1], f=x[2], family=x[3], size=x[4], piece=x[5:7], noise=x[7:9], beta=x[9:12],
                        V=x[12], B=Fraction(x[13], x[14]), K=x[17]))
    return out


def name(r):
    return f"{r['T']} of {r['N']}" + (", family" if r["family"] else "")


def family(N, T, m):
    """Holders of the specification: m sets of g parties, as masks of bits."""
    g, top = N - T + 1, 256 - 256 % N
    stream = hashlib.shake_256(b"rime-wider/family" + bytes([T, N]) + m.to_bytes(4, "little")).digest(64 * m * g)
    at, out = 0, []
    for _ in range(m):
        held = 0
        while held.bit_count() < g:
            b = stream[at]
            at += 1
            if b < top:
                held |= 1 << b % N
        out.append(held)
    return np.array(out, np.int64)


@numba.njit
def walk(sets, pairs, N, f):
    """For each corrupt set: its mask, H, the sum over honest pairs of their squared counts, and the least count."""
    lists = np.empty((f + 1, len(sets)), np.int32)
    sizes = np.zeros(f + 1, np.int64)
    lists[0] = np.arange(len(sets))
    sizes[0] = len(sets)
    total = 1
    for j in range(f):
        total = total * (N - j) // (j + 1)
    out = np.empty((total, 4), np.int64)
    count = np.zeros(N * N, np.int64)
    pick = np.zeros(f, np.int64)
    depth, done = 0, 0
    pick[0] = -1
    while depth >= 0:
        pick[depth] += 1
        if pick[depth] > N - f + depth:
            depth -= 1
            continue
        n, bit = 0, 1 << pick[depth]
        for a in range(sizes[depth]):
            u = lists[depth, a]
            if sets[u] & bit == 0:
                lists[depth + 1, n] = u
                n += 1
        sizes[depth + 1] = n
        if depth + 1 < f:
            depth += 1
            pick[depth] = pick[depth - 1]
            continue
        mask = 0
        for j in range(f):
            mask |= 1 << pick[j]
        count[:] = 0
        for a in range(n):
            for p in pairs[lists[f, a]]:
                count[p] += 1
        square, least = 0, 1 << 40
        for i in range(N):
            for j in range(i + 1, N):
                if (mask >> i) & 1 == 0 and (mask >> j) & 1 == 0:
                    c = count[i * N + j]
                    square += c * c
                    least = min(least, c)
        out[done, 0], out[done, 1], out[done, 2], out[done, 3] = mask, n, square, least
        done += 1
    return out


def exact(sets, N, mask, v, noise):
    """1^T Theta^-1 1 for pair estimates, by the identity of Woodbury."""
    hidden = sets[sets & mask == 0]
    X = np.array([(hidden >> j) & 1 for j in range(N) if not mask >> j & 1], float).T
    iu = np.triu_indices(X.shape[1], 1)
    P = X[:, iu[0]] * X[:, iu[1]]
    c = P.sum(0) * v
    return len(hidden) * v - c @ np.linalg.solve(P.T @ P * v + noise * np.eye(len(c)), c)


def hidden_sum(r):
    T, N, f, s = r["T"], r["N"], r["f"], r["size"]
    g, n = N - T + 1, N - f
    if not r["family"]:
        both = [1 / (Fraction(1, comb(n, g) * v) + Fraction(comb(g, s) ** 2, comb(n, s) * z)) / h
                for v, z, h in zip(r["piece"], r["noise"], HARD)]
        print(f"  {name(r)}: variance less 1, in each part: " + ", ".join(f"{float(x - 1):+.1e}" for x in both))
        return all(x >= 1 for x in both)
    sets = family(N, T, r["family"])
    pairs = np.array([[i * N + j for i in range(N) for j in range(i + 1, N) if u >> i & 1 and u >> j & 1]
                      for u in sets.tolist()], np.int32)
    found = walk(sets, pairs, N, f)
    H, square = found[:, 1].astype(float), found[:, 2].astype(float)
    print(f"  {name(r)}: {len(found):,} corrupt sets, {len(sets) - len(set(sets.tolist()))} repeated holder sets;"
          f" hidden pieces {int(H.min())} to {int(H.max())}; each honest pair holds at least {found[:, 3].min()}")
    least = []
    for scale, label in ((1, "at the row's variances"), (1 / 1.011, "control, before the factor 1.011")):
        both = []
        for v, z, h in zip(r["piece"], r["noise"], HARD):
            v, z = v * scale / float(h), z * scale / float(h)
            low = np.flatnonzero(H * H / (H / v + square / z) < 1.002)
            values = sorted((exact(sets, N, int(found[k, 0]), v, z), int(found[k, 0])) for k in low)
            both.append(values[0][0] if values else 1.002)
        worst = [j + 1 for j in range(N) if values[0][1] >> j & 1]
        print(f"    {label}: least variance {both[0]:.5f}, {both[1]:.5f}, at parties {worst};"
              f" {sum(x < 1 for x, _ in values)} sets under 1 in the second part")
        least.append(min(both))
    return least[0] >= 1 > least[1]


def weights(r):
    """For k holders of a piece in the signer set: the weight left on the piece, 1/k - w_k."""
    g, s = r["N"] - r["T"] + 1, r["size"]
    return [0.0] + [1 / k - sum(r["beta"][a] * comb(k - 1, a) * comb(g - k, s - 1 - a) for a in range(s)) / 2**20
                    for k in range(1, g + 1)]


@numba.njit
def over_sets(own, terms, n, size):
    """For each set A of size of the n other parties, the sum over the pieces of h(|U & A|), where terms holds the
    finite differences of h at 0: the sum over the subsets B of A of terms[|B|] times the pieces that contain B."""
    x = np.zeros(1 << n)
    for u in own:
        x[u] += 1
    for j in range(n):
        for m in range(1 << n):
            if m >> j & 1 == 0:
                x[m] += x[m | 1 << j]
    ones = np.zeros(1 << n, np.int8)
    for m in range(1, 1 << n):
        ones[m] = ones[m >> 1] + (m & 1)
        x[m] *= terms[ones[m]] if ones[m] <= size else 0.0
    x[0] *= terms[0]
    for j in range(n):
        for m in range(1 << n):
            if m >> j & 1:
                x[m] += x[m ^ 1 << j]
    return np.flatnonzero(ones == size), x[ones == size]


def rests(r):
    """The variances of a rest's coefficient in its first part, in squared units, each with its count of rests, and
    the largest ratio of 32 times the second part's variance to the first's."""
    T, N, s = r["T"], r["N"], r["size"]
    g, left = N - T + 1, np.array(weights(r)) ** 2
    noise = sum((r["beta"][a] / 2**20) ** 2 * comb(T - 1, a) * comb(N - T, s - 1 - a) for a in range(s))
    if not r["family"]:
        pieces = np.array([sum(comb(T - 1, k - 1) * comb(N - T, g - k) * left[k] for k in range(1, g + 1))])
        counts = np.array([N * comb(N - 1, T - 1)])
    else:
        sets, every = family(N, T, r["family"]), []
        terms = np.array([sum((-1) ** (j - a) * comb(j, a) * left[g - a] for a in range(j + 1)) for j in range(g)])
        for i in range(N):
            own = sets[sets >> i & 1 == 1]
            own = own & (1 << i) - 1 | own >> i + 1 << i  # the other holders, numbered without i
            outside, sums = over_sets(own, terms, N - 1, N - T)
            for k in (0, len(sums) // 2, int(sums.argmax())):
                direct = sum(left[g - (u & int(outside[k])).bit_count()] for u in own.tolist())
                assert abs(direct / sums[k] - 1) < 1e-9
            every.append(sums)
        counts, edges = np.histogram(np.concatenate(every), 400)
        pieces = edges[1:]
    r1, r2 = ((pieces * v + noise * z) / 2**20 for v, z in zip(r["piece"], r["noise"]))
    return r1, counts, (32 * r2 / r1).max()


class Check:
    """The chance that 49 mean(s) + 50 deviation(s) passes q, for s = G5 + b G6, in units of 256 r1."""

    def __init__(self, b, step=0.005, top=140):
        x = (np.arange(int(top / step)) + 0.5) * step
        f = np.convolve(stats.gamma.pdf(x, 5), stats.gamma.pdf(x, 6, scale=b))[:len(x)]
        self.step, self.x, self.f = step, x + step / 2, f / f.sum()
        self.mean, self.dev = 5 + 6 * b, sqrt(5 + 6 * b * b)
        self.u = (self.x - self.mean) / self.dev
        self.inner = self.u < 12
        self.lf = np.log(np.maximum(self.f, 1e-320))[self.inner]

    def tilt(self, t1, t2):
        u, x = self.u[self.inner], self.x[self.inner]
        w = self.lf + t1 * u + t2 * u * u
        top = w.max()
        p = np.exp(w - top)
        z = p.sum()
        p /= z
        m = p @ x
        return p, m, sqrt(p @ (x * x) - m * m), p @ (t1 * u + t2 * u * u) - log(z) - top, log(z) + top

    def within(self, q, draws=100_000):
        best = None
        for t2 in np.linspace(0, 0.12, 25):
            def gap(t1):
                _, m, d, _, _ = self.tilt(t1, t2)
                return 49 * m + 50 * d * sqrt(127 / 128) - q
            if gap(-1) < 0 < gap(1.5):
                t1 = optimize.brentq(gap, -1, 1.5)
                cost = self.tilt(t1, t2)[3]
                if best is None or cost < best[0]:
                    best = (cost, t1, t2)
        _, t1, t2 = best
        p, _, _, _, lz = self.tilt(t1, t2)
        cdf, rng, total = np.cumsum(p), np.random.default_rng(0), 0.0
        for _ in range(draws // 10_000):
            k = np.searchsorted(cdf, rng.random((10_000, 128)) * cdf[-1])
            s = self.x[k] + (rng.random(k.shape) - 0.5) * self.step
            weight = np.exp(128 * lz - (t1 * self.u[k] + t2 * self.u[k] ** 2).sum(1))
            total += weight[49 * s.mean(1) + 50 * s.std(1) > q].sum()
        return total / draws

    def beyond(self, q):
        """Some s lies past 12 deviations. The deviation is at most (mean((s - c)^2) + d^2) / 2d for all c and d > 0."""
        x, outer = self.x[self.inner], self.f[~self.inner].sum()
        edges = np.append(np.arange(12, 30.5, 0.5), np.inf)
        total = 0.0
        for low, high in zip(edges, edges[1:]):
            mass = self.f[(self.u >= low) & (self.u < high)].sum()
            if high == np.inf:
                total += mass
                continue
            one = self.mean + high * self.dev

            def bound(y):
                c, d, t = self.mean * (1 + y[0]), self.dev * np.exp(y[1]), np.exp(y[2]) / 100
                phi = lambda s: 49 * s + 25 * ((s - c) ** 2 + d * d) / d
                w = self.lf + t * phi(x)
                return 127 * (w.max() + log(np.exp(w - w.max()).sum())) - t * (128 * q - phi(one))
            best = optimize.minimize(bound, [0.05, 0.5, -1.0], method="Nelder-Mead", options=dict(xatol=1e-3, fatol=1e-2))
            total += mass * (min(1.0, np.exp(best.fun)) + 127 * outer)
        return 128 * total

    def chance(self, q):
        return self.within(q) + self.beyond(q)


def ring_sample(r1, r2, q, draws):
    """The share of rests, drawn coefficient by coefficient, whose check in the ring passes q."""
    rng, twist, hits = np.random.default_rng(2), np.exp(1j * np.pi * np.arange(256) / 256), 0
    weight = np.array([1.0] * 5 + [32.0] * 6)[:, None]
    for _ in range(draws // 500):
        x = rng.normal(size=(500, 11, 256)) * np.sqrt([r1] * 5 + [r2] * 6)[:, None]
        power = (weight * np.abs(np.fft.fft(x * twist)) ** 2).sum(1)
        a = (np.fft.ifft(power) / twist).real[:, :128]
        hits += (49 * a[:, 0] + 2 * np.sqrt(1250 * (a[:, 1:] ** 2).sum(1)) > q).sum()
    return hits / draws


def main():
    failed, table = [], rows()
    print("1. The hidden sum's variance, in units of a hard key's:")
    failed += [f"hidden sum at {name(r)}" for r in table if not hidden_sum(r)]

    found = [rests(r) for r in table]
    check = Check(max(b for _, _, b in found))
    mean = 49 * check.mean + 50 * check.dev
    levels = mean * np.linspace(1.06, 1.5, 23)
    with Pool() as pool:
        curve = interpolate.PchipInterpolator(levels, np.log(pool.map(check.chance, levels, 1)))
    print("2. Key checks: T of N | B | variance of a rest, in hard keys: mean, largest | rests | V | log10 of the chance"
          " that key generation fails, by the union bound | V at which that bound is 1%")
    for r, (r1, counts, _) in zip(table, found):
        def union(V):
            q = float(32 * r["B"] ** 2) * (V - V0) / (256 * r1)
            return counts @ np.exp(curve(np.clip(q, levels[0], levels[-1])))
        one = optimize.brentq(lambda V: log(union(V) / 0.01), 0.7 * r["V"], 1.2 * r["V"])
        hard = float(HARD[0]) / 2**20
        print(f"  {name(r)} | {float(r['B'])} | {counts @ r1 / counts.sum() / hard:.3f}, {r1.max() / hard:.3f} |"
              f" {counts.sum():,} | {r['V']:,} | {log10(union(r['V'])):.1f} | {one / 1e6:.1f} million")
    r1, b = found[0][0][0], found[0][2]
    check = Check(b)
    q = 1.08 * (49 * check.mean + 50 * check.dev)
    model, wider, seen = check.within(q), check.within(q / 1.01), ring_sample(r1, b * r1 / 32, q * 256 * r1, 40_000)
    near = lambda p: abs(seen - p) < 3 * sqrt(p / 40_000)
    print(f"  control at 1.08 times the mean: model {model:.4f}, rests in the ring {seen:.4f}, agree {near(model)};"
          f" model at 1% more variance {wider:.4f}, agree {near(wider)}")
    failed += [] if near(model) and not near(wider) else ["the model of the key check"]

    variances = sorted({v for r in table for v in r["piece"] + r["noise"] + [32 * r["V"], r["V"]]} | {2**31}, reverse=True)
    with Pool() as pool:
        worst = max(x[0] for x in pool.map(divergence, [(v, 1, 0) for v in variances], 1))
    control = divergence((55500, 1, 2**70))[0]
    print(f"3. Sample at the {len(variances)} variances of pieces, noises, nonces and the pad: divergence at most"
          f" 2^{worst:.2f}, bound 2^-92.43; control, 2^-34 of mass moved: 2^{control:.2f}")
    failed += [] if worst <= -92.43 < control else ["the sampler"]
    print("   Lambda_s at 2^64 sessions: T of N | K | hidden pieces and noises of honest groups | Lambda_s")
    for r in table:
        T, N, f = r["T"], r["N"], r["f"]
        n = N - f
        vectors = (r["family"] or comb(n, N - T + 1)) + comb(n, r["size"])  # a family's count bounds its hidden pieces
        value = T * 2.0**64 * r["K"] * (2820 * 2**-92.43 + 2 * 2**-118.1 + 2**-118) \
            + vectors * (2816 * 2**-92.43 + 2**-118.1) + (4 * T * T * 2.0**64 * 1280 + comb(n, 2) * 1536) * 2**-105.1
        print(f"  {name(r)} | {r['K']} | {vectors:,} | {value:.4f}")
    T, K, estimates = 5, group_rows()[5, 25]["K"], 4508  # the largest row of group estimates
    term = lambda k: (T * 2.0**64 * k + 1 + estimates) * (2816 * 2**-92.43 + 2**-118.1) + 4 * T * T * 2.0**64 * 1280 * 2**-105.1
    most = max(k for k in range(K, 2 * K) if term(k) < 0.01)
    print(f"  group estimates, 5 of 25, with Rime's own test and no pad | {K} | {1 + estimates:,} | {term(K):.4f}, and under 0.01 up to K = {most}")

    print("4. Key generation: T of N | kB that a party sends, the mean; party 1, which deals the most seeds")
    cells = [(name(r), r["T"], r["N"], r["family"], 10) for r in table]
    for label, T, N, m, grid in cells + [(f"group estimates, {T} of {N}", T, N, 0, 0) for T, N in ((3, 25), (5, 25))]:
        g = N - T + 1
        fixed = 64 + 1568 * (N - 1) + 32 + 64 + 352 * grid + 4416 + 32 + 8 * 4627
        pieces = m or comb(N, g)
        first = int((family(N, T, m) & 1).sum()) if m else comb(N - 1, g - 1)
        mean = fixed + pieces * (32 * (g - 1) + 64 * g) / N
        print(f"  {label} | {mean / 1e3:,.0f}; {(fixed + first * (32 * (g - 1) + 64)) / 1e3:,.0f}")
    print("failed: " + ", ".join(failed) if failed else "all checks and controls hold")
    return bool(failed)


if __name__ == "__main__":
    sys.exit(main())
