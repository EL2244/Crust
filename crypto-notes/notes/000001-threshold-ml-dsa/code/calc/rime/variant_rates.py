"""Measures the rates of suites 5 to 8: how often pieces and keys pass the key check, and how often an accepted attempt combines.

Run: python3 variant_rates.py            (four rows, about three minutes)
     python3 variant_rates.py --all [KEYS ATTEMPTS PROCESSES]   (all rows, as _variant_rates.txt was made)
Keys come from a dealer, responses carry no masks, and nonces are rounded normal variables, since none of this changes a rate.
Each attempt is weighted by the chance that all signers accept it, so no attempt is wasted. Each signature goes to the ML-DSA
verifier of the cryptography package. The controls verify it on a changed message, and run the key check on the whole share.
"""
import sys
from itertools import combinations
from math import comb, lcm, sqrt
from multiprocessing import Pool

import numpy as np

from _keycheck import TWIST, statistic, weights
from _mldsa import Q, SETS, ZETAS, expand_a, mat_vec, message_hash, pk_encode, power2round, stock_verify, times
from _steer import Key, combine, steer
from _variant_rows import TABLES, rows


def gaussian(rng, count, ps, v1, v2):
    x = np.arange(-600, 601)
    parts = [rng.choice(x, (count, m), p=np.exp(-x**2 / (2 * v)) / np.exp(-x**2 / (2 * v)).sum()) for m, v in ((ps.n1, v1), (ps.n2, v2))]
    return np.concatenate(parts, axis=1)


class Dealer:
    """Integer shares and residuals of all pairs of a signer set and a signer, in the order of weights()."""

    def __init__(self, ps, r):
        self.ps, self.r, t, n, e = ps, r, r["T"], r["N"], r["more"]
        self.w, self.scale = weights(t, n).astype(float), np.repeat([1, 4], [ps.n1, ps.n2])
        pieces, places = list(combinations(range(n), t - 1)), [(s, i) for s in combinations(range(n), t) for i in s]
        self.pairs = list(combinations(range(n), 2)) * bool(e and e[0]) + [(i, i) for i in range(n)] * (len(e) > 4)
        self.sums = np.array([[i not in u and l not in u for u in pieces] for i, l in self.pairs], float)
        weight = lambda s, i, pair: 0 if i not in pair else e[6] if pair == (i, i) else e[3] if set(pair) <= set(s) else e[2]
        self.guess = np.array([[weight(s, i, pair) for pair in self.pairs] for s, i in places], float)

    def deal(self, rng):
        ps, r, e = self.ps, self.r, self.r["more"]
        pieces = gaussian(rng, self.w.shape[1], ps, r["vp1"] / 256, r["vp2"] / 256)
        shares = np.rint(self.w @ (pieces * self.scale)).astype(np.int64)
        if not self.pairs:
            return pieces, shares, shares
        noise = np.concatenate([gaussian(rng, 1, ps, *(e[4:6] if i == l else e[:2])) for i, l in self.pairs])
        guess = np.rint(self.guess @ (self.sums @ (pieces * self.scale) + noise)).astype(np.int64)
        return pieces, shares, shares - (guess >> 16)

    def passes(self, x):
        ps, r = self.ps, self.r
        f = np.fft.ifft(x.reshape(len(x), -1, 256) * TWIST, axis=2)[:, :, :128] * 256
        power = f.real**2 + f.imag**2
        spectrum = (power[:, :ps.l].sum(axis=1) + 2 * power[:, ps.l:].sum(axis=1)) / r["nom"]
        inside = (x.min(axis=1) >= -2 ** r["nb"]) & (x.max(axis=1) < 2 ** r["nb"])
        return inside & (statistic(ps, spectrum, r["tilt"]) <= -r["off"] / 2**30)


def measure(job):
    suite, r, keys, attempts = job
    ps, rng, t = SETS[TABLES[suite][0]], np.random.default_rng(10**4 * suite + 100 * r["T"] + r["N"]), r["T"]
    dealer, big_l = Dealer(ps, r), lcm(*range(1, min(t, r["N"] - t + 1) + 1))
    ln_m, sigma = r["lnMZ"] / (64 * big_l**2 * r["V"]), np.repeat([sqrt(32 * r["V"]), sqrt(r["V"])], [ps.n1, ps.n2])
    passed = whole = drawn = verified = forged = signed = 0
    batches, single = [], r["N"] == t
    wanted = 10 * keys if single else keys
    while drawn < wanted or 32 * len(batches) < attempts:
        pieces, shares, rest = dealer.deal(rng)
        ok = dealer.passes(rest)
        if drawn < wanted:
            passed, drawn = passed + (ok.sum() if single else ok.all()), drawn + (t if single else 1)
            whole += bool(dealer.pairs) and drawn <= 20 and dealer.passes(shares).all()
        while single and not ok.all():  # at N = T a piece is drawn again until it passes
            again = dealer.deal(rng)
            order = dealer.w.argmax(axis=1)
            pieces[order[~ok]], shares[~ok] = again[0][order[~ok]], again[1][~ok]
            ok = dealer.passes(shares)
        if not ok.all() or 32 * len(batches) >= attempts:
            continue
        rho = rng.bytes(32)
        ahat, s = expand_a(ps, rho), pieces.sum(axis=0)
        t1, t0 = power2round((mat_vec(ahat, s[:ps.n1], ZETAS) + s[ps.n1:]) % Q)
        pk, key, sums = pk_encode(rho, t1), Key(ps, ahat, t0, r["hid"]), np.zeros(3)
        for _ in range(32):
            at, msg = t * rng.integers(len(shares) // t), rng.bytes(16)
            y = np.rint(rng.standard_normal((t, len(sigma))) * sigma).astype(np.int64)
            images = [(mat_vec(ahat, x[:ps.n1], ZETAS) + x[ps.n1:]) % Q for x in y]
            opened = ((2 * (sum((x + (x >> 10)) >> 13 for x in images) % 1024) + t) * Q >> 11) % Q
            pick = steer(key, message_hash(pk, b"", msg), opened)
            if pick is None:
                continue
            offset, w1, ctilde, c = pick
            shift = [times(c, x) / (big_l * dealer.scale) for x in rest[at:at + t]]
            weight = np.prod([min(1, np.exp(-np.sum((x * v + v * v / 2) / sigma**2) - ln_m)) for x, v in zip(y, shift)])
            sig = combine(ps, ahat, t1, w1, ctilde, c, (offset + y[:, :ps.n1].sum(axis=0) + times(c, s[:ps.n1])) % Q)
            sums += (1, weight, weight * bool(sig))
            if sig:
                signed, verified = signed + 1, verified + stock_verify(ps, pk, b"", msg, sig)
                forged += stock_verify(ps, pk, b"", msg + b"x", sig)
        batches.append(sums)
    b = np.array(batches)
    picks, accept, rate = b[:, 0].sum() / (32 * len(b)), b[:, 1].sum() / b[:, 0].sum(), b[:, 2].sum() / b[:, 1].sum()
    error = sqrt(((b[:, 2] - rate * b[:, 1]) ** 2).sum()) / b[:, 1].sum()
    flagged, k = picks * np.exp(-t * ln_m), r["K"]
    if suite < 7:
        fails = (1 - flagged * rate) ** k
    else:
        fails = sum(comb(k, j) * flagged**j * (1 - flagged) ** (k - j) * (1 - rate) ** min(j, 4) for j in range(min(k, 60) + 1))
    return (f"{suite} | {t} {r['N']} | {'pieces' if single else 'keys'} {passed} of {drawn}" + (f", on whole shares {whole} of 20" if dealer.pairs else "")
            + f" | {picks:.3f} | {accept * np.exp(t * ln_m):.3f} | {rate:.3f} +- {error:.3f} | {fails:.4f} | {verified} of {signed}, changed {forged}")


if __name__ == "__main__":
    every = sys.argv[1:2] == ["--all"]
    keys, attempts, processes = map(int, sys.argv[2:5]) if len(sys.argv) > 4 else (400, 1024, None) if every else (200, 512, None)
    jobs = [(suite, r, keys, attempts) for suite in (5, 6, 7, 8) for r in rows(suite)
            if every or (suite, r["T"], r["N"]) in ((5, 3, 3), (6, 2, 3), (7, 3, 5), (8, 4, 7))]
    print("suite | T N | key check passed | attempts with a pick | all accept, times M^T | accepted attempts that combine | a session fails | verified")
    with Pool(processes) as pool:
        for line in pool.imap(measure, jobs):
            print(line, flush=True)
