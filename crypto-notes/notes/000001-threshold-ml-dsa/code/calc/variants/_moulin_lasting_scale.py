"""The conditions of Moulin on a lasting engine key, with prime, lanes, counts and parts as letters, in floating point, and the bytes of a session's own fields.
It serves estimates for other designs. The constants of the theorem are those of _moulin_lasting.py."""
from functools import lru_cache
from math import ceil, exp, log, log2, pi, sqrt

from scipy.stats import chi2

import _carries_count as K
from _moulin_lasting_fit import long_sum, over

q = 8380417
P = 240 * 2**13 * q + 1
DEG, ROWS, TAG, HASH = 256, 256, 32, 64
sm = lambda s: 2 * exp(-2 * pi * pi * s * s)
lanes = lambda p: ceil(131.7 / log2(p))
claims = lambda p: lanes(p) * (ceil(log2(p)) + 1)
loss = lambda p, w, chis: 4 * 2.0**-138 + 2 * 2.0**-136.66 + float(p) ** -lanes(p) + 31 * 2.0 ** (19.4 - 2 * w) + 2 * 2.0 ** (-w * chis)      # the losses of a run, with so many vectors chi in each test
chis = lambda p, w: next(m for m in range(1, 9) if loss(p, w, m) < 2**-130.2)
probes = lambda w: ceil(261.9 / (w - 1))                       # samples in the probe, for a weak sid under 2^-261.9 a query
margin = lambda w: 11200 + 330 * probes(w)                     # of the probe, over s^2; the tail bound asks about 11,850, 12,180 and 12,510 for two, three and four samples


def least_sigma(n, room=2.0**-76):
    """The least sigma_0, in hundredths, at which the smoothing terms of n coordinates stay under room."""
    for x in range(380, 460):
        s0 = x / 100
        flat = sqrt(s0 * s0 - 10.24)
        if n * (sm(flat) + 1.01 * sm(3.2 * flat / s0)) < room:
            return s0


@lru_cache(None)
def fit(p, n, read, s, norm=5.7, parts=1, w=132, other=0.0, every=False):
    """The cut and widths that send least. n slots, read slots of read pairs, s signers, the projection in equal parts with each pair inside one part.
    It gives bits of a slot, the chance that an honest session ends (K3, K6, and a flat 0.03% for the other tests) and log2 of the main sizes, or None if no cut from 1 to w - 1 fits."""
    Q, c, part, more = 2.0**w, claims(p), n / parts, sqrt(probes(w) / 2)
    t, edge, s0 = sqrt(2 * log(2 * c) + 2 * 138 * log(2)), chi2.isf(2e-4 / parts, ROWS), least_sigma(n)
    nats = 138 * log(2) + log(parts)                           # Gram and Tail, each at 2^-138 over all parts
    gram, tn, best = (1 + over(part, 256 * log(41) + nats)) / 1.8, 1 + over(part, nats), None
    k1, passed = max(1.02, 1 + 5.5 / sqrt(part)), 1 - parts * long_sum(s, edge) - 3e-4      # K1 at six deviations or more; the chance to pass all tests but K6
    for cut in range(1, w) if every else range(int(log2(p)), w // 2):
        rest = 4.0**cut / 12 / p / p
        for sig in [s0 + 0.02 * 1.25**i for i in range(40)]:
            room = 1 / s0**2 - 1 / sig**2
            for fy, fl in ((0.5, 0.4), (0.6, 0.3), (0.7, 0.2), (0.8, 0.1), (0.85, 0.08), (0.9, 0.05), (0.3, 0.6)):
                fp = (1 - fy - fl) / 2
                row = gram * part / (room * fy) + part * (sig * sig + rest) / 2
                X = sqrt((s - 1) * edge * row) / 5 * p
                R, tail = sqrt(k1 * part * rest) * p, sqrt(tn * part) * sig * p
                F = X + R + tail
                lg = p * sqrt(c) * (181.02 * norm * sqrt(parts) * (X + R) + sqrt(n) * p / 2) / sqrt(room * fl)
                pm = p * sqrt(2 * DEG) * X / sqrt(room * fp)
                lp = p * 362 * more * 2 * sqrt(128) * (X + R) / sqrt(room * fp)
                left = Q / 2 - t * sqrt(128 * parts) * F * F - sqrt(n * parts) * p / 2 * F
                wide, probe = (left / 4.9) ** 2 / s - lg * lg, 25 * Q * Q / 16 / (ROWS * 1.35 * s) - lp * lp
                if left <= 0 or wide <= 0 or probe <= 0 or 4 * X > Q or 7 * sqrt(s) * pm > Q / (4 * s) or sqrt(128) * F * F > Q * (2 ** (-w / 256) / 2 - 0.25):
                    continue
                mu, mu2 = t * sqrt(1.1 * 2 * DEG * read) * (sig * p) ** 2, margin(w) * (sig * p) ** 2
                fail = 1 - exp(-s * (c * mu / sqrt(3 * wide) + ROWS * mu2 / sqrt(3 * probe))) * passed
                if fail < 0.5:
                    cost = ((w - cut) * n + other) / (1 - fail)
                    if best is None or cost < best[0]:
                        best = (cost, dict(cut=cut, bits=w - cut, fail=fail, sigma=sig, X=log2(X), mu=log2(mu), h=log2(sqrt(3 * wide)), zbits=ceil(log2(6.1 * sqrt(row) * p)) + 1))
    return best[1] if best else None if every else fit(p, n, read, s, norm, parts, w, other, True)


def tests(s, c, zbits, parts=1, w=132, chi=1):
    """Sent and received for nonces, four tosses, samples on masks with their counters, projections, claims and both tests in form T, each on chi vectors with a pad and a claim for each."""
    o, masks, cell, value, log_s, each = s - 1, ROWS * parts + c + ROWS, w + 16, w / 8, ceil(log2(s)), 2 * chi + 2
    handed = o * (each * cell / 8 + (masks + each) * 1.06 / 8 + TAG + each * value + 2 * (HASH + TAG))
    toss = 128 + 64
    sent = 64 + 4 * (toss + o * TAG) + masks * cell / 8 + ROWS * parts * zbits / 8 + (c + ROWS) * value + handed
    got = 64 * s + 4 * (s * toss + o * TAG) + o * masks * cell / 8 + ROWS * parts * (zbits + log_s) / 8 + (c + ROWS) * value + handed
    return sent, got


def session(p, s, n, pairs, read, opened, openings, full=0, norm=5.7, parts=1, w=132, row=None):
    """One session up to its pass, with repeats: sent, received, and the fit. pairs counts slots of all pairs, full those of pairs with no hidden slot, whose carries do not return, and row gives bits and failures in place of the fit."""
    value = ceil(log2(p))
    products = K.new(s, pairs, opened, n=1, value=value)[0], K.size(opened, value) + K.digits(pairs - full, s) / s
    other = 8 * products[0] + value * openings
    r = row or fit(p, n, read, s, norm, parts, w, other)
    if r is None:
        return None
    x = tests(s, claims(p), r["zbits"], parts, w, chis(p, w))
    sent = n * r["bits"] / 8 + products[0] + openings * value / 8 + x[0]
    got = n * (r["bits"] + ceil(log2(s))) / 8 + products[1] + openings * value / 8 + x[1]
    return sent / (1 - r["fail"]), got / (1 - r["fail"]), r
