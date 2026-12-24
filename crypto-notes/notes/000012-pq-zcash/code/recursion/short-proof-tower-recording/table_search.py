# Gates per step of the recording table, least over theta and theta' under a cap on memory; a swap with memory costs
# address + word bits.
# Names here: s = theta, st = theta', t = A, k = K, r = lambda_0, a = lambda, n = lambda'.
from math import log2, lgamma, ceil, log


def lf(n):
    return lgamma(n + 1) / log(2)


def hashcost(a, r, mu, t, tau, k, sig, ch):
    # stage 1: u = x_lo xor Tab(x_hi), r bits; stage 2: t addresses of tau bits and a key; stage 3: t words of sig bits
    n1 = ceil(max(a - r, 0) / ch)
    n2 = ceil(min(a, r) / ch)
    look = lambda w, ad: 3 * w + 2 * ad
    one = n1 * look(r, ch) + r + n2 * look(t * tau + k, ch) + t * look(sig, tau) + 2 * (r + t * tau + k + sig)
    mem = n1 * r * 2.0**ch + n2 * (t * tau + k) * 2.0**ch + t * sig * 2.0**tau
    return 2 * one, mem


def design(mu, a, n, lp, idx=None, smax=20, memcap=None):
    best = None
    for s in range(0, smax + 1):
        B = 1
        while s * B + lf(B) < lp + 2:
            B += 1  # C(T,B) S^-B <= 2^-(lp+2)
        k = lp + 2 - s
        sig = mu + s
        r = mu + lp + 4
        for st in range(2, 25):
            t = ceil((lp + 4) / st)
            tau = mu + st
            h, m = hashcost(a, r, mu, t, tau, k, sig, min(64, mu))
            W = 2 + k + a + n
            c = h + B * (4 * W + 16 * k + 20) + 2 * sig + 16 * k + 2 * a + 15 * n + 64
            mem = m + B * W * 2.0**sig
            c += 4 * 2**s + 3 * W + 2 * n
            if idx:
                a2, w2 = idx
                h2, m2 = hashcost(a2, r, mu, t, tau, k, sig, min(64, mu))
                W2 = 1 + k + w2
                c += 2 * (h2 + B * (3 * W2 + 14 * k + 20) + 2 * sig + 4 * k + 2 * W2 + 2 * a2) + 4 * n
                mem += m2 + B * W2 * 2.0**sig
            if memcap and log2(mem) - mu > memcap:
                continue
            if best is None or c < best[0]:
                best = (c, s, B, k, st, t, log2(mem) - mu)
    return best


if __name__ == '__main__':
    G = dict(b2b=(1024, 512), batch=(774, 512), kec=(1336, 1600))
    for mu in (64, 66, 70):
        for cap in (30, 24, 20, 17):
            for nm, (a, n), idx in (
                ('G deferred', G['b2b'], None),
                ('G online', G['b2b'], (320, 1024)),
                ('batch forward', G['batch'], None),
                ('batch two-way', G['batch'], (1024, 262)),
                ('leaf two-way', G['kec'], (1600, 1336)),
            ):
                b = design(mu, a, n, 146, idx, memcap=cap)
                if b:
                    print(
                        mu,
                        cap,
                        nm,
                        'gates %d 2^%.2f s %d B %d k %d st %d t %d mem 2^%.1f T' % (b[0], log2(b[0]), *b[1:]),
                    )
    # textbook circuits (fan-in 2) for one evaluation of each primitive, the yardstick for a step's cost
    add = lambda w: 5 * w - 6
    print(
        'blake2b',
        log2(96 * (6 * add(64) + 4 * 64) + 1024),
        'blake3',
        log2(56 * (6 * add(32) + 4 * 32) + 512),
        'keccak',
        log2(24 * (1280 + 320 + 1600 + 3200)),
    )
