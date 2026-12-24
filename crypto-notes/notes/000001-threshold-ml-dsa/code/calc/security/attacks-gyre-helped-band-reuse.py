"""Helped Gyre: reuse of nonces under band opening gives the key to a coordinator that only watches (proofs/gyre-helped.md, section 7).

Run: python3 attacks-gyre-helped-band-reuse.py   (about three minutes)
The two forms are joined as rule 1 of section 7 asks: psi' opens first, then the masks on its band, and psi only if the low part passes. An attempt that ends before psi gives
its nonce to a later one, with new masks, digit u and offset o. All else is the circuit of proofs/band-opening.md at the sizes of ML-DSA-65, with the offset of helped Gyre.
Ideal: the engine. Each opening is true, nobody is corrupt and nobody lies, and each attempt serves a new approved message. The coordinator only picks which nonces enter again.
Each place that opens shows w - c s2 for the same w = A y, so two views of one place give an exact equation on s1. The counts are those that fix s1 by elimination alone.
The control draws a new nonce for each attempt.
"""
from _mldsa65 import *

Y0, V0, B, I16 = 523776, GAMMA2 - 8, GAMMA2 - BETA - 1, pow(16, -1, Q)


def attempt(key, xi, message, widths, rng):
    """One attempt on the nonce xi. It gives what opens, as a dict."""
    W, W2, cap = 1 << widths[0], 1 << widths[1], widths[2]
    m, m2, u, R = rng.integers(0, W, (L, N)), rng.integers(0, W2, (K, N)), rng.integers(0, 16, (K, N)), rng.integers(0, Q, (K, N))
    x = (16 * (apply(key.A, xi // 8 - Y0) + V0) + u) % Q
    o = ((x - R) % Q - Q + 511) % 1024 - 511
    w1 = (u - ((x - o) % Q + o)) % 16
    ct, c = challenge(message_hash(key.pk, message), w1)
    e, low = centre(mul(c, key.t0)), (x - 16 * zmul(c, key.s2) + 16 * m2) % Q
    lo, hi = np.maximum(o + 16 * BETA, 16 * (V0 - B) - w1), np.minimum(o + Q - 16 * BETA, 16 * (V0 + B + 1) - w1)
    cut = np.where(e > 0, 16 * (GAMMA2 - e + 1 + V0), 16 * (-GAMMA2 - e - (w1 == 0) + 1 + V0)) - w1
    live, least = (e != 0) & (lo < cut) & (cut < hi), low - 16 * (W2 - 1)
    J = (least < lo) | (low >= hi) | live & (least < cut) & (cut <= low)
    view = dict(c=c, w1=w1, free=True, sig=None, J=np.zeros_like(J), bare=0 * low, miss=Q)
    if J.sum() > cap:
        return view
    bare = np.where(J, (low - 16 * m2) % Q, low)
    view |= dict(J=J, bare=bare * J, miss=int(np.where(J, np.maximum(lo - bare, bare - hi + 1), 0).max()))
    if view["miss"] > 0 or (live & np.where(e > 0, bare >= cut, bare < cut)).sum() > OMEGA:
        return view
    psi = (xi + 8 * zmul(c, key.s1) + 8 * m) % Q
    I, plain = (psi < 8 * BETA + 8 * (W - 1)) | (psi >= Q - 8 * BETA), (psi - 8 * m) % Q
    view["free"] = False
    if I.sum() + J.sum() <= cap and not (I & ((plain < 8 * BETA) | (plain >= Q - 8 * BETA))).any():
        view["sig"] = finish(key.A, key.t1, w1, ct, c, plain // 8 - Y0)
        assert verify(key.pk, message, view["sig"])
    return view


class Watcher:
    """The coordinator. It holds the public key with all of t, and equations on s1."""

    def __init__(s, key): s.A, s.t, s.rows, s.rhs, s.count = key.A, key.t, [], [], np.zeros(K, int)

    def places(s, view, signed=False):
        """w - c s2 at each place that the band shows, or with signed the signature. On the band, places far from 0 and q hold no wrap, so u is known."""
        if signed:
            return np.ones((K, N), bool), (apply(s.A, sig_decode(view["sig"])[1]) - mul(view["c"], s.t)) % Q
        v = view["bare"]
        return view["J"] & (4000 < v) & (v < Q - 4000), ((v - (v + view["w1"]) % 16) * I16 - V0) % Q

    def pair(s, a, b, on, signed):
        """The values differ by (c_b - c_a) s2 at the places on, with s2 = t - A s1."""
        d = b["c"] - a["c"]
        g, dt, gap = intt(s.A * ntt(d) % Q), mul(d, s.t), s.places(a)[1] - s.places(b, signed)[1]
        for r, j in zip(*np.nonzero(on)):
            s.rows.append((g[r][:, (j - np.arange(N)) % N] * np.where(np.arange(N) > j, -1, 1)).ravel())
            s.rhs.append(dt[r, j] - gap[r, j])
            s.count[r] += 1

    def enough(s): return np.minimum(s.count, N).sum() >= L * N      # a row of s2 takes at most 256 independent equations

    def solve(s):
        x, fits = solve(np.array(s.rows), np.array(s.rhs))
        return centre(x).reshape(L, N) if fits else None


def play(widths, signed, reuse, seed):
    """With signed, each failed attempt is paired with the later signature on its nonce, and nonces that missed a bound by more than 800 are dropped.
    Else one nonce that missed by more enters again and again, and each place is paired with its first view."""
    rng = np.random.default_rng(seed)
    key = Key(rng)
    spy, xi, old, pairs, attempts, first = Watcher(key), None, [], 0, 0, {}
    while not spy.enough():
        xi, attempts = rng.integers(0, Q, (L, N)) if not old or not reuse else xi, attempts + 1
        view = attempt(key, xi, b"message %d" % attempts, widths, rng)
        if signed and view["sig"]:
            for a in old:
                if not spy.enough():
                    spy.pair(a, view, spy.places(a)[0], True)
                    pairs += 1
        if not signed and (old or view["miss"] > 800):
            on, by = spy.places(view)[0], {}
            for place in zip(*np.nonzero(on)):
                by.setdefault(first.setdefault(place, len(old)), []).append(place)
            for i, ps in by.items():
                if i < len(old):
                    mask = np.zeros((K, N), bool)
                    mask[tuple(np.array(ps).T)] = True
                    spy.pair(old[i], view, mask, False)
            pairs += bool(old)
        keep = view["free"] and (view["miss"] <= 800 and len(old) < 8 if signed else bool(old) or view["miss"] > 800)
        old = old + [view] if keep or not reuse and not signed and old else []
        first = first if old else {}
    s1 = spy.solve()
    won = s1 is not None and bool((s1 == key.s1).all()) and forges(key.pk, s1, rng)
    return "%d %s in %d attempts, %d equations" % (pairs, "pairs" if signed else "entries", attempts, len(spy.rows)), won


for widths in ((15, 13, 120), (15, 12, 90)):
    for signed, text in ((True, "a failed attempt and a later signature"), (False, "one nonce, no signature")):
        for kind, reuse, seeds in (("event", True, (1, 2)), ("control", False, (1,))):
            for seed in seeds:
                counts, won = play(widths, signed, reuse, seed)
                report(kind, "masks of %d and %d bits, %s, %s, seed %d: %s" % (*widths[:2], text, "reuse" if reuse else "new nonces", seed, counts), won)
