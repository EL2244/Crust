"""A last signer that rounds alone picks the challenge and forges
(ideas/across/obstacles.md#short-arguments-near-the-main-open-problem).

Run: python3 attacks-short-kills-last-signer.py
Steps. The honest signer sends w_h = A y_h + y'_h. The last signer, whose own nonce y_a was bound before, rounds
w = w_h + A y_a alone and publishes w1. Edges are soft: a coefficient at distance d from an edge takes the far cell with
chance Q(d / sigma), so nobody can tell a chosen cell from a drawn one. A check shows the honest signer that each cell
is the true one or lies across an edge within three deviations. It takes c from the hash of the approved message and w1,
runs a Gaussian test on its share and answers z_h = y_h + c s1_h.
Move. List L choices of w1 with their challenges. Take a fresh y'', round w_h + A y'' and hash other messages on it until
a challenge is in the list. Publish that choice, and complete z_h to a signature on the other message. The search takes
the number of challenges divided by L.
Real: ML-DSA-65's ring, sizes, hashes and verifier, but for one change that lets the search run: c is drawn from the
first k bits of the commitment hash, so there are 2^k challenges in place of 2^225.3. Ideal: the dealer, the binding of
y_a and the check. Control: sharp edges, so that the same check admits the true rounding alone.
"""
from hashlib import shake_256 as xof
from math import comb

from scipy.stats import norm

from _joint_signer import *

SIGMA = 9000
h2 = lambda p: -p * np.log2(p) - (1 - p) * np.log2(1 - p)
space = np.log2(float(comb(N, TAU))) + TAU
t = np.arange(0.0005, 8, 0.001)
rng = np.random.default_rng(1)
gap = GAMMA2 - np.abs(decompose(rng.integers(0, Q, (200, K, N)))[1])
for sigma in (SIGMA, 12000, 15000):
    bits = K * N * sigma / GAMMA2 * h2(norm.sf(t)).sum() * 0.001
    drawn = h2(np.clip(norm.sf(gap / sigma), 1e-300, 1)).sum((1, 2)).mean()
    print(f"soft edges of deviation {sigma:,}: {bits:.1f} bits of choice ({drawn:.1f} on 200 drawn commitments), and a search of 2^{max(space - bits, space / 2):.1f} among 2^{space:.1f} challenges")


def short(ct, k):
    return int.from_bytes(ct[:8], "little") % (1 << k)


def ball_of(ct, k):
    return sample_in_ball(short(ct, k).to_bytes(48, "little"))


def accepts(pk, message, sig, k):
    """The standard's verifier, with c drawn from k bits."""
    ct, z, h = sig_decode(sig)
    w = (apply(expand_a(pk[:32]), z) - mul(ball_of(ct, k), unpack(pk[32:], 10).reshape(K, N) << D)) % Q
    return bool(np.abs(z).max() < GAMMA1 - BETA) and ct == shake256(message_hash(pk, message) + pack(use_hint(h, w), 4), 48)


def session(key, own, rng, k, places, sigma):
    """Gives the count of hashed messages, and forged, refused by the check, or lost to the honest test or the hints."""
    draw = lambda dev, rows: np.rint(rng.normal(0, dev, (rows, N))).astype(np.int64)
    y, e, mu = draw(60000, L), draw(8000, K), message_hash(key.pk, b"approved")
    wh = (apply(key.A, y) + e) % Q  # all that the last signer gets of the honest nonce
    w = (wh + apply(key.A, draw(60000, L))) % Q
    w1, low = decompose(w)
    near = np.argsort(-np.abs(low).ravel())[:places]
    listed, base, other = {}, w1.ravel(), (w1 + np.sign(low)).ravel() % 16
    for pick in range(1 << places):
        choice = base.copy()
        at = near[pick >> np.arange(places) & 1 == 1]
        choice[at] = other[at]
        listed[short(xof(mu + (choice[::2] | choice[1::2] << 4).astype(np.uint8).tobytes()).digest(48), k)] = choice
    fresh = draw(60000, L)
    target = high(wh + apply(key.A, fresh))
    packed, tr, calls = pack(target, 4), shake256(key.pk, 64), 0
    while True:
        calls += 1
        ct = xof(xof(tr + b"\0\0never approved %d" % calls).digest(64) + packed).digest(48)
        if short(ct, k) in listed:
            break
    said = listed[short(ct, k)].reshape(K, N)
    if ((said != high(w)) & ((said != high(w + 3 * sigma)) & (said != high(w - 3 * sigma)))).any():
        return calls, "refused"
    c = ball_of(shake256(mu + pack(said, 4), 48), k)  # the honest signer's step
    v, u = zmul(c, key.s1 - own[0]), zmul(c, key.s2 - own[1])
    b2 = (v * v).sum() / 60000 ** 2 + (u * u).sum() / 8000 ** 2
    if np.log(rng.random()) > -(y * v).sum() / 60000 ** 2 - (e * u).sum() / 8000 ** 2 - b2 / 2 - 1:
        return calls, "lost"
    sig = finish(key.A, key.t1, target, ct, c, y + v + fresh + zmul(c, own[0]))
    return calls, "forged" if sig and accepts(key.pk, b"never approved %d" % calls, sig, k) else "lost"


def play(k, places, sigma, count=16):
    rng = np.random.default_rng(k)
    key, own = Key(rng), (rng.integers(-2, 3, (L, N)), rng.integers(-2, 3, (K, N)))
    runs = [session(key, own, rng, k, places, sigma) for _ in range(count)]
    return np.mean([r[0] for r in runs]), sum(r[1] == "forged" for r in runs), sum(r[1] == "refused" for r in runs)


for k, places in ((26, 10), (30, 13)):
    calls, forged, _ = play(k, places, SIGMA)
    report("event", f"2^{k} challenges, 2^{places} choices: 2^{np.log2(calls):.1f} messages hashed in the mean, rule 2^{k - places}; {forged} of 16 sessions end in a forgery", forged > 2, ("forged", "not forged"))
calls, forged, refused = play(26, 10, 0)
report("control", f"sharp edges, the same search: {refused} of 16 sessions refused", forged, ("forged", "not forged"))
