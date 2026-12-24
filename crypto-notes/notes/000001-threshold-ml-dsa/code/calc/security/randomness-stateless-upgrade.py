"""The stateless signer for four parties: an upgrade of the masks acts as a reset, unless labels hold a version.

Run: python3 randomness-stateless-upgrade.py
Models: the pieces, roundings and tests of the printed form, in the clear and with no version in the labels, for nonce 0 of each message. All four
parties move from masks of 18 values on the low part to the printed variant with 27 values and its margins. A corrupt
evaluator asks again for old messages. If another attempt is now the first to pass, it sees psi under two challenges.
Mend: the label of each piece holds the version, so the nonce is new.
"""
from _mldsa65 import *

G = 2 * GAMMA2
FORMS = {1: (-9, 9, 592, 592, 576, 572), 2: (-13, 14, 893, 848, 832, 892)}  # range of a piece; both ends of (T1); offsets of (T2)
draw = lambda *label: np.random.default_rng(list(shake256(repr(label).encode(), 32)))


def first_pass(key, seed, message, form, tagged):
    lo, hi, bottom, top, up, down = FORMS[form]
    tag = form if tagged else 0
    X = draw(seed, tag, message, "nonce").integers(0, 8 * Q, (4, L, N))
    g = (((X << 17) // Q).sum(0) + 1 >> 17) % 8
    shift = (16 * (-apply(key.A, 2 * G * g + G) % Q) + 8 * G) % (16 * Q)
    for a in range(1024):
        r = draw(seed, tag, message, "attempt", a)
        m, m2, u2 = r.integers(-126, 126, (4, L, N)), r.integers(lo, hi, (4, K, N)), r.integers(0, 16, (4, K, N))
        X2 = np.concatenate([16 * ((apply(key.A, X // 8 - m) + m2) % Q) + u2, shift[None]])
        w1 = (((X2 << 15) // Q).sum(0) + 2 >> 15) % 16
        _, c = challenge(message_hash(key.pk, message), w1)
        psi2, ct0 = (X2.sum(0) - 16 * zmul(c, key.s2)) % Q, zmul(c, key.t0)
        y = psi2 + w1 - 8 * G
        hints = (((y + up) // 16 + ct0 > GAMMA2) | (-((down - y) // 16) + ct0 <= -GAMMA2)).sum()
        if psi2.min() >= bottom + 16 * BETA and psi2.max() < Q - top - 16 * BETA and hints <= OMEGA:
            return c, (X.sum(0) + 8 * zmul(c, key.s1)) % Q


def play(seed, tagged, messages=40):
    rng = np.random.default_rng(seed)
    key, moved, won = Key(rng), 0, False
    for n in range(messages):
        (c1, p1), (c2, p2) = (first_pass(key, seed, b"old message %d" % n, form, tagged) for form in (1, 2))
        if (c1 != c2).any():
            moved += 1
            s1 = divide(p1 - p2, 8 * (c1 - c2))
            won = won or (s1 is not None and np.abs(s1).max() <= ETA and forges(key.pk, s1, rng))
    return won, moved


for kind, seed, tagged in [("event", 1, False), ("event", 2, False), ("event", 3, False), ("mend", 1, True)]:
    won, moved = play(seed, tagged)
    report(kind, f"another challenge on {moved} of 40 old messages, seed {seed}", won)
