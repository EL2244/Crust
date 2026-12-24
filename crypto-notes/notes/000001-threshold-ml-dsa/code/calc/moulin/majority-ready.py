"""Why a batch of helped Moulin is ready only after the deposit (specs/moulin-helped.md, section 3). At 2 of 3 with f = 1, signer i
and helper j are honest and signer c is corrupt. If j has spent an attempt before it deposits, and then deposits zeros for it, the
coordinator reads the mask of the check on w from its view, and a false commitment passes Verdict at i. The field of the MAC on w is
read as F_q, and pads with c are left out, since the coordinator knows them. The control is a true term.

Run: python3 majority-ready.py
"""
import random

Q, SIZE, RUNS = 8380417, 8, 200
HOLDERS = (1, 2, 3)


def weight(points, i):
    """The Lagrange weight at 0 of i among the points."""
    r = 1
    for k in points:
        if k != i:
            r = r * k * pow(k - i, -1, Q) % Q
    return r


def share():
    """A uniform value and its shares of degree 1."""
    s, a = random.randrange(Q), random.randrange(Q)
    return s, {k: (s + a * k) % Q for k in HOLDERS}


def passes(zeros):
    i, c, j = random.sample(HOLDERS, 3)
    signers = (i, c)
    w, key = [share() for _ in range(SIZE)], [share()[1] for _ in range(SIZE)]
    mask, verdict_key = share()[1], share()[1]
    pad1, pad2 = random.randrange(Q), random.randrange(Q)
    product = lambda k: weight(HOLDERS, k) * sum(key[t][k] * w[t][1][k] for t in range(SIZE))
    term_i, term_j = product(i) + pad1, (0 if zeros else product(j)) - pad1
    part = lambda k: weight(HOLDERS, k) * verdict_key[k] * mask[k]
    # Round 1 shows the share of w of the one honest signer, and the coordinator reports a multiple of it.
    scale = weight(HOLDERS, i) * pow(weight(signers, i), -1, Q)
    report = [scale * w[t][1][i] % Q for t in range(SIZE)]
    false = any(report[t] != w[t][0] for t in range(SIZE))
    round2 = term_i - weight(signers, i) * (sum(key[t][i] * report[t] for t in range(SIZE)) + mask[i])
    # The coordinator forms the opening from its view alone.
    opened = round2 + term_j - weight(signers, c) * mask[c]
    kept = part(i) + pad2 + opened * weight(signers, i) * verdict_key[i]
    total = part(j) - pad2 + part(c) + opened * weight(signers, c) * verdict_key[c]
    return false and (kept + total) % Q == 0


random.seed(1)
for zeros, what in ((True, "the helper deposits zeros for a spent attempt"), (False, "control, a true term")):
    print(f"{what}: {sum(passes(zeros) for _ in range(RUNS))} of {RUNS} false commitments pass Verdict")
