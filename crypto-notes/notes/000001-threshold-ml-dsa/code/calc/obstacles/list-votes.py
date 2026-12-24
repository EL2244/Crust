#!/usr/bin/env python3
"""Numbers for ideas/chain/obstacles.md#shorter-consensus-votes.

    python3 list-votes.py          rows: name, value, unit, how it is formed

N = 3f + 1 validators, quorum T = N - f. One link delay is D = 50 ms, and an uplink carries
125,000 bytes a millisecond (1 Gbit/s). A kB is 1,000 bytes. The model of the lags is in
proofs/list-limits.md. The first two blocks end with controls that must come out the other way.
"""
import math

# ML-DSA-65 (FIPS 204, Tables 1 and 2).
SIG, K, L, DEG = 3309, 6, 5, 256
Q, GAMMA1, BETA, LAMBDA = 8380417, 2**19, 196, 192
GAMMA2 = (Q - 1) // 32
RATE, D = 125000, 50.0


def row(name, value, unit, how):
    print(f"{name:<30} {value:>12} {unit:<6} {how}")


def shape(n):
    f = (n - 1) // 3
    return f, n - f, (n + 7) // 8  # faults, quorum, bytes of a bitmap


def entropy():
    """Bytes of min-entropy in the response of a signer that draws its nonce uniformly."""
    p = 1 / 5.14  # expected attempts with all four tests (Kwiatkowski, ePrint 2026/2456)
    keep = lambda gamma: (2 * (gamma - BETA) - 1) / (2 * gamma)
    norms = keep(GAMMA1) ** (DEG * L) * keep(GAMMA2) ** (DEG * K)  # the two norm tests alone
    assert 0.99 * norms < p < norms
    bits = lambda p: DEG * L * math.log2(2 * GAMMA1) - math.log2(1 / p) - 2 * LAMBDA
    row("pass-rate", f"{p:.3f}", "ratio", f"1 / 5.14; the two norm tests alone pass {norms:.4f}")
    row("vote-entropy", f"{bits(p) / 8:.1f}", "B", "(25,600 - log2(1/p) - 384) / 8")
    assert bits(2**-7) / 8 >= 3151 > bits(2**-9) / 8
    row("vote-entropy-floor", 3151, "B", "holds for every pass rate of 2^-8 or more")
    slack = lambda p: 33 * (bits(p) - 8 * 3151) - 1
    row("slack-bits-100", f"{slack(p):.0f}", "bits", "f (h - 8L) - 1, the exponent of the error term")
    assert slack(1 / 16) == 131 and slack(2**-8) == -1  # control: no bound is left at p = 2^-8
    return 3151


def phase(n, far, fresh, holder_knows=True):
    """Time in ms for one holder to send the bitmap and fresh bytes to each near peer that lacks them."""
    f, t, bitmap = shape(n)
    peers = t - far - 1 if holder_knows else 3 * f - far
    return peers * (bitmap + fresh) / RATE


def worst(n, lag):
    f = shape(n)[0]
    return max((lag(far), far) for far in range(f + 1))


def bandwidth(low):
    """Lags behind BLS with bandwidth alone. far honest validators are far, and as many cheaters count."""
    for n in [25, 100]:
        f = shape(n)[0]
        row(f"bound-view-{n}", f"{f * f * low / RATE:.1f}", "ms", "f^2 L / rate")
        row(f"bound-final-{n}", f"{2 * f * f * low / RATE:.1f}", "ms", "2 f^2 L / rate")
        row(f"lists-final-{n}", f"{worst(n, lambda a: 2 * phase(n, a, a * SIG))[0]:.1f}", "ms", "two phases of whole signatures, worst count of far validators")
    n, f = 100, 33
    lists = worst(n, lambda a: 2 * phase(n, a, a * SIG))[0]
    row("relay-gain-100", f"{lists - 2 * f * f * low / RATE:.1f}", "ms", "lists less the bound")
    row("proof-room-100", round(f * low / 1000), "kB", "f L: a shorter proof in place of the list lags less than the bound")
    row("forward-early-100", f"{worst(n, lambda a: phase(n, a, a * SIG))[0] - D:.1f}", "ms", "cheaters vote on time and the holder forwards on receipt: finality at 2d + one upload, less 3d")
    row("capped-final-100", f"{2 * f * f * 2282 / RATE:.1f}", "ms", "2 f^2 x 2,282 / rate")

    def opening(size):  # min(a, f - a) cheaters that skipped notarize bring a signature too
        return lambda a: phase(n, a, a * SIG) + phase(n, a, a * size + min(a, f - a) * SIG)
    lag, at = worst(n, opening(24 + 24 + 16 * 24))
    row("openings-final-100", f"{lag:.1f}", "ms", f"finalize votes of 432 bytes, worst at {at} far validators")
    row("openings-calm", f"{100 * 432 / (2 * SIG):.1f}", "%", "432 bytes on top of two stock votes")
    # Controls: lists pass one delay from 21 far validators on, and not at 20.
    assert 2 * phase(n, 20, 20 * SIG) < D < 2 * phase(n, 21, 21 * SIG)
    assert opening(SIG)(f) == 2 * phase(n, f, f * SIG)
    assert 44**2 * low / RATE <= D < 45**2 * low / RATE  # the premise of the bound ends at f = 44


def full(n, far, check):
    """Lags of plain lists with verification on 8 cores and the time to send own votes. check is the
    time to verify one vote, in ms."""
    f, t, bitmap = shape(n)
    peers = t - far - 1
    batch = lambda k: math.ceil(k / 8) * check

    def step():
        send_own = (n - 1 - far) * SIG / RATE
        push = peers * (bitmap + far * SIG) / RATE
        c_all = batch(far)
        return send_own + min(c_all + push + c_all, max(push, c_all) + 2 * check) if far else send_own

    view = step()
    return view, view + step()


def with_checks():
    stock = 0.069  # ML-DSA-65 verify (Dilithium round 3, 179,424 cycles at 2.6 GHz)
    n = 100
    lists = max(full(n, a, stock)[1] for a in range(34))
    row("full-lists-100", f"{lists:.1f}", "ms", "plain lists with verification")


def calm():
    n, (f, t, bitmap) = 100, shape(100)
    row("votes-stock-100", round(2 * (n - 1) * SIG / 1000), "kB", "2 (N - 1) x 3,309")
    row("list-100", round((bitmap + t * SIG) / 1000), "kB", "bitmap and T signatures")


low = entropy()
bandwidth(low)
with_checks()
calm()
