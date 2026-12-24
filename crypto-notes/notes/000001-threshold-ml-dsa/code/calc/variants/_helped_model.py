"""The session model of proofs/pingo.md, for the rows of proofs/glaze-helpers-whole.md: helpers online and helpers ahead.
Rounds and the bytes sent after the message hold on a ready pool, with spare commitments ready."""
from _few import _fit
from _pingo import *

# deposits for a signer and series, values of the folding, rounds from a call to the response, products for a series
FORMS = dict(plain=(345, 19, 3, 0), coin=(98, 41, 5, 30))
MANY = ((1, 1), (2, 1), (2, 2), (3, 2), (3, 3), (4, 2), (4, 3), (4, 4))


def passing(first, second, whole=(0, 0)):
    """The chance that the format passes. whole: the variances of what the challenge multiplies beside the rests."""
    return HINTS(sqrt(second**2 + 49 * whole[1])) * z_rate(PS, sqrt(first**2 + 49 * whole[0])) - _fit.MARGIN


def hull(points):
    out = []
    for x in sorted(points, key=lambda x: x[:2]):
        if not out or x[1] < out[-1][1]:
            out.append(x)
    return out


def pool_online(t, f, active, n, load, checks, sets, attempts=POOL):
    """(sent, received, rounds) of the fixed part of a pool at a signer that is active in a share load / checks of its blocks."""
    (values, levels), own, kappa = engine_check(active, n, attempts), sets * load / checks, 128 * bits(14, t, f, 43) / 8
    return 32 + 32 * values + 32 * (t - 1) + own * kappa + 32, 32 * t + 32 * values + 32 + (sets * active - own) * kappa + 32 * (f + 1), 30 + levels


def online(t, f, active, top, passes, n, load, checks=1.0, sets=1, cells=1000 * CELLS):
    """(rounds, sent, K, received, sent after the message, attempts used). load and checks are the shares of blocks in which a holder is
    active and in which it is a signer; sets counts the active sets of a pool. All idle signers send gates."""
    p, out, coin, pool = exp(-top) * -expm1(-WINDOW), [], coin_bits(active, n) / 8, pool_online(t, f, active, n, load, checks, sets)
    for K in range(1, int(5 / p) + 5):
        proof = sum(proof_bytes(t, f, active)) + 32 + 64 * ceil(log2(K))
        up = (load * (cells + 2) + checks * (coin + pool[0] / POOL), load * (proof + 1000 * RESPONSE) + checks * 32 * (f + 1), load * 176 + (checks - load) * (f + 1) * 32)
        down = (load * cells + checks * (coin + pool[1] / POOL), (checks * active - load) * proof + checks * (2 * active + 50), active * (128 * checks + load * 48) + 70 * checks)
        for blocks, want in MANY:
            run = lambda per, call, fixed: session(blocks, 1 - (1 - p)**K, passes, (K * per + fixed) / 1000, call / 1000, 0, 2, 2, want)
            out.append((*run(*up), K, run(*down)[1], run(load * 2, up[1], up[2] - load * 128)[1], run(1000, 0, 0)[1]))
    return hull(out)


def pool_ahead(f, n, form, attempts):
    """The fixed part of a pool: (a signer sends, receives, a helper sends, receives, rounds)."""
    t, a, (values, levels), powers = 2 * f + 1, f + 1, engine_check(f + 1, n, attempts), FORMS[form][3] > 0
    kappa, up, down = 128 * bits(14, t, f, 43) / 8, 64 + 32 * values + 32 * (t - 1) + powers * 32 * t, 32 * t + 32 * values + 32 + 32 * a + powers * 64
    return up + kappa + 32 * f, down + f * kappa + 64 * f, up + 32 * a + 32 * (128 * a + 2), down + 64, 1 + max(27 + levels, 32 * powers) + 3


def ahead(f, top, passes, n, form, pool=POOL, turn=1.0, only=None, counts=None):
    """(rounds, a signer sends, a helper sends, a signer receives, a helper receives, sent after the message, attempts prepared, series, calls).
    A series has m blocks of K attempts and ends at a call or with its last block. turn: the share of pools in which a spare holder helps."""
    a, out, (places, values, release, products) = f + 1, [], counts or FORMS[form]
    p, coin, fixed = exp(-top) * -expm1(-WINDOW), coin_bits(a, n) / 8, pool_ahead(f, n, form, pool)
    for K in ([only[0]] if only else range(1, int(5 / p) + 5)):
        hit = 1 - (1 - p)**K
        for blocks, want in (MANY[:1] if only else MANY[:5]):
            run = lambda per_block, call: session(blocks, hit, passes, per_block / 1000, call / 1000, 0, 2, release, want)
            calls = sum(comb(blocks, j) * hit**j * (1 - hit)**(blocks - j) * min(j, want) for j in range(blocks + 1)) / blocks
            for m in ([only[1]] if only else range(1, 13)):
                more = 1 / (1 - (1 - calls)**m)  # series for a call
                size, both = m * K * more, more * products * 32
                body = proof_bytes(2 * f + 1, f, a)[0] + 32 + 64 * ceil(log2(m * K)) + 2 + 32 * values
                late = body + 32 * (products > 0) + 64 + 64 * a + 1000 * RESPONSE
                signer = size * (coin + fixed[0] / pool) + 64 * more + both
                helper = size * (coin + 32 + fixed[2] / pool) + more * 32 * (places * a + 1) + both
                down = size * (coin + fixed[1] / pool) + 64 * f * more + both + f * body + 2 * a + 114 + 32 * (products > 0)
                out.append((*run(K * (1000 * CELLS + 2) + 112, late + signer), turn * run(0, helper)[1], run(K * 1000 * CELLS + 112 * a + 70, down)[1],
                            turn * run(0, size * (coin + fixed[3] / pool) + both)[1], run(2 * K + 48, late)[1], run(0, 1000 * size)[1], run(0, 1000 * more)[1], run(0, 1000)[1]))
    return front(out)


def best(points, rounds):
    """The mix of two schedules at this mean number of rounds with the least price: the bytes of the busiest party plus a tenth of the bytes of both kinds."""
    price = lambda y: np.maximum(y[:, 1], y[:, 2]) + 0.1 * (y[:, 1] + y[:, 2])
    fast, slow = points[points[:, 0] <= rounds], points[points[:, 0] > rounds]
    mixes = [np.vstack([x, x + (slow - x) * ((rounds - x[0]) / (slow[:, :1] - x[0]))]) for x in fast]
    mixes = np.array([y[np.argmin(price(y))] for y in mixes])
    return mixes[np.argmin(price(mixes))]


def front(points):
    """The schedules that no other beats in rounds and in the bytes of both kinds of party."""
    out = np.empty((0, len(points[0])))
    for x in sorted(points):
        if not ((out[:, 1] <= x[1]) & (out[:, 2] <= x[2])).any():
            out = np.vstack([out, x])
    return out
