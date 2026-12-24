"""Costs of the dealt rows of proofs/glaze-helpers-whole.md: 13 of 25 on the engine and the programs of proofs/pingo-wider-check.md, sections 3.2 and 3.6.

Run: python3 helped_dealt_costs.py   (under a minute)

A pool of n attempts has ceil(n / K) blocks, and its last block may be shorter. A dealer sends its whole listing, and a receiver takes its part (specs/glaze-helped-dealt.md, "A deal").
Rounds and the bytes sent after the message hold on a ready pool, with spare commitments ready.
Control: with the counts of the wider scales and the coin as _wider_check.Design counts it, the same sessions return the printed cost row, and they miss it at a level that is a tenth higher.
"""
import _wider_check as W
from _dealt_costs import *
from _helped_model import MANY, POOL, RESPONSE, WINDOW, at_rounds, exp, expm1, hull, np, other, passing, session
from _helped_rows import ROWS as ALL, whole

T, F = 25, 12
path = 64 * ceil(log2(T - F - 2)) * (T - F - 2) / (T - 1)  # a part comes with a path, for eleven receivers of 24


def part(count, a):
    """Values of a deal that a receiver takes, in the mean over the T - 1 other places: one for each sharing below the count, at each member of U outside the coordinate of the sharing."""
    s, out = T - 2 - F, 0
    for size in range(a, 0, -1):
        batch = comb(s, size - 1)
        runs = min((-(-count // batch), count // batch), key=lambda n: n * comb(s, size) + listed(count - n * batch, s, size - 1))  # up at a tie
        used = min(count, runs * batch)
        count, out = count - used, out + used * (s - size + 1)
    return out / (T - 1)


def present(a, chain, K, pool):
    """Bytes (sent by a keeper, received) for an attempt, a call, a block and once for a pool, beside cells and responses."""
    coin, twins, fixed, _ = engine(T, T, chain, a, pool)
    (_, common, kept), (read, lists) = proof(T, F, a, K, BASE, 1), link(T, F, a, ceil(pool / K), BASE, True)
    block, m = EARLY + BASE["late"] + 3 * BASE["fold"], 13 * ceil(pool / K)
    h = ceil(log2(m / 2 + 1))
    deals = 128 + m + TESTS, TESTS * h + ROWS + 3 * (2 * (m + TESTS * (1 + h)).bit_length() + 1)  # the deals of the pool and of the link
    assert lists == 10 * sum(listed(x, T - 2 - F, a) for x in deals)
    call = (T - 1) * (common + path) + F * (10 * part(block + 3, a) + 5 / 8 * part(51, a)) + (T - F - 1) * 10 * part(block, a)
    return coin, (kept + 62 * (F + 1), call + 2 * T + 50), (176 + twins[0], 176 * T + 70 + twins[1]), \
        (32 + fixed[0] + read + lists, 32 * T + fixed[1] + (T - 1) * (read + 10 * sum(part(x, a) for x in deals) + 2 * path))


def earlier(a, chain, K, pool):
    coin, fixed, (up, common, part, _), keys, extra = W.Design(T, F, T, a=a, kappas=1, gates=False, pool=pool).parts(chain, K, 13)
    return coin, (up + keys, (T - 1) * (common + part) + 2 * T + 50), (176 + extra[0], 176 * T + 70 + (T - 1) * extra[1]), fixed[:2]


def schedules(top, passes, chain, bits, a, parts=present, pool=POOL):
    """(rounds, sent, K, received, sent after the message, attempts used, kB of a whole pool sent, received)."""
    p, out = exp(-top) * -expm1(-WINDOW), []
    for K in range(1, int(5 / p) + 5):
        coin, call, block, fixed = parts(a, chain, K, pool)
        all_ = [(pool * x + ceil(pool / K) * (y - z) + w) / 1000 for x, y, z, w in zip(coin, block, (112, 112 * T + 70), fixed)]
        for blocks, want in MANY[:5]:
            run = lambda per, c, b: session(blocks, 1 - (1 - p)**K, passes, (K * per + b) / 1000, c / 1000, 0, 2, 2, want)
            out.append((*run(192 * bits + 2 + coin[0] + fixed[0] / pool, call[0] + 1000 * RESPONSE, block[0]), K, run(192 * bits + coin[1] + fixed[1] / pool, call[1], block[1])[1],
                        run(2, call[0] + 1000 * RESPONSE, 48)[1], run(1000, 0, 0)[1], *all_))
    return hull(out)


found = [[at_rounds(x, 5), other(x, 5, 3)] for x in (schedules(top, 0.928, 15, 11, 4, earlier) for top in (2.05, 2.05 * 1.1))]
ok = [abs(x / 56.7 - 1) < 0.01 and abs(y / 247 - 1) < 0.01 for x, y in found]
print("control: %.1f kB sent and %.0f received against the printed 56.7 and 247; %.1f and %.0f at the higher level" % (*found[0], *found[1]))
print("bits of a cell, a | kB sent by a keeper at 4.5; 5; 6; 8 rounds | at 5 rounds: received, sent after the message, attempts used, kB of commitments | a pool of 1,000: kB sent, received, rounds | a first signature on 45 attempts: sent, received | seeds held")
for r in (r for r in ALL if "d" in r[10]):
    for a in (1, 2, 4, 6):
        args = r[8] / 100, passing(r[5], r[6], whole(r)), r[9], r[11], a
        x, small = schedules(*args), schedules(*args, pool=45)
        first = [(*y[:2], y[1] + y[6] * (1 - y[5] / 45), y[3] + y[7] * (1 - y[5] / 45)) for y in small]
        print(f"{r[11]}, {a} | " + "; ".join(f"{at_rounds(x, n):.1f}" for n in (4.5, 5, 6, 8)) + f" | {other(x, 5, 3):.0f}, {other(x, 5, 4):.1f}, {other(x, 5, 5):.1f}, {0.192 * r[11] * other(x, 5, 5):.1f} | {other(x, 5, 6):.0f}, {other(x, 5, 7):.0f}, "
              f"{engine(T, T, r[9], a, POOL)[3] + 4} | {other(first, 5, 2):.0f}, {other(first, 5, 3):.0f} | {comb(T - 1, a):,}")
raise SystemExit(ok != [True, False])
