#!/usr/bin/env python3
"""A price that follows the load, under a miner who fills its own blocks (Appendix F, relay, Section 4).

The load counter and the price b are those of the cell design (A.9). Demand is a fluid: at price b, cells worth
load * (b / b_min)^-elasticity of a block arrive per block interval, and intervals are exponential. A version
takes the default anchor h and expiry x of Appendix A, Section 9. It is lost if it is not mined by x or, where
wallets renew, by x + 64. A renewal pays the price of its own heights. Blocks take from all waiting versions alike.
Two rules are compared. Without a burn, the price is read at h and the miner keeps the whole fee. With a burn,
it is read at x - G, the miner keeps b_min a position and the excess is burned. The output is in moving_price.out."""
from math import exp, log, sqrt
from random import Random

B, B_MIN, G = 760, 1000, 128
W = 64 * B
TOP = 26 * W  # the greatest multiple of W with a price below 2^36


def price(counter):
    return (B_MIN << counter // W) * (W + counter % W) // W


def default_heights(tip):
    h = 8 * ((tip - 10) // 8)
    return h, (h + G + 1) // 64 * 64 - 1


def run(burn, share, fills, load, elasticity, blocks, warm, seed=1, renew=False):
    """load is a function of the height. Returns the geometric mean and the last value of b / b_min, the deviation
    of log2 b, the share of cells lost, the mean price paid, and the miner's net income per block in B * b_min."""
    rng = Random(seed)
    history = [B_MIN] * (2 * G)
    counter, pending = 0, {}  # pending cells by expiry, price and whether they may still be renewed
    arrived = lost = paid = mined = income = s1 = s2 = 0
    for t in range(2 * G, 2 * G + blocks):
        counted = t >= 2 * G + warm
        h, x = default_heights(t - 1)
        b = history[x - G if burn else h]
        new = rng.expovariate(1) * load(t - 2 * G) * B * (b / B_MIN) ** -elasticity
        pending[x, b, renew] = pending.get((x, b, renew), 0) + new
        for key in [k for k in pending if k[2] and k[0] - t < 9]:  # renewed at x - 9, under the anchor x - 23
            again = key[0] + 64, history[key[0] + 64 - G if burn else key[0] - 23], False
            pending[again] = pending.get(again, 0) + pending.pop(key)
        for key in [k for k in pending if k[0] < t]:
            lost += counted * pending.pop(key)
        total = sum(pending.values())
        taken = min(B, total)
        fees = sum(cells * p for (_, p, _), cells in pending.items()) * taken / total
        for key in pending:
            pending[key] *= 1 - taken / total
        filler = 0
        if rng.random() < share:
            filler = B - taken if fills else 0
            # Filler takes the cheaper of the expiries that this height accepts.
            least = t // 64 * 64 + 63
            cheapest = min(history[y - G] for y in (least, least + 64) if y - G < t)
            net = taken * B_MIN - filler * (cheapest - B_MIN) if burn else fees
            income += counted * net / (B * B_MIN)
        counter = min(TOP, max(0, counter + 2 * round(taken + filler) - B))
        history.append(price(counter))
        if counted:
            level = log(history[-1] / B_MIN)
            arrived, paid, mined, s1, s2 = arrived + new, paid + fees, mined + taken, s1 + level, s2 + level * level
    n = blocks - warm
    return dict(mean=exp(s1 / n), last=history[-1] / B_MIN, dev=sqrt(max(0, s2 / n - (s1 / n) ** 2)) / log(2),
                lost=lost / arrived, paid=paid / mined / B_MIN, income=income / n)


def steady(load):
    return lambda t: load


print('Blocks of B = %d cells, G = %d. Prices are in b_min, and loads in blocks.' % (B, G))
print('\nNo burn, fixed demand, a miner of share a fills its blocks. Other cells arrive at l a block.')
print('    a      l  a+(1-a)l  price after 20,000 blocks')
for a in 0.1, 0.3, 0.4:
    edge = (0.5 - a) / (1 - a)
    for l in edge - 0.05, edge - 0.02, edge + 0.02, edge + 0.05:
        print('%5.2f %6.3f %9.3f  %.4g' % (a, l, a + (1 - a) * l, run(False, a, True, steady(l), 0, 20000, 0)['last']))
print('threshold (1/2 - a)/(1 - a) at a = 0.3: %.4f = 2/7' % (0.2 / 0.7))

print('\nDoes filling pay? Elasticity 0.5, 40,000 blocks. Income is the miner\'s, net, per block of the chain.')
print('rule        a  load   mean price: honest  fills   income: honest   fills')
for burn in False, True:
    for a in 0.1, 0.3, 0.4:
        for load in 0.2, 0.4, 1.0:
            x, y = (run(burn, a, fills, steady(load), 0.5, 40000, 10000) for fills in (False, True))
            print('%-8s %4.1f %5.1f %20.2f %6.2f %16.3f %7.3f'
                  % ('burn' if burn else 'no burn', a, load, x['mean'], y['mean'], x['income'], y['income']))

print('\nThe price read at x - G, with honest miners. Demand at b_min is four times the target of half a block.')
print('elasticity  balance  mean price  deviation of log2  lost  lost if wallets renew')
for e in 0.25, 0.5, 1, 2, 3, 4, 8:
    r, again = (run(True, 0, False, steady(2.0), e, 40000, 10000, renew=renew) for renew in (False, True))
    print('%10.2f %8.2f %11.2f %18.3f %5.1f%% %21.1f%%'
          % (e, 4 ** (1 / e), r['mean'], r['dev'], 100 * r['lost'], 100 * again['lost']))

print('\nThe same after a step in demand, from a quarter of a block to five blocks, at elasticity 1 (balance 10).')
for renew in False, True:
    print('wallets renew once' if renew else 'no renewals')
    print('blocks after the step  mean price  deviation of log2  lost')
    for start, stop in (0, 500), (500, 1000), (1000, 2000), (2000, 10000):
        r = run(True, 0, False, lambda t: 0.25 if t < 1000 else 5.0, 1, 1000 + stop, 1000 + start, renew=renew)
        print('%9d to %8d %11.2f %18.3f %5.1f%%' % (start, stop, r['mean'], r['dev'], 100 * r['lost']))
r = run(True, 0, False, lambda t: 0.25 if t < 1000 else 5.0, 0, 11000, 3000, renew=True)
print('At a constant price the demand stays at five blocks, and %.0f%% is lost.' % (100 * r['lost']))
