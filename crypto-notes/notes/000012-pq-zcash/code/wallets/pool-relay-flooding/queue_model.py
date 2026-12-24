# queue_model.py: mean waits in the long run, for the first stage. Blocks are Poisson with mean gap 75 s, all
# payments lie in one band and all miners are alike. After checking the parent, a miner builds templates as in P5.
# A list takes a fixed time plus a time in proportion to its payments, t_c in all for a full template of two lists.
import random

CAP = 1250          # payments in a full block of load.py's runs
TWO_LISTS = 1009 / 1337   # share of a full template from which two lists are needed, in groups
FIXED = 0.09        # fixed time of a list as a share of t_c, from a line through the long lists of build_times.out


def wait(rate, t_c, check=1, void=False, blocks=40_000):
    """Mean wait in seconds. With void, a replacement always voids the first list."""
    rng = random.Random(1)
    def build(k): return t_c * (FIXED * (1 + (k > TWO_LISTS * CAP)) + (1 - 2 * FIXED) * k / CAP)
    left = area = mined = 0
    for _ in range(blocks):
        gap, now, n = rng.expovariate(1 / 75), check, 0
        k = min(left, CAP)
        first = k / 2 if k > TWO_LISTS * CAP else 0
        if first:
            now += build(first)
            n = first if now < gap else 0
        while True:
            k = min(left + rate * now, CAP)
            end = now + build(k - (0 if void else first))
            if end > gap: break
            n, now = k, -(-end // 10) * 10        # the next build starts at a tick
            if k == CAP: break
        area += left * gap + rate * gap * gap / 2
        left += rate * gap - n
        mined += n
    return 'unbounded' if left > 50 * CAP else '%.0f s' % (area / mined)


for check in 1, 4, 8:
    for void in False, True:
        for rate in 10, 12:
            print('check %d s, first list %s, %d per second:' % (check, 'voided' if void else 'kept', rate),
                  ', '.join('t_c %d: %s' % (t_c, wait(rate, t_c, check, void)) for t_c in (1, 15, 20, 25, 32)))
