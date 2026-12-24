# The locks of Section H: the schedule of Theorem 2(d), its simulation, the lower bounds and late challenges.
from math import cosh, log, log2
from draw import BLOCKS as X, PER_BLOCK as n, DRAW

LN2 = log(2)
K_UNIFORM = 2 * LN2
K_GENERAL = K_UNIFORM * cosh(1)
BITS = 132                     # k = 132 ln 2
K_PRIME, STAGES = 106 * LN2, 2**22   # 4 M e^k' = 2^130 runs
HARMONIC = log(X) + 0.5772156649 + 1 / (2 * X)
GRID = [0.1 * (X / 0.1) ** (i / 2000) for i in range(2001)]
SUPPLY, CAP = 21e6, 0.2        # coins; cap of one transaction


def part_a(k2, draws, K, eta, rho):
    """The minimum over Y in Theorem 2(a)."""
    return min(eta * Y + k2 * max(0, log(X) - 1 - log(1 + Y) - rho * HARMONIC) ** 2 / K**2 / draws for Y in GRID)


def lower_bound(draws, K):
    """Theorem 2(a) for small items, and for n items per block, with eta and gamma optimized."""
    small, at = max((part_a(K_PRIME * (1 - h / 100), draws, K, h / 100, 0), h) for h in range(2, 60))
    best = 0
    for h in range(max(2, at - 6), at + 7, 2):
        for gamma in (.02, .03, .04, .05, .06, .08, .1, .12, .15, .2, .25, .3, .35, .4, .5):
            eta = h / 100
            k2 = K_PRIME * (1 - eta) / (1 + gamma)
            omega = gamma**2 * k2 / (3 * log(8 * STAGES))
            rho = min(1, draws / (omega * n))
            best = max(best, (1 - gamma) * part_a(k2, draws, K, eta, rho) - 2 * log(8) / (gamma**2 * n))
    return small, best


def counter(bits, draws):
    """Theorem 2(d) at its best segment: (average lock, d0, tau)."""
    def at(j):
        r = 22 - j
        tau = (r / 2 + 1) / draws
        return 2**j / 2 + bits * LN2 * tau * r / 2, 2**j, tau
    return min(at(j) for j in range(2, 17))


def simulate(tau, d0, most):
    """The same schedule with at most `most` draws per block. An audit's bound falls as its draws are published.
    Returns draws used per block, average lock, peak lock and the fraction of full blocks.
    The last audit is published for one segment only, so fewer draws are used than the budget allows."""
    R, room, steps = BITS * LN2 * tau, most * d0, 4
    running, finished = {}, {}       # by level: [draws needed, draws published, lock taken over], or the final lock
    used = total = peak = full = 0

    def lock_of(job):
        return min(job[2], R * job[0] / max(job[1], 1e-9))

    def standing():
        return sum(finished.values()) + sum(map(lock_of, running.values()))

    for m in range(1, X // d0 + 1):
        level = (m & -m).bit_length() - 1
        old = sum(lock_of(running.pop(j)) if j in running else finished.pop(j) for j in range(level))
        need, space, wait = 2**level * d0 / tau, room, 0
        if need > room / 2 and level > 0 and d0 > R:
            # First audit the newest segment alone, so that its lock falls from d0 to R.
            space -= d0 / tau
            used += d0 / tau
            old += R
            wait = (d0 - R) * min(1, d0 / tau / room)
        else:
            old += d0
        running[level] = [need, 0, old]
        for q in range(steps):
            left, before = space / steps, standing()
            for j in sorted(running):
                job = running[j]
                x = min(left, job[0] - job[1])
                job[1] += x
                left -= x
                used += x
                if job[1] >= job[0] - 1e-9:
                    finished[j] = min(R, job[2])
                    del running[j]
            busy, after = 1 - left / (space / steps), standing()
            full += busy / steps
            # The new segment is fully locked, and two blocks pass before an audit starts.
            total += (after + (before - after) * busy / 2 + (q + .5) / steps * d0 + 2) / steps
            peak = max(peak, after + (q + 1) / steps * d0 + 2)
        total += wait
    segments = X // d0
    return used / X, total / segments, peak, full / segments


def late(draws):
    """Proposition 2: the waiting batch plus the reserve, at the best batch length."""
    return min(((d + 1) / 2 + BITS * LN2 * d / (int(draws * d) - 1), d) for d in range(1, 2000) if int(draws * d) >= 2)


def share(blocks):
    return 100 * blocks * n * CAP / SUPPLY


kB = DRAW / 1000
print('draw %d bytes; 100 blocks of caps are %.2f%% of the supply, and %.0f are all of it' % (DRAW, share(100), SUPPLY / n / CAP))
for budget in (8, 60, 1000):
    draws = budget / kB
    lock, d0, tau = counter(BITS, draws)
    burst = simulate(tau, d0, 4000 / kB)
    flat = min((simulate((log2(X / d) / 2 + 1) / draws * c, d, draws) for d in (d0, 2 * d0) for c in (.8, 1, 1.2)), key=lambda s: s[1])
    uniform, general = lower_bound(draws, K_UNIFORM), lower_bound(draws, K_GENERAL)
    print('\nbudget %d kB: draws %.3g, d0 %d, tau %.3g, audits per item %.1f' % (budget, draws, d0, tau, log2(X / d0) / 2 + 1))
    print('  Theorem 2(d): average %.0f; with g = 40: %.0f' % (lock, counter(BITS - 40, draws)[0]))
    print('  bursts of 4 MB: average %.0f (%.1f%% of supply), peak %.0f (%.1f%%), used %.0f kB, full blocks %.1f%%'
          % (burst[1], share(burst[1]), burst[2], share(burst[2]), burst[0] * kB, 100 * burst[3]))
    print('  no block over budget: average %.0f, peak %.0f, used %.0f kB' % (flat[1], flat[2], flat[0] * kB))
    print('  lower bound, rounded down: uniform %d, all %d; small items: uniform %d, all %d' % (uniform[1], general[1], uniform[0], general[0]))
    print('  bursts over the uniform bound: %.2f; small items %.2f' % (burst[1] / uniform[1], burst[1] / uniform[0]))
    print('  P2 with g = 0: average %.0f; with draws 288/89 times as large: %.0f (%.1f%% of supply)'
          % (counter(256, draws)[0], counter(256, draws * 89 / 288)[0], share(counter(256, draws * 89 / 288)[0])))
    late_lock, batch = late(draws)
    s = int(draws * batch)
    reserve = BITS * LN2 * batch / (s - 1)
    print('  late challenges: %.1f at batch length %d' % (late_lock, batch))
    print('    s %d, reserve %.1f; one rerun per batch gains d0 / (4 s^2), which passes the reserve in %.1f days'
          % (s, reserve, reserve * 4 * s * s * 75 / 86400))
    print('  last audit: 2^%.1f draws, %.0f GB; draws over k\' = 2^%.1f' % (log2(X / tau), X / tau * kB / 1e6, log2(X / tau / K_PRIME)))
    print('  bytes per transaction, with 34 for tags and caps: average %.0f, bursts %.0f, stored %.0f'
          % (budget * 1000 / n + 34, 4e6 / n + 34, DRAW / tau / n + 34))
    print('  at 50,000 per second: %.0f%% of supply' % (500 * share(burst[1])), flush=True)
