"""Freshet: the constants of proofs/freshet-spares.md, and an exhaustive model of the test on spares.

Run: python3 freshet-spares.py

Part 1 gives the counts and sizes for sessions of 1,024 views with 48 spare nonce lots and 15 spare key lots.
Part 2 plays the naming of one dealer over a small field, on all false slots and all sums and showings of corrupt senders. Hashes are ideal: a showing
on an honest dealer stands only on true points, and on a corrupt dealer a corrupt sender's showing stands at will. Where no
polynomial lies within half the distance, the decoder's result ranges over nothing and all polynomials through f rests.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import ceil, comb, log2, prod

Q, XY, XS, VIEWS = 8380417, 48, 15, 1024
slots = lambda f: 3 if f == 3 else min(5, f + 1)
up = lambda x, places: f'{ceil(x * 10 ** places) / 10 ** places:.{places}f}'


def part1():
    print('N: one session: views, chance of a false key | all sessions with the rule: views, keys, retirements | showing B;'
          ' showings and MB with the rule, and without. Bounds are rounded up.')
    for n in (4, 10, 25, 37, 100):
        f = (n - 1) // 3
        t, d, keys = n - f, f + 1, VIEWS // (1024 if f <= 12 else 512 if f <= 21 else 256)
        ny, m = -(-VIEWS * d // n), min(f + 1, max(4, -(-f // 2)))
        my = ny + XY
        gamma = 1 - F(max(my, 1 + XS, n), Q)
        rho = 1 / (gamma * (1 + XS))
        once = f * max(k * prod(1 - k * gamma / (my - j) for j in range(XY)) for k in range(1, ny + 1))
        key = sum(comb(f, j) * F(1, 16) ** j * F(15, 16) ** (f - j) * (1 - F(comb(t, d), comb(t + j, d))) for j in range(f + 1))
        views, spoiled = f * (my / (gamma * XY) - 1), f * d * rho / (gamma * t * (1 - rho))
        lots, spares = keys * (1 + XS) + my, keys * XS + XY
        size = 48 * lots + spares * (32 + 736 * -(-5 // slots(f)))
        most, before = f * (n + t), f * t + f * (n - 2 * f)
        print(f'{n}: {up(once, 1)}, {float(key):.2f} | {up(views, 0)}, {up(spoiled, 2)}, {up(views / m + spoiled, 1)}'
              f' | {size}; {most}, {most * size / 1e6:.1f}; {before}, {before * size / 1e6:.1f}')
    for n in (25, 128):
        print(f'N = {n}: log2 of 6 f / q^2 = {log2(6 * ((n - 1) // 3)) - 2 * log2(Q):.2f}')
    assert all(n - (n - 1) // 3 > (n - 1) // 3 + slots((n - 1) // 3) - 1 for n in range(4, 129))


class Toy:
    def __init__(self, n, p):
        self.n, self.p, self.f = n, p, (n - 1) // 3
        self.nu = slots(self.f)
        self.inv = [0] + [pow(x, -1, p) for x in range(1, p)]
        self.memo = {}

    def rests(self, delta):
        """The rests of true sums when the dealt slots depart from the true ones by the polynomial delta."""
        out = {}
        for l in range(1, self.n + 1):
            v = 1
            for s in range(1, self.nu + 1):
                v = v * (l + s) % self.p
            out[l] = sum(c * l ** k for k, c in enumerate(delta)) * self.inv[v] % self.p
        return out

    def curves(self, pts):
        """For each polynomial of degree f - 1 through f of the points, the parties that lie on it."""
        if pts not in self.memo:
            found = set()
            for base in combinations(pts, self.f):
                on = []
                for x, y in pts:
                    v = 0
                    for a, b in base:
                        for c, _ in base:
                            if c != a:
                                b = b * (x - c) * self.inv[(a - c) % self.p]
                        v += b
                    if v % self.p == y:
                        on.append(x)
                found.add(frozenset(on))
            self.memo[pts] = found
        return self.memo[pts]

    def decoded(self, pts):
        near = [c for c in self.curves(pts) if 2 * (len(pts) - len(c)) <= len(pts) - self.f]
        return near or [frozenset()] + list(self.curves(pts))

    def flat(self, pts):
        return len(pts) <= self.f or any(len(c) == len(pts) for c in self.curves(pts))

    def judge(self, sent, stands, shown, rule):
        """All outcomes (passes, named). sent holds the rests by repeat, stands the senders whose showing stands, shown all that show."""
        senders, out = frozenset(x for x, _ in sent[0]), set()
        for found in product(*map(self.decoded, sent)):
            fit = senders.intersection(*found)
            if len(fit) >= 2 * self.f:
                named = bool(stands - fit)
                out.add((not named, named))
                continue
            asked = {'all': stands, 'untested': shown}.get(rule, stands & frozenset(sorted(senders)[:self.f + 1]))
            named = {'none': False, 'failure': True}.get(rule)
            if named is None:
                named = not all(self.flat(tuple(pt for pt in pts if pt[0] in asked)) for pts in sent)
            out.add((False, named))
        return out

    def moves(self, corrupt, repeats):
        """Each corrupt party is silent, or sends any sums and shows or not."""
        one = [None] + [(y, s) for y in product(range(self.p), repeat=repeats) for s in (False, True)]
        return product(one, repeat=len(corrupt))

    def play(self, deltas, corrupt, late, rule, honest_dealer):
        true = [self.rests(d) for d in deltas]
        good = [l for l in range(1, self.n + 1) if l not in corrupt and l not in late]
        for move in self.moves(corrupt, len(deltas)):
            came = {l: m for l, m in zip(corrupt, move) if m}
            if len(good) + len(came) <= 2 * self.f:
                continue
            sent = [tuple(sorted([(l, t[l]) for l in good] + [(l, m[0][r]) for l, m in came.items()])) for r, t in enumerate(true)]
            ok = lambda l, m: m[1] and (not honest_dealer or all(m[0][r] == t[l] for r, t in enumerate(true)))
            stands, shown = (frozenset(good) | {l for l, m in came.items() if test(l, m)} for test in (ok, lambda l, m: m[1]))
            yield from self.judge(sent, stands, shown, rule)


def part2(n, p, repeats, sets):
    toy = Toy(n, p)
    zero = (0,) * toy.nu
    lead = lambda d: next(c for c in d if c) == 1
    every = list(product(range(p), repeat=toy.nu))
    # The first repeat that departs may be scaled to a leading one, since all tests are linear.
    false = [(zero,) * r + (d,) + rest for r in range(repeats) for d in every if d != zero and lead(d)
             for rest in product(every, repeat=repeats - r - 1)]
    print(f'N = {n}, field of {p}, repeats {repeats}, {len(false)} false dealings, corrupt sets {sets}')
    for rule, text in (('all', 'the rule'), ('none', 'control, no showings'), ('few', 'control, f + 1 senders asked'),
                       ('failure', 'control, named on failure'), ('untested', 'control, sums of showings not tested')):
        toy.memo = {}
        bad = [o for c in sets for d in false for o in toy.play(d, c, (), rule, False)]
        timely = [o for c in sets for o in toy.play((zero,) * repeats, c, (), rule, True)]
        late = [o for c in sets for k in range(1, toy.f + 1) for w in combinations([l for l in range(1, n + 1) if l not in c], k)
                for o in toy.play((zero,) * repeats, c, w, rule, True)]
        counts = (sum(a for a, _ in bad), sum(not b for _, b in bad), sum(not a for a, _ in timely), sum(b for _, b in timely + late))
        print(f'  {text}: false dealer passes {counts[0]}, unnamed {counts[1]} of {len(bad)}; honest dealer on time fails {counts[2]}'
              f' of {len(timely)}; named, late replies included, {counts[3]} of {len(timely + late)}')
        assert counts[0] == counts[2] == 0 and (counts[1] > 0) == (rule in ('none', 'few'))
        assert (counts[3] > 0) == (rule in ('failure', 'untested') and n == 7)


part1()
part2(4, 7, 2, [(1,), (3,)])
part2(7, 11, 1, [(1, 2), (3, 6)])
