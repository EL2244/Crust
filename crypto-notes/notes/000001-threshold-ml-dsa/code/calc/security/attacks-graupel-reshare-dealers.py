"""Graupel's resharing: with too few dealers, or a dealer named twice, the public lists of failed runs give the key.

Run: python3 attacks-graupel-reshare-dealers.py   (about three minutes on four cores, 2 GB)
Parties: those of _graupel_reshare.py. T - 1 old parties are corrupt and follow the steps. The new committee is 2 of 2
and honest. Operators tell the request anew for each run.
Rules: two parts of R1, each dropped alone: S lists T or more parties; S rises strictly.
Move: on such a list the new sharing holds (a / d) ok plus a vector that the corrupt shares give. The lists' value at 0,
less known terms and times d, is the integer a <wt, e> + d bl for the errors e of the zero rows and the blinds bl. So
<wt, e> shows modulo d. The run then fails R5, and the old shares stand.
  Large d: <wt, e> is exact, which is a linear equation on ok at each prime, so n / 40 runs suffice on a ring of degree n.
  d = 61: equations modulo 61 on the 3 n errors, which are smaller than 30, so 3 n / 40 runs suffice.
The counts are those of plain elimination. A search over the last few values of ok can save a run.
A dealer that is named twice runs once, and the coordinator sends each of its messages for both places. At 2 of 3 this
gives d = 2, and only a dealer that is named many times gives exact equations.
"""
from fractions import Fraction
from math import log2, prod
from multiprocessing import Pool

from _graupel_reshare import *


class World:
    def __init__(self, T, N, corrupt, S, components, drop):
        self.deal = Deal(T, N, "dealers", components)
        self.move, self.S, self.drop, n = Move(self.deal, 2, 2, "dealers"), S, drop, self.deal.ring.n
        weight = lambda points, x, a: prod(Fraction(x - k, a - k) for k in points if k != a)
        self.factor = sum(weight(S, 0, j) * weight([0] + corrupt, j, 0) for j in S)
        on = lambda c: sum(weight_at(S, 0, j) * weight_at([0] + corrupt, j, c) for j in S)
        self.known = sum(read_q(self.deal.records[c]["share"], n) * scalar(on(c)) % M6 for c in corrupt) % M6

    def run(self, number):
        """One run. Gives the weights, <wt, e> modulo d, <wt, ct0> and the check at which the new parties stop."""
        relay, olds, news = self.move.start(self.S, number, self.drop, olds=sorted(set(self.S)))
        by = {p.S[p.place]: p for p in olds}
        twice = lambda sent: [sent[j] for j in self.S]
        replies = relay.after1(twice({j: p.step1() for j, p in by.items()}) + [p.step1() for p in news])
        replies = relay.after2(twice({j: p.step2(replies[p.place]) for j, p in by.items()})
                               + [p.step2(replies[p.place]) for p in news])
        replies = relay.after3(twice({j: p.step3(replies[p.place]) for j, p in by.items()}))
        fresh, lists = to_lists(relay, news, replies)
        try:
            store(relay, news, lists)
            stop = None
        except Refuse as refused:
            stop = str(refused)
        loaded, a, d = self.deal.loaded, self.factor.numerator, self.factor.denominator
        wt = weights_of(relay.rid, fresh, self.move.n)
        first = weighed(loaded, wt, 0 * self.known)
        value = through({i + 1: read_q(x, BLINDS) for i, x in enumerate(lists)}, 0) - weighed(loaded, wt, self.known)
        whole = centred((crt(value % M6) * d + crt(first) * a) % Q, Q)
        return wt, centred(whole * pow(a, -1, d) % d, d).astype(np.int64), first, stop

    def on_key(self, number):
        wt, x, first, stop = self.run(number)
        return rows_on(self.deal.loaded, wt).astype(np.int32), (x - first[0]) % QS[0], stop

    def on_errors(self, number):
        wt, x, _, stop = self.run(number)
        return (wt % 61).astype(np.int32), x % 61, stop

    def true(self, rows, values):
        """Judge: how many equations hold on the true opening key."""
        ok = self.deal.ring.ev1(self.deal.secret["ok"], 0).ravel()
        return int(((rows.astype(np.int64) * ok % QS[0]).sum(axis=1) % QS[0] == values).sum())


def gather(kind, runs, unknowns):
    system, stops = np.empty((BLINDS * runs, unknowns + 1), dtype=np.int32), set()
    with Pool(4) as pool:
        for k, (rows, values, stop) in enumerate(pool.imap(kind, range(runs))):
            system[BLINDS * k:BLINDS * k + BLINDS] = np.hstack([rows, values[:, None]])
            stops.add(stop)
    return system, stops


def key(number):
    return world.on_key(number)


def errors(number):
    return world.on_errors(number)


def refused(*world):
    try:
        World(*world).run(0)
    except Refuse as stop:
        return str(stop)


def take_key(name):
    n, loaded = world.move.n, world.deal.loaded
    runs = -(-n // BLINDS)
    system, stops = gather(key, runs, n)
    found = solve_large(system, QS[0])
    ok = centred(loaded.ring.co1(found[0], 0), QS[0])
    report("play", f"{name}, degree {n}: {runs} runs, each stopped at {stops}, give ok and a forgery",
           (ok == world.deal.secret["ok"]).all() and forges(world.deal.pk, s1_from_ok(loaded, ok)))


C, FEW, TWICE = list(range(10, 26)), list(range(1, 17)), list(range(1, 10)) + [18, 19, 20, 21, 22, 23, 24, 25, 25]
for S in (FEW, TWICE):
    stop = refused(17, 25, C, S, 6, [])
    report("control", f"all rules, 17 of 25, dealers {S}: stopped at {stop}; lists leave", not stop)
world = World(17, 25, C, list(range(1, 18)), 60, [])
rows, values, stop = world.on_key(0)
report("control", f"all rules, 17 dealers: factor {world.factor}, the run stores: {not stop}; true equations {world.true(rows, values)} of 40",
       world.true(rows, values))

for name, S, drop in (("16 dealers", FEW, ["R1 size"]), ("17 dealers, one named twice", TWICE, ["R1 rising"])):
    world = World(17, 25, C, S, 60, drop)
    rows, values, stop = world.on_key(0)
    report("play", f"{name}, 17 of 25, degree 15360: d = 2^{log2(world.factor.denominator):.1f}; one run, stopped at {stop}, shows "
           f"{world.true(rows, values)} of 40 true equations of rank {solve(rows[:, :64], values, QS[0])[0]}", world.true(rows, values) == 40)
    if S is FEW:
        take_key(name)
    for components in (6, 10):
        world = World(17, 25, C, S, components, drop)
        take_key(name)

world = World(2, 3, [3], [1, 3, 3], 60, ["R1 rising"])
wt, x, first, _ = world.run(0)
inner = centred(weighed(world.deal.loaded, wt, rns(world.deal.secret["ok"]))[0], QS[0])  # judge
d = world.factor.denominator
report("play", f"2 of 3, dealer 3 named twice: d = {d}; {(x == inner).sum()} of 40 values are exact, and all are right modulo d", (x % d == inner % d).all())
world = World(2, 3, [3], [1] + [3] * 23, 6, ["R1 rising"])
take_key(f"2 of 3, dealer 3 named 23 times, d = 2^{log2(world.factor.denominator):.0f}")

for components in (6, 10):
    world = World(3, 61, [59, 61], [1, 59], components, ["R1 size"])
    n, loaded = world.move.n, world.deal.loaded
    runs = -(-3 * n // BLINDS) + 1
    system, stops = gather(errors, runs, 3 * n)
    least = next(k for k in range(runs - 1, runs + 1) if (found := solve_large(system[:BLINDS * k].copy(), 61)))
    R, (c0, c1) = loaded.ring, loaded.rows["zero"][0]
    ok = centred(R.co(R.mul((R.ev(centred(found[0][:n], 61).reshape(R.c, 256)) - c0) % MODS, R.inverse(c1)))[0], QS[0])
    report("play", f"2 dealers, 3 of 61, factor {world.factor}, degree {n}: {least} runs, each stopped at {stops}, give ok and a forgery",
           (ok == world.deal.secret["ok"]).all() and forges(world.deal.pk, s1_from_ok(loaded, ok)))
print("by the rule 3 n / 40, ", 3 * 15360 // BLINDS, " runs suffice at degree 15360 (scaled)", sep="")
