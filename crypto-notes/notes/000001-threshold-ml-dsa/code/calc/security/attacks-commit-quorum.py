"""Majority Moulin's commit point: waiting for the dealers alone lets one party outside them disclose its mask.

Run: python3 attacks-commit-quorum.py

The rule (Algorithm 3 of specs/moulin-majority.md): a party passes the commit point on valid tags of all other parties of the
run. Without it, a party waits for the dealers alone, the first 2f + 1 parties of S. The attack: S has more than 2f + 1 parties,
and the coordinator sends End to an honest party outside the dealers in place of the last reply of the check. This party has not
committed, so it discloses its run keys, which with the forwarded entries give its share of the mask s^. The others pass and send
their shares of s - s^ (Algorithm 6). Then f + 1 shares of the mask give s^, and so s. A second control sends End one round
later, when all tags are out and the run keys are erased.
Real: the 2,816 coefficients of s modulo P, the deal of the mask (Algorithm 1), run keys, tags, Disclose and Erase.
Left out: the rest of the batch and its check, which all parties pass, and the sealed layer (section 15), under which a
disclosure opens only on tags of all parties. SHAKE256 stands for PRF and XOF.
"""
import hashlib
import random

P = 240 * 8380417 * 2**13 + 1
COUNT = 2816


def prf(key, *parts, size=32):
    return hashlib.shake_256(key + repr(parts).encode()).digest(size)


def stream(key, label, i, j, n):
    data = prf(key, label, i, j, size=16 * n)
    return [int.from_bytes(data[16 * k : 16 * k + 16], "little") % P for k in range(n)]


def mix(points, x):
    """The values at x of the polynomials of least degree through the points {a: vector}."""
    weights = []
    for a in points:
        w = 1
        for b in points:
            if b != a:
                w = w * (x - b) * pow(a - b, -1, P) % P
        weights.append(w)
    return [sum(w * v for w, v in zip(weights, column)) % P for column in zip(*points.values())]


class Run:
    """What is public: the sets, the run identifier and the steps on them."""

    def __init__(self, T, m, rng):
        self.f, self.S, self.rid = (T - 1) // 2, list(range(1, m + 1)), rng.randbytes(64)
        self.D = self.S[: 2 * self.f + 1]
        self.n = -(-COUNT // (self.f + 1))  # dealings
        self.seeded = {i: [self.D[(k + 1 + a) % len(self.D)] for a in range(self.f + 1)] for k, i in enumerate(self.D)}

    def received(self, j, run_keys, entries):
        """The points that the other dealers gave to j, from j's run keys and the entries that were forwarded to it."""
        return {i: stream(run_keys[i], "point", i, j, self.n) if j in self.seeded[i] else
                [(e - s) % P for e, s in zip(entries[i, j], stream(run_keys[i], "deal", i, j, self.n))]
                for i in self.D if i != j}

    def extract(self, points):
        return [sum(pow(i, h, P) * points[i][g] for i in self.D) % P for g in range(self.n) for h in range(self.f + 1)][:COUNT]


class Party:
    def __init__(self, j, run, share, pair, all_tags):
        self.j, self.run, self.share, self.pair, self.all_tags = j, run, share, pair, all_tags
        self.run_keys = {i: prf(k, "run", run.rid) for i, k in pair.items() if i in run.D or j in run.D}
        self.state = "dealing"

    def deal(self):
        i, run = self.j, self.run
        base = {j: stream(self.run_keys[j], "point", i, j, run.n) for j in run.seeded[i]}
        self.own = mix(base, i)
        return {(i, j): [(a + b) % P for a, b in zip(mix(base, j), stream(self.run_keys[j], "deal", i, j, run.n))]
                for j in run.S if j != i and j not in base}

    def take(self, entries):
        points = self.run.received(self.j, self.run_keys, entries)
        self.mask = self.run.extract(points | ({self.j: self.own} if self.j in self.run.D else {}))

    def tag(self, i, j):
        return prf(self.pair[i if j == self.j else j], "echo", "committed", i, j, self.run.rid)

    def commit(self):
        if self.state != "dealing":
            return {}
        self.state, self.run_keys = "committed", None
        return {(self.j, j): self.tag(self.j, j) for j in self.pair}

    def end(self):
        shown, self.run_keys, self.state = self.run_keys, None, "dropped"
        return shown

    def enter(self, tags):
        """The commit point, and the first round of the opening of s - s^."""
        need = self.run.S if self.all_tags else self.run.D
        if self.state != "committed" or any(tags.get((i, self.j)) != self.tag(i, self.j) for i in need if i != self.j):
            return None
        return [(a - b) % P for a, b in zip(self.share, self.mask)]


def play(T, m, corrupt, ended, all_tags, late, rng):
    run = Run(T, m, rng)
    secret = [rng.randrange(-4, 5) % P for _ in range(COUNT)]
    points = {0: secret} | {j: [rng.randrange(P) for _ in range(COUNT)] for j in run.S[: run.f]}
    keys = {(i, j): rng.randbytes(64) for i in run.S for j in run.S if i < j}
    pair = lambda j: {i: keys[min(i, j), max(i, j)] for i in run.S if i != j}
    party = {j: Party(j, run, mix(points, j), pair(j), all_tags) for j in run.S}
    entries = {}
    for i in run.D:
        entries |= party[i].deal()
    for j in run.S:
        party[j].take(entries)
    # The coordinator. It reads replies, and the masks of corrupt parties.
    tags, shown = {}, {}
    if not late:
        shown = {j: party[j].end() for j in ended}
    for j in run.S:
        tags |= party[j].commit()
    if late:
        shown = {j: party[j].end() for j in ended}
    opened = {j: v for j in run.S if j not in corrupt and (v := party[j].enter(tags))}
    masks = {j: party[j].mask for j in corrupt}
    masks |= {j: run.extract(run.received(j, k, entries)) for j, k in shown.items() if k}
    found = None
    if len(opened) > run.f and len(masks) > run.f:
        first = lambda d: dict(list(d.items())[: run.f + 1])
        found = [(a + b) % P for a, b in zip(mix(first(opened), 0), mix(first(masks), 0))]
    return (f"{len(opened)} honest parties pass, {len(masks)} of {run.f + 1} shares of the mask: "
            + ("the attacker reads s" if found == secret else "s stays hidden"))


rng = random.Random(3)
for T, m, corrupt, ended in ((3, 4, [1], [4]), (3, 5, [], [4, 5]), (17, 18, list(range(1, 9)), [18])):
    print(f"T = {T}, {m} parties, {len(corrupt)} corrupt, End to {ended}")
    print("  tags of the dealers alone:", play(T, m, corrupt, ended, False, False, rng))
    print("  control, tags of all parties:", play(T, m, corrupt, ended, True, False, rng))
    print("  control, tags of all parties, End after the tags:", play(T, m, corrupt, ended, True, True, rng))
