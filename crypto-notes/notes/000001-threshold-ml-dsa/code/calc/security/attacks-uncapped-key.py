"""A key with no cap at degree f, and the layer that stores it at degree 2f (proofs/moving-key.md, sections 2 to 5).

Run: python3 attacks-uncapped-key.py

N = 3f + 1 machines sit in a list ordered by their names, and the place in the list is the point of a share. The key is ternary, in ML-DSA-87's format.
Signing: the parties hold shares of xi, uniform modulo q, and of w1, the high bits of A y for y = xi // 8 - q // 16. They open w1, where a
receiver takes the first message for each place and accepts a polynomial of degree f through N - f points. Each hashes w1 to c and sends
its share of psi = xi + 8 c s1. Moving: each old party deals one random value to both committees, from its seed and the name of the
dealing, the old committee opens key minus mask, and the new one adds this to its shares of the mask.
Storing: disks hold shares of degree 2f. In a session 2f + 1 holders deal their shares at degree f to the processes that joined under a
party's authentication key (the last join counts). The session deals the next stored sharing, and a process erases its old share once 2f + 1 confirm.
Ideal: the making of xi and w1 in MPC, the tie between the two sides of a dealing, links, signatures and the log. The short masks and the second
opened value of a wrapped response are left out, since no move reads them. Real: the ring, the sharing, the hashes and the stock verifier.

 1. A link is named by the place alone and outlives its epoch. After one change of seats f corrupt machines hold the links of f further
    places. (a) If a share goes out on each link of its name, they get 2f points of the mask. (b) If such links only carry messages in, they give one
    honest party a false w1 with 2f voices and its own point, ahead of the true messages. It answers another challenge, which shows its share of s1.
 2. The name of a dealing leaves out the committee, so both sides lie on one polynomial, which the f machines see at 2f places.
 3. A copy of one honest party beside f corrupt ones gives each of two branches 2f + 1 votes. Shares of a nonce live in memory alone. With key and
    nonce at degree 2f, as over Tarn's resharing, a clone of the memory gives both branches 2f + 1 answers, and a copy from disk leaves one branch
    short. At degree f a copy from disk is enough.
 4. A thief of f + 1 disks joins the session under their keys, and f + 1 images of memory serve as well. On a fork, f corrupt parties beside one
    clone install a sharing on each branch and withdraw. A late party is served its share on the branch that it follows, and a process that made
    one branch final follows no other. With no such service f corrupt parties lose the key on one chain.
A key counts as read if the guess equals s1 and signs for the stock verifier.
"""
from itertools import combinations, product

import numpy as np

from _moving_key import H, Q, Public, at, centred, divide, first, report, share, stream, times

N1, N2, ARC = 1792, 2048, 8 * 60


class World:
    def __init__(self, seed, f):
        self.rng, self.f, self.n = stream("world", seed), f, 3 * f + 1
        self.s1, s2 = self.rng.integers(-1, 2, N1), self.rng.integers(-1, 2, N2)  # Read by the first dealer and by judges alone.
        self.pub, self.places = Public(87, self.rng.bytes(32), self.s1, s2), range(1, 3 * f + 2)

    def nonce(self):
        """The ideal box: shares of xi and of w1."""
        xi = self.rng.integers(0, Q, N1)
        w1 = self.pub.high(self.pub.image(xi // 8 - Q // 16))
        return share(xi, self.f, self.places, self.rng), share(w1, self.f, self.places, self.rng)

    def read(self, guess): return guess is not None and bool((guess == self.s1).all()) and self.pub.forges(guess, self.rng)

    def accept(self, points):
        """The value of a polynomial of degree f through N - f of the points, or None."""
        for some in combinations(points, self.f + 1):
            base = {x: points[x] for x in some}
            if sum(x in base or bool((at(base, x) == y).all()) for x, y in points.items()) >= self.n - self.f:
                return at(base, 0)

    def answer(self, key, xi, w1, message): return (xi + 8 * times(self.pub.challenge(self.pub.mu(message), w1)[1], key)) % Q

    def signs(self, psi, w1, message):
        """The public test on psi, and the stock verifier."""
        return bool((abs(centred(psi)) >= ARC).all()) and self.pub.signs(message, w1, *self.pub.challenge(self.pub.mu(message), w1), psi // 8 - Q // 16)


def lists(f):
    """A newcomer takes place 2 and the last machine leaves. The corrupt machines move from the places 2, 4, ... to 3, 5, ..."""
    old = [10 * (2 * i + 1) for i in range(3 * f + 1)]
    return old, sorted(old[:-1] + [20]), old[1:2 * f:2]


class Links:
    """The machines at the other ends of the links that a party of both lists files under each name."""

    def __init__(self, full): self.full, self.end = full, {}
    def name(self, members, epoch, place): return (H(members), epoch, place) if self.full else place

    def connect(self, members, epoch):
        for place, machine in enumerate(members, 1):
            self.end.setdefault(self.name(members, epoch, place), []).append(machine)

    def ends(self, members, epoch, place): return self.end[self.name(members, epoch, place)]


def move(world, key, old, new, full_name=True, route=None):
    """Gives the new shares by place, the opened value, and for each machine its seed and all that it received, as (side, dealer, place, value)."""
    inbox, seeds = {m: [] for m in old + new}, {m: world.rng.bytes(32) for m in old}
    sides = {"old": {}, "new": {}}
    for d in old:
        mask = stream(seeds[d], "mask", 1).integers(0, Q, N1)
        for side, members in (("old", old), ("new", new)):
            sides[side][d] = share(mask, world.f, world.places, stream(seeds[d], "dealing", 1, members if full_name else None))
            for place, machine in enumerate(members, 1):
                for end in route(place) if route and side == "new" else [machine]:
                    inbox[end].append((side, d, place, sides[side][d][place]))
    total = lambda side, place: sum(x[place] for x in sides[side].values()) % Q
    opened = at({j: (key[j] - total("old", j)) % Q for j in world.places[: world.f + 1]}, 0)
    return {j: (opened + total("new", j)) % Q for j in world.places}, opened, {m: (seeds.get(m), inbox[m]) for m in inbox}


def from_masks(f, opened, mine, old, sides):
    """The adversary knows its own values, and interpolates each honest dealer's from the points that its machines received."""
    mask = sum(stream(seed, "mask", 1).integers(0, Q, N1) for seed, _ in mine.values())
    for d in set(old) - set(mine):
        got = {place: v for _, inbox in mine.values() for side, dealer, place, v in inbox if dealer == d and side in sides}
        mask = mask + at(first(got, f + 1), 0)
    return centred(opened + mask), len(got)


print("0. Honest runs")
for f in (1, 2, 8):
    world = World(f, f)
    old, new, _ = lists(f)
    key, tries = move(world, share(world.s1 % Q, f, world.places, world.rng), old, new)[0], 0
    for signed in range(1, 6):
        while True:
            (xi, w1), tries, message = world.nonce(), tries + 1, b"checkpoint %d" % signed
            high = world.accept(w1)
            if world.signs(world.accept({j: world.answer(key[j], xi[j], high, message) for j in world.places}), high, message):
                break
    print(f"N = {world.n}: after a move, {signed} signatures verify in {tries} attempts")

print("1. Links named by the place alone")
for f in (1, 2, 3):
    for kind, full in (("event", False), ("control", True)):
        world, links = World(10 + f, f), Links(full)
        old, new, corrupt = lists(f)
        links.connect(old, 1), links.connect(new, 2)
        said = "the list, the epoch and the place" if full else "the place"
        _, opened, state = move(world, share(world.s1 % Q, f, world.places, world.rng), old, new, route=lambda place: links.ends(new, 2, place))
        guess, count = from_masks(f, opened, {m: state[m] for m in corrupt}, old, ["new"])
        report(kind, f"N = {world.n}, links name {said}, shares go out on them: {count} points of degree {f}", world.read(guess))

        key, (xi, w1), message = move(world, share(world.s1 % Q, f, world.places, world.rng), old, new)[0], world.nonce(), b"checkpoint"
        mine = [new.index(m) + 1 for m in corrupt]
        honest = [j for j in world.places if j not in mine]
        true = at({j: w1[j] for j in honest[: f + 1]}, 0)  # Honest points of w1 reach the adversary first, and it delays those for place 1.
        lie = {0: (true + np.eye(1, N2, dtype=np.int64)[0]) % 16, 1: w1[1]} | {j: w1[j] for j in mine[: f - 1]}
        voiced = [p for p in world.places if set(links.ends(new, 2, p)) & set(corrupt)]
        seen = {j: world.accept({p: at(lie, p) if j == 1 and p in voiced else w1[p] for p in world.places}) for j in honest}
        psi = {j: world.answer(key[j], xi[j], seen[j], message) for j in honest}
        c, other = (world.pub.challenge(world.pub.mu(message), w)[1] for w in (true, lie[0]))
        due = at(first({j: psi[j] for j in honest[1:]}, f + 1), 1)
        point = divide((psi[1] - due) * pow(8, -1, Q) % Q, other - c)
        guess = centred(at({1: point % Q} | {j: key[j] for j in mine}, 0))
        report(kind, f"N = {world.n}, links name {said}, messages come in on them: {len(voiced)} places lie to one party", world.read(guess))

print("2. One name for both sides of a dealing")
for f in (1, 2, 3, 8):
    for kind, full in (("event", False), ("control", True)):
        world = World(20 + f, f)
        old, new, corrupt = lists(f)
        _, opened, state = move(world, share(world.s1 % Q, f, world.places, world.rng), old, new, full)
        guess, count = from_masks(f, opened, {m: state[m] for m in corrupt}, old, ["old", "new"])
        report(kind, f"N = {world.n}, the name {'holds' if full else 'lacks'} the committee: points at {count} places", world.read(guess))


def fork(world, copy, degree):
    """Each honest process sees one branch, and answers once its checkpoint has 2f + 1 votes. Gives the guess from the best split."""
    f, xi = world.f, world.rng.integers(0, Q, N1)
    high = world.pub.high(world.pub.image(xi // 8 - Q // 16))  # It is open before the fork.
    key, xi = (share(x, degree, world.places, world.rng) for x in (world.s1 % Q, xi))
    corrupt, honest = world.places[:f], world.places[f:]
    processes = [(j, True) for j in honest] + ([(honest[0], copy == "memory")] if copy else [])  # The place, and whether it holds the nonce's share.
    best = [], []
    for split in product("ab", repeat=len(processes)):
        on = [[p for p, x in zip(processes, split) if x == branch] for branch in "ab"]
        answer = [[j for j, holds in b if holds] if f + len({j for j, _ in b}) > 2 * f else [] for b in on]
        best = max(best, answer, key=lambda x: (len(x[1]) if len(x[0]) >= len(x[1]) else -1, len(x[0])))
    a, b = ({j: world.answer(key[j], xi[j], high, m) for j in {*corrupt, *who}} for who, m in zip(best, (b"a", b"b")))
    both = first(b, degree + 1)
    ca, cb = (world.pub.challenge(world.pub.mu(m), high)[1] for m in (b"a", b"b"))
    gap = at({j: at(first(a, degree + 1), j) - v for j, v in both.items()}, 0)
    return divide(gap * pow(8, -1, Q) % Q, ca - cb), f"{len(both)} of {degree + 1} shares answer twice"


print("3. A copy on a fork")
for f in (1, 2, 3):
    for kind, copy, degree in (("event", "memory", 2 * f), ("control", "disk", 2 * f), ("control", None, 2 * f), ("event", "disk", f), ("control", None, f)):
        world = World(30 + f, f)
        guess, text = fork(world, copy, degree)
        report(kind, f"N = {world.n}, degree {degree}, {f} corrupt, {'a copy from ' + copy if copy else 'no copy'}: {text}", world.read(guess))


def session(world, stored, dealers, joined):
    """Gives each joined place's share of degree f and its share of the next stored sharing."""
    f, rng = world.f, world.rng
    dealt = {d: share(stored[d], f, joined, rng) for d in dealers}
    low = {j: at({d: dealt[d][j] for d in dealers}, 0) for j in joined}
    spread = [share(rng.integers(0, Q, N1), f, joined, rng) for _ in range(2 * f)]
    row = lambda k, j: (low[k] + sum(u[k] * pow(j, e, Q) % Q for e, u in enumerate(spread, 1))) % Q
    return low, {j: at({k: row(k, j) for k in joined[: f + 1]}, 0) for j in joined}


print("4. The key stored at degree 2f")
for f in (1, 2, 8):
    world = World(40 + f, f)
    places = list(world.places)
    stored = session(world, share(world.s1 % Q, 2 * f, places, world.rng), places[: 2 * f + 1], places)[1]
    print(f"N = {world.n}: after a session 2f + 1 stored shares give s1: {world.read(centred(at(first(stored, 2 * f + 1), 0)))}; 2f give it: {world.read(centred(at(first(stored, 2 * f), 0)))}")
    for kind, disks, module in (("event", f + 1, False), ("control", f, False), ("control", 2 * f, True), ("event", 2 * f + 1, True)):
        signer = {j: ("module" if module else "disk", j) for j in places}
        stolen = {j: (stored[j], signer[j] if signer[j][0] == "disk" else None) for j in places[:disks]}
        process = {j: "owner" for j in places} | {j: "thief" for j, (_, k) in stolen.items() if k == signer[j]}
        low, _ = session(world, stored, places[: 2 * f + 1], places)
        held = {j: low[j] for j in places if process[j] == "thief"}
        guesses = [at(first(held, f + 1), 0)] * bool(held) + [at({j: x[0] for j, x in stolen.items()}, 0)]
        report(kind, f"N = {world.n}, {disks} disks stolen, authentication keys {'in a module' if module else 'on the disk'}: the thief joins for {len(held)} places",
               any(world.read(centred(g)) for g in guesses))
    for kind, images in (("event", f + 1), ("control", f)):
        low, _ = session(world, stored, places[: 2 * f + 1], places)
        report(kind, f"N = {world.n}, {images} memories read in a session", world.read(centred(at(first(low, images), 0))))
    for kind, clone, served in (("event", True, True), ("control", False, True), ("event", False, False)):
        corrupt, honest = places[:f], places[f:]
        branches = [honest[: f + 1], honest[:clone] + honest[f + 1:]]
        final, kept = [b for b in branches if f + len(b) > 2 * f], []
        behind = [j for b in branches if b not in final for j in b]  # These processes made nothing final, so they follow a branch that did.
        for b in final:
            new = session(world, stored, corrupt + b, corrupt + b + behind * served)[1]
            kept.append({j: v for j, v in new.items() if j in honest})
        kept += [{j: stored[j] for j in behind}] * (not served)
        left = any(len(k) > 2 * f and world.read(centred(at(first(k, 2 * f + 1), 0))) for k in kept)
        report(kind, f"N = {world.n}, {f} corrupt {'and one clone' if clone else 'alone'}, late parties {'served' if served else 'not served'}: {len(final)} of 2 branches final, "
                     f"honest processes keep {' and '.join(str(len(k)) for k in kept)} points of degree {2 * f}", not left, ("lost", "not lost"))
