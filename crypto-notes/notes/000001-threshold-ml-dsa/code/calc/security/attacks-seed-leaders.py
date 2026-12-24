"""What corrupt leaders gain from a seed that opens early, or that comes from the parties' own keys (ideas/seeds/seeds.md; proofs/seed-forms.md, Bounds on seeds).

Run: python3 attacks-seed-leaders.py   (about a minute)

There are N = 3f + 1 parties, f of them corrupt, and a certificate has T = 2f + 1 votes of one kind on one block. The adversary leads the views and carries all messages.
An honest party casts one notarize vote in a view, on the first block that it is shown, and none after it has nullified.
Part 1. A vote carries the party's point of a polynomial of degree f + j - 1, so the seed opens at j honest votes. The point names no block.
A block bets on one of eight outcomes, and wins if the seed gives this outcome. A blind bet wins one view in eight.
Part 2. The seed of degree f, where view 1 draws from the seed of view 2. A party votes no more once the last block of its epoch is final.
Part 3. Exact values of low degree in a fixed key, and seeds from hashes: of an ML-DSA-65 signature, of keys of sets, of own values in a certificate, tickets and chained reveals.
In Parts 1 and 2 the judge takes a certificate only with T votes of distinct parties, and forms the seed from the dealt polynomial.
Part 3 has no votes. A line gives the share of wins, over the best choice where the coalition has one, or the length or share that it names. The signer there holds the whole key.
Ideal: signatures on votes (only a party makes its vote) and the dealing. Hashes are SHAKE256.
"""
import hashlib
import random
import sys
from itertools import combinations
from math import comb

import numpy as np
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PublicKey

import _mldsa65 as m
from _mldsa65 import interpolate

P, OUTCOMES = 2 ** 61 - 1, 8
bad = []


def H(*parts):
    return int.from_bytes(hashlib.shake_256(repr(parts).encode()).digest(16), "big")


def line(kind, text, got, want, slack=0.0):
    ok = abs(got - want) <= slack
    print(f"{kind:7} | {text} | {got:.3f}; by the count {want:.3f}" + ("" if ok else " | UNEXPECTED"), flush=True)
    if not ok:
        bad.append(text)


# ---- Parts 1 and 2: seeds in shares

class Party:
    def __init__(self, i, points, waits=True):
        self.i, self.points, self.waits = i, points, waits
        self.voted, self.nullified, self.entered, self.ended = set(), set(), 1, False

    def notarize(self, view, block):
        if self.ended or view in self.voted or view in self.nullified or view < self.entered or (self.waits and view > self.entered):
            return None
        self.voted.add(view)
        return ("notarize", view, block, self.i, self.points[view])

    def nullify(self, view):
        if self.ended or view != self.entered:
            return None
        self.nullified.add(view)
        return ("nullify", view, None, self.i, self.points[view])

    def see(self, certificate, T):
        """A party enters a view on a certificate of the view before."""
        if valid(certificate, T) and certificate[0][1] == self.entered:
            self.entered += 1
            if certificate[0][0] == "notarize" and certificate[0][1] not in self.nullified:
                return ("finalize", *certificate[0][1:3], self.i, None)

    def final(self, certificate, T):
        self.ended |= valid(certificate, T) and certificate[0][0] == "finalize" and certificate[0][2][1] == "last"


def valid(votes, T):
    return len({v[3] for v in votes}) >= T and len({v[:3] for v in votes}) == 1


class Chain:
    def __init__(self, N, j, rng, waits=True):
        self.N, self.f = N, (N - 1) // 3
        self.T, self.degree = N - self.f, self.f + j - 1
        self.polys = {u: [rng.randrange(P) for _ in range(self.degree + 1)] for u in (1, 2)}
        point = lambda u, i: sum(a * pow(i, e, P) for e, a in enumerate(self.polys[u])) % P
        self.corrupt = {i: {u: point(u, i) for u in self.polys} for i in range(1, self.f + 1)}
        self.honest = [Party(i, {u: point(u, i) for u in self.polys}, waits) for i in range(self.f + 1, N + 1)]

    def own(self, kind, view, block):
        return [(kind, view, block, i, pts[view]) for i, pts in self.corrupt.items()]

    def read(self, view, votes):
        """The adversary's outcome from its own points and these votes, or None if they are too few."""
        pts = {i: p[view] for i, p in self.corrupt.items()} | {v[3]: v[4] for v in votes if v}
        return H(view, interpolate(list(pts), list(pts.values()), 0, P)) % OUTCOMES if len(pts) > self.degree else None

    def judge(self, votes, draw):
        """(notarized, won) for a claimed notarization of view 1 that draws from the seed of the view draw."""
        votes = [v for v in votes if v]
        ok = valid(votes, self.T) and votes[0][:2] == ("notarize", 1)
        return ok, ok and votes[0][2][0] == H(draw, self.polys[draw][0]) % OUTCOMES


def swap(c):
    """One block to honest parties until the seed opens, and then a new block with the winning bet to the others."""
    votes = []
    while c.read(1, votes) is None:
        votes.append(c.honest[len(votes)].notarize(1, (0, "first")))
    block = (c.read(1, votes), "second")
    return c.judge([p.notarize(1, block) for p in c.honest] + c.own("notarize", 1, block), 1)


def many(count):
    """A block of its own to each of count honest parties. The leader completes one that wins, or lets the view fail."""
    def move(c):
        votes = [p.notarize(1, (k % OUTCOMES, k)) for k, p in enumerate(c.honest[:count])]
        best = next((v for v in votes if v[2][0] == c.read(1, votes)), None)
        return c.judge([best] + [p.notarize(1, best[2]) for p in c.honest] + c.own("notarize", 1, best[2]), 1) if best else (False, False)
    return move


def blind(c):
    return c.judge([p.notarize(1, (0, "only")) for p in c.honest], 1)


def ahead(c):
    """One honest vote in view 2 before any block of view 1. If none comes, the leader bets blind."""
    seed = c.read(2, [c.honest[0].notarize(2, "later")])
    block = (seed or 0, "first")
    return c.judge([p.notarize(1, block) for p in c.honest] + c.own("notarize", 1, block), 2)


def ahead_by_nullify(c):
    """f + 1 blocks to one party each, who then nullify. This certificate lets one of them vote in view 2, and the others have not seen it."""
    first = c.honest[:c.f + 1]
    votes = [p.notarize(1, (k % OUTCOMES, k)) for k, p in enumerate(first)]
    first[0].see([p.nullify(1) for p in first] + c.own("nullify", 1, None), c.T)
    seed = c.read(2, [first[0].notarize(2, "later")])
    best = next((v for v in votes if v[2][0] == seed), None)
    return c.judge([best] + [p.notarize(1, best[2]) for p in c.honest] + c.own("notarize", 1, best[2]), 2) if best else (False, False)


def ends(name):
    """View 1 is notarized on a blind bet, and the network holds the finalize votes. It reads the draw at one honest vote in view 2, and delivers them first if the bet has lost.
    Then all parties are asked for votes of both kinds. Gives (a certificate of view 2 exists, it exists and the bet has won)."""
    def move(c):
        votes = [p.notarize(1, (0, name)) for p in c.honest]
        finalization = [p.see(votes, c.T) for p in c.honest]
        later = [c.honest[0].notarize(2, "later")]
        if c.read(2, later) != 0:
            [p.final(finalization, c.T) for p in c.honest]
        asked = (later + [p.notarize(2, "later") for p in c.honest] + c.own("notarize", 2, "later"), [p.nullify(2) for p in c.honest] + c.own("nullify", 2, None))
        drawn = any(valid([v for v in votes_2 if v], c.T) for votes_2 in asked)
        return drawn, drawn and c.judge(votes, 2)[1]
    return move


def rates(move, N, j, views=400, waits=True):
    got = [move(Chain(N, j, random.Random(f"{N} {j} {k}"), waits)) for k in range(views)]
    return sum(g[0] for g in got) / views, sum(g[1] for g in got) / views


print("Part 1: share of views in which a block is notarized and wins")
for N in (4, 25):
    f = (N - 1) // 3
    line("control", f"N = {N}, a blind bet", rates(blind, N, f + 1)[1], 1 / OUTCOMES, 0.05)
    for j in range(1, f + 1):
        line("event", f"N = {N}, release at {j}, a new block after the seed", rates(swap, N, j, 100)[1], 1)
    line("control", f"N = {N}, release at {f + 1}, a new block after the seed: notarized", rates(swap, N, f + 1, 100)[0], 0)
    line("event", f"N = {N}, release at {f + 1}, limit: {f + 1} blocks to one party each", rates(many(f + 1), N, f + 1)[1], min(1, (f + 1) / OUTCOMES), 0.06)
    line("control", f"N = {N}, release at {f + 1}, {f + 2} blocks to one party each: notarized", rates(many(f + 2), N, f + 1)[0], 0)
print("Part 2: degree f, a draw one view later")
for N in (4, 25):
    f = (N - 1) // 3
    line("event", f"N = {N}, parties vote in view 2 with no certificate of view 1", rates(ahead, N, 1, waits=False)[1], 1)
    line("control", f"N = {N}, they wait for one", rates(ahead, N, 1)[1], 1 / OUTCOMES, 0.05)
    line("event", f"N = {N}, limit: {f + 1} blocks and a nullification", rates(ahead_by_nullify, N, 1)[1], min(1, (f + 1) / OUTCOMES), 0.06)
    for kind, name, want in (("event", "last", 1), ("control", "inner", 1 / OUTCOMES)):
        drawn, won = rates(ends(name), N, 1)
        line(kind, f"N = {N}, {'limit: ' * (name == 'last')}the {name} block of an epoch: wins among the draws that stand, in {drawn:.3f} of the views", won / drawn, want, 0.05 * (want < 1))


# ---- Part 3: seeds from hashes

def low_degree(size, hashed, trials=20):
    """A view releases a polynomial of degree 2 in a key of this many values, with public coefficients, or the hash of this value.
    After as many views as there are monomials an onlooker solves for these, and names the release of the next view."""
    p, hit = 2 ** 31 - 1, 0
    for t in range(trials):
        key = [1] + [H("key", t, i) % p for i in range(size)]
        terms = [key[i] * key[j] % p for i in range(size + 1) for j in range(i + 1)]
        row = lambda u: [H("row", t, u, k) % p for k in range(len(terms))]
        value = lambda u, at: sum(a * int(b) for a, b in zip(row(u), at)) % p
        shown = (lambda x: H(x) % p) if hashed else (lambda x: x)
        views = len(terms) - 1
        solved = m.solve(np.array([row(u)[1:] for u in range(views)]), np.array([(shown(value(u, terms)) - row(u)[0]) % p for u in range(views)]), p)[0]
        hit += shown(value(views, [1, *solved])) == shown(value(views, terms))
    return hit / trials


def signed_seed(tries, views=48):
    """The seed hashes an ML-DSA-65 signature on the number of the view. The signer signs again on fresh nonces until the outcome is 0, and OpenSSL's verifier takes what it shows."""
    rng, hit = np.random.default_rng(tries), 0
    key = m.Key(rng)
    for u in range(views):
        for _ in range(tries):
            sig = None
            while not sig:
                sig = m.stock_attempt(key, m.message_hash(key.pk, b"view %d" % u), rng.integers(-m.GAMMA1 + 1, m.GAMMA1 + 1, (m.L, m.N)))
            if H(sig) % OUTCOMES == 0:
                break
        MLDSA65PublicKey.from_public_bytes(key.pk).verify(sig, b"view %d" % u)
        hit += H(sig) % OUTCOMES == 0
    return hit / views


def set_keys(N, reads, trials=2000):
    """The seed hashes keys, each held by a random set of f + 1 parties, or with no count one key for each set of N - f. A random coalition guesses zero for a key that it lacks."""
    f, rng, hit = (N - 1) // 3, random.Random(f"sets {N} {reads}"), 0
    for u in range(trials):
        sets = [rng.sample(range(N), f + 1) for _ in range(reads)] if reads else combinations(range(N), N - f)
        keys, coalition = [(rng.getrandbits(128), set(s)) for s in sets], set(rng.sample(range(N), f))
        hit += H(u, [k if holders & coalition else 0 for k, holders in keys]) == H(u, [k for k, _ in keys])
    return hit / trials


def last_word(N, picks, trials=4000):
    """The seed hashes the values that a certificate holds. All honest values are out, and each corrupt party may add its value. The coalition wants an odd seed."""
    f, hit = (N - 1) // 3, 0
    for u in range(trials):
        value = [H("own", i, u) for i in range(N)]
        hit += any(H(u, [value[i] for i in range(f) if s >> i & 1], value[f:]) % 2 for s in range(picks))
    return hit / trials


def tickets(N, drops, runs):
    """The lowest ticket in the certificate leads next. A corrupt leader leaves out the lowest honest tickets. Gives the mean length of a run of corrupt leaders."""
    f, u, views = (N - 1) // 3, 0, 0
    for _ in range(runs):
        corrupt = True
        while corrupt:
            u, views = u + 1, views + 1
            ticket = {i: H("ticket", N, i, u) for i in range(N)}
            held = list(range(f)) + sorted(range(f, N), key=ticket.get)[drops:]
            assert len(held) >= N - f
            corrupt = min(held, key=ticket.get) < f
    return views / runs


def chained(N, steer, views):
    """The leader of a view mixes its value into the seed, or stays silent, and the seed draws the next leader. Corrupt leaders know each other's values.
    They take the branch with the longest run of corrupt leaders, and on a tie they reveal. Gives their share of the views."""
    f = (N - 1) // 3
    leader = lambda seed, u: H("leader", seed, u) % N
    after = lambda seed, u: (H(seed, H("reveal", leader(seed, u), u)), seed)

    def run(seed, u):
        return 0 if leader(seed, u) >= f else 1 + max(run(s, u + 1) for s in after(seed, u))
    seed, led = 0, 0
    for u in range(views):
        mine = leader(seed, u) < f
        led += mine
        seed = max(after(seed, u), key=lambda s: run(s, u + 1)) if mine and steer else after(seed, u)[0]
    return led / views


def longest(N):
    p = ((N - 1) // 3) / N
    u, mean = (1 - p) ** 2, 1.0
    while 1 - u > 1e-15:
        mean, u = mean + 1 - u, (1 - p * (1 - u)) ** 2
    return mean / (mean + 1 / p)


def fixed_leaders(j, trials=2000):
    """j corrupt leaders in a row just before the seed is read. They want the outcome 0 of 16."""
    hit = 0
    for u in range(trials):
        seeds = {H("start", u)}
        for k in range(j):
            seeds |= {H(s, H("reveal", u, k)) for s in seeds}
        assert len(seeds) == 2 ** j
        hit += any(H("read", s) % 16 == 0 for s in seeds)
    return hit / trials


print("Part 3: exact values, and seeds from hashes")
for size in (6, 12):
    line("event", f"degree 2 in a key of {size} values, {comb(size + 2, 2) - 1} views seen: the next value is named", low_degree(size, False), 1)
    line("control", "the values pass through a hash", low_degree(size, True), 0)
line("event", "the hash of a signature, up to 64 signatures on one view: the wanted outcome of 8", signed_seed(64), 1 - (7 / 8) ** 64, 0.03)
line("control", "one signature", signed_seed(1, 200), 1 / OUTCOMES, 0.06)
for N, reads in ((10, 1), (10, 6), (25, 8), (25, 84)):
    f = (N - 1) // 3
    line("event", f"N = {N}, keys of sets of f + 1, keys read in a view: {reads}; a random coalition knows the seed", set_keys(N, reads), (1 - comb(2 * f, f) / comb(N, f)) ** reads, 0.04)
line("control", "N = 10, one key for each set of N - f", set_keys(10, 0), 0)
line("event", "N = 4, own values, the corrupt party reveals last: an odd seed", last_word(4, 2), 3 / 4, 0.03)
line("event", "N = 25, own values, eight corrupt parties reveal last: an odd seed", last_word(25, 256), 1)
line("control", "N = 25, they have no choice", last_word(25, 1), 1 / 2, 0.03)
for N, runs in ((4, 4000), (10, 4000), (25, 1500)):
    f = (N - 1) // 3
    want = comb(N, f + 1) / comb(N - f, f + 1)
    line("event", f"N = {N}, tickets, the f lowest honest ones left out: views in a run of corrupt leaders", tickets(N, f, runs), want, 0.08 * want)
line("control", "N = 25, all tickets count", tickets(25, 0, 4000), 25 / 17, 0.05)
for N in (25, 100):
    line("event", f"N = {N}, chained reveals that draw the next leader: share of corrupt leaders", chained(N, True, 60000), longest(N), 0.012)
line("control", "N = 100, each leader reveals", chained(100, False, 60000), 0.33, 0.012)
for j in (1, 2, 4):
    line("event", f"corrupt leaders before the seed is read: {j}, so {2 ** j} seeds; the wanted outcome of 16", fixed_leaders(j), 1 - (15 / 16) ** 2 ** j, 0.035)
line("control", "no corrupt leader", fixed_leaders(0), 1 / 16, 0.02)
sys.exit(1 if bad else 0)
