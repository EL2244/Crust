"""Pingo's key generation under repeats and copies: the plain form, the bound form, and the bound form with rules left out.

Run: python3 randomness-pingo-keys.py   (about two minutes on four cores)
Models: proofs/pingo-keys.md, section 2, on ramp rows at true sizes, with rules 4 to 7 of proofs/resets-glaze.md, section 1.1.
Tests have the names of specs/pingo.md, sections 4 and 13. The plain form keeps rule 5, and G10 is the test in rule 6.
Real: boxes, tags, roots, pads, veils and gates on SHAKE256, the ring, the bound B of the key check and the verifier.
Ideal: a table stands for ML-KEM and equal identifiers for signatures. Masks (uniform), pieces and noises (rounded normals)
come from a generator that SHAKE256 seeds. The key check runs in floating point and adds 0.2% for the rounding of its factor.
A repeat is a new run on old bytes. The adversary reads messages and the runs of corrupt parties.
Part 3 estimates, at the roots of X^256 + 1, how often a seed that the dealer picks with the salt in hand is refused.
"""
import copy
import hashlib
from functools import reduce
from itertools import combinations
from multiprocessing import get_context

import numpy as np

from _mldsa65 import *

H = lambda *x, size=64: hashlib.shake_256(repr(x).encode()).digest(size)
xor = lambda a, b: (np.frombuffer(a, np.uint8) ^ np.frombuffer(b, np.uint8)).tobytes()
stream = lambda *x: np.random.default_rng(int.from_bytes(H(*x, size=32), "little"))
roots = lambda a: np.fft.fft(a * np.exp(-1j * np.pi * np.arange(N) / N))[..., :128]
cover = lambda sid, j, sd, x: xor(bytes(64) + x, H("commit", sid, j, sd, size=64 + len(x)))
veil = lambda step, name, i, parcels, values: H("veil", step, name, i, H("parcels", parcels), list(values))
fold = lambda values: reduce(xor, values, bytes(32))
KEM, INV, RHO = {}, pow(1024, -1, Q), np.repeat([7.2, 1.475], [5, 6])[:, None]
# N, T', B, s, v, w, beta
ROWS = {3: (5, 3, 0.0658, 2, 3.648, 4.134, (356553, 133444)), 5: (7, 5, 0.0427, 2, 0.1272, 4.21, (75614, 47349))}
PLAIN, BOUND = {5}, {4, 5, 6, "G10", 7}


class Stop(Exception):
    pass


def test(ok, what):
    if not ok:
        raise Stop(what)


def statistic(x, a, B, floor=0):
    V = np.repeat([115000**2 // a, 20250**2 // a - 5592406], [5, 6])[:, None]
    k2 = ((abs(x)**2 / V).sum(-2) + floor * 256 * (RHO**2 / V).sum()) * 1.002 / (1 - max(32 * 1183**2 / V[0, 0], 1200**2 / V[-1, 0]))
    return (49 * k2.mean(-1) + 44.76 * k2.std(-1)) / B**2


class Run:
    def __init__(self, i, row, fresh, rules):
        self.i, self.run, self.rules, (self.n, self.a, self.B, self.s, self.v, self.w, self.beta) = i, H("run", i, fresh), rules, row
        self.others = [j for j in range(self.n) if j != i]
        self.held = list(combinations(range(self.n), self.n - self.a + 1))
        self.dealer = {u: u[m % len(u)] for m, u in enumerate(self.held)}

    root = lambda self, *G: H("root", self.sid, sorted(G), [self.seed[u] for u in self.held if set(G) <= set(u)])
    same = lambda self, a, b, kem: H("same", self.sid, a, b, kem, self.root(a, b), size=32)
    gate = lambda self, a, b: H("gate", self.lst, a, b, self.root(a, b), size=32)
    image = lambda self, x: (apply(self.A, x[:L] % Q) + x[L:]) % Q
    draw = lambda self, label, G, v: np.rint(stream(label, self.salt, G, self.root(*G)).standard_normal((11, N)) * RHO * 1024 * v**0.5).astype(np.int64)

    def one(self):
        self.coin, self.seed = H(self.run, 0), {u: H(self.run, 1, u, size=32) for u, d in self.dealer.items() if d == self.i}
        self.cm, self.out = H("coin", self.i, self.coin), {j: (H(self.run, 2, j), H(self.run, 3, j)) for j in self.others}
        KEM.update({(j, ct): ss for j, (ct, ss) in self.out.items()})
        return self.cm, {j: self.box(j) for j in self.others}

    def box(self, j):
        seeds = b"".join(s for u, s in self.seed.items() if j in u and self.dealer[u] == self.i)
        box = xor(seeds, H("pad", self.i, j, self.cm, self.out[j], size=len(seeds)))
        return self.out[j][0], box, H("tag", self.i, j, self.cm, self.out[j], box)

    def two(self, cms, parcels):
        test(cms[self.i] == self.cm, "G2")
        self.cms, self.sid, self.got = cms, H("view", cms), {}
        for j, (ct, box, tag) in parcels.items():
            self.got[j] = ct, KEM[self.i, ct]
            test(tag == H("tag", j, self.i, cms[j], self.got[j], box), "G2")
            seeds = xor(box, H("pad", j, self.i, cms[j], self.got[j], size=len(box)))
            self.seed.update((u, seeds[32 * k:32 * k + 32]) for k, u in enumerate(u for u, d in self.dealer.items() if d == j and self.i in u))
        hide = veil(0, self.sid, self.i, parcels, (self.same(j, self.i, self.out[j]) for j in self.others))
        return xor(self.coin, hide) if 4 in self.rules else self.coin, {j: self.same(self.i, j, self.got[j]) for j in self.others}

    def check(self, sets=None):
        piece = {u: self.draw("piece", u, self.v) for u in self.seed}
        est = {G: self.draw("noise", G, self.w) + sum(p for u, p in piece.items() if set(G) <= set(u)) for G in combinations(range(self.n), self.s) if self.i in G}
        rest = lambda A: sum(p / len(A & set(u)) for u, p in piece.items()) - sum(self.beta[len(A & set(G)) - 1] / 2**20 * e for G, e in est.items())
        return max(statistic(roots(rest(set(A)) / 1024), self.a, self.B) for A in sets or combinations(range(self.n), self.a) if self.i in A)

    def three(self, coins, sames):
        test(len(coins) == self.n and all(H("coin", j, c) == self.cms[j] for j, c in enumerate(coins)), "G3")
        test(all(sames[j] == self.same(j, self.i, self.out[j]) for j in self.others), "G4")
        toss = H("toss", self.sid, coins, size=96)
        self.salt, self.rho, self.A = toss[32:], toss[:32], expand_a(toss[:32])
        test(7 in self.rules or self.check() <= 1, "G5")
        p = sum((self.draw("piece", u, self.v) for u in self.seed if self.dealer[u] == self.i), np.zeros((11, N), np.int64))
        frac, img = p % 1024, self.image(p * INV % Q)
        for j in self.others:
            g, sign = stream("mask", self.salt, self.root(self.i, j)), 1 if j > self.i else -1
            frac, img = (frac + sign * g.integers(0, 1024, (11, N))) % 1024, (img + sign * g.integers(0, Q, (K, N))) % Q
        self.sd, self.op = H(self.run, 4, self.root(self.i) if 5 in self.rules else None), pack(frac, 10) + pack(img, 23)
        self.com = cover(self.sid, self.i, self.sd, self.op)
        return self.com, {}

    def four(self, coms, _):
        test(coms[self.i] == self.com, "G6")
        self.coms, self.lst = coms, H("list", self.sid, coms)
        if 6 not in self.rules:
            return self.sd, {}
        return xor(self.sd, veil(1, self.lst, self.i, None, (self.gate(j, self.i) for j in self.others))), {j: self.gate(self.i, j) for j in self.others}

    def five(self, sds, gates):
        test("G10" not in self.rules or fold(gates.values()) == fold(self.gate(j, self.i) for j in self.others), "G10")
        both = [cover(self.sid, j, sd, self.coms[j][64:]) for j, sd in enumerate(sds)]
        test(len(both) == self.n and all(x[:64] == self.coms[j][:64] for j, x in enumerate(both)), "G7")
        ops = [x[64:] for x in both]
        test(7 not in self.rules or self.check() <= 1, "G5")
        phi = sum(unpack(op[:3520], 10) for op in ops).reshape(11, N) % 1024
        self.t = (sum(unpack(op[3520:7936], 23) for op in ops).reshape(K, N) - self.image(phi * INV % Q)) % Q
        return H("id", self.sid, self.lst, self.salt, phi.tobytes(), self.t.tobytes()), {}


def keygen(row, fresh, rules, change=lambda step, sent, runs: None, last="five"):
    """The coordinator relays each round and takes each veil off with the values toward its owner. tape holds its replies."""
    runs = [Run(i, row, fresh(i), rules) for i in range(row[0])]
    sent, tape = [r.one() for r in runs], {}
    for step in ("two", "three", "four", "five"):
        change(step, sent, runs)
        common, toward = [m[0] for m in sent], [{j: m[1][i] for j, m in enumerate(sent) if i in m[1]} for i in range(row[0])]
        if step == "three" and 4 in rules:
            common = [xor(x, veil(0, H("view", tape["two"][0]), i, tape["two"][1][i], toward[i].values())) for i, x in enumerate(common)]
        if step == "five" and 6 in rules:
            common = [xor(x, veil(1, H("list", H("view", tape["two"][0]), tape["four"][0]), i, None, toward[i].values())) for i, x in enumerate(common)]
        tape[step] = common, toward
        if step == last != "five":
            return runs, tape, None
        sent = [getattr(r, step)(common, toward[r.i]) for r in runs]
    return runs, tape, [m[0] for m in sent]


def resume(procs, coms, tape, rules, honest):
    """Rounds 4 and 5 on another list. For parties with no process here the coordinator has the strings and gates of the first run only.
    For each place it takes the string that opens the commitment, if it has one. Gives the name that each honest process signs, or its stop."""
    sid, out, end = H("view", tape["two"][0]), {i: p.four(coms, None) for i, p in procs.items()}, {}
    toward = [{j: out[j][1][i] if j in out else tape["five"][1][i][j] for j in range(len(coms)) if j != i} if 6 in rules else {} for i in range(len(coms))]
    new = {i: xor(x, veil(1, H("list", sid, coms), i, None, toward[i].values())) if 6 in rules else x for i, (x, _) in out.items()}
    new.update((i, p.sd) for i, p in procs.items() if i not in honest)
    sds = [new[i] if i in new and cover(sid, i, old, b"") != coms[i][:64] else old for i, old in enumerate(tape["five"][0])]
    for i in honest:
        try:
            end[i] = procs[i].five(sds, toward[i])[0]
        except Stop as stop:
            end[i] = str(stop)
    return end


print("1. A planted key at 5 of 5: party 0 is corrupt, and it has seen the openings of a first run")
rng = np.random.default_rng(1)
cancel = lambda ops, frac, img: pack((frac.ravel() - sum(unpack(x[:3520], 10) for x in ops)) % 1024, 10) + pack((img.ravel() - sum(unpack(x[3520:], 23) for x in ops)) % Q, 23)
for form, rules in (("plain form", PLAIN), ("bound form", BOUND), ("bound form without G10", BOUND - {"G10"})):
    stored = {}
    runs, tape, kids = keygen(ROWS[3], lambda i: 0, rules, lambda step, sent, runs: step == "four" and stored.update((r.i, copy.copy(r)) for r in runs))
    mine, cheat = rng.integers(-4, 5, (11, N)), stored.pop(0)
    ops = [cover(cheat.sid, j, tape["five"][0][j], tape["four"][0][j][64:])[64:] for j in range(1, 5)]
    op = cancel(ops, np.zeros((11, N), np.int64), cheat.image(mine))
    forged = lambda p: forges(p.rho + pack(power2round(p.t)[0], 10), mine[:L], rng)
    if "G10" in rules or rules == PLAIN:
        report("event", f"{form}, nobody corrupt, all repeat: the same key again", kids == keygen(ROWS[3], lambda i: 0, rules)[2], ("yes", "no"))
        for good, kind in ((None, "event"), (4, "control")):
            again, second, _ = keygen(ROWS[3], lambda i: int(i == good), rules, last="four")
            again[0].com = cover(again[0].sid, 0, again[0].sd, op)
            end = resume(dict(enumerate(again)), [again[0].com] + second["four"][0][1:], second | {"five": tape["five"]}, rules, range(1, 5))
            assert len(set(end.values())) == 1 and isinstance(end[1], bytes)  # all four honest parties sign one name
            report(kind, f"{form}, {'all honest parties repeat' if good is None else 'party 4 has new bytes'}: all sign one key, and the cheater tries a forgery", forged(again[1]), ("planted", "not planted"))
    cheat.sd = rng.bytes(64)
    cheat.com = cover(cheat.sid, 0, cheat.sd, op)
    for copied in ((1, 2, 3, 4), (1,)):
        procs = {0: cheat} | {i: copy.copy(stored[i]) for i in copied}
        end = resume(procs, [cheat.com] + tape["four"][0][1:], tape, rules, copied)
        signed = [i for i in copied if isinstance(end[i], bytes) and end[i] != kids[i] and end[i] == end[1] and forged(procs[i])]
        if len(copied) == 4:
            report("event", f"{form}, all honest parties are copied after round 3: {len(signed)} sign a second key under which the cheater forges", len(signed) == 4, ("planted", "not planted"))
        else:
            report("mend" if "G10" in rules else "event", f"{form}, party 1 alone is copied: a second key under which the cheater forges" + (f", stop at {end[1]}" if not signed else ""),
                   signed, ("the copy signs it", "the copy does not sign"))
runs, tape, _ = keygen(ROWS[3], lambda i: 0, PLAIN, last="four")
cheat, coms = runs[0], tape["four"][0]
ops = [cover(cheat.sid, j, copy.copy(runs[j]).four(coms, None)[0], coms[j][64:])[64:] for j in (1, 2, 3)]
g = stream("mask", cheat.salt, cheat.root(0, 4))
cheat.com = cover(cheat.sid, 0, cheat.sd, cancel(ops, g.integers(0, 1024, (11, N)), cheat.image(mine) + g.integers(0, Q, (K, N))))
end = resume(dict(enumerate(runs)), [cheat.com] + coms[1:], tape | {"five": ([b""] * 5, None)}, PLAIN, range(1, 5))
assert len(set(end.values())) == 1 and isinstance(end[1], bytes)
report("control", "plain form, no run has ended, and party 4 is held back while copies of the others open: all sign one key, and the cheater tries a forgery", forged(runs[1]), ("planted", "not planted"))

print("2. One repeat at 5 of 7 with five active: party 2 runs again, and parties 0 and 1 are corrupt")
U, (b0, b1) = (0, 1, 2), np.array(ROWS[5][6]) / 2**20
new, hidden = 0.1272 * (1 - 2 * b0)**2 + 2 * 4.21 * b0**2, 6 * 0.1272 * (1 / 3 - 2 * b1)**2 + 4 * 4.21 * b1**2


def replay(key, runs, tape, seed, rules):
    """Party 2 on its old bytes and the recorded replies, with another seed for the set 0, 1, 2. Gives the rounds that it answered and its stop, and the process."""
    r, d, c = Run(2, ROWS[5], key, rules), copy.copy(runs[0]), copy.copy(runs[1])
    d.seed, c.seed, done = d.seed | {U: seed}, c.seed | {U: seed}, ""
    r.one()
    try:
        r.two(tape["two"][0], tape["two"][1][2] | {0: d.box(2)})
        done = "2"
        r.three(tape["three"][0], tape["three"][1][2] | {x.i: x.same(x.i, 2, x.got[2]) for x in (d, c)})
        done = "2 3 4"
        end = resume({0: d, 1: c, 2: r}, tape["four"][0][:2] + [r.com] + tape["four"][0][3:], tape, rules, [2])[2]
        done += " 5" if isinstance(end, bytes) else " " + end
    except Stop as stop:
        done += " " + str(stop)
    return done, r


def known(d, c, seed):
    """What parties 0 and 1 know of the rest of party 2 in the set 2 to 6: the part that this seed draws, or with no seed the part that stays."""
    if seed is None:
        return sum((d if 0 in u else c).draw("piece", u, d.v) for u in d.held if 2 in u and u != U and {0, 1} & set(u)) * (1 / 2 - b0 - b1) / 1024
    d.seed[U] = c.seed[U] = seed
    return ((1 - 2 * b0) * d.draw("piece", U, d.v) - b0 * (d.draw("noise", (0, 2), d.w) + c.draw("noise", (1, 2), d.w))) / 1024


def search(runs, bits, top):
    """The dealer ranks seeds by the key check on what it knows, with the mean of the hidden part."""
    d, c = copy.copy(runs[0]), copy.copy(runs[1])
    d.seed, c.seed = dict(d.seed), dict(c.seed)
    fixed, seeds = known(d, c, None), [H("try", x, size=32) for x in range(1 << bits)]
    score = np.concatenate([statistic(roots(fixed + np.array([known(d, c, s) for s in seeds[k:k + 512]])), 5, d.B, hidden) for k in range(0, 1 << bits, 512)])
    return [(seeds[k], roots(fixed + known(d, c, seeds[k]))) for k in np.argsort(-score)[:top]]


def trial(key):
    runs, tape, kids = keygen(ROWS[5], lambda i: key, PLAIN)
    assert len(set(kids)) == 1
    best = search(runs, BITS, TOP)
    seen = [replay(key, runs, tape, s, PLAIN) for s, _ in best]
    good = next(s for (s, _), (y, _) in zip(best, seen) if y == "2 3 4 5")
    return [(key, s, x, good, r.check([range(2, 7)]) > 1) for (s, x), (y, r) in zip(best, seen) if y == "2 G5"]


KEYS, BITS, TOP = 8, 16, 60
with get_context("fork").Pool(4) as pool:
    found = pool.map(trial, range(KEYS))
refused, counts = sum(found, []), list(map(len, found))
report("event", f"plain form, the {TOP} most promising of 2^{BITS} seeds on each of {KEYS} certified keys: {len(refused)} of {KEYS * TOP} replays refused, by key {counts}",
       refused, ("the verdict shows", "it does not show"))
key, bad, x, good, there = refused[0]
fresh = (rng.standard_normal((2000, 11, 128)) + 1j * rng.standard_normal((2000, 11, 128))) * (128 * hidden)**0.5 * RHO
share = (statistic(x + fresh, 5, 0.0427) > 1).mean()
print(f"   {sum(y[4] for y in refused)} of them fail in the set 2 to 6, on which the dealer ranks. The first does, and it would fail there beside {100 * share:.1f}% of other hidden parts")
assert there and 0 < share < 0.5
print("   below: the rounds that party 2 answers, and the test at which it stops")
for out in ((4, 6, "G10", 7), (5, 6, "G10", 7), (7,), (6, "G10"), (5, "G10"), (5,), ("G10",), (4,), ()):
    rules = BOUND - set(out)
    form = "plain form" if rules == PLAIN else "bound form" + (" without " + ", ".join(map(str, out)) if out else "")
    runs, tape, kids = keygen(ROWS[5], lambda i: key, rules)
    (one, r), (two, _) = (replay(key, runs, tape, s, rules) for s in (bad, good))
    assert r.check() > 1
    shows = out not in ((5,), ("G10",), (4,), ())
    report("event" if shows else "mend" if not out else "control", f"{form}, this seed and one that passes: {one}; {two}", one != two, ("the verdict shows", "it does not show"))
    if out in ((5,), ()):
        r = replay(key, runs, tape, good, rules)[1]
        read = cover(runs[0].sid, 2, tape["five"][0][2], r.com[64:])[64:]
        assert r.op != runs[2].op
        report("event" if out else "mend", f"{form}, the new opening under the recorded pad", read == r.op, ("shows", "does not show"))
    if out in ((4, 6, "G10", 7), (4,), ()):
        side, d, c = Run(2, ROWS[5], key, rules), copy.copy(runs[0]), copy.copy(runs[1])
        side.one()
        d.cm = H("another")
        cms, mine = [d.cm] + tape["two"][0][1:], tape["two"][1][2] | {0: d.box(2)}
        sent = side.two(cms, mine)[0]
        d.sid = c.sid = H("view", cms)  # the coordinator has new tags of 0 and 1, and old ones of the others
        tags = [x.same(x.i, 2, x.got[2]) for x in (d, c)] + [tape["three"][1][2][j] for j in range(3, 7)]
        opens = any(H("coin", 2, x) == cms[2] for x in (sent, xor(sent, veil(0, d.sid, 2, mine, tags))))
        report("event" if out else "mend", f"{form}, the coin on a list that no good party holds", opens, ("shows", "does not show"))

print("3. The same row: the dealer picks among 2^k seeds by the part of the rest that it knows. Refusals, and bits for each replay")
rng = np.random.default_rng(2)
draw = lambda v, *s: (rng.standard_normal((*s, 11, 128), dtype=np.float32) + 1j * rng.standard_normal((*s, 11, 128), dtype=np.float32)) * np.float32((128 * v)**0.5) * RHO.astype(np.float32)
unseen, rates = draw(hidden, 2000), {12: [], 16: []}
print(f"   of the variance of a rest the dealer draws {new / 0.3654:.2f} again, and {hidden / 0.3654:.2f} is hidden")
for key in range(15):
    fixed, best = draw(8 * 0.1272 * (1 / 2 - b0 - b1)**2), (0, None)
    for n in range(1, 17):
        x = fixed + draw(new, 4096)
        s = statistic(x, 5, 0.0427, hidden)
        best = max(best, (s.max(), x[s.argmax()]), key=lambda y: y[0])
        if n in (1, 16):
            rates[12 + int(np.log2(n))].append((statistic(best[1] + unseen, 5, 0.0427) > 1).mean())
for k, r in rates.items():
    p = np.median(r)
    print(f"   k = {k} | refused for {100 * p:.1f}% of hidden parts in the median of 15 keys, {100 * max(r):.0f}% for the worst of them | {-p * np.log2(p) - (1 - p) * np.log2(1 - p):.2f} bit")
