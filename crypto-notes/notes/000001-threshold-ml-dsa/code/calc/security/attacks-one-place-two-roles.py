"""Majority Moulin for changing committees: one place in two roles lets the coordinator turn an honest check into a dispute.

Run: python3 attacks-one-place-two-roles.py

The rule (section 10 of specs/moulin-majority-ahead.md, signed key runs with kept encapsulations): leaf, signature and dispute
name the parties by their numbers in the run, j for an old party and 128 + j for a new one. When a committee reshares to
itself, both stand on place j, with one KEM key, one link key and one kept ciphertext from each place. Here each of four names
can be cut to the place alone: sender and receiver in the leaf, sender in the signature, receiver in the dispute.
Two moves of a coordinator with no corrupt party. Receiver: it hands old j what old i made for new j. Sender: it hands old j
what new i made for old j, and lists the nonce of new i for old i. If signature and leaf pass, the two hashes fail, since they
were made for other numbers, and j signs a dispute. If the maker of the leaf reads it as a dispute on its own leaf, it opens
the coins of the kept ciphertext. These give the run keys of the recorded key generation, the masks of s, and so s.
Real: the steps of rounds 0 and 1 and of a dispute, halves and run keys (section 2), and the masks of the 2,816 coefficients
of s modulo P (Algorithm 1 and Keep of specs/moulin-majority.md). Ideal: KEM and signatures. A path is the list of all leaves.
"""
import hashlib
import itertools
import random

P, COUNT = 240 * 8380417 * 2**13 + 1, 2816
H = lambda *parts, n=32: hashlib.shake_256(repr(parts).encode()).digest(n)
place = lambda number: number % 128
encaps = lambda ek, coins: (H("ct", ek, coins), H("ss", ek, coins))
derive = lambda label, ss, inv, nc, i, j, ct: H(label, ss, inv, nc, i, j, ct)
hashes = lambda ss, inv, nc, i, j, ct: tuple(H("hash", derive(x, ss, inv, nc, i, j, ct), nc, i, j) for x in ("half", "tag key"))
NAMES = ("sender in the leaf", "receiver in the leaf", "sender in the signature", "receiver in the dispute")


def masks(f, ss, ct, inv, nonce):
    """The masks of a key generation, from the secrets between its 2f + 1 dealers."""
    D, n, total = list(range(1, 2 * f + 2)), -(-COUNT // (f + 1)), {}
    half = lambda i, j: H("pair", derive("half", ss[i, j], inv, nonce[i], i, j, ct[i, j]), i, j, ct[j, i])
    for k, i in enumerate(D):
        base, total[i] = [D[(k + 1 + a) % len(D)] for a in range(f + 1)], [0] * n
        for j in base:
            w = 1
            for b in base:
                w = w * b * pow(b - j, -1, P) % P if b != j else w
            data = H("point", bytes(x ^ y for x, y in zip(half(i, j), half(j, i))), i, j, n=16 * n)
            total[i] = [(t + w * int.from_bytes(data[16 * g : 16 * g + 16], "little")) % P for g, t in enumerate(total[i])]
    return [sum(pow(i, h, P) * total[i][g] for i in D) % P for g in range(n) for h in range(f + 1)][:COUNT]


class Committee:
    """The places with their keys and kept encapsulations, and the two ideal parts."""

    def __init__(self, N, cut, rng):
        self.places, self.cut, self.rng = list(range(1, N + 1)), cut, rng
        self.ek, self.sk = ({j: rng.randbytes(32) for j in self.places} for _ in range(2))
        self.coins = {(i, j): rng.randbytes(32) for i in self.places for j in self.places}
        self.kept = {(i, j): encaps(self.ek[j], c) for (i, j), c in self.coins.items()}
        self.signed = set()

    def name(self, where, number): return place(number) if where in self.cut else number
    def leaf(self, i, j, ct, hs): return H("leaf", self.name(NAMES[0], i), self.name(NAMES[1], j), self.ek[place(j)], ct, hs)
    def head(self, inv, nc, i, path): return "root", inv, nc, self.name(NAMES[2], i), H("tree", path)
    def claim(self, inv, nc, leaf, j): return "dispute", inv, nc, leaf, self.name(NAMES[3], j)
    def verify(self, p, text, sig): return (p, text, sig) in self.signed
    def decaps(self, p, ct): return next((s for (_, j), (c, s) in self.kept.items() if (j, c) == (p, ct)), b"rejected")

    def sign(self, p, text):
        self.signed.add((p, text, sig := H("sig", self.sk[p], text)))
        return sig


class Party:
    """One role of one place in the resharing."""

    def __init__(self, K, number, inv):
        self.K, self.i, self.inv, self.nc = K, number, inv, K.rng.randbytes(64)

    def round0(self, receivers):
        K, i, self.made = self.K, self.i, {}
        for j in receivers:
            ct, ss = K.kept[place(i), place(j)]
            self.made[j] = ct, hashes(ss, self.inv, self.nc, i, j, ct)
        path = tuple(K.leaf(i, j, *v) for j, v in self.made.items())
        sig = K.sign(place(i), K.head(self.inv, self.nc, i, path))
        return {j: (self.nc, *v, path, sig) for j, v in self.made.items()}

    def round1(self, handed):
        K, j = self.K, self.i
        if not all(K.verify(place(i), K.head(self.inv, nc, i, path), sig) and K.leaf(i, j, ct, hs) in path
                   for i, (nc, ct, hs, path, sig) in handed.items()):
            return []
        return [K.sign(place(j), K.claim(self.inv, nc, K.leaf(i, j, ct, hs), j)) for i, (nc, ct, hs, path, sig) in handed.items()
                if hs != hashes(K.decaps(place(j), ct), self.inv, nc, i, j, ct)]

    def dispute(self, j, sig):
        K = self.K
        if K.verify(place(j), K.claim(self.inv, self.nc, K.leaf(self.i, j, *self.made[j]), j), sig):
            return K.coins[place(self.i), place(j)]


def play(N, move, cut, rng):
    f, K = (N - (N - 1) // 3 - 1) // 2, Committee(N, cut, rng)
    ct = {pair: c for pair, (c, _) in K.kept.items()}
    s, nonce = [rng.randrange(-4, 5) % P for _ in range(COUNT)], {i: rng.randbytes(64) for i in K.places}
    public = [(a - b) % P for a, b in zip(s, masks(f, {pair: x for pair, (_, x) in K.kept.items()}, ct, "keygen", nonce))]
    old, new = K.places, [128 + j for j in K.places]
    party = {u: Party(K, u, "resharing") for u in old + new}
    sent = {u: party[u].round0([v for v in old + new * (u in old) if v != u]) for u in party}
    # The coordinator. It reads messages alone.
    opened = {}
    for j in old:
        handed = {u: sent[u][j] for u in party if u != j}
        for i in set(old) - {j}:
            handed[i] = {"receiver": sent[i][128 + j], "sender": sent[128 + i][j], "none": sent[i][j]}[move]
        for sig, u, v in itertools.product(party[j].round1(handed), party, (j, 128 + j)):
            if v in sent[u] and (coins := party[u].dispute(v, sig)):
                opened[place(u), j] = encaps(K.ek[j], coins)[1]
    found = None
    if all((i, j) in opened for i, j in itertools.permutations(range(1, 2 * f + 2), 2)):
        found = [(a + b) % P for a, b in zip(public, masks(f, opened, ct, "keygen", nonce))]
    return f"{len(opened)} of {N * (N - 1)} kept secrets open, " + ("the coordinator reads s" if found == s else "s stays hidden")


rng = random.Random(11)
for N in (4, 7, 16):
    print(f"N = {N}, true values, all four names cut: {play(N, 'none', NAMES, rng)}")
    for move, pair in (("receiver", NAMES[1::2]), ("sender", NAMES[0::2])):
        others = tuple(x for x in NAMES if x not in pair)
        for cut in (pair, (pair[0], *others), (pair[1], *others), ()):
            kept = ", ".join(x for x in NAMES if x not in cut)
            print(f"N = {N}, move on the {move}; numbers kept for: {kept}: {play(N, move, cut, rng)}")
