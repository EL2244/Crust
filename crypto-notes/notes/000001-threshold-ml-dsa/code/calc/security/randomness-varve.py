"""Varve: what known coins at one honest member do to the count of honest votes that open a seed.

Run: python3 randomness-varve.py
Models: steps 2, 5 and 8 of the session in specs/varve.md, on four rows of 21 values over F_3329, with no masks and no tests.
The KEM is ideal. The attacker holds f members, reads all posts, and knows the fresh bytes of one honest member of the base.
A move leaves the lasting secret out of the hash for some coins of this member, so that they follow from the known bytes:
the encryption coins of its files for late parties, those of its dealing as well, or the coins of its KEM key for the session.
Control: all coins hash the lasting secret, as the specification asks. The attacker makes the same guesses in each run.
"""
from itertools import combinations

import numpy as np

from _mldsa65 import interpolate, shake256

P, WIDTH = 3329, 4 * 21
at = lambda points, x: interpolate(list(points), list(points.values()), x, P)
H = lambda *a: shake256(repr(a).encode(), 32)
values = lambda *a: np.frombuffer(shake256(repr(a).encode(), 2 * WIDTH), dtype="<u2").astype(np.int64) % P


def votes_needed(parties, late, raw):
    rng = np.random.default_rng(5)
    f = (parties - 1) // 3
    members, absent = list(range(1, parties - late + 1)), range(parties - late + 1, parties + 1)
    base, corrupt, h = members[:parties - f], members[:f], f + 1
    lasting, fresh, sealed = {i: rng.bytes(32) for i in range(1, parties + 1)}, {i: rng.bytes(32) for i in members}, {}
    coin = lambda i, use, j: H(i, use, j, fresh[i], None if i == h and use in raw else lasting[i])

    def encaps(ek, m):
        sealed[ek, H("ct", ek, m)] = H("shared", ek, m)
        return H("ct", ek, m), H("shared", ek, m)

    decaps = lambda dk, ct: sealed.get((H("ek", dk), ct), H("reject", dk, ct))
    ek = {j: H("ek", coin(j, "session key", 0)) for j in members}

    # Deal: the pad of each dealer at degree f. The f members after the dealer are streamed, and the others get a part.
    pad, point, ct, part = {i: values("pad", lasting[i]) for i in members}, {}, {}, {}
    for i in members:
        stream = {}
        for j in set(members) - {i}:
            ct[i, j], key = encaps(ek[j], coin(i, "dealing", j))
            stream[j] = values("stream", i, j, key)
        fixed = {0: pad[i]} | {j: stream[j] for j in (members[(i + k) % len(members)] for k in range(f))}
        point |= {(i, j): at(fixed, j) for j in members}
        part |= {(i, j): (point[i, j] - stream[j]) % P for j in stream}
    # The pads of the base fix the polynomial of a row. A dealer outside the base has a public offset from its pad to its point.
    true = {j: at({i: pad[i] for i in base}, j) for j in range(parties + 1)}
    offset = {j: (true[j] - pad[j]) % P for j in members}
    # Help: the file of member h holds its point of each late party's polynomial, under a key that it seals to that party.
    toward = lambda j, x: at({i: point[i, x] for i in base}, j)
    file = {j: (toward(j, h) - values("help", j, h, encaps(H("listed", j), coin(h, "files", j))[1])) % P for j in absent}

    # The attacker reads posts, the points of its own members, and the fresh bytes of h.
    guess = lambda use, j: H(h, use, j, fresh[h], None)
    routes = [
        {j: at({c: toward(j, c) for c in corrupt} | {h: file[j] + values("help", j, h, H("shared", H("listed", j), guess("files", j)))}, 0) for j in absent},
        {h: at({j: part[h, j] + values("stream", h, j, H("shared", ek[j], guess("dealing", j))) for j in corrupt + [h + 1]}, 0)},
        {i: offset[i] + at({c: point[i, c] for c in corrupt} | {h: part[i, h] + values("stream", i, h, decaps(guess("session key", 0), ct[i, h]))}, 0) for i in members if i != h},
    ]
    for votes in range(parties):
        for tried in (s for n in range(4) for s in combinations(routes, n)):
            have = {i: x for route in tried for i, x in route.items()} | {c: true[c] for c in corrupt}
            have |= {i: true[i] for i in [i for i in base if i not in have][:votes]}      # a vote shows the point of its party
            if len(have) >= len(base) and (at(dict(list(have.items())[:len(base)]), 0) == true[0]).all():
                return votes


print("honest votes until the seeds of all four rows open, with raw coins of: files; files and dealing; session key; none (control)")
for parties in (4, 25, 26, 37):
    f = (parties - 1) // 3
    got = [[votes_needed(parties, late, raw) for raw in (["files"], ["files", "dealing"], ["session key"], [])] for late in (f, f - 1, 0)]
    assert got == [[parties - 2 * f - late, parties - 2 * f - late - 1, int(late == f), parties - 2 * f] for late in (f, f - 1, 0)]
    print(f"N = {parties}, f = {f}: with f honest parties late", *got[0], "| with f - 1 late", *got[1], "| with nobody late", *got[2])
