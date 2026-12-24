"""Majority Moulin's long opening: a party that takes its own share from the coordinator opens the coordinator's vector.

Run: python3 attacks-own-share.py

Left out: in the first round of OpenLong, party j tests the tags and the fit of the shares that it is handed, but
takes its own share from the coordinator's reply. The attack: among 2f + 1 parties with f corrupt, j holds only f
shares under honest tags. So the coordinator draws one polynomial of degree f through them and a value of its choice
at 0, and hands it out as j's own share and the corrupt parties' shares. Every honest party then opens a vector that
the attacker chose. The mend: j uses its own share from memory, so f + 1 honest shares fix each polynomial and the
false list fails the fit test.
The steps are those of OpenLong in specs/moulin-majority.md, section 2, on a vector of two groups. A dealer shares the
vector. The tags of the second round are left out, since the coordinator relays honest entries unchanged there. So is
the sealed layer, whose hash of a private part covers what the party was sent. The script judges the opened vector and
plays no key generation around it.
"""
import hashlib
import random

Q = 8380417
P = 240 * Q * 2**13 + 1  # the prime of the openings
GROUPS = 2  # the opened vector has GROUPS * (f + 1) coordinates


def value(coeffs, x):
    return sum(c * pow(x, e, P) for e, c in enumerate(coeffs)) % P


def coefficients(points):
    """The coefficients of the polynomial of least degree through the points (a, y), modulo P."""
    out = [0] * len(points)
    for a, y in points:
        basis, den = [1], 1
        for b, _ in points:
            if b != a:
                basis = [(u - b * w) % P for u, w in zip([0] + basis, basis + [0])]
                den = den * (a - b) % P
        scale = y * pow(den, -1, P) % P
        out = [(o + scale * c) % P for o, c in zip(out, basis)]
    return out


def fits(points, f):
    """The fit test: all points lie on one polynomial of degree f."""
    line = coefficients(points[: f + 1])
    return all(value(line, a) == y for a, y in points[f + 1 :])


def run(f, m, own_from_memory, rng, cheat=True):
    parties = list(range(1, m + 1))
    honest, corrupt = parties[: m - f], parties[m - f :]
    true = [rng.randrange(P) for _ in range(GROUPS * (f + 1))]
    false = [rng.randrange(P) for _ in range(GROUPS * (f + 1))]
    sharing = [[x] + [rng.randrange(P) for _ in range(f)] for x in true]
    share = {i: [value(s, i) for s in sharing] for i in parties}
    keys = {(i, j): rng.randbytes(32) for i in parties for j in parties if i < j}
    tag = lambda i, j, x: hashlib.sha3_256(keys[min(i, j), max(i, j)] + repr((i, j, x)).encode()).digest()
    # Group g of a vector is the polynomial with its f + 1 coordinates as coefficients.
    group = lambda vec, g, x: value(vec[g * (f + 1) : (g + 1) * (f + 1)], x)
    opened = {}
    for j in honest:
        # First round: each party sends j its shares of the values Q_g(j), with a tag, and the coordinator relays them.
        reply = {i: [group(share[i], g, j) for g in range(GROUPS)] for i in parties}
        tags = {i: tag(i, j, reply[i]) for i in parties if i != j}
        if cheat:  # j's own entry and the corrupt entries come from one false polynomial
            base = [i for i in honest if i != j][:f]
            for i in corrupt + [j]:
                reply[i] = [value(coefficients([(0, group(false, g, j))] + [(a, reply[a][g]) for a in base]), i)
                            for g in range(GROUPS)]
            tags.update({c: tag(c, j, reply[c]) for c in corrupt})
        if own_from_memory:
            reply[j] = [group(share[j], g, j) for g in range(GROUPS)]
        if any(tags[i] != tag(i, j, reply[i]) for i in tags):
            return f"party {j} stops, a tag fails"
        lists = [[(i, reply[i][g]) for i in parties] for g in range(GROUPS)]
        if not all(fits(points, f) for points in lists):
            return f"party {j} stops, its list does not fit"
        opened[j] = [coefficients(points[: f + 1])[0] for points in lists]
    # Second round: each party sends its values Q_g(j), and all read the coefficients.
    opened.update({c: [group(false if cheat else true, g, c) for g in range(GROUPS)] for c in corrupt})
    lists = [[(i, opened[i][g]) for i in parties] for g in range(GROUPS)]
    if not all(fits(points, f) for points in lists):
        return "the second round does not fit"
    read = sum((coefficients(points[: f + 1]) for points in lists), [])
    if read == false:
        return "every honest party opens the attacker's vector"
    return "the true vector opens" if read == true else "another vector opens"


rng = random.Random(1)
for f in (1, 2, 3):
    for memory in (False, True):
        where = "memory" if memory else "the coordinator"
        print(f"f = {f}, {2 * f + 1} parties, honest coordinator, own share from {where}: {run(f, 2 * f + 1, memory, rng, cheat=False)}")
    for m, memory in ((2 * f + 1, False), (2 * f + 1, True), (2 * f + 2, False)):
        where = "memory" if memory else "the coordinator"
        print(f"f = {f}, {m} parties, own share from {where}: {run(f, m, memory, rng)}")
