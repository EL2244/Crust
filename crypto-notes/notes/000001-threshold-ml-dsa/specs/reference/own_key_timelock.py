#!/usr/bin/env python3
"""own_key_timelock.py FILE  forms the values of a file in code/own-key-timelock/vectors again from
specs/own-key-timelock.md, and compares them. It branches on secrets and erases nothing. ML-KEM-1024 and ML-DSA come
from code/rime/reference/fips.py, which needs the packages of requirements.txt beside it."""
import pathlib
import sys

from Cryptodome.Hash import cSHAKE256

sys.path.append(str(pathlib.Path(__file__).resolve().parents[2] / "code" / "rime" / "reference"))
import fips

P, W, KEM, SLOT = 3329, 21, 1568, 1632


def le(x): return x.to_bytes(8, "little")
def xor(a, b): return bytes(x ^ y for x, y in zip(a, b))


def encode_string(s):
    n = max(1, ((8 * len(s)).bit_length() + 7) // 8)
    return bytes([n]) + (8 * len(s)).to_bytes(n, "big") + s


def H(name, *fields):
    """A stream: read(n) gives the next n bytes."""
    return cSHAKE256.new(b"".join(map(encode_string, fields)), b"own-key-timelock/" + name.encode())


def value(stream):
    out = []
    while len(out) < W:
        x = int.from_bytes(stream.read(3), "little")
        out += [c for c in (x % 4096, x // 4096) if c < P]
    return out[:W]


def encode(v): return sum(x << 12 * i for i, x in enumerate(v)).to_bytes(32, "little")


def decode(b):
    x = int.from_bytes(b, "little")
    v = [x >> 12 * i & 4095 for i in range(W)]
    return v if x < 2**252 and max(v) < P else None


def epoch(committee, n, late): return b"\1" * 32 + le(2) + committee + le(n) + bytes([late])
def context(ep, view): return H("context", ep, le(view)).read(64)
def release(root, cx, j): return H("release", root, cx, le(j)).read(32)
def digest(cx, j, rel): return H("announce", cx, le(j), rel).read(32)


def keys(cx, salt, j, rel):
    seed = H("seed", cx, salt, le(j), rel).read(64)
    return fips.kem_keygen(seed[:32], seed[32:])


def batch(ep, j, salt, views, items):
    kind = b"\0" if salt is None else b"\1" + salt
    return H("batch", ep + le(j) + kind + le(len(views)) + b"".join(map(le, views)) + items).read(64)


class Table:
    """The table of a view, from a pair of key and digest, or None, for each party. With too few keys T is None."""

    def __init__(t, ep, view, salt, late, announced):
        t.n, t.cx, t.salt, t.entry = len(announced), context(ep, view), salt, announced
        f = (t.n - 1) // 3
        keyed = [j for j, e in enumerate(announced) if e and fips.kem_key_valid(e[0])]
        if len(keyed) < 2 * f + 1:
            t.T = None
            return
        t.J = keyed[:2 * f + 1] if late else keyed
        t.T = f + 1 if late else len(t.J) - f
        listed = (b"\1" + b"".join(announced[j]) if j in t.J else b"\0" for j in range(t.n))
        t.D = H("table", t.cx + salt + bytes([t.T]) + b"".join(listed)).read(64)

    def expand(t, kappa):
        s = H("expand", t.cx, encode(kappa))
        return [value(s) for _ in range(t.n)], [s.read(32) for _ in range(t.n)]

    def share(t, kappa, a, j):
        return [(kappa[k] + sum(a[i - 1][k] * (j + 1)**i for i in range(1, t.T))) % P for k in range(W)]

    def wrap(t, label, tail, j, ct, key):
        s = H("wrap", t.D, label, tail[:32], tail[32:], le(j), ct, key)
        return s.read(32), value(s)

    def enc(t, kappa, label, message):
        (a, coin), s, out = t.expand(kappa), H("mask", t.D, label, encode(kappa)), b""
        tail = xor(message, s.read(32)) + s.read(64)
        for j in t.J:
            key, ct = fips.kem_encaps(t.entry[j][0], coin[j])
            tag, pad = t.wrap(label, tail, j, ct, key)
            out += ct + encode([(x + y) % P for x, y in zip(t.share(kappa, a, j), pad)]) + tag
        return out + tail

    def secret(t, label, message, fresh): return value(H("secret", t.D, label, message, fresh))

    def open(t, label, given, data, deciding):
        """The message, or the word Refuse or Wait."""
        if len(data) != SLOT * len(t.J) + 96:
            return "Refuse"
        slots, tail = [data[SLOT * i:SLOT * (i + 1)] for i in range(len(t.J))], data[-96:]
        padded = [decode(s[KEM:KEM + 32]) for s in slots]
        if None in padded:
            return "Refuse"
        good, failed = {}, 0
        for j, s, sh in zip(t.J, slots, padded):
            if j not in given or digest(t.cx, j, given[j]) != t.entry[j][1]:
                continue
            ek, dk = keys(t.cx, t.salt, j, given[j])
            if ek != t.entry[j][0]:
                continue
            tag, pad = t.wrap(label, tail, j, s[:KEM], fips.kem_decaps(dk, s[:KEM]))
            if tag == s[-32:]:
                good[j + 1] = [(x - y) % P for x, y in zip(sh, pad)]
            else:
                failed += 1
        if len(good) >= t.T:
            points, kappa = sorted(good)[:t.T], [0] * W
            for x in points:
                weight = 1
                for y in points:
                    weight = weight * y * pow(y - x, -1, P) % P if y != x else weight
                kappa = [(k + weight * z) % P for k, z in zip(kappa, good[x])]
            message = xor(tail[:32], H("mask", t.D, label, encode(kappa)).read(32))
            return message if t.enc(kappa, label, message) == data else "Refuse"
        return "Refuse" if failed > len(t.J) - t.T or deciding and failed else "Wait"


def fixed(label, index):
    """The seeds of the tests (common/harness)."""
    return fips.shake256(b"harness/seed" + le(index) + label.encode()).read(32)


def short(data): return fips.shake256(data).read(32)


def announce(ep, view, salt, roots):
    cx = context(ep, view)
    rel = {j: release(root, cx, j) for j, root in enumerate(roots) if root}
    return rel, [(keys(cx, salt, j, rel[j])[0], digest(cx, j, rel[j])) if j in rel else None for j in range(len(roots))]


def known():
    salt, message = b"\x09" * 32, b"\x22" * 32
    for name, late in (("in-view", 0), ("late", 1)):
        ep = epoch(b"\3" * 64, 7, late)
        roots = [None if j == 1 else fixed(f"vectors/root/{j}", 0) for j in range(7)]
        rel, entry = announce(ep, 5, salt, roots)
        yield f"{name} context", context(ep, 5)
        for j in rel:
            yield from ((f"{name} root {j}", roots[j]), (f"{name} release {j}", rel[j]),
                        (f"{name} digest {j}", entry[j][1]), (f"{name} key {j}", short(entry[j][0])))
        yield f"{name} batch of key 0", batch(ep, 0, salt, [5], entry[0][0])
        yield f"{name} batch of digest 0", batch(ep, 0, None, [5], entry[0][1])
        yield f"{name} batch of digests 0 and 2 for views 5 and 6", batch(ep, 0, None, [5, 6], entry[0][1] + entry[2][1])
        t = Table(ep, 5, salt, late, entry)
        data = t.enc(t.secret(b"label", message, b"\x33" * 64), b"label", message)
        yield from ((f"{name} D", t.D), (f"{name} e and h of slot 0", data[KEM:SLOT]), (f"{name} w and v", data[-96:]),
                    (f"{name} sealed", short(data)))

        def verdicts(parties, data):
            both = (t.open(b"label", {j: rel[j] for j in parties}, data, deciding) for deciding in (0, 1))
            return "[" + ", ".join("Accept" if x == message else x for x in both) + "]"
        yield f"{name} verdicts of 0 2 3 4 5", verdicts([0, 2, 3, 4, 5], data)
        yield f"{name} verdicts of 0 2", verdicts([0, 2], data)
        spoiled = data[:SLOT - 1] + bytes([data[SLOT - 1] ^ 1]) + data[SLOT:]
        yield f"{name} verdicts of 0 2, last bit of h flipped", verdicts([0, 2], spoiled)

        def changed(places):
            return bytes(places.get(at, x) for at, x in enumerate(data))

        def tags(count): return changed({SLOT * i - 1: data[SLOT * i - 1] ^ 255 for i in range(1, count + 1)})
        def word(at, x): return changed({at: x % 256, at + 1: x // 256})
        spare, last = len(t.J) - t.T, SLOT * len(t.J) - 34
        for what, parties, x in (
                ("t releases", t.J[spare:], data), ("t - 1 releases", t.J[:t.T - 1], data),
                ("no release, one byte less", [], data[:-1]), ("no release, one byte more", [], data + b"\0"),
                ("no release, an entry of 3328", [], word(KEM, 3328)), ("no release, an entry of 3329", [], word(KEM, 3329)),
                ("no release, a top bit", [], changed({KEM + 31: 16})),
                ("no release, a last entry of 3328", [], word(last, 3328)),
                ("no release, a last entry of 3329", [], word(last, 3329)), ("no release, the last bit", [], word(last, 2**15)),
                ("slots - t false tags and their releases", t.J[:spare], tags(spare)),
                ("one more", t.J[:spare + 1], tags(spare + 1)),
                ("t releases, another ciphertext changed", t.J[1:t.T + 1], changed({0: data[0] ^ 255}))):
            yield f"{name} verdicts of {what}", verdicts(parties, x)
        (key, dig), given = entry[0], {j: rel[j] for j in rel if j <= t.T}
        for what, post in (("another digest", (key, entry[2][1])), ("another key", (entry[2][0], dig)),
                           ("an invalid key", (b"\xff\xff" + key[2:], dig))):
            u = Table(ep, 5, salt, late, [post] + entry[1:])
            x = u.enc(u.secret(b"label", message, b"\x33" * 64), b"label", message)
            yield f"{name} D with {what} at party 0", u.D
            verdict = u.open(b"label", given, x, 1)
            yield f"{name} verdict of 0 to t with {what}", "Accept" if verdict == message else verdict
            thin = Table(ep, 5, salt, late, [post] + entry[1:6] + [None]).T
            yield f"{name} threshold with {what} and no post of party 6", f"Some({thin})" if thin else "None"


def inner():
    ep, salt, roots = epoch(b"\3" * 64, 7, 1), b"\x09" * 32, [fixed("root", j) for j in range(7)]
    t = Table(ep, 5, salt, 1, announce(ep, 5, salt, roots)[1])
    kappa = t.secret(b"l", b"\x22" * 32, b"\x33" * 64)
    a, coin = t.expand(kappa)
    yield from (("root 0", roots[0]), ("D", t.D), ("sigma", encode(kappa)), ("coefficient 1", encode(a[0])),
                ("coins 0", coin[0]), ("share 0", encode(t.share(kappa, a, 0))))


def board():
    vote = [fips.keygen(65, fixed("vote", j))[0] for j in range(4)]
    yield from ((f"vote key {j}", short(key)) for j, key in enumerate(vote))
    name = b"the name of a source in 32 bytes, epoch, a view."
    committee = H("committee", *map(le, (1952, 2, 8, 10, 20)), name, *vote).read(64)
    ep = epoch(committee, 4, 1)
    salt = H("salt", ep, b"\7" * 24).read(32)
    t = Table(ep, 9, salt, 1, announce(ep, 9, salt, [fixed("root", j) for j in range(4)])[1])
    yield from (("committee", committee), ("salt", salt), ("D of view 9", t.D))
    yield "root from 01..01, vote key 0 and 02..02", H("root", b"\1" * 32, vote[0], b"\2" * 32).read(32)
    yield "hedge from the name n, 01..01 and 03..03", H("hedge", b"n", b"\1" * 32, b"\3" * 64).read(64)


if __name__ == "__main__":
    path = pathlib.Path(sys.argv[1])
    lines = [tuple(x.split(" = ")) for x in path.read_text().splitlines() if x and x[0] != "#"]
    formed = [(name, x if isinstance(x, str) else x.hex()) for name, x in {"known": known, "inner": inner, "board": board}[path.stem]()]
    for a, b in zip(lines, formed):
        if a != b:
            sys.exit(f"the line {a[0]} differs")
    if len(lines) != len(formed):
        sys.exit("the number of lines differs")
    print(len(lines), "lines agree")
