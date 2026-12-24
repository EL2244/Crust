"""Sections 2 and 3 of specs/moulin-unaided.md on the channel keys of J6: tasks, coins, the digest, echoes, commitments and tosses."""
from arrays import *

Hash = lambda label, *parts: hashlib.sha3_512(strings((b"moulin-u/" + label.encode(),) + parts)).digest()
G = lambda label, *parts: cshake("moulin-u/" + label, strings(parts))
xor = lambda a, b: bytes(x ^ y for x, y in zip(a, b, strict=True))


def PRF(key, label, *parts):
    head = left(136) + string(key)
    return cSHAKE256._new(head + bytes(-len(head) % 136) + strings(parts) + b"\0\1", b"moulin-u/" + label.encode(), b"KMAC")


def task(design, g, members, name):
    """The parts of a task of kind batch with no attempts. Party j has the index j + 1."""
    return design, b"\2", b"\0", g, bytes([len(members)]) + b"".join(le(j + 1, 2) for j in members), name


def summed(fields, bits):
    """The sums over the integers of one packed field of each party, at the bits that hold them."""
    count = len(fields[0])
    return pack(sum(fields), bits + (len(fields) - 1).bit_length()) if count else b""


class Channel:
    """All members of a session. starts holds the secret and the string of the coins of each, and pair(i, j) is a pair key."""

    def __init__(c, task, members, pair, starts):
        c.task, c.members, c.starts, c.index = task, members, starts, [le(j + 1, 2) for j in members]
        c.key = lambda a, b: hashed("glaze-joined")("engine-pair", pair(members[a], members[b])).read(32)
        c.others = lambda a: [b for b in range(len(members)) if b != a]

    def take(c, common): c.dg = Hash("view", c.dg, common)

    def nonces(c):
        """The entries of round 0. It fixes sid, and take on the common part of this round follows."""
        out = [PRF(hk, "nonce", st, *c.task).read(64) for hk, st in c.starts]
        c.sid = c.dg = Hash("sid", *c.task, *out)
        c.early = [PRF(hk, "coins", st, c.sid, b"early").read(64) for hk, st in c.starts]
        return out

    def coin(c, a, step, number): return PRF(c.early[a], "draw", step, le(number, 2)).read(64)
    def mask(c, a, number, rnd): return G("commit", c.sid, c.index[a], b"toss-%d" % number, rnd).read(128)

    def commitments(c, count):
        """The entry of each member on the tosses 1 to count."""
        one = lambda a, t: xor(c.mask(a, t, c.coin(a, b"toss-rnd", t)), bytes(64) + c.coin(a, b"piece", t))
        c.listed = [[one(a, t) for t in range(1, count + 1)] for a in range(len(c.members))]
        return [b"".join(x) for x in c.listed]

    def echo(c, name, values):
        """Messages, the common part and the private parts. The digest is not yet moved."""
        tag = lambda a, b: PRF(c.key(a, b), "echo", name, c.index[a], c.index[b], c.dg, values[a]).read(32)
        all = range(len(c.members))
        return [values[a] + b"".join(tag(a, b) for b in c.others(a)) for a in all], b"".join(values), [b"".join(tag(a, b) for a in c.others(b)) for b in all]

    def toss(c, number):
        """A round with the echo of a toss alone: messages, replies and the toss on the digest after it."""
        rnd = [c.coin(a, b"toss-rnd", number) for a in range(len(c.members))]
        sent, common, private = c.echo(b"toss-%d" % number, rnd)
        opened = [xor(c.listed[a][number - 1], c.mask(a, number, x)) for a, x in enumerate(rnd)]
        assert all(x[:64] == bytes(64) for x in opened)
        c.take(common)
        return sent, [common + x for x in private], Toss(c.dg, le(sum(num(x[64:]) for x in opened) % 2**512, 64))
