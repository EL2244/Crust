"""Links, base transfers and both runs of a pair (section 5.1)."""
from arrays import *
from columns import T, grow, puncture, xor

TIMES = np.zeros((256, 256), np.uint8)
for e in range(8):
    x = np.arange(256) << e
    for k in range(14, 7, -1):
        x ^= (x >> k & 1) * (0x11B << k - 8)
    TIMES[np.arange(256) >> e & 1 == 1] ^= x.astype(np.uint8)
bits = lambda b: np.unpackbits(np.frombuffer(b, np.uint8), bitorder="little")
total = lambda x: np.bitwise_xor.reduce(x, 0)
psid = lambda sid, j, h: H("pair-sid", sid, bytes([min(j, h), max(j, h)])).read(64)


def linked(pairs, plan, sid, i, h, round):
    """The streams of the link from place i to place h, which read the numbers of both."""
    a, b = plan.members[i], plan.members[h]
    return lambda name, *parts: pairs.K("glaze-lasting/link-" + name, a, b, psid(sid, a, b), bytes([round]), *parts)


def link(pairs, plan, sid, h, round, dg, message):
    """The padded and tagged message to place h."""
    if not message:
        return b""
    F = linked(pairs, plan, sid, plan.members.index(pairs.i), h, round)
    padded = xor(message, F("pad").read(len(message)))
    return padded + F("tag", dg, padded).read(32)


def unlink(pairs, plan, sid, j, round, dg, sent):
    if not sent:
        return b""
    F = linked(pairs, plan, sid, j, plan.members.index(pairs.i), round)
    assert sent[-32:] == F("tag", dg, sent[:-32]).read(32)
    return xor(sent[:-32], F("pad").read(len(sent) - 32))


class Run:
    """One end of a run that gives count transfers."""

    def __init__(r, psid, chooser, holder, number, count): r.way, r.count, r.size = psid + bytes([chooser, holder, number]), count, -(-count // 8) + 20

    def sums(r, tree, leaves, hole=0):
        """The sum of all known columns, and the sums by bit of the index XOR the hole."""
        column = lambda w, leaf: T("run-bits", r.way, le(w, 8), T("run-leaf", r.way, le(w, 8), leaf, 32), r.size) if leaf else bytes(r.size)
        g = np.array([np.frombuffer(column(tree + (x << 16), v), np.uint8) for x, v in enumerate(leaves)])
        return total(g), [total(g[(np.arange(256) ^ hole) >> e & 1 == 1]) for e in range(8)]

    def rows(r, by): return sum(np.unpackbits(np.array(by)[:, e], axis=1, bitorder="little") << e for e in range(8)).T
    def out(r, row, y): return T("run-out", r.way, le(row, 8), y.tobytes() + bytes(5), 32)

    def weigh(r, seed, x):
        chi = np.frombuffer(H("run-weights", r.way, seed).read(20 * (8 * r.size - 160)), np.uint8).reshape(-1, 20)
        masks = np.kron(np.eye(20, dtype=np.uint8), 1 << np.arange(8, dtype=np.uint8)[:, None])
        return total(TIMES[x[:, :, None], np.vstack([chi, masks])[:, None]])

    def grow(r, roots, both):
        grown = [grow(r.way, c, roots[32 * c:32 * c + 32], 8, both[8 * c:8 * c + 8]) for c in range(27)]
        u, v = zip(*[r.sums(c, leaves) for c, (_, leaves) in enumerate(grown)])
        r.choices, r.t = np.unpackbits(u[0], bitorder="little"), r.rows(v)
        return b"".join(m for m, _ in grown) + b"".join((x ^ u[0]).tobytes() for x in u[1:])

    def hold(r, choices, picked, message, seed):
        assert len(message) == 17280 + 26 * r.size
        held = [puncture(r.way, c, message[640 * c:640 * c + 640], 8, choices[8 * c:], picked[8 * c:]) for c in range(27)]
        fix = np.frombuffer(bytes(r.size) + message[17280:], np.uint8).reshape(27, -1)
        r.delta, r.seed = np.array([x[0] for x in held], np.uint8), seed
        r.q = r.rows([[w ^ fix[c] * (x[0] >> e & 1) for e, w in enumerate(r.sums(c, x[2], x[0])[1])] for c, x in enumerate(held)])
        return seed

    def answer(r, seed):
        r.picked = [r.out(row, r.t[row]) for row in range(r.count)]
        return r.weigh(seed, np.hstack([r.choices[:, None], r.t])).tobytes()

    def check(r, answer):
        a = np.frombuffer(answer, np.uint8).reshape(28, 20)
        assert (r.weigh(r.seed, r.q) == a[1:] ^ TIMES[r.delta[:, None], a[0]]).all()
        r.both = [(r.out(row, r.q[row]), r.out(row, r.q[row] ^ r.delta)) for row in range(r.count)]


class End:
    """The end of place i toward place j. A subclass gives the strings and the first two turns."""

    def __init__(p, sid, i, j, grows, count, draws, wide, other):
        p.psid, p.j, p.grows, p.count, p.draws, p.wide, p.other = psid(sid, i, j), j, grows, count, draws, wide, other
        g, h = (i, j) if grows else (j, i)
        p.runs = Run(p.psid, g, h, 1, count + 216), Run(p.psid, h, g, 2, count)

    def turn(p, turn, incoming=b""):
        """The message of this turn from turn 2 on, on that of the turn before. The holder acts in even turns, and sets wide to z before turn 2."""
        one, two = p.runs
        roots, seed = (lambda: p.draws.bytes("run-root", p.j, 864)), (lambda: p.draws.bytes("run-seed", p.j, 32))
        assert p.grows == turn % 2
        if turn == 2:
            return one.hold(p.bits, [p.string(t, z) for t, z in enumerate(p.wide)], incoming, seed())
        if turn in (3, 6):
            return p.runs[turn // 6].answer(incoming)
        if turn == 4:
            one.check(incoming)
            return two.grow(roots(), one.both[p.count:])
        if turn == 5:
            return two.hold([int(b) for b in one.choices[p.count:]], one.picked[p.count:], incoming, seed())
        two.check(incoming)
        return b""

    def sending(p): return p.runs[p.grows].both[:p.count]
    def receiving(p): return [int(b) for b in p.runs[1 - p.grows].choices[:p.count]], p.runs[1 - p.grows].picked[:p.count]
