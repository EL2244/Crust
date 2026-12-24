"""A session of specs/moulin-unaided-engine.md among all members, on the insecure engine of the tests, which shows each value."""
import sys

import numpy as np

from rows import NOTE, J, le, need

sys.path.append(NOTE + "/code/glaze/lasting/reference")
from channel import G, PRF, Channel

P, SLOTS = J.P, 16384


def draw(s, count):
    out = np.zeros(0, np.uint64)
    while len(out) < count:
        raw = np.frombuffer(s.read(6 * (count - len(out))), np.uint8).reshape(-1, 6)
        x = np.pad(raw, ((0, 0), (0, 2))).view("<u8").ravel() % 2**44
        out = np.append(out, x[x < P])
    return out.astype(np.int64)


def pack(values):
    bits = np.unpackbits(np.asarray(values, "<u8").ravel().view(np.uint8).reshape(-1, 8), axis=1, bitorder="little")
    return np.packbits(bits[:, :44], bitorder="little").tobytes()


def parts(task):
    out = []
    while task:
        size = int.from_bytes(task[1:1 + task[0]], "big") // 8
        out, task = out + [task[1 + task[0]:][:size]], task[1 + task[0] + size:]
    return out


class Session(Channel):
    """opened maps the number of a pair to its opened slots. A variable is a list of places (ciphertext, slot) or (pair, slot)."""

    def __init__(s, meter, task, members, pair, starts, count, pairs, opened):
        super().__init__(parts(task), members, pair, starts)
        s.meter, s.waiting, s.round, s.all, s.claims = meter, [task] * len(members), 0, range(len(members)), []
        nonces = s.nonces()
        s.turn(nonces, b"".join(nonces))
        listed, s.values = s.commitments(3), np.array([s.stream(a, b"upload", count * SLOTS).reshape(count, SLOTS) for a in s.all])
        shown = s.values.sum(0) % P
        s.turn([x + pack(v) for x, v in zip(listed, s.values)], b"".join(listed) + pack(shown))
        s.tossed(1)
        open = np.zeros((len(pairs), SLOTS), bool)
        for e, slots in opened.items():
            open[e, slots] = True
        masks = np.zeros((len(members), len(pairs), SLOTS), np.int64)
        for a in s.all:
            masks[a][~open] = s.stream(a, b"products", int((~open).sum()))
        sent = masks.copy()
        sent[0] = (sent[0] + np.array([shown[j].astype(object) * shown[k] % P for j, k in pairs], np.int64)) % P
        total, s.products = sent.sum(0) % P, -masks % P
        hidden = [[e for e in range(len(pairs)) if e % len(members) == a] for a in s.all]
        for a in s.all:
            s.products[a, hidden[a]] = (s.products[a, hidden[a]] + total[hidden[a]] * ~open[hidden[a]]) % P
        s.squares = np.where(open, total, 0)
        s.turn([pack(x) for x in sent], pack(total[open]), [pack(total[e][~open[e]]) for e in hidden])

    def stream(s, a, name, count): return draw(G("draw", s.coin(a, b"engine", s.round), name, le(0, 2)), count)

    def turn(s, messages, common, private=None, taken=False):
        """The members answer the last reply with these messages, and the coordinator forms the next reply."""
        s.meter.round(s.members, s.waiting, lambda a, _: messages[a])
        if not taken:
            s.take(common)
        s.waiting, s.round = [common + x for x in private or [b""] * len(messages)], s.round + 1

    def tossed(s, number):
        sent, replies, toss = s.toss(number)
        s.turn(sent, b"", replies, True)
        return toss.total

    def pads(s, count):
        out = np.zeros((len(s.members), count), np.int64)
        for a in s.all:
            for b in range(a + 1, len(s.members)):
                x = draw(PRF(s.key(a, b), "prep", s.index[a], s.index[b], le(s.round, 2), s.dg), count)
                out[a], out[b] = (out[a] + x) % P, (out[b] - x) % P
        return out

    def open(s, shares):
        """One round that opens these values. shares holds a line for each member."""
        shares = np.array(shares % P, np.int64)
        sent = (shares + s.pads(shares.shape[1])) % P
        total = sent.sum(0) % P
        s.turn([pack(x) for x in sent], pack(total))
        return total.astype(object)

    def final(s):
        """The five rounds of the final check. This engine sends no proof."""
        for number in (2, 3):
            s.tossed(number)
            s.turn([b""] * len(s.members), b"")
        sent, common, private = s.echo(b"final", [b""] * len(s.members))
        s.turn(sent, common, private)
        s.meter.round(s.members, s.waiting, lambda a, _: None)
