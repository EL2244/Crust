"""Tools of the adversary for plays on the engine of unaided Moulin. They read messages and public values alone."""
import numpy as np

import _moulin_unaided_plays as K
from _moulin_unaided_plays import P, WHOLE

N, NK = 16384, 5895
layout = WHOLE.plain.build


def recorded(s, i, rounds):
    """The messages of party i in these rounds, as they went over the wire. They are handed on unread."""
    return {rno: dict(s.sent[rno][i]) for rno in rounds if i in s.sent.get(rno, {})}


def replay(s, i, messages):
    for rno, fields in messages.items():
        for name, value in fields.items():
            s.put(rno, i, name, value)


def leave(s, *parties):
    """In a copy, the session waits no more for processes that run once."""
    for i in parties:
        s.wait.pop(i, None)


def phases(fields, sk, which):
    """The slots of the ciphertexts with these numbers, from their fields in round 1 and the secret under them."""
    r, E, out = WHOLE.ring, WHOLE.engine, {}
    for j in which:
        x = E.rns_unpack(fields["ct%d" % j], 4, (N,)).scale(r.PRIMES[0])
        ct = r.R(1, np.concatenate([np.zeros((1, N), dtype=np.uint64), x.res]))
        out[j] = r.slots(((ct - WHOLE.crs.A(j) * r.R.of(1, sk)).centred() % P).astype(np.int64))
    return out


def at(slots, places):
    return np.array([slots[j][s] for j, s in places], dtype=np.int64)


def mask_places(kind):
    """The places of the masks on s1: the first values of R in key generation, and the bare masks of the key rows otherwise."""
    B = layout(kind, 4 if kind == "batch" else 0, False, 0)
    if kind == "key":
        return B.plain_at["R"][:1280]
    rows = {row.name: row for row in B.row_list}
    return [rows["key", j].masks[c] for j in range(427) for c in range(3)][:1280]


def masks(kind, fields, sk):
    places = mask_places(kind)
    return at(phases(fields, sk, sorted({j for j, _ in places})), places)


def opened(s, rno, name, count):
    """The first values of a sum modulo P that the coordinator returned."""
    data = s.got[rno][0][name]
    return K.unpack(data, 8 * len(data) // 44, P)[:count]


def summed(s, rno, name):
    """The sum modulo P of the messages in hand."""
    return sum(s.values(rno, i, name) for i in s.sent[rno] if name in s.sent[rno][i]) % P
