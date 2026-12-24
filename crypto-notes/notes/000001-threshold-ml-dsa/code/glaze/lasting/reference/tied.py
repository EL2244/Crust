"""Step 6 of the set-up and the store, on rows (sections 3 to 5)."""
from arrays import *
from columns import basis, grow, puncture, sums, tag

FIRST = np.array([basis(range(13, 25), 13 + c) for c in range(31)])


class Base:
    """The base of one party. Partners go by places."""

    def keep(b, listed): assert not any(listed)
    def label(b, j, h): return "setup-leaf", b.sid + bytes([j, h])

    def commit(b, h, both):
        """The bytes before the link (none on rows), and the message of step 6."""
        b.roots[h], d = b.draws.bytes("root", h, 32 * 31), b.depth
        grown = [grow(b.sid + bytes([b.i, h, 0]), c, b.roots[h][32 * c:32 * c + 32], d, both[d * c:]) for c in range(31)]
        u, b.tags[h] = (np.array(x).T for x in zip(*[sums(b.label(b.i, h), c, d, v, len(b.rows)) for c, (_, v) in enumerate(grown)]))
        return b"", b"".join(m for m, _ in grown) + pack((b.rows - u) % Q, 132)

    def hold(b, j, choices, picked, message):
        d, size = b.depth, 64 * b.depth + 128
        held = [puncture(b.sid + bytes([j, b.i, 0]), c, message[size * c:size * c + size], d, choices[d * c:], picked[d * c:]) for c in range(31)]
        digits, sent = obj(x[0] for x in held), unpack(message[31 * size:], 132, b.rows.size).reshape(-1, 31)
        assert sent.max() < Q
        keys = np.array([sums(b.label(j, b.i), c, d, x[2], len(b.rows), x[0]) for c, x in enumerate(held)]).T
        b.held[j] = digits, b"".join(y for x in held for y in x[1]), (keys + digits * sent) % Q

    def store(b, g, n, name, share):
        """Store and marks."""
        party = b.pairs.i
        out = b.head + g + bytes([party, b.plan.t, n]) + name + b.sid + pack(share, 132)
        for j in b.plan.partners(b.i):
            digits, paths, keys = b.held[j]
            out += b.roots[j] + pack(b.tags[j][:-3].T, 132) + pack(digits, 16) + paths + pack(keys[:-3].T, 132)
        return out + tag("store", b.pairs.own, out), bytes(4) + tag("marks", b.pairs.own, name + bytes([party]) + bytes(4))
