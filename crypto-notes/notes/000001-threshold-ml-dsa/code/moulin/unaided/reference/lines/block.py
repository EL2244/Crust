"""The vectors of moulin-block."""
import numpy as np
from moulin import block, grid, online, party, plain
from moulin.encoding import join, pack
from moulin.field import P
from moulin.world import World
from .runs import MESSAGE, Lines, signatures
from .tapes import long, show, tape

N = block.N


def maps():
    B, four = block.build(), lambda v: long(np.asarray(v, dtype="<u4").tobytes())
    edges = np.diff(np.pad(B.opened, ((0, 0), (1, 1))).astype(np.int8), axis=1)
    pair, slot = np.nonzero(edges)
    ends = lambda kind, sets: B.places[kind][:, 0].reshape(sets, -1)[:, [0, -1]]
    attempts = np.stack([ends(k, grid.ATTEMPTS) for k in ("test", "cell", "digit")], axis=1).reshape(-1, 2)
    signs = block.public_signs(tape("sid").read(64), tape("total").read(64))
    sums, on = grid.Sums(signs), lambda f, name, n: long(pack(f(tape(name).uniform(n, P)), P))
    return [("counts", "%d %d %d" % (B.nc, len(B.pairs), B.opened.sum())),
            ("pairs", long(np.array(B.pairs, dtype="<u2").tobytes())),
            ("opened", four(N * (B.nc + pair) + slot)),
            ("copy slots", four(B.copies)), ("copy entries", four(B.copy_entries)),
            ("masks of MACs", four(B.m2)), ("sources of lines", four(B.sources)),
            ("masks of short", four(B.left[:grid.LINES])), ("masks of long", four(B.right[:grid.LINES])),
            ("sources of out", four(B.left[grid.LINES:])), ("masks of mix", four(B.right[grid.LINES:])),
            ("bits of attempt 237", four(B.bits[237])), ("square masks of attempt 237", four(B.squares[237])),
            ("places of rows", four(np.concatenate([ends("key", 1), attempts, ends("prod", 1), ends("cover", grid.ATTEMPTS)]))),
            ("public signs", long(b"".join(signs))),
            ("sums", on(sums, "inputs", grid.POINTS + 2 * grid.LINES)), ("sums transposed", on(sums.transposed, "weights", 2 * grid.LINES)),
            ("mixer", on(grid.mixer, "inputs", grid.LINES)), ("mixer transposed", on(grid.mixer_transposed, "weights", grid.COORDINATES))]


def whole(key_set, lattice=False):
    run, S = Lines("vectors"), [1, 3]
    w = World(run.committee(2, 3, 0, key_set))
    for c in range(9):
        run.coins(w.places, "keygen", 0, c)
        if not w.keygen().aborts:
            break
    out = [("share %d" % p.i, long(p.shares[w.name].bytes())) for p in w.places]

    def steps(what, opens, res):
        assert not res.aborts, res.aborts
        to = dict.fromkeys(S, join(opens))
        for r, (_, sent, replies) in enumerate(res.wire + [[None, {}, None]]):
            for way, values in (("to", to or {}), ("from", sent)):
                out.extend(("%s step %d %s %d" % (what, r, way, i), show(v, -1)) for i, v in values.items())
            to = replies

    plain.LATTICE = lattice
    run.coins(w.places, "block", 0, 3)
    res = w.batch(S, grid.ATTEMPTS, kind=party.BLOCK, keep=long)
    steps("Offline", w.task, res)
    sid, left = res.out[0], sorted(w.coord.batches[res.out[0]].att)
    out.append(("void", str([a for a in range(grid.ATTEMPTS) if a not in left])))
    res = w.sign(S, sid, left[-8:], MESSAGE)
    steps("Online", online.request(sid, left[-8:], MESSAGE), res)
    return out + [("signatures", long(signatures(w, res, left[-8:], MESSAGE)))]


def on_plain():
    return whole(5)


def wide():
    return whole(6)


def on_lattice():
    return whole(5, True)
