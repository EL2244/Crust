"""The task of a pool: the parts of the appendix of specs/moulin-unaided.md, and the name of section J6."""
from rows import J, le
from glaze_joined import string


def joined(group, S, blocks):
    r = group.row
    name = J.D("pool-task", b"".join(le(x, 4) for x in (blocks, r.Kb, r.chain, r.comb)), le(r.far, 8), group.sn)
    return b"".join(map(string, (b"glaze/jn", b"\2", b"\0", group.g, bytes([len(S)]) + b"".join(le(i + 1, 2) for i in S), name)))
