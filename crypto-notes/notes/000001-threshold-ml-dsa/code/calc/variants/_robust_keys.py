"""Pair keys, subkeys, marks, signed prints, the gate and certificates of proofs/tables-large-robust.md, for its toys. Claims are signed with ML-DSA-87."""
import hashlib

import numpy as np
from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric import mldsa


def H(*parts, size=32):
    raw = (np.ascontiguousarray(p).tobytes() if isinstance(p, np.ndarray) else p if isinstance(p, bytes) else repr(p).encode() for p in parts)
    return hashlib.shake_256(b"".join(len(x).to_bytes(8, "little") + x for x in raw)).digest(size)


class Event(Exception):
    """The coordinator names these parties, or counts them as late."""

    def __init__(s, how, who, why):
        super().__init__(how, who, why)
        s.how, s.who, s.why = how, sorted(set(who)), why


SIGNERS = {}


def holds(j, text, sig):
    try:
        SIGNERS[j].public_key().verify(sig, text, b"tables-large-robust")
        return True
    except InvalidSignature:
        return False


class Keys:
    def __init__(s, N, seed, drop=(), dealer="first", salt=None):
        """One run of pair keys. A holder forms its name from the salt of the deal and the key of the dealer, and the run lists a key for claims at each place."""
        s.N, s.drop, s.shown = N, set(drop), []
        s.run = H("run", seed if salt is None else salt, dealer * ("dealer" not in s.drop))
        s.k = [[H(seed, "pair", min(j, l), max(j, l)) for l in range(N)] for j in range(N)]      # k[j][l] as j holds it; k[j][j] is the own key
        for j in list(range(N)) + ["stranger"]:
            if j not in SIGNERS:
                SIGNERS[j] = mldsa.MLDSA87PrivateKey.from_seed_bytes(H("claims", j))
        s.names = [[s.name(j, l, s.k[j][l]) for l in range(N)] for j in range(N)]      # the record: prints, signed at the set-up, with equal entries
        s.memo = {}

    def name(s, j, l, k): return H("print", s.run, min(j, l), max(j, l), k, size=64)
    def derive(s, k, j, l, label): return H(H(k, "layer", s.run), "sub", min(j, l), max(j, l), label)

    def sub(s, j, l, label):
        """The subkey that j holds toward l under this label."""
        at = s.k[j][l], min(j, l), max(j, l), label
        if at not in s.memo:
            s.memo[at] = s.derive(s.k[j][l], j, l, label)
        return s.memo[at]

    def mark(s, j, l, label, key): return H("mark", s.run, *((j, l) if "order" in s.drop else (min(j, l), max(j, l))), label, key, size=64)
    def text(s, j, l, label, mark): return H("claim", s.run, j, l, label * ("gate label" not in s.drop), mark, size=64)
    def sign(s, j, l, label, mark, by=None): return SIGNERS[j if by is None else by].sign(s.text(j, l, label, mark), b"tables-large-robust")
    def valid(s, j, l, label, mark, sig, by=None): return holds(j if by is None else by, s.text(j, l, label, mark), sig)

    def claim(s, j, l, label):
        """An honest party signs its mark on any label."""
        m = s.mark(j, l, label, s.sub(j, l, label))
        return m, s.sign(j, l, label, m)

    def gate(s, j, l, label, mark, sig, su=None, by=None):
        """An honest party shows the lasting key of this run only on a signature of the other end, on this run and under the key that it lists, on another mark for this label.
        su: the run that the request names. by: a key for claims that the request offers."""
        run, key = su if su and "one run" in s.drop else s, by if "listed key" in s.drop else None
        if "gate" in s.drop or run.valid(l, j, label, mark, sig, key) and mark != s.mark(j, l, label, s.sub(j, l, label)):
            s.shown.append((j, l))
            return s.k[j][l]
        return None

    # ---- certificates for a point. A leaf names step, digest and wire, and all leaves stand for a path
    SINGLE = ("s - a",)      # the steps of these toys that show single wires
    def root(s, j, leaves): return H("point", s.run, j, *[H(*x) for x in leaves], size=64)

    def points(s, j, step, digest, pts, cheat=False):
        """Holder j signs the bare points that it has sent in this step, under one root."""
        if step not in s.SINGLE and "steps" not in s.drop and not cheat:
            return None
        leaves = [(step, digest, wire, x) for wire, x in enumerate(pts)]
        return leaves, SIGNERS[j].sign(s.root(j, leaves), b"tables-large-robust")

    def judge(s, f, items, through):
        """items: (holder, signed leaves, leaf). The first 2f + 1 must fit the degree f. Gives the last holder if its point is off. through(holders, points, holder) interpolates."""
        who, leaf = [j for j, _, _ in items], [x[0][i] for _, x, i in items]
        if len(set(who)) != 2 * f + 2 or not all(holds(j, s.root(j, x[0]), x[1]) for j, x, _ in items):
            return None
        if leaf[0][0] not in s.SINGLE and "steps" not in s.drop or len({x[:3 - ("one wire" in s.drop)] for x in leaf}) > 1:
            return None
        on = [(through(who[:f + 1], [x[3] for x in leaf[:f + 1]], j) == x[3]).all() for j, x in zip(who, leaf)]
        return who[-1] if all(on[:-1]) and not on[-1] else None

    def settle(s, j, l, label, opened, lie=None):
        """The coordinator holds two values for one label. opened: the subkey that each end has opened, or None. lie(step, who, value) plays the cheaters."""
        lie = lie or (lambda step, who, value: value)
        said = {}
        for a, b in ((j, l), (l, j)):
            said[a] = lie("claim", a, s.claim(a, b, label))
            if said[a] is None or not s.valid(a, b, label, *said[a]):
                raise Event("late", [a], "no signed mark")
            if opened.get(a) is not None and s.mark(a, b, label, opened[a]) != said[a][0]:
                raise Event("named", [a], "its mark is not that of the key it opened")
        if said[j][0] == said[l][0]:
            return
        for a, b in ((j, l), (l, j)):
            k = lie("gate", a, s.gate(a, b, label, *said[b]))
            if k is not None and s.name(a, b, k) == s.names[a][b]:
                true = s.mark(a, b, label, s.derive(k, a, b, label))
                raise Event("named", [x for x in (j, l) if said[x][0] != true], "the lasting key refutes its mark")
        raise Event("late", [j, l], "no key that meets the print")
