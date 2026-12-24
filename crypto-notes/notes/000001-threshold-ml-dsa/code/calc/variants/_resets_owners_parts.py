"""Parts under seals in resets_owners_inputs.py (Table A): a key generation among three guards with one sealed list of inputs, on numbers modulo 251 and real hashes.

Round 1 opens 32 values, named coin below, which no hash expands. In round 2 holder 0 enters 32 private values, each times one of them, under a seal, in a part that holder 1 does not see. In round 3 holder 2 seals a note. MACs on the last digest stand for Verdict.
"""
import copy

from _inputs_kit import *

P, ALL, WIDE = 251, (0, 1, 2), 32
num = lambda *a: np.frombuffer(flow(4 * WIDE, "num", a), np.uint32).astype(np.int64) % P      # one number for each place
listed = lambda x: isinstance(x, np.ndarray) and x.shape == (WIDE,) and 0 <= x.min() and x.max() < P
sum32 = lambda xs: functools.reduce(xor, xs, bytes(32))
phi = lambda U, j: (U[0] - j) * pow(U[0] + 1, -1, P) % P if U else 1
weight = lambda j: {0: 3, 1: -3, 2: 1}[j]
def part(g, y): return flow(64, "part", 2, g, 0, y)
def chain(r, g, *e): return H("chain", r, g, e)
def tag(k, r, g, a, b): return flow(32, "seal", k, r, g, a, b)
def stream(r, g, j, tags): return num("stream", r, g, j, tags)


class Member(Party):
    def __init__(s, net, j, pair, seeds, corrupt):
        super().__init__(net, j, corrupt)
        s.pair, s.seeds, s.kept, s.m = pair, seeds, net.rng.bytes(32), {}

    def base(s, ok):
        if not ok:
            s.m = dict(stop=True)
            raise Refused("base")

    def point(s, label, without=None): return sum(phi(U, s.name) * num(k, label, s.m["rid"]) for U, k in s.seeds.items() if without not in U) % P
    def toward(s, r, j): return [tag(s.pair[l if j == s.name else j], r, s.m["g"], l, j) for l in ALL if l != j and s.name in (l, j)]

    @step("carriers", "unseen")
    def profile(s, carriers, unseen):
        """From the caller. unseen is the set that does not see the part of the input, or None if the input lies in no part."""
        s.base(unseen is None or len(unseen) <= 1)
        s.need(no_input_in_a_part=not (carriers and unseen is not None))
        s.m = dict(pro=(carriers, unseen))
        return True

    @step("rid")
    def first(s, rid):
        s.base(set(s.m) == {"pro"})
        s.need(sender_sees_its_part=0 not in (s.m["pro"][1] or ()))
        s.m.update(rid=H(rid, s.m["pro"]), r=1)
        s.m["g"] = s.m["rid"]
        return (weight(s.name) * s.point("coin") + sum((1 if s.name < l else -1) * num(k, "pad", s.m["g"]) for l, k in s.pair.items())) % P

    @step("coin")
    def second(s, coin):
        s.base(s.m.get("r") == 1 and listed(coin))
        s.m.update(r=2, g=chain(1, s.m["g"], coin))
        if s.name != 0:
            return dict(tag=s.toward(2, 0)[0])
        s.m["y"] = (s.private() * coin - sum(num(k, "mask", s.m["rid"]) for k in s.seeds.values())) % P
        return dict(sealed=(s.m["y"] + stream(2, s.m["g"], 0, s.toward(2, 0))) % P)

    def private(s): return num(s.kept, "private", s.m["rid"])

    @step("got?", "key?")
    def third(s, got=None, key=None):
        """key is K, at the sender. got is the hash in the set that does not see the part, and else the list, which the sender takes from memory."""
        m = s.m
        s.base(m.get("r") == 2 and (key is not None) == (s.name == 0))
        unseen = m["pro"][1]
        if s.name == 0:
            right = key == sum32(s.toward(2, 0))
            s.base(len(key) == 32 and (right or unseen is not None))
            m["r"] = None
            s.need(sum_before_part=right)
        if s.name in (unseen or ()):
            s.base(isinstance(got, bytes) and len(got) == 64)
        elif s.name != 0:
            s.base(listed(got))
            m["y"] = got
        e = m["y"] if unseen is None else got if s.name in unseen else part(m["g"], m["y"])
        m.update(r=3, g=chain(2, m["g"], e), wire=(s.point("mask", 0) + m.get("y", 0) * phi(unseen, s.name)) % P)
        return dict(tag=s.toward(3, 2)[0]) if s.name != 2 else dict(sealed=(7 + stream(3, m["g"], 2, s.toward(3, 2))) % P)

    @step("got")
    def last(s, got):
        """got is K at holder 2, and else its note."""
        s.base(s.m.get("r") == 3 and (got == sum32(s.toward(3, 2)) if s.name == 2 else listed(got)))
        s.m.update(r=4, g=chain(3, s.m["g"], np.full(WIDE, 7) if s.name == 2 else got))
        return {v: flow(32, "verdict", k, s.m["g"], s.name, v) for v, k in s.pair.items()}

    @step("total")
    def verdict(s, total):
        s.base(s.m.get("r") == 4 and total == sum32(flow(32, "verdict", k, s.m["g"], l, s.name) for l, k in s.pair.items()))
        s.m["r"] = "pass"
        return True


def begin(n, carriers, unseen, cheater=2):
    pair, seeds = {(a, b): n.rng.bytes(32) for a in ALL for b in ALL if a < b}, {(u,): n.rng.bytes(32) for u in ALL}
    ps = [Member(n, j, {l: pair[min(j, l), max(j, l)] for l in ALL if l != j}, {U: k for U, k in seeds.items() if j not in U}, j == cheater) for j in ALL]
    if not all([p.profile(carriers=carriers, unseen=unseen) for p in ps]):
        return None
    rid = n.rng.bytes(32)
    sent = [p.first(rid=rid) for p in ps]
    return None if any(x is None for x in sent) else (ps, sum(sent) % P)


def main(ps, coin, unseen, change=lambda h: h, shift=0):
    """A run on the true coin. It gives the list and the verdicts."""
    sent = [p.second(coin=coin) for p in ps]
    g, tags = ps[2].m["g"], [sent[1]["tag"], sent[2]["tag"]]
    y = (sent[0]["sealed"] - stream(2, g, 0, tags) + shift) % P
    sent = [p.third(**dict(key=sum32(tags)) if j == 0 else {}, **dict(got=change(part(g, y))) if j in (unseen or ()) else dict(got=y) if j else {}) for j, p in enumerate(ps)]
    tags = [sent[0]["tag"], sent[1]["tag"]]
    note = (sent[2]["sealed"] - stream(3, ps[2].m["g"], 2, tags)) % P
    macs = [p.last(got=sum32(tags) if j == 2 else note) or {} for j, p in enumerate(ps)]
    return y, [p.verdict(total=sum32(macs[l].get(v, bytes(32)) for l in ALL if l != v)) for v, p in enumerate(ps)]


def wire_of(ps): return (2 * ps[0].m["wire"] - ps[1].m["wire"]) % P


def whole(n, carriers, unseen):
    ps, coin = begin(n, carriers, unseen, None)
    passed = main(ps, coin, unseen)[1]
    return all(passed) and all(wire_of(ps) == (3 * ps[1].m["wire"] - 2 * ps[2].m["wire"]) % P) and all(wire_of(ps) == ps[0].private() * coin % P)


def shifted(n):
    """The sender lies in the set that does not see its part. The others get its list plus a shift, and the sender gets the hash of this list."""
    run, shift = begin(n, False, (0,)), 1 + n.rng.integers(P - 1, size=WIDE)
    return bool(run) and all(main(*run, (0,), shift=shift)[1][:2]) and all(wire_of(run[0]) == (run[0][0].private() * run[1] + shift) % P)


def guess(n, carriers=False):
    """A copy of holder 0 takes a false coin at the first place and a false K. Its list differs from the true one at this place alone, and the cheater tests all 251 such lists on the tag that the copy then sends toward it."""
    run = begin(n, carriers, (1,))
    if not run:
        return False
    ps, coin = run
    q = copy.copy(ps[0])
    q.m = dict(q.m)
    other = (coin + (1 + int(n.rng.integers(P - 1))) * (np.arange(WIDE) == 0)) % P
    y = main(ps, coin, (1,))[0]
    q.second(coin=other)
    out, g = q.third(key=n.rng.bytes(32)), chain(1, ps[2].m["rid"], other)
    fits = [x for x in range(P) if out and out["tag"] == tag(ps[2].pair[0], 3, chain(2, g, part(g, np.append(x, y[1:]))), 0, 2)]
    return len(fits) == 1 and (y[0] - fits[0]) * pow(int(coin[0] - other[0]), -1, P) % P == ps[0].private()[0]


def other_hash(n):
    """Holder 1 gets another hash for the part. The move works if an honest holder passes."""
    run = begin(n, True, (1,))
    return bool(run) and any(main(*run, (1,), lambda h: n.rng.bytes(64))[1][:2])
