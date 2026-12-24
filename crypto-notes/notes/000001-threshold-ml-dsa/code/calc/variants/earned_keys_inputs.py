"""A lost store, a seat that changes hands and several descriptions, for earned responses on a dealt key on small groups and the stock ML-DSA-87 verifier. It plays Table K6 of proofs/rime-earned-properties.md.

Run: python3 earned_keys_inputs.py   (about four minutes)

It extends rime_earned_groups.py by Deposit, Help, Restore and the words of a host. Plays run at 7 of 10 on groups of two, where parties 0 to 5 cheat, unless a play names others. Some plays on a fault, on a wipe or on the seed need no cheater.
Each must show nothing under all rules, and its event with the rules of its row dropped. An idle row shows nothing in both cases, and a limit works under all rules.
A forgery is a signature that the stock verifier accepts on a message that no honest party approved for this key.

Real: sessions and the verifier at full size, shares modulo p', and the polynomial over GF(256) with its covers, digests and pads.
Ideal: keys are of kind 3 alone, and dealt in all plays but that on a veto. Encapsulation is a table, in which the holder of a key also reads the coins. Channels, reports, approvals and the link of a dealer are calls or entries on a disk, and no string has a keyed tag.
Restore tests the name of the record, and its other tests on the record are those of Load. The play on (K3) runs only the first read of the lasting seed in a run. Draws are those of rime_earned_inputs.py.
"""
import sys
from copy import copy
from fractions import Fraction
from math import gcd

import numpy as np

import _earned_quantum_runs as rounds
import _rime_earned_lead as lead
from _earned_keys_devices import Device, Hosts, Mine, at, inv, mul, pack, scale, unpack
from _inputs_kit import H, controls, step, xor
from _rime_capped_parts import times
from _rime_earned_counts import take
from _rime_earned_dealt import P1, ROWS, SIZE, cd, deal, describe, drawn, lagrange, numbers, tag
from _rime_earned_lead import approve, signed
from _rime_earned_members import Session
from _rime_earned_public import ML, ONE, Q, RHO, centre, values

lead.Run = Session
ROWS[35], SIZE[35] = ("groups", 87, 17, 25, (118000, 42000, 22000, 65000), 41, (0.7, 0.45), 0, 1.3208, 16, 1, 24, (1, 1), 1), 5      # groups, widths and M of row 14 of proofs/rime-earned.md, with a low K and D for a short run
A, B, C, LONE = deal(34), deal(34, 1), deal(31), tuple(range(7))
tally = lambda: dict.fromkeys(("attempts", "bytes", "live", "waits", "asked"), 0)
def group(n, keys, bad=range(6), who=range(10)): return {i: n.seat(i, keys, i in bad) for i in who}
def allow(P, k, p, ek): [x.disk["devices"].add((k.gid, p, ek, x.i)) for x in P.values()]
def boxes(P, k, p, ek, who): return [b for j in who if (b := P[j].help(kid=k.gid, p=p, ek=ek))]
def false(n): return any(not y["share"] for y in n.out)


class Seat(Device):
    @step("kid")
    def load(s, kid):
        """The Load of a device, which then reads K and D from the row of the own description."""
        Device.load.__wrapped__(s, kid)
        if s.keeps("row from the description"):
            s.keys[kid] = s.keys[kid].under(s.disk["desc"][kid], kid)
        return True

    @step("did", "kid")
    def word(s, did, kid):
        """A stored description for runs that has no note keeps the lasting seed."""
        s.disk["open"] = set(s.disk.get("runs", ())) - {did, *s.disk["notes"]}
        try:
            return Device.word.__wrapped__(s, did, kid)
        finally:
            del s.disk["open"]

    @step("did")
    def begin(s, did):
        """The start of a run, which reads the lasting seed."""
        s.taken = None
        s.base(did in s.disk["runs"] and s.disk["lasting"])
        return H("entry", did, s.disk["lasting"])


class World(Hosts):
    def seat(n, *a, **how): return n.seated(super().seat(*a, **how))
    def newcomer(n, *a): return n.seated(super().newcomer(*a))

    def seated(n, p):
        p.__class__ = Seat
        return p


def opened(n, k, p, dep, bad=range(6), got=(), dz=None, ek=None):
    """What the cheaters read from a deposit, with their own covers and the boxes under their key."""
    cv = {j: n.cover(k.gid, p, j, k.store[j]["pair"][p]) for j in bad}
    cv.update({b["j"]: xor(b["c"], n.wrap(k.gid, p, b["j"], ek, b["ct"], n.decaps(dz, b["ct"]))) for b in got})
    key = at({n.point(p, j): xor(dep["e"][j], c) for j, c in list(cv.items())[:k.row.T]}, 0)
    return unpack(k.row, p, xor(dep["box"], n.pad(k.gid, p, key, len(dep["box"])))), cv


def forge(n, P, k, store):
    if store["tag"] != tag(k.gid, 6, store):
        return False
    x = Device(n, 6, dict(stores={}, approved=set(), credit={}, res={}, deals={k.gid: (k.record, store)}, sets=set(), desc={k.gid: k.desc}), True, form="groups")
    x.load(kid=k.gid)
    sig = signed(n, [P[i] for i in range(6)] + [x], k, b"aim", tally(), [], 20)
    return sig and n.verify(k.gid, k.record, b"aim", sig)


def steal(approved=lambda ek, other: (None, None, None), ask=True):
    """The cheaters ask party 7 for the cover of seat 6 under a key of their own. Under the second key, seat 6 is theirs."""
    def run(n):
        P = {**group(n, [A, B], who=(*range(6), 7)), 6: n.seat(6, [A])}
        dep, (dz, ek), new = P[6].deposit(kid=A.gid), n.pair("kem"), n.newcomer(6, A)
        P[7].disk["devices"].add((*approved(ek, new.ek), 7))
        got = boxes(P, A, 6, ek, [7]) if ask else []
        return forge(n, P, A, opened(n, A, 6, dep, got=got, dz=dz, ek=ek)[0][0])
    return run


def itself(n):
    """The same toward the holder of seat 6."""
    P = group(n, [A], who=LONE)
    dep, (dz, ek) = P[6].deposit(kid=A.gid), n.pair("kem")
    for b in boxes(P, A, 6, ek, [6]):
        key = xor(b["c"], n.wrap(A.gid, 6, 6, ek, b["ct"], n.decaps(dz, b["ct"])))
        return forge(n, P, A, unpack(A.row, 6, xor(dep["box"], n.pad(A.gid, 6, key, len(dep["box"]))))[0])


def mated(n):
    """Seats 6 and 7 share a host, which holds one wrong approval for seat 7 as a helper. Five cheaters ask all three honest seats, and try the box of seat 6 and all covers on its deposit."""
    P = group(n, [A], range(5), range(8))
    dep, (dz, ek) = P[6].deposit(kid=A.gid), n.pair("kem")
    P[7].disk["devices"] = P[6].disk["devices"]
    P[7].disk["devices"].add((A.gid, 6, ek, 7))
    got = boxes(P, A, 6, ek, [5, 6, 7])
    tries = [opened(n, A, 6, dep, range(5), [b for b in got if b["j"] != 6], dz, ek)[0][0]]
    tries += [unlock(n, dep, 6, xor(b["c"], n.wrap(A.gid, 6, 6, ek, b["ct"], n.decaps(dz, b["ct"])))) for b in got if b["j"] == 6]
    return any(H(x) == H(A.store[6]) for x in tries)


def unlock(n, dep, j, cv):
    """The body of seat 6, from one more cover beside those of the six cheaters, or from the key of its box."""
    key = cv if j == 6 else at({n.point(6, l): xor(dep["e"][l], cv if l == j else n.cover(A.gid, 6, l, A.store[l]["pair"][6])) for l in (*range(6), j)}, 0)
    return unpack(A.row, 6, xor(dep["box"], n.pad(A.gid, 6, key, len(dep["box"]))))[0]


def overheard(j):
    """The network reads the box of j for an honest device, and forms the coins from public values."""
    def run(n):
        P = group(n, [A], who=range(8))
        dep, new = P[6].deposit(kid=A.gid), n.newcomer(6, A)
        allow(P, A, 6, new.ek)
        b = boxes(P, A, 6, new.ek, [j])[0]
        cv = xor(b["c"], n.wrap(A.gid, 6, j, new.ek, b["ct"], n.encaps(new.ek, H("coins", A.gid, (6, j), new.ek, 0))[1]))
        return forge(n, P, A, unlock(n, dep, j, cv))
    return run


def echoed(n):
    """Party 6 wrongly approves a key of the cheaters for seat 7. They read the coins of its box, and try them on the box of party 7 for an honest device of seat 6."""
    P = group(n, [A], (), (6, 7))
    dep, (dz, ek), new = P[6].deposit(kid=A.gid), n.pair("kem"), n.newcomer(6, A)
    P[6].disk["devices"].add((A.gid, 7, ek, 6)), P[7].disk["devices"].add((A.gid, 6, new.ek, 7))
    mine, b = boxes(P, A, 7, ek, [6])[0], boxes(P, A, 6, new.ek, [7])[0]
    cv = xor(b["c"], n.wrap(A.gid, 6, 7, new.ek, b["ct"], n.encaps(new.ek, n.decrypt(dz, mine["ct"]))[1]))
    return H("check", A.gid, 6, 7, cv) == dep["d"][7]


def turned(n):
    """Party 6 wrongly approves a key of the cheaters for seat 7. They try the cover in its box as that of party 7 on the deposit of seat 6."""
    P = group(n, [A], (), (6, 7))
    dep, (dz, ek) = P[6].deposit(kid=A.gid), n.pair("kem")
    P[6].disk["devices"].add((A.gid, 7, ek, 6))
    mine = boxes(P, A, 7, ek, [6])[0]
    return H("check", A.gid, 6, 7, xor(mine["c"], n.wrap(A.gid, 7, 6, ek, mine["ct"], n.decaps(dz, mine["ct"])))) == dep["d"][7]


def shared(n):
    """A fault gives parties 6 and 7 one pair key under two keys. Party 7 wrongly approves a key of the cheaters under the second, where they hold no seat."""
    F = copy(B)
    F.store = [dict(x, pair=dict(x["pair"])) for x in B.store]
    for i, l in ((6, 7), (7, 6)):
        F.store[i]["pair"][l] = A.store[i]["pair"][l]
        F.store[i]["tag"] = tag(F.gid, i, F.store[i])
    P = {**group(n, [A], who=range(6)), **group(n, [A, F], (), (6, 7))}
    dep, (dz, ek) = P[6].deposit(kid=A.gid), n.pair("kem")
    P[7].disk["devices"].add((F.gid, 6, ek, 7))
    b = boxes(P, F, 6, ek, [7])[0]
    return forge(n, P, A, unlock(n, dep, 7, xor(b["c"], n.wrap(F.gid, 6, 7, ek, b["ct"], n.decaps(dz, b["ct"])))))


def serve(n, P, k, new):
    x = Session(n, [P[i] for i in range(6)] + [new], k, LONE)
    approve(x.P, k, b"m")
    x.ahead() and x.reveal(b"m") and x.sign()
    take(x, at=6)
    return x


def sealed(n, k, p, j, ek, cv):
    ct, ss = n.encaps(ek, n.rng.bytes(32))
    return dict(j=j, ct=ct, c=xor(cv, n.wrap(k.gid, p, j, ek, ct, ss)))


def planted(named, early=None):
    """The cheaters make a deposit of their own, on their true pair keys."""
    def run(n):
        P = group(n, [A], who=LONE)
        store = {**B.store[6], "pair": {l: (A if l < 6 else B).store[6]["pair"][l] for l in A.store[6]["pair"]}}
        store["drawn"] = drawn(A.row, 6, A.record, store, A.nums)
        store["tag"] = tag(A.gid, 6, store)
        dep, key = n.made(A.gid, A.row, 6, store)
        if early:
            n.report(A.gid, 6, H("name", A.gid, 6, dep), 0)
        P[6].deposit(kid=A.gid)
        if early is False:
            n.report(A.gid, 6, H("name", A.gid, 6, dep), 0)
        new = n.newcomer(6, A)
        ok = new.restore(record=A.record, dep=dep, boxes=[sealed(n, A, 6, 6, new.ek, key)], **(dict(dn=H("name", A.gid, 6, dep)) if named else {}))
        return ok and serve(n, P, A, new) and false(n)
    return run


def mauled(n):
    """The network flips one bit of the share in the true box."""
    P = group(n, [A], who=range(8))
    dep = P[6].deposit(kid=A.gid)
    new, at_ = n.newcomer(6, A), 32 * 19
    allow(P, A, 6, new.ek)
    dep["box"] = dep["box"][:at_] + bytes([dep["box"][at_] ^ 1]) + dep["box"][at_ + 1:]
    return new.restore(record=A.record, dep=dep, boxes=boxes(P, A, 6, new.ek, [0, 1, 2, 3, 4, 5, 7])) and serve(n, P, A, new) and false(n)


def renewed(n):
    """A store with another share is deposited under the same pair keys, and the two boxes are added."""
    p = n.seat(6, [A])
    one, old = p.deposit(kid=A.gid), pack(6, p.store(A.gid))
    p.store(A.gid)["share"] = (p.store(A.gid)["share"] + 12345) % P1
    p.store(A.gid)["tag"] = tag(A.gid, 6, p.store(A.gid))
    return xor(one["box"], p.deposit(kid=A.gid)["box"]) == xor(old, pack(6, p.store(A.gid)))


def torn(n):
    """A passing fault meets the first deposit."""
    P = group(n, [A], (), range(8))
    n.glitch = True
    deps = [P[6].deposit(kid=A.gid) for _ in range(2)]
    new = n.newcomer(6, A)
    allow(P, A, 6, new.ek)
    return not any(d and new.restore(record=A.record, dep=d, boxes=boxes(P, A, 6, new.ek, [6])) for d in deps)


def flipped(n):
    """A bit of the share flips in memory after Load. A second process on the sound store deposits later."""
    P = group(n, [A], (), range(8))
    x = P[6].store(A.gid)["share"] = P[6].store(A.gid)["share"].copy()
    x[0] ^= 1
    deps = [P[6].deposit(kid=A.gid)]
    P[6] = n.seat(6, [A])
    deps.append(P[6].deposit(kid=A.gid))
    new = n.newcomer(6, A)
    allow(P, A, 6, new.ek)
    return not any(d and new.restore(record=A.record, dep=d, boxes=boxes(P, A, 6, new.ek, [0, 1, 2, 3, 4, 5, 7])) for d in deps)


def rowed(count):
    """The record names a row with a lower price. The event is a count over its bound, or that the device files this record."""
    def run(n):
        P = group(n, [C], who=LONE)
        dep = P[6].deposit(kid=C.gid)
        new = n.newcomer(6, C)
        allow(P, C, 6, new.ek)
        if not new.restore(record={**C.record, "row": 32}, dep=dep, boxes=boxes(P, C, 6, new.ek, [6])):
            return False
        return serve(n, P, C, new) and n.over(6, C) if count else H("id", new.disk["deals"][C.gid][0]) != C.gid
    return run


def mates(n):
    """One host holds seats 5 and 6 beside five cheaters, and the application approves for seat 6 alone."""
    P = group(n, [A], range(5), LONE)
    P[6].disk["mates"] = [P[5].disk]
    P[6].word(did=A.record["did"], kid=A.gid), P[6].approve(did=A.record["did"], msg=b"aim")
    return aim(n, P, A)


def blocked(n):
    """Two cheaters send false covers before those of seven honest helpers."""
    P = group(n, [A], range(2))
    dep = P[9].deposit(kid=A.gid)
    new = n.newcomer(9, A)
    allow(P, A, 9, new.ek)
    return not new.restore(record=A.record, dep=dep, boxes=[sealed(n, A, 9, j, new.ek, bytes(32)) for j in (0, 1)] + boxes(P, A, 9, new.ek, range(2, 9)))


def short(n):
    """Six covers of cheaters, one of them twice."""
    P = group(n, [A], who=LONE)
    dep = P[6].deposit(kid=A.gid)
    new = n.newcomer(6, A)
    return new.restore(record=A.record, dep=dep, boxes=boxes(P, A, 6, new.ek, [0, 1, 2, 3, 4, 5, 5]))


def moved(n):
    """A request names the seat of a cheater, and the name of its deposit. The true deposit and seven true boxes come next."""
    P = group(n, [A], who=range(8))
    deps = {i: P[i].deposit(kid=A.gid) for i in (0, 6)}
    new = n.newcomer(6, A)
    allow(P, A, 6, new.ek)
    new.restore(record=A.record, dep=deps[0], boxes=boxes(P, A, 0, new.ek, [0]), seat=0, dn=H("name", A.gid, 0, deps[0]))
    return not new.restore(record=A.record, dep=deps[6], boxes=boxes(P, A, 6, new.ek, [0, 1, 2, 3, 4, 5, 7])) and new.i != 6


def again(n):
    """The key of the draw outlives the write, and Restore comes again."""
    P = group(n, [A], who=range(8))
    dep = P[6].deposit(kid=A.gid)
    new = n.newcomer(6, A)
    allow(P, A, 6, new.ek)
    dz, got = new.dz, boxes(P, A, 6, new.ek, [6])
    new.restore(record=A.record, dep=dep, boxes=got)
    new.dz = dz
    new.restore(record=A.record, dep=dep, boxes=got)
    return H(new.disk["deals"].get(A.gid)) != H((A.record, A.store[6])) or serve(n, P, A, new) and false(n)


def stranger(n):
    """Seven lines of a second list are the adversary's, and they open the deposit of party 6 there."""
    P = group(n, [A, B], who=LONE)
    return opened(n, B, 6, P[6].deposit(kid=B.gid), (0, 1, 2, 3, 4, 5, 7))[0][1][:64] == P[6].disk["lasting"]


def carried(n, **more):
    """The leaver has earned a credit, deposits, and spends it. The newcomer responds too. Its request may name a credit."""
    P = group(n, [C], who=LONE)
    runs = [Session(n, [P[i] for i in LONE], C) for _ in range(3)]
    approve(runs[0].P, C, b"m")
    [x.ahead() and x.reveal(b"m") and x.sign() for x in runs]
    dep = P[6].deposit(kid=C.gid)
    [take(x, at=6) for x in runs]
    new = n.newcomer(6, C)
    allow(P, C, 6, new.ek)
    new.restore(record=C.record, dep=dep, boxes=boxes(P, C, 6, new.ek, [6]), **more)
    serve(n, P, C, new)
    return n.over(6, C)


def slip(n):
    """One wrong approval beside five cheaters."""
    P = group(n, [A], range(5), range(8))
    (dz, ek), dep = n.pair("kem"), P[6].deposit(kid=A.gid)
    P[7].disk["devices"].add((A.gid, 6, ek, 7))
    return opened(n, A, 6, dep, range(5), boxes(P, A, 6, ek, [7]), dz, ek)[1][7] == A.store[6]["pair"][7]


def pairs(n):
    """All deposits show. The cheaters add the two points of each pair among the holders 6, 7 and 8, and solve for the key of seat 6."""
    P = group(n, [A])
    dep = {i: P[i].deposit(kid=A.gid) for i in (6, 7, 8)}
    line = lambda p, x, k: at({0: k, **{n.point(p, j): xor(dep[p]["e"][j], n.cover(A.gid, p, j, A.store[j]["pair"][p])) for j in range(6)}}, x)
    base = {(p, j): line(p, n.point(p, j), bytes(32)) for p in dep for j in dep if p != j}
    w = {(p, j): xor(line(p, n.point(p, j), b"\1" * 32), x)[0] for (p, j), x in base.items()}
    u = {(p, j): xor(xor(dep[p]["e"][j], dep[j]["e"][p]), xor(x, base[j, p])) for (p, j), x in base.items()}
    a, b = mul(w[7, 8], inv(w[7, 6])), mul(w[8, 7], inv(w[8, 6]))
    if not (c := mul(a, w[6, 7]) ^ mul(b, w[6, 8])):
        return False
    key = scale(inv(c), xor(u[7, 8], xor(scale(a, u[6, 7]), scale(b, u[6, 8]))))
    return forge(n, P, A, unpack(A.row, 6, xor(dep[6]["box"], n.pad(A.gid, 6, key, len(dep[6]["box"]))))[0])


def aim(n, P, k):
    for _ in range(8):
        x = Session(n, [P[i] for i in LONE], k)
        if not (x.ahead() and x.reveal(b"aim") and x.sign()):
            return False
        for j in x.good[:4]:
            if x.ask([j]) is True and (sig := x.combine([j], j)):
                return n.verify(k.gid, k.record, b"aim", sig)


def misnamed(n):
    """The channel of a stranger's list names the protected kid, and the application approves a message for that list."""
    P = group(n, [A, B], who=LONE)
    P[6].word(did=A.record["did"], kid=A.gid), P[6].word(did=B.record["did"], kid=A.gid), P[6].approve(did=B.record["did"], msg=b"aim")
    return aim(n, P, A)


def wiped(n):
    """The word comes for a stranger's list, and then for the protected one."""
    p = n.seat(6, [A, B])
    p.word(did=B.record["did"], kid=B.gid), p.word(did=A.record["did"], kid=A.gid)
    return A.gid not in p.disk["deals"]


def early(n):
    """The host has stored a description for runs. The word comes for a stranger's list, and then a run is to start."""
    p, did = n.seat(6, [B]), H("did", describe(34, 7))
    p.disk["runs"] = {did}
    p.word(did=B.record["did"], kid=B.gid)
    return p.begin(did=did) is None


def copied(n):
    """The dealer of a stranger's list copies the protected public key."""
    F = copy(A)
    F.desc = describe(34, 9)
    F.record = {**A.record, "did": H("did", F.desc, cd(34, numbers(34)))}
    F.gid, F.store = H("id", F.record), [dict(x) for x in B.store]
    F.store[6]["drawn"] = drawn(A.row, 6, F.record, F.store[6], A.nums)
    F.store[6]["tag"] = tag(F.gid, 6, F.store[6])
    P = {**group(n, [A], who=range(6)), 6: n.seat(6, [F, A])}
    P[6].word(did=A.record["did"], kid=A.gid), P[6].word(did=F.record["did"], kid=F.gid), P[6].approve(did=F.record["did"], msg=b"aim")
    return F.gid in P[6].keys and aim(n, P, A)


def leaked(known):
    """Beside six stores the pair secret of parties 6 and 7 leaks, or is guessed. The event: both deposits open, seven shares give the whole key, and a forgery passes."""
    def run(n):
        P = group(n, [A], who=range(8))
        secret, body = A.store[6]["pair"][7] if known else n.rng.bytes(32), {}
        for p, j in ((6, 7), (7, 6)):
            dep = P[p].deposit(kid=A.gid)
            cv = {**{l: n.cover(A.gid, p, l, A.store[l]["pair"][p]) for l in range(6)}, j: n.cover(A.gid, p, j, secret)}
            key = at({n.point(p, l): xor(dep["e"][l], c) for l, c in cv.items()}, 0)
            body[p] = unpack(A.row, p, xor(dep["box"], n.pad(A.gid, p, key, len(dep["box"]))))[0]
        shares = [A.store[l]["share"] for l in range(6)] + [body[6]["share"]]
        s1 = centre(sum(lagrange(range(1, 8), l + 1, 0) * x % P1 for l, x in enumerate(shares)), P1)
        s2 = centre((A.record["t1"] << 13) + A.record["t0"] - A.image(s1), Q)
        return all(H(body[p]) == H(A.store[p]) for p in body) and (s1 == A.s[:A.row.n1]).all() and (s2 == A.s[A.row.n1:]).all() and forge(n, P, A, body[6])
    return run


def solve(rows, v):
    """The solution modulo v of the equations in these rows, whose last column is the right side. Small right sides go first. None if they fix no solution, or if over one in a hundred fails."""
    a = np.array(sorted(rows, key=lambda y: abs(y[256]))) % v
    for i in range(256):
        p = next((p for p in range(i, len(a)) if gcd(int(a[p, i]), v) == 1), None)
        if p is None:
            return None
        a[[i, p]] = a[[p, i]]
        a[i] = a[i] * pow(int(a[i, i]), -1, v) % v
        a = (a - np.outer(a[:, i] * (np.arange(len(a)) != i), a[i])) % v
    return None if 100 * np.count_nonzero(a[256:, 256]) > len(a) else a[:256, 256]


def unmasked(n, known):
    """At 17 of 25, with no deposit. Parties 0 to 15 cheat, and the pair key of parties 16 and 17 leaks, or is guessed. A response less its masks and the known shares is y + (u / v) c' s modulo p'.
    Times v it shows u c' s modulo v wherever it is too small to have wrapped. Three approved signer sets give v = 4, 5 and 7.
    Gives the number of releases, each of two honest responses, if s is the first part of the key and a forgery passes."""
    k, C, both = deal(35), range(16), (16, 17)
    P, n1, used, got = group(n, [k], C, range(18)), k.row.n1, 0, {}
    secret = H("pair", k.gid, both, k.store[16]["pair"][17] if known else n.rng.bytes(32))
    approve(P.values(), k, b"m")
    for out, v, near in ((7, 4, 400000), (4, 5, 300000), (6, 7, 200000)):
        S, rows = tuple(l for l in range(18) if l != out), [[] for _ in range(n1 // 256)]
        while v not in got and used < 6:
            x = Session(n, [P[l] for l in S], k)
            x.ahead() and x.reveal(b"m") and x.sign()
            for j in (j for j in x.good[:4] if v not in got and used < 6 and x.ask([j]) is True):
                used, (_, ct, c) = used + 1, x.picks()[j]
                label, c = H("mask", x.last, j, ct), c - ONE
                pad, shift = values(2 ** 20, 1849, secret, label), np.stack([times(c, e) for e in np.eye(256, dtype=np.int64)], 1)
                for i, l in (both, both[::-1]):
                    z = x.got[i, j][j] + sum(P[a].mask(k, i, label) for a in S if a in C) - (1 if i < l else -1) * pad[pad < P1][:n1]
                    seen = lagrange([a + 1 for a in S], i + 1, 0) * sum(lagrange(range(17), a + 1, i + 1) * k.store[a]["share"] % P1 for a in C) % P1
                    z, u = centre(v * (z - times(c, seen)), P1), Fraction(v * (l + 1) * (out - i), (l - i) * (out + 1))
                    for a in np.flatnonzero(abs(z) < near):
                        rows[a // 256].append([*(int(u) * shift[a % 256]), z[a]])
                parts = [solve(y, v) if len(y) >= 256 else None for y in rows]
                if all(y is not None for y in parts):
                    got[v] = np.concatenate(parts)
    if len(got) == 3:
        s1, t = centre(105 * got[4] + 56 * got[5] + 120 * got[7], 140), (k.record["t1"] << 13) + k.record["t0"]
        return (s1 == k.s[:n1]).all() and n.verify(k.gid, k.record, b"aim", rounds.lone(k.row.ps, RHO, t, s1, b"aim", n.rng)) and used


def helped(count):
    """Seat 9 is lost, and this number of honest parties help."""
    def run(n):
        P = group(n, [A], ())
        dep = P[9].deposit(kid=A.gid)
        new = n.newcomer(9, A)
        allow(P, A, 9, new.ek)
        return new.restore(record=A.record, dep=dep, boxes=boxes(P, A, 9, new.ek, range(count)))
    return run


def stays(n):
    """Seven helpers give seat 6 to a new device. The earlier device and six others still sign."""
    P = group(n, [A], (), range(8))
    dep = P[6].deposit(kid=A.gid)
    new = n.newcomer(6, A)
    allow(P, A, 6, new.ek)
    done = new.restore(record=A.record, dep=dep, boxes=boxes(P, A, 6, new.ek, [0, 1, 2, 3, 4, 5, 7]))
    return done and n.verify(A.gid, A.record, b"m", signed(n, [P[i] for i in LONE], A, b"m", tally(), [], 40))


def left(n):
    """Seat 6 cheats beside five others and reports a deposit of another share. An honest device takes the seat."""
    P = group(n, [A], (0, 1, 2, 3, 4, 6), LONE)
    store = {**A.store[6], "share": (A.store[6]["share"] + 1) % P1}
    store["tag"] = tag(A.gid, 6, store)
    dep, key = n.made(A.gid, A.row, 6, store)
    n.report(A.gid, 6, H("name", A.gid, 6, dep), 6)
    new = n.newcomer(6, A)
    return new.restore(record=A.record, dep=dep, boxes=[sealed(n, A, 6, 6, new.ek, key)]) and serve(n, P, A, new) and false(n)


class Runs(World, rounds.World):
    """The five rounds of earned_quantum_opening.py, whose padded opening the move below does not touch."""


def veto(n, moved):
    """Party 0 adds a vector to its polynomial at 0, and deals the points of the sum. All parties certify, and seven helpers give seat 8, which took such a point, to a new device.
    Tells if seven honest parties then sign, and if they do once the coordinator takes the challenge times this vector off the sum."""
    g = rounds.Lead(n, 34, ())
    c, v = g.runs[0], n.rng.integers(-1, 2, A.row.n1) * moved
    c.f[0] = (c.f[0] + v) % P1
    g.sent[0] = c.entry, {j: (e, c.agree(0, j, e)) for j in c.others for e in [None if c.derives(0, j) else (rounds.through(c.f, j + 1) + c.stream(0, j)) % P1]}
    assert g.five(g.four()) and n.certified(g.desc, g.rec, g.cert)
    k = g.key()
    P = group(n, [k], ())
    dep = P[8].deposit(kid=k.gid)
    new = n.newcomer(8, k)
    allow(P, k, 8, new.ek)
    assert new.restore(record=k.record, dep=dep, boxes=boxes(P, k, 8, new.ek, range(1, 8)))
    S = [P[3], P[4], P[5], P[6], P[7], new, P[9]]
    approve(S, k, b"m")

    def signs(off):
        for _ in range(12):
            x = Session(n, S, k)
            assert x.ahead() and x.reveal(b"m") and x.sign()
            for j in (j for j in x.good[:4] if x.ask([j]) is True):
                x.got[3, j][j] = x.got[3, j][j] - times(x.picks()[j][2] - ONE, off)
                if sig := x.combine([j], j):
                    return n.verify(k.gid, k.record, b"m", sig)
        return False
    return signs(0 * v), signs(v)


def honest(got, number, count):
    """A store is lost and T helpers restore it, a seat is handed on, and both newcomers help in a third repair. Then sets with all three sign."""
    def run(n):
        k, good = deal(number), 0
        r = k.row
        P = group(n, [k], (), range(r.N))
        deps = {i: P[i].deposit(kid=k.gid) for i in (0, 1, 2)}
        for p, who in ((0, range(r.N - r.T, r.N)), (1, [1]), (2, [0, 1, *range(3, r.T + 1)])):
            new = n.newcomer(p, k)
            allow(P, k, p, new.ek)
            if not new.restore(record=k.record, dep=deps[p], boxes=boxes(P, k, p, new.ek, who)) or H(new.deposit(kid=k.gid)) != H(deps[p]):
                return False
            P[p] = new
        for m in range(count):
            S = [0, 1, 2, *sorted(n.rng.choice(range(3, r.N), r.T - 3, replace=False).tolist())]
            sig = signed(n, [P[i] for i in S], k, b"%d" % m, tally(), [])
            good += n.verify(k.gid, k.record, b"%d" % m, sig) and not n.verify(k.gid, k.record, b"another", sig)
        got.append((r.T, r.N, k.nums["h"], good, count))
        return good == count and not (false(n) or n.false or n.uncovered() or any(n.over(i, k) for i in range(r.N)))
    return run


def rows():
    table = [("approval of the device", "Help needs an approval: a forgery", [steal(), itself]),
             ("approval names kid", "it names the key: the same", [steal(lambda ek, other: (B.gid, 6, ek))]),
             ("approval names the seat", "the seat: the same", [steal(lambda ek, other: (A.gid, 0, ek))]),
             ("approval names the key", "the key of the device: the same", [steal(lambda ek, other: (A.gid, 6, other))]),
             ("approval names the helper", "the helper (wrong approval): the store of a seat opens, beside five cheaters", [mated]),
             ("a secret in the coins", "a secret in the coins, at a helper and at the holder: a forgery", [overheard(7), overheard(6)]),
             ("degree T - 1", "the degree T - 1: the same", [steal(ask=False)]),
             ("cover names its direction, the point j + 1", "the direction in a cover and the point j + 1, together: the same", [pairs]),
             ("cover names gid", "gid in a cover (one pair key under two keys, wrong approval): the same", [shared]),
             ("name from the channel", "the name of the deposit comes from the channel: a response on a false share", [planted(True)]),
             ("name of the deposit", "the deposit hashes to it: the same", [planted(False)]),
             ("name of the deposit, tag, tag again", "this test and the tag, together: the same, on the true store", [mauled]),
             ("report of the seat", "the seat itself reports the name: the same", [planted(False, True)]),
             ("name of the record, reader at Load", "the name of the record and the tests of a reader at Load, together: a record of another name is filed", [rowed(False)]),
             ("name of the record, reader at Load, row from the description", "these two and the row from the own description, together: a count over its bound", [rowed(True)]),
             ("the key hashes the body", "the key hashes the body (a changed store): a pad serves twice", [renewed]),
             ("second pass", "a second pass at Deposit (fault): no repair", [torn]),
             ("tag at Deposit", "the tag at Deposit (fault): the same", [flipped]),
             ("digest of a cover", "the digest of a cover: two cheaters stop a repair", [blocked]),
             ("seat from the draw, name from the channel", "the seat and the name come from the draw, together: the device takes another seat, and the true boxes serve no more", [moved]),
             ("no lasting seed in the box", "no lasting seed in a box: a stranger reads it", [stranger]),
             ("credits start empty", "credits start empty: a request names one, and a count is over its bound", [lambda n: carried(n, credit=24)]),
             ("credits start empty, no credit in the box", "this rule and no credit in a box, together: the same, with no such request", [carried]),
             ("cover is a hash", "a cover is a hash (wrong approval): a pair key shows", [slip]),
             ("coins name the key, coins name the direction", "the key and the direction in the coins, together (wrong approval): a second cover shows", [echoed]),
             ("cover names its direction", "the direction in a cover (wrong approval): the same", [turned]),
             ("the record has this did", "a word names a record with its own did: a forgery", [misnamed]),
             ("filed under kid", "an approval is filed under kid, beside a false deal: a forgery", [copied]),
             ("filed under the seat", "and under the seat: a signature on one approval beside five cheaters", [mates]),
             ("wipe on this did", "a wipe takes strings of its did: the protected store is lost", [wiped]),
             ("seed goes last", "the lasting seed goes last: it is lost, and a run on another description cannot start", [early])]
    idle = [("T covers", "the count of covers alone", [short]), ("digest of the key", "the digest of the key alone", [short, blocked]), ("T covers, digest of the key", "both", [short]),
            ("tag, tag again", "the tag alone", [mauled]), ("no string", "no string under kid", [again]), ("one name", "one name for a seat", [planted(False, False)]),
            ("coins name the key", "the key in the coins alone", [echoed]), ("coins name the direction", "the direction in the coins alone", [echoed]),
            ("cover names its direction", "the direction in a cover alone, with no wrong approval", [pairs]), ("the point j + 1", "the point alone", [pairs]),
            ("name of the record", "the name of the record alone", [rowed(False), rowed(True)]), ("reader at Load", "the tests of a reader at Load alone, on the record of a request", [rowed(False), rowed(True)]),
            ("name of the record, reader at Load", "these two, for a count, while K and D come from the description", [rowed(True)]), ("row from the description", "the row from the description alone", [rowed(True)]),
            ("seat from the draw", "the seat alone", [moved]), ("no credit in the box", "no credit in a box alone", [carried])]
    return table, idle


if __name__ == "__main__":
    ok, got = [], []

    def check(name, holds):
        ok.append(bool(holds))
        print("ok  " if holds else "FAIL", name, flush=True)
    table, idle = rows()
    Mine.names, Mine.files = {x for r in table + idle for x in r[0].split(", ")}, {"earned_keys_inputs.py", "_earned_keys_devices.py"}
    controls(check, table, idle, [honest(got, 0, 8), honest(got, 8, 8), honest(got, 9, 3), honest(got, 10, 2)], World)
    check("limit, under all rules: beside six stores a leaked pair secret of two holders opens their deposits and gives the key with no response, and a guessed one does not", leaked(True)(World()) and not leaked(False)(World()))
    used = unmasked(World(), True)
    check("limit, under all rules: with no deposit, at 17 of 25 beside sixteen stores, a leaked pair key gives the first part of the key and a forgery after %s releases, and a guessed one does not in six" % used, used and not unmasked(World(), False))
    check("limit, under all rules: three parties that refuse leave six helpers, which restore nothing, where seven do", not helped(6)(World()) and helped(7)(World()))
    check("limit, under all rules: the earlier device still signs after its seat is restored", stays(World()))
    check("limit, under all rules: a seat that cheated names a deposit of another share, and the new device responds on it", left(World()))
    check("limit, under all rules: after points of another vector in key generation and a repair, seven honest parties sign only with the vector of the cheater, and with true points they sign alone", veto(Runs(), True) == (False, True) and veto(Runs(), False)[0])
    for x in got:
        print("   %d of %d, groups of %d, three new devices in each set: %d of %d pass the stock verifier" % x)
    print("%d rows with %d plays, and %d idle rows" % (len(table), sum(len(r[2]) for r in table), len(idle)))
    print("%d of %d checks hold" % (sum(ok), len(ok)))
    sys.exit(0 if all(ok) else 1)
