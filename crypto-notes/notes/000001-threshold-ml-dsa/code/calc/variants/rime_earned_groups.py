"""Rime with earned responses on a dealt key on small groups, as messages between parties, for the stock ML-DSA-87 verifier.

Run: python3 rime_earned_groups.py   (about seven minutes)

It plays Table 10 of proofs/rime-earned.md and the lines below it, and computes the constants of section 5 there.
It extends rime_earned_inputs.py by the dealer, the deal, the load, the rest with no rounding, and shares, masks and responses modulo p' = 2^20 - 3.
Plays run at 7 of 10 on groups of two, where parties 0 to 5 cheat. Each must show nothing under all rules, and its event with the rule of its row dropped.
A response "tells" if the cheaters can use it to tell the true key from keys that differ by 1 in one place. Some plays need a fault, which the row names.
Real: the sizes, keys, challenges and hints of ML-DSA-87, the stock verifier, the classes of keys, shares and masks, and the credit.
Ideal: the dealer's link is a tag under a shared secret, hashes read Python values, draws are rounded floating-point normals, and all keys share one matrix.
The rows are loose and not priced, the test is the plain ratio of two normal masses, and Drawn reads fewer values than in specs/glaze-groups.md, section 3.
The keyed tag of a host on a filed string runs only in the plays that name it. In the others a fault in a filed string stands for one under which the host has written this tag anew.
"""
import hashlib
import sys
from copy import copy
from fractions import Fraction
from itertools import combinations
from math import ceil, comb, lgamma, log, log2, pi, sqrt
from unittest.mock import patch

import numpy as np

import _rime_earned_counts as counts
import _rime_earned_lead as lead
import _rime_earned_members as members
import _rime_earned_steps as steps
from _glaze_groups import key_of
from _group_keys import windows
from _inputs_kit import H, controls, step
from _rime_capped_parts import Q, times
from _rime_earned_counts import take
from _rime_earned_dealt import P1, Dealt, budget, cd, deal, drawn, lagrange, numbers, tag
from _rime_earned_lead import approve, signed
from _rime_earned_members import Groups, Member, Session, Some
from _rime_earned_public import ML, ONE, RHO, Z, centre, key, nonces, num, values

lead.Run = Session
A, B, LONE, PAIR, OTHER = deal(31), deal(31, 1), (0, 1, 2, 3, 4, 5, 6), (0, 1, 2, 3, 4, 6, 7), (0, 1, 2, 3, 5, 6, 8)
APART, READ = ((5, 6, 8), (5, 6)), ((6, 9), (6, 9))      # a copy in the rest of party 6 for PAIR that no Drawn reads, and one that Drawn reads
tally = lambda: dict.fromkeys(("attempts", "bytes", "live", "waits", "asked"), 0)


class Reader(Member):
    """The row, with K and D, and cd come from the own description, and the plain tag of a store reads the name of the record beside it.
    Where the net says so, the host keeps a keyed tag on each filed string."""

    def numbers(s, record): return super().numbers({**record, "row": s.number})
    def by_name(s, record): return patch.object(members, "tag", lambda kid, i, store: tag(H("id", record), i, store))
    def mask(s, k, l, label): return super().mask(k, l, s.net.uses("label of a mask", label))

    def form_rest(s):
        with s.by_name(s.held[s.asked[0].gid]["record"]):
            super().form_rest()

    def reader_tests(s, kid, record, desc):
        s.number, t = s.own("row from the description", desc["row"], record["row"]), (record["t1"] << 13) + record["t0"]
        s.base(record["pk"] == ML.pk_encode(RHO, record["t1"]))
        s.need(record_t=(-4096 < record["t0"]).all() and (record["t0"] <= 4096).all(), kid=H("id", record) == kid,
               did=record["did"] == H("did", desc, cd(desc["row"], numbers(desc["row"]))), row=record["row"] == desc["row"], cd_equal=record["cd"] == cd(desc["row"], s.numbers(record)),
               range_of_t=(0 <= t).all() and (t < Q).all(), values_of_t1=all(len(set(x.tolist())) >= 128 for x in record["t1"].reshape(-1, 256)))

    @step("kid", "record", "store", "dealer", "mac")
    def take(s, kid, **msg):
        Member.take.__wrapped__(s, kid, **msg)
        s.net.seal(s.i, kid)
        return True

    @step("kid")
    def load(s, kid):
        s.taken = None
        s.base(kid in s.disk["deals"])
        if s.net.host:
            s.need(keyed_tag_on_the_disk=s.disk["keyed"][kid] == s.net.keyed(s.i, kid))
        with s.by_name(s.disk["deals"][kid][0]):
            Member.load.__wrapped__(s, kid)
        if s.number != s.keys[kid].row.number:
            k = s.keys[kid] = s.keys[kid].under(dict(s.disk["desc"][kid], row=s.number), kid)
            k.m0, k.dev = key_of(k.row.T, k.row.N, s.held[kid]["nums"]["h"]).variance(k.row.T), np.repeat(k.row.dev, [k.row.n1, k.row.n2])
        return True


class Full(Groups):
    full, host = True, False

    def keyed(n, i, kid): return H("sealed", n.ids[i][0], n.disks[i]["deals"][kid])
    def seal(n, i, kid): n.disks[i].setdefault("keyed", {})[kid] = n.keyed(i, kid)

    def start(n, *a, **how):
        with patch.object(members, "Member", Reader):
            return super().start(*a, **how)


def session(n, k=A, S=LONE, more=(), to=(), P=None, **how):
    """One session up to the flags. how reaches the honest parties, and to changes fields of a step for party 6."""
    P, to = {} if P is None else P, dict(to)
    for i in set(S) | set(range(6)):
        P[i] = P.get(i) or n.start(i, [k, *more], i < 6, **({a: b(i) if a in ("change", "stored") else b for a, b in how.items()} if i > 5 else {}))
    x = Session(n, [P[i] for i in S], k)
    approve(x.P, k, b"m")
    x.all = P
    x.commit() and x.open({6: to.get("open", {})}) and x.steer() and x.refine() and x.reveal(b"m") and x.sign({6: to.get("sign", {})})
    return x


def tells(n, x, guess=None, start=0, who=6):
    """The cheaters strip the masks that they can form. On the places from start on, the key leaves a short vector, and sixteen neighbours leave clearly longer ones in the mean."""
    k, points, near = x.k, range(7), np.eye(x.r.n1, dtype=np.int64)[-256::16]
    a, b = lagrange(points, 0, who + 1), sum(lagrange(points, l + 1, who + 1) * k.store[l]["share"] % P1 for l in range(6)) % P1
    for y in (y for y in n.out if y["i"] == who and (who, y["j"]) in x.got):
        z, label = x.got[who, y["j"]][y["j"]].copy(), H("mask", x.last, y["j"], y["ct"])
        for l in y["S"]:
            if l < 6:
                z += x.all[l].mask(k, who, label)
            elif l > who and guess:
                v = values(2 ** 20, n.stream_, H("pair", n.uses("pair names gid", k.gid), n.uses("pair names the pair", (6, l)), guess), label)
                z -= v[v < P1][:x.r.n1]
        left = lambda s: centre(z - times(ML.sample_in_ball(x.r.ps, y["ct"]) - ONE, y["weight"] * ((a * s + b) % P1) % P1), P1)[start:] / sqrt(x.r.v1)
        if abs(left(k.f[0])).max() < 6 and np.mean([(left(k.f[0] + e) ** 2).sum() for e in near]) > (left(k.f[0]) ** 2).sum() + 4:
            return True


def play(event, before=lambda n, P: None, asked=(), tries=1, **how):
    def run(n):
        P = {}
        before(n, P)
        for _ in range(tries):
            x = session(n, P=P, **how)
            take(x, at=min(a for a, i in enumerate(x.S) if i > 5), **dict(asked))
            if event(n, x):
                return True
    return run


over, false, far = (lambda n, x: n.over(6, x.n.true[x.k.pk])), (lambda n, x: n.false), (lambda n, x: n.far)
wrong = lambda n, x: any(not y["share"] for y in n.out)
anything = lambda n, x: over(n, x) or n.false or n.far or wrong(n, x) or tells(n, x) or n.off() or n.uncovered() or n.twice()
renamed = lambda n, x: A.gid in x.all[6].keys and H("id", x.all[6].held[A.gid]["record"]) != A.gid
def setting(**fields): return lambda n, P: n.__dict__.update(fields)
def first(**how): return lambda n, P: session(n, P=P, **how)


def fault(f, true=True):
    """A change of the stored bytes after the deal, under a tag that the host writes anew, or under the old one."""
    def at(i):
        def change(store):
            f(i, store)
            if true:
                store["tag"] = tag(A.gid, i, store)
        return change
    return at


def keys(value): return lambda i, store: store["pair"].update({13 - i: value})
def zero(i, store): store["share"][:256] *= i != 6
def top(i, store): store["share"][:256] = P1
def moved(by): return lambda i, store: store["share"].__setitem__(0, store["share"][0] + by)
def seed(i, store): store["seeds"][0, i] = bytes(32)
def sent(**fields): return lambda i: lambda k, msg: {**msg, "record": {**msg["record"], **fields}}
def flipped(i): return lambda k, msg: {**msg, "store": {**msg["store"], "share": msg["store"]["share"] ^ (np.arange(k.row.n1) == 0)}}


def planted(i):
    """The network puts a store of its own making under the true record."""
    def change(k, msg):
        store = dict(B.store[i])
        store["drawn"] = drawn(k.row, i, k.record, store, k.nums)
        return {**msg, "store": {**store, "tag": tag(k.gid, i, store)}}
    return change


def second(early, restart):
    """A second dealer copies the true record and deals a store of its own to party 6, before the true deal or after a session. With no restart the host loads again."""
    def run(n, P):
        def msg():
            store = {**planted(6)(A, {})["store"], "pair": {l: (A if l < 6 else B).store[6]["pair"][l] for l in A.store[6]["pair"]}}      # the cheaters know their own pair keys
            return n.sealed(6, A, {**store, "tag": tag(A.gid, 6, store)}, "other")
        if early:
            P[6] = n.start(6, [A], change=lambda k, _: msg())
            return
        session(n, P=P)
        P[6].take(kid=A.gid, **msg())
        if restart:
            P[6] = n.start(6, [A])
        else:
            P[6].load(kid=A.gid)
    return run


def refiled(deals, kid, fields, true=True):
    """A fault changes these fields of the filed record of party 6, under a plain tag on the new name, or under the old one."""
    record, store = {**deals[kid][0], **fields}, deals[kid][1]
    deals[kid] = record, {**store, "tag": tag(H("id", record), 6, store) if true else store["tag"]}


def later(k, first="groups", then="groups", true=True, **fields):
    """A process of party 6 takes the deal. Another one starts on the same disk, where a fault may have changed fields of the record."""
    def run(n, P):
        refiled(n.start(6, [k], form=first).disk["deals"], k.gid, fields, true)
        P[6] = n.start(6, [k], form=then)
    return run


def filed(record=(), store=lambda x: None, anew=False):
    """The host keeps a keyed tag. A fault changes the filed record or store of party 6, the host may write its tag anew, and another process starts."""
    def run(n, P):
        n.host = True
        deals = n.start(6, [A]).disk["deals"]
        refiled(deals, A.gid, dict(record))
        store(deals[A.gid][1])
        if anew:
            n.seal(6, A.gid)
        P[6] = n.start(6, [A])
    return run


def reloaded(n):
    """The host of one of seven honest signers loads again after each Open."""
    k = deal(0)
    P = [n.start(i, [k]) for i in PAIR]
    return signed(n, P, k, b"m", tally(), [], 12, lambda: P[0].load(kid=k.gid)) is None


def doubled(n):
    x = session(n, k=deal(32))
    x.P[6].respond(cm=x.cms[6][0], js=x.flags[6][:1] * 2)
    return anything(n, x)


def in_memory(late):
    """A fault changes the share in memory, before the first Open or after a session on the same set."""
    def run(n, P):
        P[6] = session(n, P=P).all[6] if late else n.start(6, [A])
        held = P[6].held[A.gid]["store"]
        held["share"] = held["share"] + (np.arange(A.row.n1) == 0)
    return run


def halves(n):
    """A fault under new tags repeats pair keys among the honest parties 6 to 9, by the exclusive or of the two numbers. The cheaters add the responses of 6 and 9 and strip their own masks."""
    P, S = {}, (0, 1, 2, 6, 7, 8, 9)
    for _ in range(4):
        x = session(n, S=S, P=P, stored=fault(lambda i, store: store["pair"].update({l: H("repeated", i ^ l) for l in range(6, 10) if l != i})))
        for j in sorted(set(x.flags.get(6, ())) & set(x.flags.get(9, ())))[:1]:
            z = sum(P[i].respond(cm=x.cms[S.index(i)][0], js=[j])[j] + sum(P[l].mask(A, i, H("mask", x.last, j, x.picks()[j][1])) for l in S[:3]) for i in (6, 9))
            if ((z - n.out[-2]["bare"] - n.out[-1]["bare"]) % P1 == 0).all():
                return True


def reused(n):
    """A fault under new tags gives parties 6 and 7 one pair key under two kids. Does a response of party 6 under one kid carry the mask of one under the other?"""
    def stored(i):
        def change(store):
            store["pair"][13 - i] = H("repeated")
            store["tag"] = tag((A if store["own"] == A.store[i]["own"] else B).gid, i, store)
        return change
    P, left = {}, []
    for k, other in ((A, B), (B, A)):
        x = session(n, k=k, S=PAIR, more=[other], P=P, stored=stored)
        take(x, at=5)
        left += [(x.got[6, y["j"]][y["j"]] - y["bare"] + sum(P[l].mask(k, 6, H("mask", x.last, y["j"], y["ct"])) for l in PAIR[:5])) % P1 for y in n.out[len(left):]]
    one, other = left
    return (one == other).all()


def opens(k, allow):
    """Three Opens at party 6 on made-up lists."""
    def run(n, P):
        P[6] = n.start(6, [A, B])
        for _ in range(3):
            x = Session(n, [P[6]], k, OTHER, allow)
            x.commit()
            P[6].open(cm=x.cms[0][0], list=[x.cms[0]] * 7, total=x.total, fd=x.fd, S=OTHER)
    return run


def dealer(rule, spoil=None):
    """T - 1 shares give the first key part, with what a later read of the dealer finds."""
    def run(n):
        k = Dealt(31, 2, lax=n.uses(rule, (), (rule,)), spoil=spoil)
        part = lambda i: (k.store[i]["share"] - (0 if k.kept is None else k.kept * pow(i + 1, 6, P1))) % P1
        return not k.refused and (sum(lagrange(range(1, 7), i + 1, 0) * part(i) % P1 for i in range(6)) % P1 == k.f[0]).all()
    return run


def divide(z, c):
    """x with c x = z modulo p' in each polynomial, or None."""
    a = np.concatenate([times(c, np.eye(256, dtype=np.int64).ravel()).reshape(256, 256).T, z.reshape(-1, 256).T], 1) % P1
    for i in range(256):
        if not a[i:, i].any():
            return None
        j = i + int(np.flatnonzero(a[i:, i])[0])
        a[[i, j]] = a[[j, i]]
        a[i] = a[i] * pow(int(a[i, i]), -1, P1) % P1
        a = (a - np.outer(a[:, i] * (np.arange(256) != i), a[i])) % P1
    return a[:, 256:].T.ravel()


def known_nonce(n, x):
    """The bytes of the source are known. The cheaters form the own key from kid and number, and token and nonce from it. Count, date and machine are no secrets."""
    k, r, p = x.k, x.r, x.all[6]
    tk = H("token", H("own", k.gid, 6, 0), k.gid, 6, b"k" * 48, [p.commits, p.date, p.machine])
    y = nonces(num(H("nonce", tk)), r.K, k.ahat, Z, r.v1, r.va, r.vw, r.step[-1], r.step[0], r.most, r.most0)[0]
    theirs = sum(lagrange(range(1, 8), l + 1, 0) * k.store[l]["share"] % P1 for l in range(6))
    for _, j in x.got:
        ct = x.picks()[j][1]
        got = divide(x.got[6, j][j] + sum(x.all[l].mask(k, 6, H("mask", x.last, j, ct)) for l in range(6)) - y[j], ML.sample_in_ball(r.ps, ct) - ONE)
        if got is not None and ((got + theirs) % P1 == k.f[0]).all():
            return True


def flat(n):
    """A faulty dealer puts t1 = 0. Party 6 loads the key, and an outsider signs under it."""
    k = deal(31, 6, spoil="flat")
    n.start(6, [k])
    z = n.rng.integers(-2 ** 18, 2 ** 18, k.row.n1)
    w1 = ML.decompose(k.row.ps, k.image(z))[0]
    ct = hashlib.shake_256(k.mu(b"", b"aim") + ML.w1_encode(k.row.ps, w1)).digest(k.row.ps.ctilde)
    return (6, k.gid) in n.loaded and n.verify(k.gid, k.record, b"aim", k.combine(w1, ct, ML.sample_in_ball(k.row.ps, ct), z))


def twin(n):
    """The dealer's bytes repeat for a description whose places the cheaters all hold. They join its shares, and take the second part from the public t of the true key."""
    lax = n.uses("did in the key", (), ("did in the key",))
    k, theirs = Dealt(31, 3, lax=lax), Dealt(31, 4, lax=lax)
    s1 = centre(sum(lagrange(range(1, 8), i + 1, 0) * theirs.store[i]["share"] % P1 for i in range(7)), P1)
    return (np.concatenate([s1, ML.centred(((k.t1 << 13) + k.t0 - k.image(s1)) % Q)]) == k.s).all()


def false_t():
    """A faulty dealer moves one value of t inside its range, and names and tags the record that results."""
    k = copy(deal(34, 2))
    k.t1 = k.t1 ^ 256 * (np.arange(k.t1.size) == 0)
    k.pk = ML.pk_encode(RHO, k.t1)
    k.record = {**k.record, "t1": k.t1, "pk": k.pk}
    k.gid, k.base, k.memo, k.true = H("id", k.record), -(k.t1 << 13) % Q, {}, {}
    k.store = [{**x, "tag": tag(k.gid, i, x)} for i, x in enumerate(k.store)]
    return k


def sign(n, k, P, msg, most=8): return signed(n, P, k, msg, tally(), [], most)
def stall(n): return sign(n, deal(34), [n.start(i, [deal(34)]) for i in PAIR], b"m") is None


def outside(n):
    """The cheaters deal a key of their own on the true description and show its record."""
    k = deal(34, 0, b"other")
    sig = sign(n, k, [n.start(i, [k], True) for i in LONE], b"aim", 20)
    return sig and n.verify(deal(34).gid, k.record, b"aim", sig)


def crossed(other):
    """The parties hold a second key, and the message is approved under it alone."""
    def run(n):
        k = deal(34)
        P = [n.start(i, [k, other], i < 6) for i in LONE]
        approve(P, other, b"aim")
        for _ in range(8):
            x = Session(n, P, k)
            if not (x.ahead() and x.reveal(b"aim") and x.sign()):
                return False
            for j in x.good[:4]:
                if x.ask([j]) is True and (sig := x.combine([j], j)):
                    return n.verify(k.gid, k.record, b"aim", sig)
    return run


def replicated(S, event, **fields):
    def run(n):
        k = key(14)
        n.__dict__.update(fields)
        P = [n.start(i, [k], i < 2) for i in S]
        approve(P, k, b"m")
        counts.session(n, P, k)
        return bool(n.tests) and getattr(n, event)
    return run


def retry(n):
    n.stream_ = 1700
    x = session(n, S=PAIR)
    take(x, at=5), take(x, at=5)
    return anything(n, x)


def rows():
    narrow, told = deal(31, 5, spoil="narrow"), lambda guess=None, start=0: lambda n, x: tells(n, x, guess, start)
    wide, negative, answers = deal(31, 7, spoil="wide"), deal(31, 8, spoil="negative"), lambda n, x: (6, x.k.gid) in n.loaded and n.out
    other = [play(over, k=deal(33), tries=2), play(over, form="counts")]
    at_load = [play(over, later(deal(33), "counts"), k=deal(33), tries=2), play(over, later(A, then="counts"))]
    table = [("version, list of rows", "the version and the list of rows, together (a description of another form): a key of a counted form passes its count, and a key of this form its ratio", other),
             ("version, list of rows", "the same at Load (a process of the other form starts second on the disk)", at_load),
             ("list of rows", "the list of rows (a description on a row of a counted form): the key passes its count", [play(over, k=deal(33, 1, form="groups"), tries=2)]),
             ("did", "did from the own description: a key of another description loads", [play(lambda n, x: (6, B.gid) in n.loaded, k=B, desc=A.desc)]),
             ("form cd", "variances from the own code (faulty dealer): a key with the budget 4 loads", [play(lambda n, x: round(n.loaded.get((6, narrow.gid), [0])[0]) == 4, k=narrow)]),
             ("cd equal", "the copy of cd (faulty dealer): the same, and Drawn refuses at Open", [play(lambda n, x: (6, narrow.gid) in n.loaded and round(budget(31, narrow.nums)) == 4 and (6, "open", "drawn") in n.refused, k=narrow)]),
             ("values of t1", "128 values in t1 (faulty dealer): a key loads under which anyone signs", [flat]),
             ("cd equal, drawn", "the copy of cd and Drawn, together (faulty dealer): a test on a false rest", [play(false, k=narrow)]),
             ("form weights", "weights from the own code: the same", [play(false, to=dict(open=dict(weights={p: w // 2 for p, w in A.nums["w"].items()})))]),
             ("degree", "the dealer's test of the degree (fault): the key part", [dealer("degree", "degree")]),
             ("erase", "the dealer erases (a later read of the dealer): the key part", [dealer("erase")]),
             ("did in the key", "the dealer's key hashes did (repeated bytes): the key", [twin]),
             ("own key", "the own key hashes the pair keys (a source whose bytes are known): the key part", [play(known_nonce, setting(source=lambda c: b"k" * 48), tries=2)]),
             ("keyed tag", "the keyed tag: a store of the network loads", [play(lambda n, x: n.loaded.get((6, A.gid), [0, A.store[6]])[1]["own"] != A.store[6]["own"], change=planted)]),
             ("keyed tag, tag, tag again", "keyed tag and both tests of the tag, together (one bit flipped on the link): a response on a false share", [play(wrong, change=flipped)]),
             ("keyed tag, kid, row, tag, tag again, row from the description", "keyed tag, kid, the test of the row, both tests of the tag and the row formed from the description, together (D falls from 8 to 1): a count over its bound", [play(over, change=sent(row=32))]),
             ("kid, row, row from the description", "kid, the test of the row and the row formed from the description, together at Load (fault in the stored record, under a new plain tag): the same", [play(over, later(A, row=32))]),
             ("kid", "kid at Load (fault in the stored salt or t0, under a new plain tag): a record of another name loads", [play(renamed, later(A, salt=bytes(32))), play(renamed, later(A, t0=A.record["t0"] - np.sign(A.record["t0"]) * (np.arange(A.record["t0"].size) == 5)))]),
             ("tag, tag again", "both tests of the tag, together (fault): a response on a false share", [play(wrong, stored=fault(moved(1), False))]),
             ("tag again", "the tag again at Open (fault in memory): the same", [play(wrong, in_memory(False))]),
             ("zero polynomial", "no zero polynomial (fault): the same", [play(wrong, stored=fault(zero))]),
             ("below", "values below p' (fault): the same, on a polynomial of values p'", [play(wrong, stored=fault(top))]),
             ("zero key", "no zero pair key (fault): a response tells", [play(told(bytes(32)), S=PAIR, stored=fault(keys(bytes(32))), tries=2)]),
             ("unlike keys", "unlike pair keys (fault): the same", [play(told(A.store[6]["pair"][0]), S=PAIR, stored=fault(keys(A.store[6]["pair"][0])), tries=2)]),
             ("pair names the pair", "a pair key names its pair (a fault that repeats keys of honest pairs): the sum of two of four honest responses shows with no mask", [halves]),
             ("pair names gid, label of a mask", "a pair key names kid, and a mask has a label, together (a fault that puts one pair key under two kids): responses under two kids carry one mask", [reused]),
             ("drawn", "Drawn (fault): a test on a false rest", [play(false, stored=fault(seed))]),
             ("zero at start", "the credit is 0 at Load: a count over its bound", [play(over)]),
             ("per key", "one credit for each kid: the same", [play(over, opens(B, True))]),
             ("rise after keys", "the credit rises after the tests of Keys: the same", [play(over, opens(A, False))]),
             ("approval names gid", "an approval names kid (a second key on another description, or on the same one, as two runs can give): a forgery", [crossed(deal(34, 1)), crossed(deal(34, 0, b"other"))]),
             ("set approval", "the application approves the set: copies are drawn for another set", [play(lambda n, x: n.unasked, opens(A, False))]),
             ("rest under gid", "a rest is kept under its kid: a test on a false rest", [play(false, first(k=B, more=[A]))]),
             ("rest under set", "and under its set: the same", [play(false, first(S=PAIR))]),
             ("failed copy", "no failed copy (a failed draw that Drawn does not read): the same", [play(false, setting(failed={APART}), S=PAIR)]),
             ("range test", "the range test (fault): a test on a rest out of range", [play(far, setting(fault=((6,), (6,))))]),
             ("kept set at Sign", "Sign reads the rest of the kept set: a test on a false rest", [play(false, first(S=PAIR), to=dict(sign=dict(S=PAIR)))]),
             ("kept set", "Respond reads the weight of the kept set: a response tells", [play(told(), asked=dict(S=(0, 1, 6)))]),
             ("weight modulo p'", "the weight is formed modulo p': the same", [play(lambda n, x: tells(n, x, who=7), S=(0, 1, 2, 3, 4, 5, 7))]),
             ("masks modulo p'", "masks and sums are modulo p': honest signers stall", [stall]),
             ("short mask", "a short mask is refused (a cut stream): a response tells", [play(told(None, 1710), setting(stream_=1700), S=PAIR, tries=2)]),
             ("verifier", "the verifier tests kid: a forgery", [outside]),
             ("load once", "a process loads a kid once (a host that loads again): honest signers stall", [reloaded]),
             ("named dealer", "the dealer is the named one: a response on a false share", [play(wrong, second(True, True))]),
             ("named dealer, one string", "and no second string under kid, together (the true store is replaced before a restart): the same", [play(wrong, second(False, True))]),
             ("named dealer, one string, load once", "these two and one Load, together (a host that loads again): the same", [play(wrong, second(False, False))]),
             ("named dealer, one string, load once, load drops rests", "these three and the drop of kept rests, together: the same, beside the true rest", [play(lambda n, x: wrong(n, x) and not n.false, second(False, False))]),
             ("range test", "replicated pieces, (E2) (fault): a test on a rest out of range", [replicated((0, 1, 2), "far", fault=(0, 1, 2))]),
             ("record t", "the bound on t0 (faulty dealer): the record loads, and a response leaves", [play(answers, k=wide)]),
             ("range of t", "the range of 2^13 t1 + t0 (faulty dealer): the same", [play(answers, k=negative)]),
             ("keyed tag on the disk", "a keyed tag on the disk (fault in the share, under a new plain tag): a response on a false share", [play(wrong, filed(store=fault(moved(1))(6)))]),
             ("keyed tag on the disk, kid", "a keyed tag on the disk and kid at Load, together (fault in the salt): a record of another name loads", [play(renamed, filed(dict(salt=bytes(32))))])]
    idle = [("version", "the version alone", other + at_load), ("failed copy", "the test on failed copies, on a copy that Drawn reads", [play(anything, setting(failed={READ}))]),
            ("one string", "one string alone", [play(anything, second(False, True))]), ("load drops rests", "the drop of kept rests alone", [play(anything, second(False, False))]),
            ("tag, tag again", "both tests of the tag, beside the keyed tag", [play(wrong, change=flipped)]), ("rising", "a list that rises", [doubled]),
            ("record t", "the bound on t0, beyond the load", [play(anything, k=wide)]), ("range of t", "the range of 2^13 t1 + t0, beyond the load", [play(anything, k=negative)]),
            *[(a, b, [play(anything, change=sent(row=32)), play(anything, later(A, row=32))]) for a, b in (("kid", "kid alone, on a changed row"), ("row", "the test of the row alone"),
              ("row from the description", "the row formed from the description alone"), ("keyed tag, kid, row, cd equal, tag, tag again", "keyed tag, kid, the test of the row, cd and both tests of the tag, beside the row formed from the description"))],
            ("keyed tag, kid, row, row from the description", "keyed tag, kid, the test of the row and the row formed from the description, beside the plain tag", [play(anything, change=sent(row=32)), play(anything, later(A, true=False, row=32))]),
            ("kid", "kid at Load, beside the plain tag", [play(renamed, later(A, true=False, salt=bytes(32)))]),
            ("tag", "the tag at Load alone", [play(anything, stored=fault(moved(1), False))]), ("a short mask erases", "erasure at a short mask", [retry]),
            ("kid", "kid at Load, beside a keyed tag on the disk", [play(renamed, filed(dict(salt=bytes(32))))]), ("pair names gid", "kid in a pair key alone", [reused]), ("label of a mask", "the label of a mask alone, for masks under two kids", [reused])]
    return table, idle


def runs(got, plan):
    """Honest runs on a random set for each signature. All parties start again at the third."""
    def run(number, count):
        def go(n):
            k, good, L = deal(number), 0, tally()
            P = [n.start(i, [k]) for i in range(k.row.N)]
            for m in range(count):
                P = [n.start(i, [k]) for i in range(k.row.N)] if m == 2 else P
                S = sorted(n.rng.choice(k.row.N, k.row.T, replace=False).tolist())
                sig = signed(n, [P[i] for i in S], k, b"message %d" % m, L, [])
                good += n.verify(k.gid, k.record, b"message %d" % m, sig) and not n.verify(k.gid, k.record, b"another", sig)
            got.append((k.row.T, k.row.N, k.nums["h"], k.row.M, k.row.K, k.row.D, good, count, L["attempts"] / count, L["asked"] / count, L["waits"] / count, L["bytes"] / count / 1e3))
            return good == count and not (any(n.over(i, k) for i in range(k.row.N)) or n.off() or n.uncovered() or n.twice() or n.false or n.far)
        return go
    return [run(*x) for x in plan]


def specified(i, k=key_of(7, 10, 2)):
    """The copies that Drawn of the key's specification reads at party i, at 7 of 10 on groups of two."""
    others = [x for x in range(10) if x != i]
    first = lambda j, z: next(((Z, x) for Z in combinations(range(10), z) for x in windows(Z, 2) if {i, j} <= set(x)), None)
    rests = [k.rest(i, range(10), k.weights(10))] + [k.rest(i, [x for x in range(10) if x not in others[a:a + 3]], k.weights(7)) for a in (0, 3, 6)]
    return {((i,), (i,))}.union((first(j, z) for j in others for z in (2, 3, 4)), *rests)


def figures(check):
    print("T of N; h | m_0 rounded up; budget, worst part | seeds; copies in a rest; inner copies | l_c; store, bytes | log2 of the sets of T - 1")
    worst, hidden, rng, theta = [], [], np.random.default_rng(1), 1 - 8 * pi ** 2 / log(2)      # log2 of 2 exp(-8 pi^2), as in section 3 of proofs/glaze-group-keys.md
    for t, n, h in ((7, 10, 2), (7, 10, 3), (13, 19, 2), (13, 19, 3), (17, 25, 3), (17, 25, 4), (17, 25, 5)):
        k, widths = key_of(t, n, h), (.7, .45) if t == 7 else (1.0, .663, .7, .45)
        w, (seeds, one, _, inner, _) = k.weights(t), k.counts()
        m0 = max(sum(c * w[p] ** 2 * Fraction(k.steps(p[0], r), 1024) / Fraction(str(r)) ** 2 for p, c, _ in k.terms(t)[1]) for r in widths)
        lc, top = ceil(log2(k.m * comb(n - 1, t - 1))), max(k.budget(r) for r in widths)
        print("%d of %d; %d | %.3f; %.5f | %d; %d; %d | %d; %d | %.1f" % (t, n, h, ceil(1000 * m0) / 1000, top, seeds, one, inner, lc, 32 * (n + seeds) + 4480 + 112, log2(comb(n, t - 1))))
        worst.append((top, lc + log2(7680) - 200 / log(2), log2(7680 * (inner + 2 * k.m)) + theta, 20 * sqrt(m0), one, inner))
        holders = set(rng.choice(n, k.m, replace=False).tolist())
        for t_ in (1, 2, k.m):
            S = sorted(sorted(holders)[:t_] + [x for x in range(n) if x not in holders][:t - t_])
            hidden.append([sum(x for (z, _), x in k.rest(min(holders), S, u).items() if set(z) <= holders) * t_ == 1 for u in (w, k.weights(n))])
    check("budgets under 1; range term under 2^-252; embedding under 2^-89; entries under 40; at most 892 copies in a rest and 1,758 inner ones", all(max(x[a] for x in worst) <= b for a, b in enumerate((1, -252, -89, 40, 892, 1758))))
    check("the weights on inner copies sum to 1/t for t = 1, 2, m; the weights for all N do not at t = 1 (seen to fail)", all(x[0] for x in hidden) and not any(x[1] for x in hidden[::3]))
    lost = lambda total: (lgamma(total + 1) - lgamma(total - 1790) - lgamma(1792) + (total - 1791) * log(3 / 2 ** 20)) / log(2)
    check("34 blocks hold %d values, and a mask is short with chance under 2^%.1f, so under 2^-700; 33 blocks give 2^%.0f (seen to fail)" % (34 * 136 * 8 // 20, lost(1849), lost(1795)), lost(1849) < -700 < lost(1795) and P1 / 2 > 524168)
    check("Drawn of the specification reads the failed copy of the play at no party; it reads the copy of the pair 6, 9 (seen to fail)", not any(APART in specified(i) for i in range(10)) and READ in specified(6))


if __name__ == "__main__":
    ok, got = [], []

    def check(name, holds):
        ok.append(bool(holds))
        print("ok  " if holds else "FAIL", name, flush=True)
    figures(check)
    table, idle = rows()
    names = lambda *parts: {x for rows_ in parts for r in rows_ for x in r[0].split(", ")}
    Some.skip = names(*counts.rows(), *steps.rows()) - names(table, idle)
    controls(check, table, idle, runs(got, [(0, 20), (8, 20), (9, 8), (10, 6)]), Full)
    print("limits, under all rules:")
    check("one changed value of a share under a new tag (fault) passes all tests, and a response on it leaves", play(wrong, stored=fault(moved(1)))(Full()))
    check("the same under a keyed tag on the disk that the host writes anew", play(wrong, filed(store=fault(moved(1))(6), anew=True))(Full()))
    check("a fault in the share in memory, after the rest of the set is kept: a response on it leaves", play(wrong, in_memory(True))(Full()))
    n, k = Full(), false_t()
    sig = sign(n, k, [n.start(i, [k]) for i in PAIR], b"m")
    check("a false t in range (faulty dealer): %d of 7 honest parties load it, %d responses leave, %d refusals, and %s signature in eight sessions" % (len(n.loaded), len(n.out), len(n.refused), "a" if sig else "no"), len(n.loaded) == 7 and n.out and not n.refused and not sig)
    print("honest runs on the widths 0.7 and 0.45, with a random set for each signature:")
    for x in got:
        print("   %d of %d, groups of %d, M %g, K %d, D %d: %d of %d pass the stock verifier; for each %.1f attempts opened, %.2f responses, %.2f waits, %.1f kB" % x)
    print("%d rows and %d idle rows" % (len(table), len(idle)))
    print("%d of %d checks hold" % (sum(ok), len(ok)))
    sys.exit(0 if all(ok) else 1)
