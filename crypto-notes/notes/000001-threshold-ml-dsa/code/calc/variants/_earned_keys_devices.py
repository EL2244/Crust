"""Devices and hosts of earned_keys_inputs.py: the deposit of a store, help, restore, and the words of a host that holds several descriptions."""
import sys
from copy import copy
from itertools import combinations
from pathlib import Path

import numpy as np

from _inputs_kit import H, flow, step, xor
from _rime_earned_members import Groups, Member
from _rime_earned_public import row
from _rime_earned_dealt import SIZE, tag

EXP = [1]
for _ in range(254):
    EXP.append(EXP[-1] ^ EXP[-1] << 1 ^ (0x11B if EXP[-1] & 0x80 else 0))
EXP, LOG = np.array(EXP * 2), np.zeros(256, int)
LOG[EXP[:255]] = np.arange(255)
def scale(a, v): return bytes(len(v)) if a == 0 else bytes(0 if x == 0 else int(EXP[LOG[a] + LOG[x]]) for x in v)
def mul(a, b): return scale(a, bytes([b]))[0]
def inv(a): return int(EXP[255 - LOG[a]])


def at(points, x):
    """The value at x of the polynomial over GF(256) through these points."""
    out = bytes(32)
    for a, v in points.items():
        w = 1
        for b in points:
            if b != a:
                w = mul(w, mul(x ^ b, inv(a ^ b)))
        out = xor(out, scale(w, v))
    return out


def pack(i, store, more=b""): return b"".join([store["pair"][l] for l in sorted(store["pair"])] + [store["own"]] + [store["seeds"][g] for g in sorted(store["seeds"])] + [store["share"].astype("<u4").tobytes(), store["drawn"], store["tag"], more])


def unpack(r, i, x):
    sets, others = [g for g in combinations(range(r.N), SIZE[r.number]) if i in g], [l for l in range(r.N) if l != i]
    cut = lambda a: x[32 * a:32 * a + 32]
    a = len(others) + 1 + len(sets)
    end = 32 * a + 4 * r.n1
    return dict(pair={l: cut(b) for b, l in enumerate(others)}, own=cut(len(others)), seeds={g: cut(len(others) + 1 + b) for b, g in enumerate(sets)},
                share=np.frombuffer(x[32 * a:end], "<u4").astype(np.int64), drawn=x[end:end + 32], tag=x[end + 32:end + 64]), x[end + 64:]


class Mine(set):
    """The rules that the code in these files tests, and those of the base toys that a row names."""
    names, files = set(), set()

    def add(s, x):
        f = sys._getframe(1)
        while f.f_code.co_name in ("keeps", "lax", "own", "need", "uses"):
            f = f.f_back
        if x in s.names or Path(f.f_code.co_filename).name in s.files:
            super().add(x)


class Hosts(Groups):
    """The channel of each description holds the names of deposits. Operators write approvals of devices on the disks."""

    full = True

    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.met, n.names, n.glitch, n.coins = Mine(), {}, False, {}

    def encaps(n, ek, coins):
        ct, ss = super().encaps(ek, coins)
        n.coins[ek, ct] = coins
        return ct, ss

    def decrypt(n, dz, ct):
        """As in ML-KEM, the holder of a key also reads the coins of a ciphertext."""
        return n.coins.get((flow(32, "kem", dz), ct))

    def seat(n, i, k, corrupt=False, **how):
        p = n.start(i, k if isinstance(k, list) else [k], corrupt, **how)
        p.__class__ = Device
        p.disk.setdefault("devices", set()), p.disk.setdefault("notes", {}), p.disk.setdefault("lasting", n.rng.bytes(64))
        return p

    def newcomer(n, i, k, corrupt=False):
        """A new device draws its key. The operator names description, key, seat and deposit, from the channel."""
        disk = dict(stores={}, approved=set(), credit={}, res={}, deals={}, sets=set(), desc={k.gid: k.desc}, devices=set(), notes={}, lasting=n.rng.bytes(64))
        p = Device(n, i, disk, corrupt, form="groups")
        p.dz, p.ek = n.pair("kem")
        p.draw = dict(kid=k.gid, seat=i, dn=n.names.get((k.gid, i)))
        return p

    def cover(n, kid, p, j, secret): return n.uses("cover is a hash", H("cover", n.uses("cover names gid", kid), n.uses("cover names its direction", (p, j), (min(p, j), max(p, j))), secret), secret)
    def report(n, kid, p, dn, by):
        """The group files one name for each seat, on the word of this seat."""
        if n.uses("report of the seat", by == p, True) and n.uses("one name", (kid, p) not in n.names, True):
            n.names[kid, p] = dn

    def point(n, p, j): return n.uses("the point j + 1", j + 1, j + (j < p))
    def pad(n, kid, p, k, size): return flow(size, "box", kid, p, k)
    def wrap(n, kid, p, j, ek, ct, ss): return H("wrap", kid, p, j, ek, ct, ss)

    def made(n, kid, r, p, store, more=b"", low=0):
        """The deposit of this store, and its key."""
        body = pack(p, store, more)
        g = flow(32 * r.T, "deposit", kid, p, [store["pair"][l] for l in sorted(store["pair"])], n.uses("the key hashes the body", body))
        g = [g[32 * a:32 * a + 32] for a in range(r.T - low)]
        value = lambda x: [y := bytes(32), *[y := xor(scale(x, y), c) for c in g[::-1]]][-1]
        cv = {j: n.cover(kid, p, j, x) for j, x in store["pair"].items()}
        return dict(box=xor(body, n.pad(kid, p, g[0], len(body))), e={j: xor(value(n.point(p, j)), c) for j, c in cv.items()}, d={j: H("check", kid, p, j, c) for j, c in {**cv, p: g[0]}.items()}), g[0]


class Device(Member):
    loading = False

    def store(s, kid): return s.held[kid]["store"]

    def extra(s):
        """What a body holds beside the store: nothing."""
        return (s.disk["lasting"] if s.lax("no lasting seed in the box") else b"") + (bytes([max([0, *s.credit.values()])]) if s.lax("no credit in the box") else b"")

    @step("kid")
    def load(s, kid):
        """The Load of the base, where one name drops all tests of a reader on the record."""
        s.loading = True
        try:
            return Member.load.__wrapped__(s, kid)
        finally:
            s.loading = False

    def reader_tests(s, kid, record, desc):
        if not (s.loading and s.lax("reader at Load")):
            super().reader_tests(kid, record, desc)

    @step("kid")
    def deposit(s, kid):
        n, s.taken = s.net, None
        s.base(kid in s.keys)
        more = s.extra()
        dep, s.more = n.made(kid, s.keys[kid].row, s.i, s.store(kid), more, s.lax("degree T - 1"))[0], more
        if n.glitch:
            n.glitch, dep["box"] = False, bytes([dep["box"][0] ^ 1]) + dep["box"][1:]
        s.need(second_pass=H(dep) == H(n.made(kid, s.keys[kid].row, s.i, s.store(kid), more, s.lax("degree T - 1"))[0]), tag_at_Deposit=s.store(kid)["tag"] == tag(kid, s.i, s.store(kid)))
        n.report(kid, s.i, H("name", kid, s.i, dep), s.i)
        return dep

    @step("kid", "p", "ek")
    def help(s, kid, p, ek):
        n, s.taken = s.net, None
        s.base(kid in s.keys and 0 <= p < s.keys[kid].row.N)
        fits = lambda a: (a[0] == kid or s.lax("approval names kid")) and (a[1] == p or s.lax("approval names the seat")) and (a[2] == ek or s.lax("approval names the key")) and (a[3] == s.i or s.lax("approval names the helper"))
        s.need(approval_of_the_device=any(fits(a) for a in s.disk["devices"]))
        x = s.store(kid)
        cv, secret = (n.made(kid, s.keys[kid].row, p, x, getattr(s, "more", b""), s.lax("degree T - 1"))[1], x["pair"]) if p == s.i else (n.cover(kid, p, s.i, x["pair"][p]), x["pair"][p])
        ct, ss = n.encaps(ek, H("coins", kid, n.uses("coins name the direction", (p, s.i), (min(p, s.i), max(p, s.i))), n.uses("coins name the key", ek), n.uses("a secret in the coins", secret)))
        return dict(j=s.i, ct=ct, c=xor(cv, n.wrap(kid, p, s.i, ek, ct, ss)))

    @step("record", "dep", "boxes", "dn?", "seat?", "credit?")
    def restore(s, record, dep, boxes, dn=None, seat=None, credit=None):
        n, s.taken, kid = s.net, None, s.draw["kid"]
        p, dn = s.own("seat from the draw", s.draw["seat"], seat), s.own("name from the channel", s.draw["dn"], dn)
        s.base(s.dz)
        r = row(record["row"])
        s.need(name_of_the_record=H("id", record) == kid, name_of_the_deposit=H("name", kid, p, dep) == dn)
        good = {}
        for b in boxes:
            cv = xor(b["c"], n.wrap(kid, p, b["j"], s.ek, b["ct"], n.decaps(s.dz, b["ct"])))
            if b["j"] in dep["d"] and b["j"] not in good and (H("check", kid, p, b["j"], cv) == dep["d"][b["j"]] or s.lax("digest of a cover")):
                good[b["j"]] = cv
        s.need(T_covers=p in good or len(good) >= r.T)
        k = good[p] if p in good else at({n.point(p, j): xor(dep["e"][j], c) for j, c in list(good.items())[:r.T]}, 0)
        s.need(digest_of_the_key=H("check", kid, p, p, k) == dep["d"][p])
        store, more = unpack(r, p, xor(dep["box"], n.pad(kid, p, k, len(dep["box"]))))
        trial = copy(s)      # the tests of Load come before the write
        trial.i, trial.keys, trial.disk = p, {}, {**s.disk, "deals": {kid: (record, store)}, "stores": {}}
        s.base(trial.load(kid=kid))
        s.need(no_string=kid not in s.disk["deals"])
        s.i, s.disk["deals"][kid], s.dz, s.more = p, (record, store), None, more
        s.load(kid=kid)
        if start := s.own("credits start empty", 0, more[-1] if more else credit):
            s.credit[kid, "lead"] = start
        return True

    # words of the host, each from the channel of one description
    def did(s, kid): return s.disk["deals"][kid][0]["did"]

    @step("did", "kid")
    def word(s, did, kid):
        s.taken = None
        s.base(kid in s.keys)
        s.need(the_record_has_this_did=s.did(kid) == did)
        s.disk["notes"][did] = kid
        for x in [x for x in s.disk["deals"] if x != kid and (s.did(x) == did or s.lax("wipe on this did"))]:
            del s.disk["deals"][x], s.keys[x]
        if all(s.did(x) in s.disk["notes"] for x in s.disk["deals"]) and not s.disk.get("open") or s.lax("seed goes last"):
            s.disk["lasting"] = None
        return True

    @step("did", "msg")
    def approve(s, did, msg):
        s.taken = None
        s.base(did in s.disk["notes"])
        kid = s.disk["notes"][did]
        same = [x for x in s.keys if s.keys[x].pk == s.keys[kid].pk] if s.lax("filed under kid") else [kid]
        for disk in [s.disk, *(s.disk.get("mates", []) if s.lax("filed under the seat") else [])]:
            disk["approved"] |= {(x, b"", msg) for x in same}
        return True
