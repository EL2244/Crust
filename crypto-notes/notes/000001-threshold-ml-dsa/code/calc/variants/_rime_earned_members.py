"""Processes of rime_earned_groups.py: the steps that the key on small groups changes, and the range test for replicated pieces."""
from copy import copy
from math import sqrt

import numpy as np

from _glaze_groups import key_of
from _inputs_kit import H, rising, step
from _rime_capped_parts import Q, times
from _rime_earned_dealt import P1, budget, cd, drawn, lagrange, numbers, rest, tag
from _rime_earned_lead import Run
from _rime_earned_parties import Process, World
from _rime_earned_public import ML, ONE, RHO, centre, values


class Some(set):
    """The rules that a run met, less those that only the first script plays."""
    skip = set()
    def add(s, x): return None if x in s.skip else super().add(x)


class Groups(World):
    """Private links of the dealer, and the faults that a play may cause: failed draws, a moved value and a short stream."""

    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.met, n.ids, n.links = Some(), [n.pair("sig") for _ in range(25)], {}
        n.failed, n.fault, n.stream_, n.false, n.far, n.loaded = set(), None, 1849, False, False, {}

    def sealed(n, i, k, store=None, dealer="named"):
        """The message of a dealer to party i, over the link between them. The store is secret there, so the network may only replace it or flip its bits, as under a pad."""
        store = store or k.store[i]
        return dict(record=k.record, store=store, dealer=dealer, mac=H("deal", n.links.setdefault((dealer, i), n.rng.bytes(32)), k.record, store))

    def start(n, i, keys, corrupt=False, change=lambda k, msg: msg, stored=lambda store: None, desc=None, **how):
        """A process of party i. The first one takes the deals, and each one loads them."""
        new = i not in n.disks
        disk = n.disks.setdefault(i, dict(stores={}, approved=set(), credit={}, res={}, deals={}, sets=set(), desc={}))
        if not hasattr(keys[0], "record"):
            p = Ranged(n, i, disk, corrupt, **how)
            for k in keys:
                n.true[k.pk], disk["stores"][k.pk] = k, k.store[i]
                p.recover(desc=k.desc, pk=k.pk, certs=[n.sign(sk, k.gid) for sk, _ in n.ids[:k.row.N]])
            return p
        p = Member(n, i, disk, corrupt, **{"form": "groups", **how})
        for k in keys:
            n.true[k.pk] = k
            if new or k.gid not in disk["deals"]:
                disk["desc"][k.gid] = desc or k.desc      # the application approves the description, and the dealer's channel names kid
                if p.take(kid=k.gid, **change(k, n.sealed(i, k))):
                    stored(disk["deals"][k.gid][1])
            p.load(kid=k.gid)
        return p

    def verify(n, kid, record, msg, sig):
        """A verifier that trusts this name."""
        return n.uses("verifier", H("id", record) == kid, True) and ML.stock_verify(ML.SETS[87], record["pk"], b"", msg, sig)


class Ranged(Process):
    """Replicated pieces: the range test (E2)."""

    def prepare(s, key, S):
        x = key.rest(s.i, S)[0].copy()
        x[0] += 2 ** 10 * (s.net.fault == S and not s.corrupt)
        s.need(range_test=(abs(x) <= 20 * key.dev * sqrt(key.m0)).all())
        s.rests[key.pk, S] = x, key.rest(s.i, S)[1]
        s.net.far |= bool((abs(x) > 20 * key.dev * sqrt(key.m0)).any())


class Member(Process):
    def numbers(s, record): return s.own("form cd", numbers(record["row"]), s.net.true[record["pk"]].nums)

    def prepare(s, key, S): pass

    @step("kid", "record", "store", "dealer", "mac")
    def take(s, kid, record, store, dealer, mac):
        desc, s.taken = s.disk["desc"][kid], None
        s.need(version=desc["form"] == s.form, **s.row_test(desc), named_dealer=dealer == "named", one_string=kid not in s.disk["deals"], keyed_tag=mac == H("deal", s.net.links.get((dealer, s.i)), record, store))
        s.reader_tests(kid, record, desc)
        s.disk["deals"][kid] = record, store
        return True

    def reader_tests(s, kid, record, desc):
        s.need(record_t=record["pk"] == ML.pk_encode(RHO, record["t1"]) and (abs(record["t0"]) <= 4096).all(), kid=H("id", record) == kid,
               did=record["did"] == H("did", desc, cd(desc["row"], numbers(desc["row"]))), row=record["row"] == desc["row"], cd_equal=record["cd"] == cd(record["row"], s.numbers(record)))
        if s.net.full:
            t = (record["t1"] << 13) + record["t0"]
            s.need(range_of_t=(0 <= t).all() and (t < Q).all(), values_of_t1=all(len(set(x.tolist())) >= 128 for x in record["t1"].reshape(-1, 256)))

    @step("kid")
    def load(s, kid):
        s.taken = None
        s.base(kid in s.disk["deals"])
        (record, store), n = s.disk["deals"][kid], s.net
        if n.full:
            desc = s.disk["desc"][kid]
            s.need(version=desc["form"] == s.form, **s.row_test(desc))
            s.reader_tests(kid, record, desc)
        pair = list(store["pair"].values())
        s.need(load_once=kid not in s.keys, tag=store["tag"] == tag(kid, s.i, store), below=(store["share"] < P1).all(), zero_polynomial=store["share"].reshape(-1, 256).any(1).all(),
               zero_key=bytes(32) not in pair, unlike_keys=len(set(pair)) == len(pair))
        k = n.true[record["pk"]].under(dict(s.disk["desc"][kid], row=record["row"]), kid)      # the code for public values, which takes them from record and row
        mine = dict(t1=record["t1"], t0=record["t0"], m0=key_of(k.row.T, k.row.N, s.numbers(record)["h"]).variance(k.row.T), dev=np.repeat(k.row.dev, [k.row.n1, k.row.n2]))
        if not all(np.array_equal(x, getattr(k, a)) for a, x in mine.items()):
            k = copy(k)
            k.__dict__.update(mine, base=-(record["t1"] << 13) % Q, memo={})
        s.keys[kid] = k
        s.rests = s.rests if s.lax("load drops rests") else {a: x for a, x in s.rests.items() if a[0] != kid}
        s.held = {**getattr(s, "held", {}), kid: dict(record=record, store={**store, "seeds": dict(store["seeds"])}, nums=s.numbers(record), drawn=False)}
        s.disk["stores"][record["pk"]] = dict(own=H("own", kid, s.i, n.uses("own key", pair)))
        s.credit = {a: x for a, x in s.credit.items() if a[0] != kid}
        if not s.corrupt:
            n.loaded[s.i, kid] = budget(record["row"], s.held[kid]["nums"]), store
        return True

    def pair(s, k, l): return H("pair", s.net.uses("pair names gid", k.gid), s.net.uses("pair names the pair", (min(s.i, l), max(s.i, l))), s.held[k.gid]["store"]["pair"][l])
    def place(s, k, S): return None if s.lax("rest under gid") else k.gid, None if s.lax("rest under set") else S

    def form_rest(s):
        """Keys: the approval of the set, the tag again, Drawn once after a load, the draws and the range test."""
        (k, S, weights), n = s.asked, s.net
        s.need(set_approval=(k.gid, S) in s.disk["sets"])
        if s.place(k, S) in s.rests:
            return
        n.unasked |= (k.gid, S) not in s.disk["sets"] and not s.corrupt
        h, r = s.held[k.gid], k.row
        s.need(tag_again=lambda: h["store"]["tag"] == tag(k.gid, s.i, h["store"]), drawn=lambda: h["drawn"] or drawn(r, s.i, h["record"], h["store"], h["nums"], n.failed) == h["store"]["drawn"])
        h["drawn"] = True
        x, bad = rest(r, s.i, S, h["record"], h["store"], {**h["nums"], "w": s.own("form weights", h["nums"]["w"], weights)}, *(() if s.corrupt else (n.failed, n.fault)))
        s.need(failed_copy=not bad, range_test=(abs(x) <= 20 * k.dev * sqrt(k.m0)).all())
        s.rests[s.place(k, S)] = x

    def earn(s, name, r, k=None):
        if s.lax("rise after keys"):
            super().earn(name, r, k)
            return s.form_rest()
        s.form_rest()
        super().earn(name, r, k)

    @step("cm", "list", "total", "fd", "S", "weights?")
    def open(s, cm, list, total, fd, S, weights=None):
        s.asked = s.find(cm)["key"], S, weights
        return Process.open.__wrapped__(s, cm, list, total, fd, S)

    def rest(s, k, S):
        at = s.place(k, s.own("kept set at Sign", S, s.named))
        s.base(at in s.rests)
        x = s.rests[at]
        if not s.corrupt:
            s.net.false |= not np.array_equal(x, s.net.true[k.pk].truth(s.i, S))
            s.net.far |= bool((abs(x) > 20 * k.dev * sqrt(k.m0)).any())
        return x, None

    @step("cm", "seeds", "tags", "S?")
    def sign(s, cm, seeds, tags, S=None):
        s.named = S
        return Process.sign.__wrapped__(s, cm, seeds, tags)

    def mask(s, k, l, label):
        """The first values below p' of the stream. A short stream gives None, or zeros if the rule is dropped."""
        n1, x = k.row.n1, values(2 ** 20, s.net.stream_, s.pair(k, l), label)
        x = x[:n1] if "masks modulo p'" in s.net.drop else x[x < P1][:n1]
        return x if len(x) == n1 else np.pad(x, (0, n1 - len(x))) if not s.keeps("short mask") else None

    @step("cm", "js", "S?")
    def respond(s, cm, js, S=None):
        net, asked, s.taken = s.net, H(cm, js, S), None
        if asked in s.stored:
            return s.stored[asked]
        st = s.find(cm)
        name, price = s.books(st), len(js) * st["key"].row.D * (s.form in ("groups", "shaped"))
        if price > s.has(name):
            return "wait"
        st, k, r = s.at(cm, "respond")
        s.need(rising=rising(js))
        s.base(js and set(js) <= st["flags"] and not set(js) & set(st["gone"]) and len(st["gone"]) + len(js) <= 4)
        S, mod = s.own("kept set", st["S"], S), net.uses("masks modulo p'", P1, 2 ** 20)
        weight = lagrange([l + 1 for l in S], s.i + 1, 0, net.uses("weight modulo p'", P1, Q))
        masks = {j: {l: s.mask(k, l, H("mask", st["last"], j, st["picks"][j][1])) for l in S if l != s.i} for j in js}
        short = [j for j in js if any(x is None for x in masks[j].values())]
        if short:
            st["gone"] += [] if s.lax("a short mask erases") else short
            s.taken = None
            s.need(short_mask=False)
        if s.form == "counts":
            s.base(s.disk["res"].get(k.gid, 0) + len(js) <= r.Q or s.corrupt)
            s.disk["res"][k.gid] = s.disk["res"].get(k.gid, 0) + len(js)
        s.put(name, s.has(name) - price)
        st["gone"] += js
        out = {}
        for j in js:
            value = st["picks"][j][1]
            bare = (st["y"][j] + times(ML.sample_in_ball(r.ps, value) - ONE, weight % P1 * s.held[k.gid]["store"]["share"] % P1)) % P1
            out[j] = (bare + sum((1 if s.i < l else -1) * x for l, x in masks[j].items())) % mod
            if not s.corrupt:
                net.out.append(dict(i=s.i, pk=k.pk, tk=st["tk"], j=j, ct=value, S=S, I=st["sets"][j], bare=bare, weight=weight % P1,
                                    share=np.array_equal(s.held[k.gid]["store"]["share"] % P1, net.true[k.pk].store[s.i]["share"]),
                                    covered=(st["tk"], j, value, st["S"], True) in {x[:5] for x in net.tests} and net.log[st["tk"]]["fined"].get(j) == set(st["sets"][j].tolist())))
        s.stored[asked] = out
        return out


class Session(Run):
    """The coordinator adds the responses modulo p'. The applications approve its set."""

    def __init__(x, n, P, k, S=None, allow=True, **who):
        super().__init__(n, P, k, S, **who)
        for p in P if allow else ():
            p.disk["sets"].add((k.gid, x.S))

    def combine(x, js, j, pick=None):
        z = sum(x.got[p.i, *js][j] for p in x.P) + x.k.off(x.file, x.named[j], x.low[j])[0]
        return x.k.combine(*(pick or x.picks()[j]), centre(z, x.n.uses("masks modulo p'", P1, 2 ** 20)))
