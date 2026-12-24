"""Parties for rime_fixed_inputs.py. Each step takes one message and makes the tests of Tables A and B in section 10 of proofs/rime-variants.md.

KEM and signatures are ideal, SHAKE256 stands for H and F, and places are numbered from 0. At full size samplers, accept test and key check use floating point.
In plays one coefficient of each first part is a linear form: pads are uniform, pieces and noises have the variances of the row, and the view leaves the key a width.
A value is hidden while its key does not follow from the view by these rules: a hash follows from its inputs, a secret key opens its ciphertexts and shows their coins, and two strings under one pad show each other.
Left out are (V27) and the host's mark, the test that ek is valid, the test of the description in Recover, the confirmed data at Request of a repair, the expected place, and the published gid before an approval.
need() makes a test that has a row, and uses() a rule on how a value is formed, picked, filtered or stored. base() makes a test that has no row and is never dropped: tests of the base, lengths, the version 4, a parent named exactly when the generation is above 0, and the order of Pass, Entries and Certification.
"""
from fractions import Fraction
from itertools import combinations
from math import exp, lcm

import numpy as np

from _few import PS, _keycheck, rime
from _inputs_kit import PRIME, Lin, Net, Party, Refused, flow, plain, step, xor

globals().update({k: getattr(rime("_mldsa"), k) for k in "Q ZETAS expand_a mat_vec message_hash pk_encode power2round stock_verify times".split()})
globals().update({k: getattr(rime("_steer"), k) for k in ("Key", "combine", "steer")})
cols = lambda line: dict(zip("T N vp1 vp2 K V hid ell nom tilt off nb ve1 ve2 wout win vo1".split(), map(int, line.split() + ["0"])))
# (suite, T, N, generations that the row is sized for). The last two rows serve plays only: 4 of 5 at three times the variances of suite 7, and stock pieces.
ROWS = {(7, r["T"], r["N"], g): r for name, g, _, line in rime("_options").ROWS if name != "one matrix" for r in [cols(line)]}
ROWS[7, 4, 5, 3], ROWS[11, 3, 5, 1] = dict(vp1=3 * 25508, ve1=0, vo1=3 * 213), dict(vp1=256 * 20 / 3, ve1=0, vo1=0)
NEED = {7: 7.1, 11: 2.5}      # the width that the hidden piece must keep
SCALE, BASE = np.repeat([1, 4], [1280, 1536]), set()
rng = lambda seed: np.random.default_rng(np.frombuffer(seed[:32], "<u4"))
gauss = lambda seed, v1, v2: np.rint(rng(seed).standard_normal(2816) * np.repeat([v1**0.5, v2**0.5], [1280, 1536])).astype(np.int64)
HK = lambda tag, *a, n=64: flow(n, "rime/keygen", tag, *a)
H = lambda tag, *a, n=64: flow(n, "rime/flags-65", tag, *a)
same = lambda a, b: plain(a) == plain(b)
sets = lambda T, N, *out: [U for U in combinations(range(N), T - 1) if not set(out) & set(U)]
dealer = lambda U: min(set(range(len(U) + 1)) - set(U))


class Scene(Net):
    def __init__(n, seed=0, drop=(), full=False):
        super().__init__(seed, drop)
        n.full, n.sig2, n.seen, n.wraps, n.images, n.bad, n.opened = full, {}, set(), {}, {}, set(), 0
        n.coins, n.own, n.log, n.groups, n.pubs, n.leaked = {}, {}, [], [], {}, {}      # coins belong to the KEM, and the rest is what the adversary holds as bytes

    def rule(n, parents, child):
        if (tuple(parents), child) not in n.seen:
            n.seen.add((tuple(parents), child))
            super().rule(parents, child)

    def of(n, key, out):
        n.rule(key if isinstance(key, list) else [key], out)
        return out

    def value(n, key, *var):
        """A short vector with these variances, or a uniform pad."""
        if n.full:
            return gauss(key, *var) if var else rng(key).integers(0, Q, 1280)
        x = n.stream(key, 1, var[:1])
        n.sig2.update({k: var[0] for k in x[0].c if var})
        return x

    def keypair(n, kind, sk):
        n.sks[flow(32, kind, sk)] = sk
        return sk, flow(32, kind, sk)

    def encaps(n, ek, coins):
        ct, ss = super().encaps(ek, coins)
        n.coins[ek, ct] = coins
        if ek in n.sks:
            n.rule((n.sks[ek], ct), coins)      # decryption shows the coins
        return ct, ss

    def seal(n, padkey, parts):
        """Parts of 32 bytes under a pad. Two parts under one place of one pad show each other."""
        for k, x in enumerate(parts):
            n.rule((padkey,), x)
            for y in n.wraps.setdefault((padkey, k), set()) - {x}:
                n.rule((x,), y), n.rule((y,), x)
            n.wraps[padkey, k].add(x)
        return xor(b"".join(parts), HK("pad", padkey, n=32 * len(parts)))

    def unseal(n, padkey, x):
        n.opened += 1
        x = xor(x, HK("pad", padkey, n=len(x)))
        return [x[k:k + 32] for k in range(0, len(x), 32)]

    def width(n, target):
        """The deviation that the view leaves to the form target. Pads go by elimination, and short values by conditioning."""
        known = n.close()
        hidden, pivots, rel = {v for (k, _, _), v in n.var.items() if k not in known}, {}, []
        lift = lambda f: {k: Fraction(v - PRIME * (2 * v > PRIME)) for k, v in f.c.items() if k in hidden}
        for r in map(lift, set(n.forms)):
            while pads := [k for k in r if k not in n.sig2]:
                lead = max(pads)
                if lead not in pivots:
                    pivots[lead], r = r, {}
                    break
                p, t = pivots[lead], r[lead] / pivots[lead][lead]
                r = {k: v for k in r.keys() | p.keys() for v in [r.get(k, 0) - t * p.get(k, 0)] if v}
            rel += [r] if r else []
        goal = lift(target)
        at = sorted(goal.keys() | {k for r in rel for k in r})
        dev = np.array([n.sig2[k]**0.5 for k in at])
        g, R = (np.array([[float(r.get(k, 0)) for k in at] for r in x]).reshape(len(x), len(at)) * dev for x in ([goal], rel))
        return float(np.linalg.norm(g[0] - R.T @ np.linalg.lstsq(R.T, g[0], rcond=None)[0] if rel else g[0]))


def describe(suite, T, N, ngen, gen, parent, keys, name=b"toy"): return dict(version=4, suite=suite, T=T, N=N, ngen=ngen, gen=gen, parent=parent, name=name, keys=tuple(keys))


class Desc:
    def __init__(d, x):
        d.__dict__.update(x, x=x, pid=HK("description", x))
        d.sized = (d.suite, d.T, d.N, d.ngen) in ROWS
        d.R = ROWS.get((d.suite, d.T, d.N, d.ngen)) or max(((g, r) for (s, t, n, g), r in ROWS.items() if (s, t, n) == (d.suite, d.T, d.N) and g < d.ngen), default=(0, None), key=lambda x: x[0])[1]
        d.last, d.L = d.gen + 1 >= d.ngen, lcm(*range(1, min(d.T, d.N - d.T + 1) + 1))


class Role(Party):
    def base(s, **tests):
        for name, t in tests.items():
            BASE.add(name)
            if not s.corrupt and not (t() if callable(t) else t):
                raise Refused("base " + name)

    def uses(s, rule):
        """False if a rule on how a value is formed, picked, filtered or stored is dropped. It holds alike for all parties, so corrupt ones form what honest ones form."""
        s.net.met.add(rule)
        return rule not in s.net.drop

    def some(s, where, **parts): return [v if s.uses("%s in %s" % (k, where)) else None for k, v in parts.items()]
    def formed(s, rule, own, copy): return own if s.uses(rule) or copy is None else copy
    def first(s, x): return x[:1280] if s.net.full else x

    def decode(s, x):
        s.base(decodes=x["version"] == 4 and len(x["keys"]) == x["N"] and (x["parent"] is None) == (x["gen"] == 0))
        return Desc(x)

    def fits(s, d):
        s.base(distinct_keys=len(set(d.keys)) == d.N)
        s.need(under_ngen=d.gen < d.ngen, majority=d.ngen == 1 or d.N >= 2 * d.T - 1, estimates=d.suite == 7, sized_row=d.sized)
        if not d.R:
            raise Refused("not held")
        return d

    def child(s, d, gid, c, at):
        """The helper's test of a new description c under the group (d, gid)."""
        s.need(**{k + " at " + at: v for k, v in dict(parent=c.parent == gid, next=c.gen == d.gen + 1, last=c.gen < d.ngen, suite=c.suite == d.suite, T=c.T == d.T, N=c.N == d.N,
                                                      ngen=c.ngen == d.ngen).items()})

    def check(s, data, rule="certified"):
        d, pub = s.fits(s.decode(data["desc"])), data["public"]
        s.need(layout=("images" in pub) == (d.gen == 0))
        s.base(lengths=list(pub["ids"]) == sets(d.T, d.N) and list(pub["sums"]) == ([] if d.last else sets(d.T, d.N)))
        gid = HK("group", d.pid, data["view"], pub)
        signed = lambda: all(s.net.valid(k, c[1], "certify", gid, l, c[0]) for l, (k, c) in enumerate(zip(d.keys, data["certs"], strict=True)))
        s.need(**{rule: signed}) if rule != "certified" else s.base(certified=signed)
        return d, gid, pub

    def whole(s, pub):
        """t and dif of a group."""
        if "images" not in pub:
            return pub["t"], pub["dif"]
        return (sum(pub["images"].values()) % Q, np.zeros(1280, np.int64)) if s.net.full else (H("sum", pub["images"]), np.array([Lin()], object))

    def image(s, rho, key, x): return (mat_vec(matrix(rho), x[:1280], ZETAS) + x[1280:]) % Q if s.net.full else H("image", rho, key)
    def ident(s, seed, sid, U): return H("piece/id", seed, sid, U)

    def piece(s, d, seed, sid, U):
        key = s.net.of(seed, H("piece/key", seed, sid, U, n=32))
        return key, s.net.value(key, d.R["vp1"] / 256, d.R.get("vp2", 0) / 256)

    def link(s, seed, sid, U, V): return s.net.of(seed, H("link", seed, s.some("link", sid=sid, U=U, V=V), n=32))

    def grow(s, link, sid, U, V):
        x = H("grow", link, s.some("grow", sid=sid, U=U, V=V), n=128)
        return x[:64], s.net.of(link, x[64:96]), s.net.value(s.net.of(link, x[96:]))

    def summary(s, checks, a): return H("summary", s.some("summary", checks=checks, a=a))

    def ahead(s, d, seed, sid, U):
        """The check values and a of U."""
        g = {V: s.grow(s.link(seed, sid, U, V), sid, U, V) for V in sets(d.T, d.N)}
        return {V: x[0] for V, x in g.items()}, (s.first(s.piece(d, seed, sid, U)[1]) + sum(x[2] for x in g.values())) % Q

    def coins(s, seed, gid, pid, i, p, ek):
        parts = s.some("coins", gid=gid, pid=pid, i=i, p=p, ek=ek) if pid else (gid, i, p, ek)
        return s.net.of(seed, HK("renew" if pid and s.uses("prefix") else "repair", seed, *[x for x in parts if x is not None], n=32))

    def wrap(s, key, gid, pid, i, p, ct):
        parts = s.some("wrap", gid=gid, pid=pid, i=i, p=p) if pid else (gid, i, p)
        return s.net.of(key, HK("renew/wrap" if pid and s.uses("prefix") else "wrap", key, *[x for x in parts if x is not None], ct))

    def after(s, sid, c): return H("next", sid, None if s.uses("sid from sid only") else c.pid) if s.uses("next") else sid
    def passed(s, pid, p): return "pass", s.some("pass", pid=pid, place=p)
    def view(s, pid, entries): return HK("view", pid, 1, entries) if s.uses("view") else b""

    def public(s, c, rho, sid, t, dif, a, entries):
        at = {V: entries[dealer(V)][V] for V in sets(c.T, c.N)}
        return dict(rho=rho, sid=sid, ids={V: e[0] for V, e in at.items()}, sums={V: e[2] for V, e in at.items() if not c.last}, t=t, dif=(dif + sum(a) - sum(e[1] for e in at.values())) % Q)

    def public0(s, d, rho, sid, entries):
        at = {U: entries[dealer(U)][U] for U in sets(d.T, d.N)}
        return dict(rho=rho, sid=sid, ids={U: e[0] for U, e in at.items()}, sums={U: e[2] for U, e in at.items() if not d.last}, images={U: e[1] for U, e in at.items()})

    def confirmed(s, data, acks, pid, at=None):
        d, gid, pub = s.check(data)
        good = lambda: len(acks) == d.N and all(s.net.valid(k, x, "ack", gid) for k, x in zip(d.keys, acks))
        s.need(pid_at_retire=d.pid == pid) if at == "retire" else s.base(pid=d.pid == pid)
        s.need(**{"acks at " + at: good}) if at else s.base(acks=good)
        return d, gid, pub


MEMO = {}
matrix = lambda rho: MEMO[rho] if rho in MEMO else MEMO.setdefault(rho, expand_a(PS, rho))


class Share(Role):
    """What Load gives: pieces, keys and estimates of place i."""

    def __init__(s, dev, d, gid, rho, sid, i, seeds):
        super().__init__(dev.net, i, dev.corrupt)
        s.d, s.gid, s.rho, s.sid, s.i, s.seeds, s.mem, R = d, gid, rho, sid, i, seeds, {}, d.R
        s.pieces = {U: s.piece(d, x, sid, U) for U, x in seeds.items()}
        both = {l: sets(d.T, d.N, i, l) for l in range(d.N)}
        s.keys = {l: s.net.of([seeds[U] for U in us], H("pair", sid, sorted({i, l}), [seeds[U] for U in us], n=32)) for l, us in both.items()}
        label = sid if s.uses("estimates on sid") else (sid, d.pid)
        s.est = {l: s.net.value(s.net.of(s.keys[l], flow(32, "F", s.keys[l], "ESTIMATE", label)), R["vo1" if l == i else "ve1"], R.get("ve2")) + sum(s.pieces[U][1] for U in us) * (SCALE if s.net.full else 1)
                 for l, us in both.items() if R["vo1" if l == i else "ve1"]}

    def share(s, S): return sum(s.d.L // len(set(S) - set(U)) * x for U, (_, x) in s.pieces.items()) * SCALE
    def residual(s, S): return s.share(S) - (sum(s.d.R["win" if l in S else "wout"] * x for l, x in s.est.items()) >> 16)

    def checked(s):
        """(V9). In plays it is ideal, and fails at the pairs of sid and place that the play names."""
        if not s.net.full:
            return (s.sid, s.i) not in s.net.bad
        at, R = H("checked", s.sid, s.i, s.seeds), s.d.R
        xs = (s.residual(S) for S in combinations(range(s.d.N), s.d.T) if s.i in S)
        return MEMO[at] if at in MEMO else MEMO.setdefault(at, all(abs(x).max() < 2**R["nb"] and _keycheck.statistic(PS, _keycheck.spectra(PS, x.reshape(1, 11, 256), np.ones((1, 1)), 2) / R["nom"], R["tilt"])[0] <= R["off"] / -2**30 for x in xs))

    def expose(s):
        """What many signatures show: the estimates, and the image of each piece. Images under two matrices give a piece."""
        s.net.show(list(s.est.values()))
        for key, _ in s.pieces.values():
            if len(s.net.images.setdefault(key, set()) | {s.rho}) > 1:
                s.net.tell(key)
            s.net.images[key].add(s.rho)


class Device(Role):
    """A machine with its seed, its store, its memory (run and processes) and the words of its caller (said, next, approved, and in_use for the published gid)."""

    def __init__(s, net, name, corrupt=False):
        super().__init__(net, name, corrupt)
        s.seed = s.fresh()
        s.sk, s.vk = net.keypair("sig", net.of(s.seed, HK("identity", s.seed, n=32)))
        s.store, s.kept, s.run, s.proc, s.said, s.in_use, s.asked, s.renews, s.next, s.approved = {}, None, None, {}, [], None, None, False, None, set()

    def holds(s, x):
        if not x or not s.seed:
            raise Refused("not held")
        return x

    def take(s, desc, place):
        d = s.fits(s.decode(s.holds(desc)))
        s.base(own_key=0 <= place < d.N and d.keys[place] == s.vk)
        return d

    def load(s, d, gid, pub, i, seeds):
        sh = Share(s, d, gid, pub["rho"], pub["sid"], i, seeds)
        s.need(identifiers=all(s.ident(x, sh.sid, U) == pub["ids"][U] for U, x in seeds.items()))
        s.base(images=lambda: all(same(s.image(sh.rho, *sh.pieces[U]), pub["images"][U]) for U in seeds if "images" in pub), key_check=sh.checked)
        return sh

    def box(s, gid, i, seeds):
        secret = b"".join(seeds.values())
        mac = HK("mac", s.seed, gid, i, secret)
        for x in seeds.values():
            s.net.rule((s.seed,), x)
        return xor(secret, HK("box", s.seed, mac, n=len(secret))) + mac

    def close(s, d, view, pub, i, seeds):
        s.formed_gid, s.run = HK("group", d.pid, view, pub), None
        box = s.box(s.formed_gid, i, seeds)
        s.load(d, s.formed_gid, pub, i, seeds)
        return box, s.net.sign(s.sk, "certify", s.formed_gid, i, box)

    # Table A. The toss of rho and sid and the private messages of key generation are ideal.
    @step("desc", "place")
    def start(s, desc, place):
        d = s.take(desc, place)
        s.need(keygen_at_0=d.gen == 0)
        s.run = dict(d=d, i=place, dealt={U: s.fresh() for U in sets(d.T, d.N) if dealer(U) == place})
        return s.run["dealt"]

    @step("rho", "sid", "seeds")
    def deal(s, rho, sid, seeds):
        r = s.holds(s.run)
        s.net.tell(*seeds.values() if s.corrupt else ())
        r.update(rho=rho, sid=sid, seeds=seeds, own={U: (s.ident(x, sid, U), s.image(rho, *s.piece(r["d"], x, sid, U)), None if r["d"].last else s.summary(*s.ahead(r["d"], x, sid, U))) for U, x in seeds.items()})
        return {U: r["own"][U] for U in r["dealt"]}

    @step("entries")
    def certify0(s, entries):
        r, s.run = s.holds(s.run), None
        s.need(summary_at_keygen=all(entries[dealer(U)][U][2] == x[2] for U, x in r["own"].items()))
        return s.close(r["d"], HK("view", r["d"].pid, 4, entries), s.public0(r["d"], r["rho"], r["sid"], entries), r["i"], r["seeds"])

    @step("data")
    def recover(s, data):
        if not s.uses("store after tests"):
            s.store[None] = data
        d, gid, pub = s.check(s.holds(data))
        s.base(own_key=s.kept or s.vk in d.keys)
        i, box = s.kept or (d.keys.index(s.vk), data["certs"][d.keys.index(s.vk)][0])
        secret = xor(box[:-64], HK("box", s.seed, box[-64:], n=len(box) - 64))
        s.base(mac=box[-64:] == HK("mac", s.seed, gid, i, secret))
        s.proc[gid] = s.load(d, gid, pub, i, {U: secret[32 * k:32 * k + 32] for k, U in enumerate(sets(d.T, d.N, i))})
        s.store.setdefault(gid, data)
        return True

    @step("gid")
    def ack(s, gid):
        s.need(stored_first=s.holds(gid) in s.store)
        return s.net.sign(s.sk, "ack", gid)

    def loaded(s, gid): return s.holds(s.proc.get(gid if s.uses("loaded gid") else s.in_use or gid))

    def word(s, kind, **f):
        loose, free = not s.keeps("kind at " + kind), {k for k in f if kind == "Help" and not s.keeps(k + " confirmed")}
        return any((k == kind or loose) and all(x in free or x == "pid" and k != kind or w[x] == v for x, v in f.items()) for k, w in s.said)

    def kem(s, kind, gid, p): return s.net.keypair("kem", s.net.of(s.seed, HK("renew", s.seed, s.some("dk", gid=gid, p=p), n=32) if kind == "Help" else HK("repair", s.seed, gid, 0, p, b"", n=32)))

    def alien(s, pid): return any(HK("description", x["desc"]) != pid for x in s.store.values())

    @step("kind", "gid", "p", "pid?")
    def request(s, kind, gid, p, pid=None):      # all fields come from the owner, and they are stored; pid is the one that the owner of a repair trusts
        if kind == "Help":
            s.need(one_request=not s.renews or s.asked == (kind, gid, p), empty_store=not s.store and not s.kept)
        else:
            s.need(renewal_at_Request=not s.renews, data_at_Request=not s.alien(pid))
        s.asked, s.renews = (kind, gid, p), s.renews or kind == "Help"      # a Request of a resharing stays on record
        return s.kem(kind, s.holds(gid), p)[1]

    @step("gid", "p", "ek")
    def mend(s, gid, p, ek):
        """Help of a repair."""
        sh = s.holds(s.proc.get(gid))
        s.base(place_of_repair=0 <= p < sh.d.N and p != sh.i)
        s.need(published_gid=gid == s.in_use)
        s.base(repair_confirmed=s.word("repair", gid=gid, p=p, ek=ek))
        ct, key = s.net.encaps(ek, s.coins(s.seed, gid, None, sh.i, p, ek))
        return dict(i=sh.i, ct=ct, x=s.net.seal(s.wrap(key, gid, None, sh.i, p, ct), [sh.seeds[U] for U in sets(sh.d.T, sh.d.N, sh.i, p)]))

    @step("data", "msgs")
    def restore(s, data, msgs):
        (d, gid, pub), (_, asked, p), got = s.check(data), s.holds(s.asked), {}
        s.need(renewal_at_Restore=not s.renews, data_at_Restore=not s.alien(d.pid))
        s.base(gid_of_request=gid == asked)
        for m in msgs:
            parts = s.net.unseal(s.wrap(s.net.decaps(s.kem("repair", gid, p)[0], m["ct"]), gid, None, m["i"], p, m["ct"]), m["x"])
            got.update({U: x for U, x in zip(sets(d.T, d.N, m["i"], p), parts) if s.ident(x, pub["sid"], U) == pub["ids"][U]})
        s.base(all_seeds=len(got) == len(sets(d.T, d.N, p)))
        seeds = {U: got[U] for U in sets(d.T, d.N, p)}
        s.proc[gid], s.kept, s.store[gid] = s.load(d, gid, pub, p, seeds), (p, s.box(gid, p, seeds)), data
        return True

    # Table B
    @step("gid", "desc", "p", "ek", "pid?")
    def help(s, gid, desc, p, ek, pid=None):
        sh, c = s.loaded(gid), s.decode(desc)
        s.need(published_gid=gid == s.in_use)
        s.child(sh.d, gid, c, "Help")
        pid = s.formed("pid formed", c.pid, pid)
        s.need(place_at_Help=0 <= p < sh.d.N, confirmed=s.word("Help", gid=gid, pid=pid, p=p, ek=ek))
        ct, key = s.net.encaps(ek, s.coins(s.seed, gid, pid, sh.i, p, ek))
        return dict(i=sh.i, ct=ct, x=s.net.seal(s.wrap(key, gid, pid, sh.i, p, ct), [s.link(x, sh.sid, U, V) for U, x in sh.seeds.items() for V in sets(sh.d.T, sh.d.N, p)]))

    @step("gid")
    def publish(s, gid):
        sh = s.holds(s.proc.get(gid))
        s.need(last_at_Publish=not sh.d.last)
        return {U: s.ahead(sh.d, x, sh.sid, U) for U, x in sh.seeds.items()}

    @step("desc", "parent", "pub", "msgs", "sid?")
    def passes(s, desc, parent, pub, msgs, sid=None):
        s.run, got, (_, asked, place) = None, {}, s.holds(s.asked)
        c, (d, gid, P) = s.take(desc, place), s.check(parent, "certified parent")
        s.need(gid_of_data=gid == asked)
        s.child(d, asked, c, "Pass")
        s.need(new_keys=not set(c.keys) & set(d.keys))
        mine, dk = sets(c.T, c.N, place), s.kem("Help", asked, place)[0]
        s.base(lengths=all(U in sets(d.T, d.N) and list(x[0]) == sets(c.T, c.N) for U, x in pub.items()))
        s.need(all_published=len(pub) == len(sets(d.T, d.N)), summary_at_Pass=all(s.summary(*x) == P["sums"].get(U) for U, x in pub.items()), at_most_N=len(msgs) <= c.N)
        for m in msgs:
            layout = [(U, V) for U in sets(d.T, d.N, m["i"]) for V in mine]
            if (0 <= m["i"] < d.N or not s.uses("sender range")) and len(m["x"]) == 32 * len(layout):
                g, pid, p = s.formed("names formed", (asked, c.pid, place), m.get("names"))
                for (U, V), x in zip(layout, s.net.unseal(s.wrap(s.net.decaps(dk, m["ct"]), g, pid, m["i"], p, m["ct"]), m["x"])):
                    if U in pub and (U, V) not in got and (not s.uses("check value") or s.grow(x, P["sid"], U, V)[0] == pub[U][0][V]):
                        got[U, V] = x
        s.need(all_links=all((U, V) in got for U in sets(d.T, d.N) for V in mine))
        sid = s.formed("sid formed", s.after(P["sid"], c), sid)
        g = {V: [s.grow(x, P["sid"], U, V) for (U, W), x in got.items() if W == V] for V in mine}
        seeds = {V: s.net.of([y[1] for y in x], (sum(int.from_bytes(y[1], "little") for y in x) % 2**256).to_bytes(32, "little")) for V, x in g.items()}
        sh = Share(s, c, None, P["rho"], sid, place, seeds)
        s.need(key_check_at_Pass=sh.checked)
        own = {V: (s.ident(x, sid, V), (s.first(sh.pieces[V][1]) + sum(y[2] for y in g[V])) % Q, None if c.last else s.summary(*s.ahead(c, x, sid, V))) for V, x in seeds.items()}
        s.run = dict(d=c, i=place, P=P, a=[x[1] for x in pub.values()], sid=sid, seeds=seeds, own=own, at=2)
        return s.net.sign(s.sk, *s.passed(c.pid, place))

    def turn(s, at):
        r, s.run = s.holds(s.run), None
        s.base(order=r.get("at") == at)
        return r

    @step("passes")
    def entries(s, passes):
        r = s.turn(2)
        c = r["d"]
        s.need(all_passes=set(passes) == set(range(c.N)), signed_passes=all(s.net.valid(c.keys[l], x, *s.passed(c.pid, l)) for l, x in passes.items()))
        s.run = dict(r, at=3)
        return {V: x for V, x in r["own"].items() if dealer(V) == r["i"]}

    @step("entries", "rho?", "t?", "dif?", "a?")
    def certify(s, entries, rho=None, t=None, dif=None, a=None):
        r = s.turn(3)
        c, (t0, dif0) = r["d"], s.whole(r["P"])
        s.base(lengths=len(entries) == c.N and all(list(e) == [V for V in sets(c.T, c.N) if dealer(V) == l] for l, e in enumerate(entries)))
        own = lambda k: all(same(entries[dealer(V)][V][k], x[k]) for V, x in r["own"].items())
        s.need(identifier_at_certify=own(0), b_at_certify=own(1), summary_at_certify=own(2))
        pub = s.public(c, s.formed("rho formed", r["P"]["rho"], rho), r["sid"], s.formed("t formed", t0, t), s.formed("dif formed", dif0, dif), s.formed("a kept", r["a"], a), entries)
        return s.close(c, s.view(c.pid, entries), pub, r["i"], r["seeds"])

    @step("data", "acks", "parent")
    def retire(s, data, acks, parent):
        (d, _, _), (_, gid, pub) = s.confirmed(data, acks, s.holds(s.next), "retire"), s.check(parent)
        own = [s.store[s.in_use]] if s.in_use in s.store else s.holds(s.store).values()
        s.need(parent_at_retire=gid == d.parent, own_public=all(same(x["public"], pub) for x in own))
        s.seed, s.sk, s.kept, s.run, s.proc = None, None, None, None, {}
        return True

    @step()
    def give_up(s):
        s.holds(s.asked)
        s.need(nothing_stored=not s.store and not s.kept)
        s.seed, s.sk, s.run, s.proc = None, None, None, {}
        return True

    def restart(s): s.run, s.proc = None, {}

    # A session, with accept bits first, at full size only. It is that of the base.
    def state(s, gid, hd, at):
        sh = s.holds(s.proc.get(gid))
        return sh, s.holds(sh.mem.pop((hd, at), None))

    @step("gid", "salt")
    def commit(s, gid, salt):
        sh, hd = s.holds(s.proc.get(gid)), s.fresh(64)
        R, tk = sh.d.R, H("token", gid, sh.i, hd, salt)
        y = [gauss(flow(32, "F", sh.keys[sh.i], "NONCE", tk, j), 32 * R["V"], R["V"]) for j in range(R["K"])]
        sd = flow(48, "F", sh.keys[sh.i], "TAG", tk)
        cm, pad = opened(gid, sh.i, sd, R["K"])
        sh.mem[hd, 1] = dict(tk=tk, y=y, sd=sd, cm=cm)
        return hd, cm, (np.concatenate([(w + (w >> 10)) >> 13 for w in (s.image(sh.rho, None, x) for x in y)]) + pad) % 1024

    @step("gid", "hd", "S", "cms", "total", "msg")
    def reveal(s, gid, hd, S, cms, total, msg):
        sh, st = s.state(gid, hd, 1)
        s.base(signers=len(S) == len(set(S)) == sh.d.T and all(0 <= l < sh.d.N for l in S) and sh.i in S, own_cm=cms[S.index(sh.i)] == st["cm"], approved=(gid, S, msg) in s.approved)
        sh.mem[hd, 2] = dict(st, S=S, cms=cms, total=total, msg=msg)
        return st["sd"]

    @step("gid", "hd", "sds")
    def sign(s, gid, hd, sds):
        sh, st = s.state(gid, hd, 2)
        R, L, x, pub = sh.d.R, sh.d.L, sh.residual(st["S"]), s.store[gid]["public"]
        s.base(opens=len(sds) == len(st["S"]) == len(st["cms"]) and all(opened(gid, l, sd, R["K"])[0] == cm for l, sd, cm in zip(st["S"], sds, st["cms"])))
        picks, lb = steered(sh.d, gid, sh.rho, s.whole(pub)[0], st["S"], st["cms"], st["total"], sds, st["msg"])
        flags = []
        for j, (p, y) in enumerate(zip(picks, st["y"])):
            w = times(p[3], x) if p else 0 * x
            e = 2.0 * L * (y[:1280] @ w[:1280] + 8 * (y[1280:] @ w[1280:])) + w[:1280] @ w[:1280] + 2 * (w[1280:] @ w[1280:]) + R["ell"]
            flags.append(bool(p) and bool(e <= 0 or rng(flow(32, "F", sh.keys[sh.i], "COIN", st["tk"], lb, j)).random() < exp(-e / (64 * L * L * R["V"]))))
        sh.mem[hd, 3] = dict(st, picks=picks, lb=lb, flags=flags)
        return flags

    @step("gid", "hd", "want")
    def respond(s, gid, hd, want):
        sh, st = s.state(gid, hd, 3)
        s.base(four_wanted=len(want) <= 4 and all(0 <= j < len(st["flags"]) for j in want))
        mask = lambda l, j: (1 if l > sh.i else -1) * rng(flow(32, "F", sh.keys[l], "MASK", st["lb"], j)).integers(0, Q, 1280)
        return {j: (st["y"][j][:1280] + times(st["picks"][j][3], sh.share(st["S"])[:1280]) * pow(sh.d.L, -1, Q) + sum(mask(l, j) for l in st["S"] if l != sh.i)) % Q for j in want if st["flags"][j]}


def opened(gid, l, sd, K):
    x = H("commit", gid, l, sd, n=64 + 3072 * K)
    return x[:64], np.frombuffer(x[64:], "<u2").astype(np.int64) % 1024


def steered(d, gid, rho, t, S, cms, total, sds, msg):
    """Picks and lb. All parties form them alike from public values."""
    t1, t0 = power2round(t)
    mu = message_hash(pk_encode(rho, t1), b"c", msg)
    ssid = H("session", gid, mu, S, cms, total)
    if ssid not in MEMO:
        key, x = Key(PS, matrix(rho), t0, d.R["hid"]), (total - sum(opened(gid, l, sd, d.R["K"])[1] for l, sd in zip(S, sds))) % 1024
        MEMO[ssid] = [steer(key, mu, ((2 * c + d.T) * Q >> 11) % Q) for c in x.reshape(-1, 1536)]
    return MEMO[ssid], H("challenges", ssid, [p and p[2] for p in MEMO[ssid]])


class Desk(Role):
    """A coordinator, a relying party or the clerk of the group. It holds public values only."""
    tested, stored = (), {}

    @step("data", "acks", "pid")
    def file(s, data, acks, pid):
        """The group tests confirmed data and stores them."""
        s.confirmed(data, acks, pid, "group")
        s.tested = (*s.tested, pid)
        if s.keeps("group stores first"):
            s.stored = s.stored | {pid: dict(data=data, acks=acks)}

    @step("pid")
    def word(s, pid):
        """The word of the group for retiring."""
        s.base(tests_before_the_word=pid in s.tested)
        return pid

    def published(s, parent, offers):
        out = {}
        for U, x in (y for o in offers if o for y in o.items()):
            if U not in out and (not s.keeps("Desk tests published") or s.summary(*x) == parent["public"]["sums"].get(U)):
                out[U] = x
        return dict(sorted(out.items()))

    @step("data", "acks", "pid")
    def take(s, data, acks, pid):
        _, gid, pub = s.confirmed(data, acks, pid)
        return gid, pub["rho"], *s.whole(pub)
