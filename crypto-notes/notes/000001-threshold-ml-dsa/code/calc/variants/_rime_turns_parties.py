"""Parties for rime_turns_toy.py. Each step takes one message and makes the tests of Tables A and B in proofs/rime-in-turns.md; the steps of bound turns and of two forms with late cells make tests of their own.

KEM and signatures are ideal, SHAKE256 stands for H and F, samplers, the accept test and the key check use floating point, and parties are numbered from 0.
need() makes a test that has a row of plays. base() makes a test of Rime's specification that has no play here.
Left out are Request, Restore, (V27), the hedge of the salt, the expected place and the counts of the host. An approval names gid, ctx and msg, and not S and W.
No gid is published: a key counts as in use once a relying party takes it.
"""
import importlib
from itertools import combinations
from math import exp, gcd, isqrt, lcm

import numpy as np

from _inputs_kit import Party, Refused, flow, rising, step
from _rime_turns import GAUSS, GAUSS_ROWS, PS, ROWS, _keycheck

globals().update({k: getattr(importlib.import_module("_mldsa"), k) for k in
                  "Q ZETAS centred expand_a intt mat_vec message_hash ntt pk_encode power2round sample_in_ball stock_verify times".split()})
globals().update({k: getattr(importlib.import_module("_steer"), k) for k in ("Key", "admissible", "combine", "steer")})

row = lambda f, L, dist, cols, N=None, var=None, est=None: dict(zip("K V ell nom tilt off nb".split(), cols), f=f, L=L, dist=dist, N=N, var=var, est=est)
TABLE = {"four blocks": row(2, 2, "stock", ROWS["four blocks"]), "Fano": row(2, 6, "stock", ROWS["Fano plane"]), "six blocks": row(2, 2, "stock", ROWS["six blocks"]),
         "Fano gauss": row(2, 6, "gauss", GAUSS_ROWS["Fano plane"], var=GAUSS), "four blocks gauss": row(2, 2, "gauss", GAUSS_ROWS["four blocks"], var=GAUSS),
         "2 of 3": row(1, 2, "stock", (14, 225500000, 30320000000, 98850000, 32, 31857919919, 6), 3),
         "2 of 5": row(1, 2, "stock", (18,) + ROWS["Rime 2 of 5"][1:], 5),
         "6 of 6": row(5, 1, "stock", (276, 93400000, 4539000000, 19770000, 34, 33851858486, 5), 6),
         "2 of 2 gauss": row(1, 1, "gauss", (9, 210000000, 4565000000, 8840000, 36, 40888982674, 6), 2, (14689 / 256, 557 / 256)),
         "3 of 5 estimates": row(2, 6, "estimates", (10, 150200000, 172340000000, 456400000, 34, 41025384416, 9), 5, (47899 / 256, 1990 / 256), (213, 144, 133067, 50051, 0, 0, 0)),
         "4 of 5 estimates": row(3, 2, "estimates", (20, 121200000, 16848000000, 47900000, 34, 40745720020, 7), 5, (25508 / 256, 1075 / 256), (0, 0, 0, 0, 213, 143, 53469))}
FORMS = ("gates", "tags", "bound", "late at pass", "late at call")
ZERO, SCALE = bytes(32), np.repeat([1, 4], [1280, 1536])

xor = lambda a, b: (int.from_bytes(a, "little") ^ int.from_bytes(b, "little")).to_bytes(len(a), "little") if len(a) == len(b) else None
rng = lambda seed: np.random.default_rng(np.frombuffer(seed[:32], "<u4"))
HK = lambda tag, *a, n=64: flow(n, "rime/keygen", tag, *a)
F = lambda key, purpose, counter, label, n=32: flow(n, "F", key, purpose, counter, label)
gauss = lambda seed, v1, v2: np.rint(rng(seed).standard_normal(2816) * np.repeat([v1**0.5, v2**0.5], [1280, 1536])).astype(np.int64)
cell = lambda w: (w + (w >> 10)) >> 13
is_set = lambda x, n: isinstance(x, tuple) and all(isinstance(i, int) and 0 <= i < n for i in x) and rising(x)
sized = lambda xs, n: all(isinstance(x, bytes) and len(x) == n for x in xs)
BASE = set()


class Desc:
    """What follows from a description: holders, dealers, worker sets and weights."""
    memo, walks = {}, 0

    def __init__(d, x):
        d.x, d.pid = x, HK("description", x)
        d.__dict__.update(x)
        d.R, d.sets = TABLE[d.row], [set(u) for u in d.blocks]
        d.word = "turns-%s-%s-%s" % (d.form, d.schedule, d.dist)
        d.holders = [[i for i in range(d.N) if i not in u] for u in d.sets]

    def walk(d):
        """Worker sets, L and the test of the cover. This step walks all sets of f + 1 parties."""
        shape = (d.N, d.f, d.blocks, d.bound)
        if shape not in Desc.memo:
            work, counts = set(), {1}
            Desc.walks += 1
            for W in combinations(range(d.N), d.f + 1):
                h = [len(set(W) - u) for u in d.sets]
                top = lcm(*h) if min(h) else 0
                if top and all(sum((top // k)**2 for u, k in zip(d.sets, h) if i not in u) * d.bound[1] <= d.bound[0] * top**2 for i in W):
                    work.add(W), counts.update(h)
            Desc.memo[shape] = work, lcm(*counts), all(any(set(c) <= u for u in d.sets) for c in combinations(range(d.N), d.f))
        d.work, d.L, d.covers = Desc.memo[shape]
        return d

    def H(d, tag, *a, n=64): return flow(n, "rime", d.word, tag, *a)
    def held(d, *ps): return [u for u, h in enumerate(d.holders) if all(p in h for p in ps)]
    def dealt(d, i): return [u for u, h in enumerate(d.holders) if h and h[0] == i]
    def deal(d, i, l): return [u for u in d.dealt(i) if l in d.holders[u]]
    def weights(d, W, i): return {u: d.L // sum(l not in d.sets[u] for l in W) for u in d.held(i)}

    def piece(d, seed, sid, u):
        key = d.H("piece/key", seed, sid, d.blocks[u])
        return rng(key).integers(-4, 5, 2816) if d.dist == "stock" else gauss(key, *d.R["var"])


def describe(form, schedule, dist, f, T, N, row, bound, blocks, keys, name=b"toy"):
    return dict(version=2, form=form, schedule=schedule, dist=dist, f=f, T=T, N=N, row=row, bound=bound, blocks=tuple(tuple(sorted(u)) for u in sorted(map(sorted, blocks))), name=name, keys=tuple(keys))


class Role(Party):
    def base(s, **tests):
        for name, t in tests.items():
            BASE.add(name)
            if not s.corrupt and not (t() if callable(t) else t):
                raise Refused("base " + name)

    def uses(s, rule):
        """False if a rule on how a value is formed is dropped. It holds alike for all parties."""
        s.net.met.add(rule)
        return rule not in s.net.drop

    def decode(s, x):
        s.base(decodes=lambda: x["version"] == 2 and x["form"] in FORMS and x["schedule"] in ("masked", "flags") and x["row"] in TABLE and len(x["keys"]) == x["N"]
               and x["bound"][1] > 0 and gcd(*x["bound"]) == 1 and all(is_set(u, x["N"]) for u in x["blocks"]) and list(x["blocks"]) == sorted(x["blocks"]))
        return Desc(x)

    def fits(s, d):
        """The tests of (V1) that do not read the own place."""
        d.walk()
        if d.form.startswith("late"):
            s.need(late_f=d.f == 1)
        s.need(sizes=d.f < d.T <= d.N, four_corrupt=d.f <= 4, no_redraw=d.dist != "gauss" or d.N > d.f + 1, row_f=d.R["f"] == d.f, row_L=d.R["L"] == d.L,
               row_dist=d.R["dist"] == d.dist, distinct_blocks=len(set(d.blocks)) == len(d.blocks), cover=d.covers, some_workers=bool(d.work),
               distinct_keys=len(set(d.keys)) == d.N)
        if d.dist == "estimates":
            s.need(all_sets=set(d.blocks) == set(combinations(range(d.N), d.f)), row_N=d.R["N"] == d.N, flags_first=d.schedule == "flags")
        if not all(d.holders) or d.dist != "stock" and not d.R["var"] or d.dist == "estimates" and not d.R["est"]:
            raise Refused("not held")
        return d

    def check(s, data, own, rule):
        """Check: (V10), then the own tests of the caller, then (V1). Gives the description, gid and the result of own."""
        d = s.decode(data["desc"])
        gid = HK("group", d.pid, data["view"], data["public"])
        s.need(certified=lambda: all(s.net.valid(d.keys[l], data["certs"][l][1], "certify", gid, l, data["certs"][l][0]) for l in range(d.N)))
        if not s.keeps(rule):
            s.fits(d)
        out = own(d, gid)
        return s.fits(d), gid, out


class Relier(Role):
    """A relying party: it takes a key, and then verifies as a stock verifier does."""

    @step("data", "acks")
    def take(s, data, acks):
        d, gid, _ = s.check(data, lambda d, gid: s.base(pid=d.pid == s.pid), "pid first")
        s.need(acknowledged=len(acks) == d.N and all(s.net.valid(k, x, "ack", gid) for k, x in zip(d.keys, acks)))
        return Group.of(d, gid, data["public"]).pk


class Group:
    """Public values of one key."""
    memo = {}

    @staticmethod
    def of(d, gid, public):
        if gid not in Group.memo:
            g = Group.memo[gid] = Group()
            g.d, g.gid, g.sid, g.ids, g.t, g.picks = d, gid, public["sid"], public["ids"], public["t"], {}
            g.a = expand_a(PS, public["rho"])
            g.t1, t0 = power2round(sum(g.t) % Q)
            g.pk, g.steering = pk_encode(public["rho"], g.t1), Key(PS, g.a, t0, isqrt((d.f + 1) * (d.R["V"] + 5592406)))
        return Group.memo[gid]

    def image(g, x): return (mat_vec(g.a, x[:1280], ZETAS) + x[1280:]) % Q
    def mu(g, ctx, msg): return message_hash(g.pk, ctx, msg)

    def opened(g, l, sd, K):
        x = g.d.H("commit", g.gid, l, sd, n=64 + 3072 * K)
        return x[:64], np.frombuffer(x[64:], "<u2").astype(np.int64) % 1024

    def pick(g, mu, cells):
        at = (mu, cells.tobytes())
        if at not in g.picks:
            g.picks[at] = steer(g.steering, mu, ((2 * cells + g.d.f + 1) * Q >> 11) % Q)
        return g.picks[at]

    def all_picks(g, mu, total, pads): return [g.pick(mu, x) for x in ((total - sum(pads)) % 1024).reshape(-1, 1536)]
    def share_image(g, W, i): return sum(k * g.t[u] for u, k in g.d.weights(W, i).items()) * pow(g.d.L, -1, Q) % Q


class Member(Role):
    """A party with its store (the seed) and its caller. One object also plays one run of key generation."""

    def __init__(s, net, name, corrupt=False, twin=None):
        super().__init__(net, name, corrupt)
        s.seed, s.approved = (twin.seed, twin.approved) if twin else (s.fresh(), set())
        s.sk = HK("identity", s.seed, n=32)
        s.vk = flow(32, "sig", s.sk)
        net.sks[s.vk] = s.sk

    def view(s, r, entries): s.v = HK("view", s.v, r, [HK("entry", e) for e in entries])
    def draw(s, *a): return HK("draw", s.run, s.v, *a)
    def turn(s, r):
        s.base(order=getattr(s, "at", None) == r)
        s.at = None

    @step("desc", "place")
    def start(s, desc, place):      # both come from the caller
        d = s.d = s.fits(s.decode(desc))
        s.base(own_key=d.keys[place] == s.vk)
        s.i, s.v, s.trusted = place, d.pid, desc
        s.run = HK("run", s.seed, d.pid, s.fresh())
        s.role = s.draw("role")
        s.coin, s.seeds = d.H("dkg/draw", s.role, "coin"), {u: d.H("dkg/draw", s.role, "seed", d.blocks[u], n=32) for u in d.dealt(place)}
        s.mine, s.at = (s.draw("nonce"), d.H("dkg/coin", d.pid, place, s.coin), [s.digest(place, l, [s.seeds[u] for u in d.deal(place, l)]) for l in range(place + 1, d.N)]), 1
        return s.mine

    def digest(s, i, l, seeds): return s.d.H("dkg/deal", s.d.pid, i, l, seeds)

    @step("entries")
    def reply1(s, entries):
        d = s.d
        s.turn(1)
        s.base(own_entry=len(entries) == d.N and entries[s.i] == s.mine,
               empty_deals=lambda: all(entries[l][2][m - l - 1] == s.digest(l, m, []) for l in range(d.N) for m in range(l + 1, d.N) if not d.deal(l, m)))
        s.e1 = entries
        s.view(1, entries)
        s.dk, ek = s.net.pair("kem")
        s.mine, s.at = (ek, s.coin), 2
        return s.mine, s.net.sign(s.sk, "round", s.v, s.i, s.mine)

    def key_id(s, key, i, l): return F(key, "ID", (min(i, l), max(i, l)), s.d.H("id", s.sid), 64)
    def seed_id(s, seed, u): return s.d.H("piece/id", seed, s.sid, s.d.blocks[u])

    @step("entries", "sigs")
    def reply2(s, entries, sigs):
        d, i = s.d, s.i
        s.turn(2)
        s.base(own_entry=len(entries) == d.N and entries[i] == s.mine, signed=lambda: all(s.net.valid(d.keys[l], sigs[l], "round", s.v, l, entries[l]) for l in range(d.N)),
               coins=lambda: all(s.e1[l][1] == d.H("dkg/coin", d.pid, l, entries[l][1]) for l in range(d.N)))
        out = d.H("dkg/rho", s.v, [e[1] for e in entries], n=96)
        s.rho, s.sid = out[:32], out[32:]
        s.view(2, entries)
        s.v2, s.keys, tags, private = s.v, {}, [], {}
        for l in range(i + 1, d.N):
            ct, key = s.net.encaps(entries[l][0], s.draw("m", l)[:32])
            ps, deal = HK("pair", key, s.v, i, l, ct), b"".join(s.seeds[u] for u in d.deal(i, l))
            private[l] = ct, xor(deal, HK("pad", ps, n=len(deal)))
            s.keys[l] = d.H("dkg/pairkey", HK("give", ps), n=32)
            tags.append(HK("tag", ps, private[l][1]))
        s.keys[i], s.op, a = d.H("root/key", d.H("dkg/draw", s.role, "root"), n=32), d.H("dkg/draw", s.role, "opening", s.v, n=48), expand_a(PS, s.rho)
        images = b"".join(((mat_vec(a, x[:1280], ZETAS) + x[1280:]) % Q).astype("<u4").tobytes() for x in (d.piece(s.seeds[u], s.sid, u) for u in d.dealt(i)))
        hidden = xor(bytes(64) + images, d.H("dkg/image", s.v, i, s.op, n=64 + len(images))) if images else b""
        ids = [s.seed_id(s.seeds[u], u) for u in d.dealt(i)] if d.dist == "estimates" else [s.key_id(s.keys[l], i, l) for l in range(i, d.N)]
        s.mine, s.at = (tags, ids, hidden), 3
        return s.mine, private

    @step("entries", "private")
    def reply3(s, entries, private):
        d, i = s.d, s.i
        s.turn(3)
        s.base(own_entry=len(entries) == d.N and entries[i] == s.mine and sorted(private) == list(range(i)))
        for l in range(i):
            ct, x = private[l]
            ps = HK("pair", s.net.decaps(s.dk, ct), s.v2, l, i, ct)
            s.base(lengths=len(x) == 32 * len(d.deal(l, i)))
            s.need(pair_tag=entries[l][0][i - l - 1] == HK("tag", ps, x))
            deal = xor(x, HK("pad", ps, n=len(x)))
            seeds = [deal[32 * k:32 * k + 32] for k in range(len(x) // 32)]
            s.base(deal_digest=s.e1[l][2][i - l - 1] == s.digest(l, i, seeds))
            s.seeds.update(zip(d.deal(l, i), seeds))
            s.keys[l] = d.H("dkg/pairkey", HK("give", ps), n=32)
        s.e3 = entries
        s.view(3, entries)
        s.mine, s.at = s.op if d.dealt(i) else b"", 4
        return s.mine

    @step("entries")
    def reply4(s, entries):
        d, i, t = s.d, s.i, {}
        s.turn(4)
        s.base(own_entry=len(entries) == d.N and entries[i] == s.mine)
        for l in (l for l in range(d.N) if d.dealt(l)):
            s.base(lengths=len(s.e3[l][2]) == 64 + 6144 * len(d.dealt(l)))
            x = xor(s.e3[l][2], d.H("dkg/image", s.v2, l, entries[l], n=len(s.e3[l][2])))
            t.update(zip(d.dealt(l), np.frombuffer(x[64:], "<u4").astype(np.int64).reshape(-1, 1536)))
            s.base(images=x[:64] == bytes(64) and all(t[u].max() < Q for u in d.dealt(l)))
        s.view(4, entries)
        s.public = dict(rho=s.rho, sid=s.sid, ids=[e[1] for e in s.e3], t=[t[u] for u in range(len(d.blocks))])
        gid = HK("group", d.pid, s.v, s.public)
        secret = b"".join([s.keys[l] for l in range(d.N) if d.dist != "estimates"] + [s.seeds[u] for u in d.held(i)])
        mac = HK("mac", s.seed, gid, i, secret)
        box = xor(secret, HK("box", s.seed, mac, n=len(secret))) + mac
        s.load(d, gid, s.public, i, secret)
        return box, s.net.sign(s.sk, "certify", gid, i, box)

    def load(s, d, gid, public, i, secret):
        g, parts = Group.of(d, gid, public), [secret[k:k + 32] for k in range(0, len(secret), 32)]
        s.d, s.sid, held = d, g.sid, d.held(i)
        seeds = dict(zip(held, parts[len(parts) - len(held):]))
        pieces = {u: d.piece(seeds[u], g.sid, u) for u in held}
        s.base(piece_images=all((g.image(pieces[u]) == g.t[u]).all() for u in held))
        if d.dist == "estimates":
            s.base(seed_ids=all(s.seed_id(seeds[u], u) == g.ids[d.holders[u][0]][d.dealt(d.holders[u][0]).index(u)] for u in held))
            keys = {l: seeded(g, seeds, i, l) for l in range(d.N)}
        else:
            keys = dict(enumerate(parts[:d.N]))
            s.need(pair_ids=all(s.key_id(keys[l], i, l) == g.ids[min(i, l)][abs(i - l)] for l in range(d.N)))
        p = Signer(s, g, i, keys, seeds, pieces)
        s.need(key_check=lambda: p.checked())
        return p

    def recover(s, data, place=None, box=None):
        """Recover: the seed and the trusted description come from the own store, and the data from anyone. Gives a process, or None.
        Place and box together come from the store, as after a repair. A place alone picks one of two places of a repeated key."""
        def own(d, gid, box=box):
            if box is None:
                s.base(own_key=s.vk in d.keys and (place is None or d.keys[place] == s.vk))
            i = d.keys.index(s.vk) if place is None else place
            box = data["certs"][i][0] if box is None else box
            secret = xor(box[:-64], HK("box", s.seed, box[-64:], n=len(box) - 64))
            s.base(mac=box[-64:] == HK("mac", s.seed, gid, i, secret))
            return i, secret
        try:
            s.need(trusted_description=data["desc"] == s.trusted)
            d, gid, (i, secret) = s.check(data, own, "mac first")
            return s.load(d, gid, data["public"], i, secret)
        except Refused as e:
            s.net.refused.append((s.name, "recover", e.args[0]))

    def ack(s, process): return process and s.net.sign(s.sk, "ack", process.g.gid)      # only a key that it has recovered


def seeded(g, seeds, i, l): return g.d.H("pair", g.sid, sorted({i, l}), [seeds[u] for u in g.d.held(i, l)], n=32)


class Names(Role):
    """Labels of a session. Workers, approvers and coordinators form them alike."""

    def some(s, where, **parts): return [v if s.uses("%s in %s" % (k, where)) else None for k, v in parts.items()]
    def ak(s, key, sender, mu): return F(key, "APPROVE", sender if s.uses("sender") else 0, s.g.d.H("approval", s.some("ap", gid=s.g.gid, mu=mu)))
    def gate(s, mu, ssid, i, S, W, keys): return s.g.d.H("gate", s.g.gid, mu, i, s.some("gate", names=(ssid, S, W)), keys, n=48) if s.uses("gate") else bytes(48)
    def lk(s, mu, ssid, S, W, hds): return s.g.d.H("bound", s.g.gid, s.some("lk", mu=mu, ssid=ssid, S=S, W=W, hds=hds))
    def lb(s, ssid, picks): return s.g.d.H("challenges", ssid, [p[2] if p else bytes(48) for p in picks])
    def late_label(s, ssid, j, ct): return s.g.d.H("mask", ssid, j, s.some("masks", challenge=ct))
    def digest(s, a, j, salt, cells): return s.g.d.H("cells", s.g.gid, a, j, salt, cells)

    def ssid(s, mu, S, W, cms, total, hds):
        return s.g.d.H("session", s.g.gid, mu, W, cms, total, s.some("ssid", S=S, hds=hds) if s.g.d.form == "bound" else None)

    def late_ssid(s, mu, W, b, cm, sw, ds): return s.g.d.H("session", s.g.gid, mu, W, b, cm, s.some("ssid", sw=sw), ds)
    def mask(s, key, i, l, label): return (1 if l > i else -1) * rng(F(key, "MASK", (min(i, l), max(i, l)), label)).integers(0, Q, 1280)


class Signer(Names):
    """A process that passed Recover on one gid."""

    def __init__(s, m, g, i, keys, seeds, pieces):
        super().__init__(m.net, i, m.corrupt)
        s.g, s.d, s.i, s.keys, s.seeds, s.pieces, s.approved = g, g.d, i, keys, seeds, pieces, m.approved
        s.mem, s.used, s.served, s.sent, s.memo, s.confirmed = {}, set(), [], 0, {}, set()

    def clone(s):
        c = object.__new__(Signer)
        c.__dict__.update(s.__dict__, mem=dict(s.mem), used=set(s.used), served=list(s.served))
        return c

    def draw(s): return s.served.pop(0) if s.served else s.fresh(48)

    def key(s, l):
        s.need(held=l in s.keys)
        return s.keys.get(l, ZERO)

    def share(s, W): return sum(k * s.pieces[u] for u, k in s.d.weights(W, s.i).items()) * SCALE

    def residual(s, W, near=None):
        if s.d.dist != "estimates":
            return s.share(W)
        v1, v2, out, inside, o1, o2, own = s.d.R["est"]
        if not s.memo:
            s.memo = {l: gauss(F(s.keys[l], "ESTIMATE", 0, s.g.sid), *((o1, o2) if l == s.i else (v1, v2))) + sum(s.pieces[u] for u in s.d.held(s.i, l)) * SCALE for l in range(s.d.N)}
        return s.share(W) - (sum((own if l == s.i else inside if l in (near or W) else out) * x for l, x in s.memo.items()) >> 16)

    def passes(s, W, near=None):
        x, R = s.residual(W, near), s.d.R
        xi = _keycheck.spectra(PS, x.reshape(1, 11, 256), np.ones((1, 1)), 2) / R["nom"]
        return abs(x).max() < 2**R["nb"] and _keycheck.statistic(PS, xi, R["tilt"])[0] <= R["off"] / 2**30

    def checked(s):
        sets = [W for W in sorted(s.d.work) if s.i in W]
        same = {tuple(s.d.weights(W, s.i).items()) + (W if s.d.dist == "estimates" else ()): W for W in sets}
        return all(s.passes(W) for W in same.values())

    def take(s, hd, kind, rule="once"):
        s.need(**{rule.replace(" ", "_"): (hd, kind) not in s.used})
        if (hd, kind) not in s.mem:
            raise Refused("not held")
        s.used.add((hd, kind))
        return dict(s.mem[hd, kind])

    def new_offer(s, fresh):
        hd = s.d.H("handle", fresh)
        s.mem[hd, "offer"] = {}
        s.used.discard((hd, "offer"))
        return hd

    def approves(s, ctx, msg): return any((g == s.g.gid or not s.keeps("by gid")) and (c, m) == (ctx, msg) for g, c, m in s.approved)
    def formed(s, rule, own, copy): return own if copy is None or s.keeps(rule) else copy

    def sets(s, S, W, T=None):
        """(V12) on S and W."""
        s.base(lengths=isinstance(S, tuple) and isinstance(W, tuple))
        s.need(worker_set=W in s.d.work, own_place=s.i in W, members=is_set(S, s.d.N), size=len(S) == s.formed("numbers", s.d.T, T), holds_W=set(W) <= set(S))

    @step("gid", "p", "ek")
    def help(s, gid, p, ek):
        s.base(repair=s.d.dist == "estimates" and gid == s.g.gid and p != s.i)
        s.need(place_of_repair=0 <= p < s.d.N, confirmed=(gid, p, ek) in s.confirmed)
        ct, key = s.net.encaps(ek, HK("repair", s.keys[s.i], gid, s.i, p, ek, n=32))
        seeds = b"".join(s.seeds[u] for u in s.d.held(s.i) if p not in s.d.sets[u])
        return s.i, ct, xor(seeds, HK("pad", HK("wrap", key, gid, s.i, p, ct), n=len(seeds)))

    @step()
    def offer(s): return s.new_offer(s.draw())

    @step("hd", "salt", "K", "S?", "W?", "hds?", "role?")
    def commit(s, hd, salt, K, S=None, W=None, hds=None, role=None):
        d, g, i = s.d, s.g, s.i
        s.take(hd, "offer")
        s.base(lengths=len(salt) == 32 and (hds is not None) == (d.form == "bound") and (role in ("opener", "holder")) == d.form.startswith("late"))
        s.need(range_K=1 <= K <= d.R["K"])
        fresh = s.draw()
        if d.form == "bound":
            if s.keeps("sets at Commit"):
                s.sets(S, W)
            s.base(lengths=sized(hds, 64))
            s.need(own_handle=len(hds) == len(S) and i in S and hds[S.index(i)] == hd)
            tk = d.H("token", g.gid, i, hd, salt, fresh, s.some("tk", K=K, S=S, W=W, hds=hds))
        else:
            tk = d.H("token", g.gid, i, hd, salt)
        y = [gauss(F(s.keys[i], "NONCE", 0, d.H("nonce", tk, j)), 32 * d.R["V"], d.R["V"]) for j in range(K)]
        st = dict(tk=tk, y=y, hi=np.concatenate([cell(g.image(x)) for x in y]), K=K, S=S, W=W, hds=hds, role=role, sd=F(s.keys[i], "TAG", 2, tk, 48))
        s.base(new_handle=d.H("handle", fresh) != hd)
        nxt = s.new_offer(fresh)
        s.mem[hd, "commit"] = st
        if role == "holder":
            st["salts"] = [F(s.keys[i], "TAG", 3, d.H("salt", tk, j)) for j in range(K)]
            st["ds"] = [s.digest(i, j, st["salts"][j], x) for j, x in enumerate(st["hi"].reshape(K, -1))]
            s.sent += 64 + 64 * K
            return st["ds"], nxt
        st["cm"], pad = g.opened(i, st["sd"], K)
        st["sw"] = (st["hi"] + pad) % 1024
        s.sent += 128 + 1920 * K
        return st["cm"], st["sw"], nxt

    @step("W", "ctx", "msg", "mu?", "hd?", "S?", "hds?", "ssid?")
    def approve(s, W, ctx, msg, mu=None, hd=None, S=None, hds=None, ssid=None):
        bound = s.d.form == "bound"
        if bound:
            s.take(hd, "offer", "offer once")
        s.base(lengths=lambda: len(ctx) < 256 and all((x is not None) == bound for x in (hd, S, hds, ssid)) and (not bound or sized(hds + [ssid], 64)))
        s.need(approver_W=W in s.d.work, not_in_W=s.i not in W, approver_approves=s.approves(ctx, msg))
        mu, to = s.formed("own mu", s.g.mu(ctx, msg), mu), [l for l in W if l != s.i]
        if not bound:
            s.sent += 32 * len(W)
            return {l: s.ak(s.key(l), s.i, mu) for l in to}
        s.need(approver_S=is_set(S, s.d.N) and len(S) == s.d.T == len(hds) and set(W) <= set(S), approver_handle=lambda: s.i in S and hds[S.index(s.i)] == hd)
        fresh = s.draw()
        s.need(approver_new_handle=s.d.H("handle", fresh) != hd)
        nxt = s.new_offer(fresh)
        s.sent += 64 + 80 * len(W)
        return {l: F(s.key(l), "TAG", s.i, s.lk(mu, ssid, S, W, hds), 80) for l in to}, nxt

    def binds(s, hd, S, W, ctx, msg, mu, T):
        st = s.take(hd, "commit")
        s.base(lengths=len(ctx) < 256)
        s.sets(S, W, T)
        s.need(worker_approves=s.approves(ctx, msg))
        st.update(kept=(st["S"], st["W"]), S=S, W=W, mu=s.formed("own mu", s.g.mu(ctx, msg), mu))
        return st

    def do_reveal(s, hd, S, W, cms, total, ctx, msg, mu=None, T=None, form=None):
        st, i = s.binds(hd, S, W, ctx, msg, mu, T), s.i
        form, rest = s.formed("form", s.d.form, form), [p for p in S if p not in W]
        s.base(lengths=len(cms) == len(W) and sized(cms, 64) and total.shape == (1536 * st["K"],) and 0 <= total.min() and total.max() < 1024 and not form.startswith("late"))
        if i not in W:      # the step reads the rank of i in W
            raise Refused("not held")
        s.need(own_cm=cms[W.index(i)] == st["cm"])
        if form == "bound":
            s.need(kept_S=S == st["kept"][0], kept_W=W == st["kept"][1])
        st.update(cms=cms, total=total, ssid=s.ssid(st["mu"], S, W, cms, total, st["hds"]))
        out, passes = st["sd"], {}
        if form == "gates":
            out = xor(out, s.gate(st["mu"], st["ssid"], i, S, W, [s.ak(s.key(p), p, st["mu"]) for p in rest]))
        if form == "bound":
            lk = s.lk(st["mu"], st["ssid"], S, W, st["hds"])
            for l in set(W) - {i}:
                out, passes[l] = xor(out, F(s.key(l), "TAG", l, st["ssid"], 80)[32:]), F(s.key(l), "TAG", i, st["ssid"], 80)
            for p in rest if s.uses("approver gates") else ():
                out = xor(out, F(s.key(p), "TAG", p, lk, 80)[32:])
        s.mem[hd, "reveal"] = st
        s.sent += 48 + 80 * len(passes)
        return out, passes

    @step("hd", "S", "W", "cms", "total", "ctx", "msg", "mu?", "T?", "form?")
    def reveal(s, **m): return s.do_reveal(**m)

    def accept(s, c, x, y, label):
        w, R, L = times(c, x), s.d.R, s.d.L
        e = 2.0 * L * (y[:1280] @ w[:1280] + 8 * (y[1280:] @ w[1280:])) + w[:1280] @ w[:1280] + 2 * (w[1280:] @ w[1280:]) + R["ell"]
        return e <= 0 or rng(F(s.keys[s.i], "COIN", 0, label)).random() < exp(-e / (64 * L**2 * R["V"]))

    def answer(s, st, j, c, label):
        s.sent += 3680
        return (st["y"][j][:1280] + times(c, s.share(st["W"])[:1280]) * pow(s.d.L, -1, Q) + sum(s.mask(s.key(l), s.i, l, label) for l in st.get("pair", st["W"]) if l != s.i)) % Q

    def do_sign(s, hd, sds, keys, S=None, W=None, cms=None, mu=None, total=None, form=None):
        st, g, i = s.take(hd, "reveal"), s.g, s.i
        form, W = s.formed("form", s.d.form, form), s.formed("Sign keeps W", st["W"], W)
        st.update(W=W, cms=s.formed("Sign keeps list", st["cms"], cms), S=s.formed("Sign keeps S", st["S"], S), mu=s.formed("Sign keeps mu", st["mu"], mu), total=s.formed("Sign keeps sum", st["total"], total))
        rest, own = [p for p in st["S"] if p not in W], W.index(i)
        s.base(lengths=len(sds) == len(W) and sized(sds, 48) and sized(keys.values(), 32) and sorted(keys) == sorted({"gates": [], "tags": rest, "bound": set(W) - {i} | set(rest)}[form]))
        pads = [g.opened(l, sd, st["K"]) for l, sd in zip(W, sds)]
        s.need(own_sd=pads[own][0] == st["cms"][own], opens=all(p[0] == cm for n, (p, cm) in enumerate(zip(pads, st["cms"])) if n != own))
        if form == "tags":
            s.need(approval_keys=all(keys[p] == s.ak(s.key(p), p, st["mu"]) for p in rest))
        if form == "bound":
            lk = s.lk(st["mu"], st["ssid"], st["S"], W, st["hds"])
            s.need(worker_tags=all(keys[l] == F(s.key(l), "TAG", l, st["ssid"], 80)[:32] for l in set(W) - {i}),
                   approver_tags=all(keys[p] == F(s.key(p), "TAG", p, lk, 80)[:32] for p in rest))
        st["picks"] = g.all_picks(st["mu"], st["total"], [p[1] for p in pads])
        s.base(a_pick=any(st["picks"]))
        st["lb"], x = s.lb(st["ssid"], st["picks"]), s.residual(W, None if s.d.dist != "estimates" or s.keeps("estimates on W") else st["S"])
        st["flags"] = [bool(p) and s.accept(p[3], x, y, s.d.H("coin", st["tk"], st["lb"], j)) for j, (p, y) in enumerate(zip(st["picks"], st["y"]))]
        s.sent += (st["K"] + 7) // 8
        if s.d.schedule == "masked":
            return st["flags"], {j: s.answer(st, j, st["picks"][j][3], s.d.H("mask", st["lb"], j)) for j, b in enumerate(st["flags"]) if b}
        s.mem[hd, "sign"] = st
        return st["flags"], {}

    @step("hd", "sds", "keys", "S?", "W?", "cms?", "mu?", "total?", "form?")
    def sign(s, **m): return s.do_sign(**m)

    @step("hd", "S", "W", "cms", "total", "ctx", "msg", "sd", "keys")
    def both(s, sd, keys, **m):
        """The remote worker in the schedule for two workers."""
        s.need(two_with_tags=s.d.form == "tags" and s.d.f == 1)
        out = s.do_reveal(**m)
        own = s.mem[m["hd"], "reveal"]["sd"]
        return out, s.do_sign(m["hd"], [own if l == s.i else sd for l in m["W"]], keys)

    def wanted(s, st, want):
        s.base(lengths=is_set(want, st["K"]))
        s.need(four_wanted=len(want) <= 4)
        return [j for j in want if st["flags"][j] or not s.keeps("own flag") and st["picks"][j]]

    @step("hd", "want")
    def respond(s, hd, want):
        st = s.take(hd, "sign")
        return {j: s.answer(st, j, st["picks"][j][3], s.d.H("mask", st["lb"], j)) for j in s.wanted(st, want)}

    # late cells
    def roles(s, st, role, opener):
        s.need(opener_in_W=role == "opener" or opener in st["W"], role=st["role"] == role, own_number=role != "opener" or opener == s.i, other_number=role == "opener" or opener != s.i)
        if ("cm" if role == "opener" else "ds") not in st:
            raise Refused("not held")
        st["rest"], st["other"] = [p for p in st["S"] if p not in st["W"]], opener if opener != s.i else [l for l in st["W"] if l != s.i][0]
        st["pair"] = st["W"] if s.uses("masks on W") else [st["other"] if role == "opener" else opener]      # without the rule masks lie between the two roles

    @step("hd", "S", "W", "opener", "ds", "ctx", "msg")
    def late_open(s, hd, S, W, opener, ds, ctx, msg):
        st = s.binds(hd, S, W, ctx, msg, None, None)
        s.roles(st, "opener", opener)
        s.base(lengths=len(ds) == st["K"] and sized(ds, 64))
        st.update(ds=ds, ssid=s.late_ssid(st["mu"], W, opener, st["cm"], st["sw"], ds))
        s.mem[hd, "open"] = st
        s.sent += 48
        return xor(st["sd"], s.gate(st["mu"], st["ssid"], s.i, S, W, [s.ak(s.key(p), p, st["mu"]) for p in st["rest"]]))

    def test(s, st, j, c, ct): return s.accept(c, s.residual(st["W"]), st["y"][j], s.d.H("coin", st["tk"], st["ssid"], j, ct))

    @step("hd", "S", "W", "opener", "cm", "sw", "sd", "ds", "keys", "ctx", "msg")
    def late_hold(s, hd, S, W, opener, cm, sw, sd, ds, keys, ctx, msg):
        st = s.binds(hd, S, W, ctx, msg, None, None)
        s.roles(st, "holder", opener)
        s.base(lengths=sw.shape == (1536 * st["K"],) and 0 <= sw.min() and sw.max() < 1024 and len(ds) == st["K"] and sized(ds + [cm], 64) and len(sd) == 48 and sorted(keys) == st["rest"])
        head, pad = s.g.opened(opener, sd, st["K"])
        s.need(holder_cm=head == cm, own_digests=ds == st["ds"], holder_keys=all(keys[p] == s.ak(s.key(p), p, st["mu"]) for p in st["rest"]))
        st.update(ssid=s.late_ssid(st["mu"], W, opener, cm, sw, ds), picks=s.g.all_picks(st["mu"], sw + st["hi"], [pad]))
        st["flags"] = [bool(p) and s.test(st, j, p[3], p[2]) for j, p in enumerate(st["picks"])]
        s.mem[hd, "hold"] = st
        up = [j for j, b in enumerate(st["flags"]) if b]
        s.sent += 1 + len(up) * (1952 if s.d.form == "late at pass" else 48)
        return {j: s.cells(st, j) if s.d.form == "late at pass" else st["picks"][j][2] for j in up}

    def cells(s, st, j): return st["hi"][1536 * j:1536 * j + 1536], st["salts"][j]

    @step("hd", "want")
    def late_give(s, hd, want):
        st = s.take(hd, "hold")
        up = s.wanted(st, want)
        s.sent += 1952 * len(up) * (s.d.form == "late at call")
        return {j: (s.cells(st, j), s.answer(st, j, st["picks"][j][3], s.late_label(st["ssid"], j, st["picks"][j][2]))) for j in up}

    def joined(s, st, j, x, salt):
        s.base(lengths=x.shape == (1536,) and 0 <= x.min() and x.max() < 1024 and len(salt) == 32)
        s.need(cell_digests=s.digest(st["other"], j, salt, x) == st["ds"][j])
        return s.g.pick(st["mu"], (x + st["hi"][1536 * j:1536 * j + 1536]) % 1024)

    @step("hd", "sd", "got", "most")
    def late_test(s, hd, sd, got, most):
        """The opener's test. got holds cells and salts (first form) or challenges (second form)."""
        st = s.take(hd, "open")
        s.base(lengths=is_set(tuple(got), st["K"]))
        s.need(opener_sd=s.g.opened(s.i, sd, st["K"])[0] == st["cm"])
        if s.d.form == "late at call":
            c = {j: sample_in_ball(PS, ct) for j, ct in got.items()}
            s.need(filter=all(admissible(PS, x) for x in c.values()))
            st.update(tested=got, flags=[j in got and s.test(st, j, c[j], got[j]) for j in range(st["K"])], picks=[j in got for j in range(st["K"])])
            s.mem[hd, "tested"] = st
            s.sent += 1
            return st["flags"]
        s.need(four_wanted=0 <= most <= 4)
        picks = {j: s.joined(st, j, *x) for j, x in got.items()}
        up = [j for j, p in picks.items() if p and s.test(st, j, p[3], p[2])][:most]
        return {j: s.answer(st, j, picks[j][3], s.late_label(st["ssid"], j, picks[j][2])) for j in up}

    @step("hd", "got")
    def late_call(s, hd, got):
        st, out = s.take(hd, "tested"), {}
        for j in s.wanted(st, tuple(got)):
            p, ct = s.joined(st, j, *got[j]), st["tested"][j]
            s.need(same_challenge=bool(p) and p[2] == ct)
            out[j] = s.answer(st, j, sample_in_ball(PS, ct), s.late_label(st["ssid"], j, ct))
        return out


class Desk(Names):
    """A coordinator. It holds public values and the list of named parties. Session, Late and signs() keep the approval keys."""

    def __init__(s, net, g):
        super().__init__(net, "desk")
        s.g, s.named = g, []

    def opens(s, l, sd, cm, K):
        """The test of an opening. A failure names nobody."""
        if s.g.opened(l, sd, K)[0] == cm:
            return True
        if not s.keeps("names nobody"):
            s.named.append(l)

    def finish(s, pick, zs, ctx, msg):
        sig = combine(PS, s.g.a, s.g.t1, pick[1], pick[2], pick[3], (pick[0] + sum(zs)) % Q)
        return sig if sig and stock_verify(PS, s.g.pk, ctx, msg, sig) else None
