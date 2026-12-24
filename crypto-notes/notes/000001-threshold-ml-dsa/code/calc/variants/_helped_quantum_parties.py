"""Parts of helped_quantum_inputs.py: the world, hosts, key generation and batches of helped Gyre on one slot.

Shared values are linear forms, and the lock keys K are numbers. A value with K among its coefficients joins the view once a party that knows these has fallen, or at once in the wide view. A form names the links ("plain" or "named" secrets) and the runs ("plain" or "named"). The count ("kept" or "loose") is a field of each host, apart from the form.
"""
import copy

import _inputs_kit
from _inputs_kit import *

NS, WIDTH = 2, 16      # coefficients of s1; the count wraps at WIDTH
BASE = dict(links="plain", runs="plain")


def weights(xs, at):
    """Lagrange weights of the places xs at the point at."""
    out = []
    for x in xs:
        num = den = 1
        for y in xs:
            if y != x:
                num, den = num * (at - y) % PRIME, den * (x - y) % PRIME
        out.append(num * pow(den, -1, PRIME) % PRIME)
    return out


def through(points, at): return sum(v * w for v, w in zip(points.values(), weights(list(points), at)))
def nums(count, *a): return np.array([int.from_bytes(flow(8, a, i), "little") % PRIME for i in range(count)], object)


def step(*fields):
    """A step of the kit. A refusal inside a key generation or a batch also ends it."""
    def mark(f):
        g = _inputs_kit.step(*fields)(f)

        def run(s, **msg):
            n, was, out = len(s.net.refused), getattr(s, "under_way", False), g(s, **msg)      # the last step is under way until it has passed
            if len(s.net.refused) > n and (was or getattr(s, "under_way", False)):
                s.at = None
            return out
        return run
    return mark


class World(Net):
    def __init__(n, seed=0, drop=(), wide=False):
        Net.__init__(n, seed, drop)
        n.calls, n.places, n.weak, n.short, n.stuck, n.wide, n.lent = [], {}, 0, None, flow(32, "stuck"), wide, []
        n.tell(n.stuck)

    def lend(n, forms, *hosts):
        """The adversary sees these values, whose coefficients hold K or points of K that only these hosts know."""
        n.lent += [(hosts, f) for f in forms if isinstance(f, Lin)]

    def view(n): return n.forms + [f for hosts, f in n.lent if n.wide or any(x.corrupt for x in hosts)]

    def keeps(n, rule):
        n.met.add(rule)
        return rule not in n.drop

    def G(n, who, label, secrets, *public, size=32):
        """One call of the oracle by the code of a host. The value is known once all secret inputs are."""
        out = flow(size, label, secrets, public)
        n.rule(secrets, out)
        n.calls.append((who, label, secrets, public))
        return out

    def S(n, who, label, key, count, *public):
        n.calls.append((who, label, (key,), public))
        return n.stream(key, count, label, *public)

    def is_weak(n, ek): return int.from_bytes(flow(2, "weak", ek), "little") < n.weak * 65536

    def encaps(n, ek, coins):
        ct, ss = Net.encaps(n, ek, coins)
        n.places[ss] = ct
        if n.is_weak(ek):
            n.tell(ss)
        return ct, ss

    def sums(n, target):
        """The number of independent sums on the forms in target that the view fixes."""
        known, view = n.close(), n.view()
        hidden, pivots, new = {v for (k, _, _), v in n.var.items() if k not in known}, {}, 0
        for i, form in enumerate(view + list(target)):
            r = {k: v for k, v in form.c.items() if k in hidden}
            while r:
                lead = max(r)
                if lead not in pivots:
                    inv = pow(r[lead], -1, PRIME)
                    pivots[lead], new = {k: v * inv % PRIME for k, v in r.items()}, new + (i >= len(view))
                    break
                t, p = r[lead], pivots[lead]
                r = {k: v for k in r.keys() | p.keys() for v in [(r.get(k, 0) - t * p.get(k, 0)) % PRIME] if v}
        return len(target) - new


class Host(Party):
    """A machine with its lasting key, its callers' sources and its disk. kind is "machine", "made" (by the adversary), "other" (a key that honest code made for another use)
    or "played" (the adversary acts under the key of a whole machine, with what it knows)."""

    def __init__(s, net, name, kind="machine", own=None, ek=None, count="kept"):
        Party.__init__(s, net, name, kind != "machine")
        s.kind, s.count, s.history, s.bad, s.lie, s.form, s.filed, s.work = kind, count, [], {}, {}, None, [], []
        s.own = own or (s.draw() if s.corrupt or s.keeps("own drawn") or name != 0 else net.stuck)
        s.ek = ek or flow(32, "kem", s.own)
        if not ek:
            net.sks[s.ek] = s.own
        s.guard, s.disk, s.open, s.runs = s.draw(), dict(runs=set(), batches=set(), keys={}, counts={}, names={}, at=0), {}, {}

    def draw(s):
        s.history.append(s.fresh())
        return s.history[-1]

    def seed(s, use):
        """A caller's seed. bad[use] names a faulty source, which an honest host has only where the tables allow it or the rule is dropped."""
        how = s.bad.get(use)
        if not how or not (use == "nonce" and s.count == "kept") and s.keeps(use + " seed fresh"):
            return s.draw()
        if how == "pool":      # a generator whose state lies on the disk
            s.disk["at"] += 1
            return flow(32, "pool", s.guard, s.disk["at"])
        return how if isinstance(how, bytes) else s.net.stuck

    def fall(s):
        s.corrupt = True
        s.net.tell(s.own, *s.history)

    def decaps(s, ct):
        if s.ek in s.net.sks and s.net.sks[s.ek] == s.own:
            return s.net.decaps(s.own, ct)
        ss = s.net.kem.get((s.ek, ct))      # a player with no secret key has only what it knows
        return ss if ss in s.net.close() else s.draw()

    @step("ct")
    def other_design(s, ct):
        """Another design on this machine, which files the secrets of ML-KEM as they are."""
        s.need(own_here_only=False)
        s.filed.append(s.decaps(ct))
        return True

    def seal(s, body): return flow(32, "stored", s.guard, body)

    def store(s, body):
        if body["form"]["runs"] == "plain":
            body["name"] = None
        elif not s.net.keeps("name in string"):
            s.disk["names"][s.filed_name(body)] = body.pop("name")
        s.disk["keys"][body["kid"]] = (body, s.seal(body))

    def filed_name(s, body):
        """Where a name outside the string is filed. Section 12 of specs/gyre-helped.md files records by kid. Under the number alone, the last run fills the place."""
        return (body["kid"], body["me"]) if s.net.keeps("records by kid") else body["me"]

    def load(s, kid):
        body, mac = s.disk["keys"][kid]
        if mac != s.seal(body) or body["kid"] != kid:
            raise Refused("load")
        return dict(body) if "name" in body else dict(body, name=s.disk["names"][s.filed_name(body)])

    @step("kid", "peer", "at", "byte")
    def overwrite(s, kid, peer, at, byte):
        """A writer sets one byte of a pair key at rest and sees whether the next load passes. The byte stays as it was written."""
        s.need(store_shut=False)
        keys = s.disk["keys"][kid][0]["helpers"]
        keys[peer] = keys[peer][:at] + bytes([byte]) + keys[peer][at + 1:]
        return bool(s.load(kid))

    def snapshot(s): return copy.deepcopy(s.disk), {k: (set(x.live), copy.deepcopy(x.att)) for k, x in s.open.items()}, {k: (x, set(x.spent)) for k, x in s.runs.items()}, [x.twin() for x in s.work if x.under_way]

    def clone(s, kid):
        """A copy of a running signer, or None."""
        if s.keeps("one copy"):
            return s.net.refused.append((s.name, "clone", "one copy"))
        twin = copy.copy(s.open[kid])
        twin.live, twin.att, twin.approved = set(twin.live), copy.deepcopy(twin.att), set(twin.approved)
        return twin

    def clone_helper(s, task):
        """A copy of a helper that has passed, or None."""
        if s.keeps("one helper"):
            return s.net.refused.append((s.name, "clone", "one helper"))
        return s.runs[task].twin()

    def restart(s, old=None):
        """All processes end. The adversary may offer an old disk, with what a careless host wrote there from memory."""
        s.open, s.runs, s.back, s.work = {}, {}, {}, []
        if old:
            disk, signers, runs, work = old
            s.work = [x for x in work if not s.keeps("no batch under way" if isinstance(x, Batch) else "no run under way")]
            for part, rule in (("counts", "count stays"), ("runs", "run tasks stay"), ("batches", "batch tasks stay")):
                if part == "counts" and s.count == "loose" or not s.keeps(rule):
                    s.disk[part] = copy.deepcopy(disk[part])
            s.disk["at"] = disk["at"]
            s.back = {k: (set() if s.keeps("no live nonce") else live, {} if s.keeps("no attempt") else att) for k, (live, att) in signers.items()}
            for k, (x, spent) in ({} if s.keeps("no batch") else runs).items():
                s.runs[k], x.spent = x, set(spent)


class Role(Party):
    def __init__(s, host, role):
        Party.__init__(s, host.net, (role, host.name))
        s.host, s.at = host, 0

    corrupt = property(lambda s: s.host.corrupt, lambda s, x: None)

    def form(s, ok):
        if not ok:
            raise Refused("form")

    def turn(s, i):
        if s.at != i:
            raise Refused("order")
        s.at = i + 1

    def twin(s): return copy.copy(s)

    def named(s, label, rule=None, field=None, told=None):
        """With named runs the run's name stands beside the field of the base, under each label by a rule of its own. Corrupt parties keep the format of the build."""
        base = () if rule is None else (field,)
        if s.rec["form"]["runs"] == "plain":
            return base
        name = s.rec["name"] if told is None or s.keeps("name formed") else told
        return (base if rule is None or s.net.keeps(rule) else ()) + ((name,) if s.net.keeps("name in " + label) else ())


class Batch(Role):
    """A helper in one batch. draws random sharings stay as outputs. products lists this helper's points of the products, one for each kept show."""

    def __init__(s, host, rec, keys, kid, task, seed, draws, products=()):
        Role.__init__(s, host, "helper")
        s.rec, s.keys, s.kid, s.task, s.seed, s.draws, s.products = rec, keys, kid, task, seed, draws, list(products)
        s.M, s.h, s.me, s.spent = rec["M"], rec["h"], rec["me"], set()
        host.work.append(s)

    under_way = property(lambda s: s.at is not None and s.at < 5)

    def twin(s):
        x = copy.copy(s)
        x.spent = set(s.spent)
        return x

    def line(s, i, j, use, count): return s.net.S(s.host, "deal", s.keys[i + j - s.me], count, i, j, use, *s.named("deal", "rid kept", s.rid))
    def follow(s, i): return [(i + u) % s.M for u in range(1, s.h + 2)]
    def mac(s, i, j): return s.net.G(s.host, "echo", (s.keys[i + j - s.me],), i, j, s.rid, s.dg, *s.named("echo"))

    @step("task")
    def nonce(s, task):
        s.turn(0), s.form(task == s.task)
        s.mine = s.net.G(s.host, "nonce", (s.keys[s.me], s.seed), s.me, task, *s.named("nonce"), size=64)
        return s.mine

    @step("nonces")
    def deal(s, nonces):
        s.turn(1), s.form(len(nonces) == s.M and nonces[s.me] == s.mine)
        s.rid = s.dg = H("batch", s.kid, s.task, nonces)
        s.nr, s.nc = (-(-x // (s.M - s.h)) for x in (s.draws + len(s.products), len(s.products)))
        drawn = {j + 1: s.line(s.me, j, 0, s.nr) for j in s.follow(s.me)}
        s.own = through(drawn, s.me + 1)
        return {j: through(drawn, j + 1) + s.line(s.me, j, 2, s.nr) for j in range(s.M) if j != s.me and j + 1 not in drawn}

    @step("dealt")
    def show(s, dealt):
        s.turn(2)
        peers = [i for i in range(s.M) if i != s.me]
        s.form(set(dealt) == {i for i in peers if s.me not in s.follow(i)} and all(len(x) == s.nr for x in dealt.values()))
        r = {i: s.own if i == s.me else dealt[i] - s.line(i, s.me, 2, s.nr) if i in dealt else s.line(i, s.me, 0, s.nr) for i in range(s.M)}
        w = weights(range(1, s.M + 1), 0)
        z = {i: s.line(i, s.me, 1, s.nc) for i in peers}
        z[s.me] = sum(s.line(s.me, j, 1, s.nc) * w[j] for j in peers) * -pow(w[s.me], -1, PRIME)
        r, z = (np.concatenate([sum(x[i] * pow(i + 1, o, PRIME) for i in x) for o in range(s.M - s.h)]) for x in (r, z))
        s.out, s.mask = r[:s.draws], r[s.draws:s.draws + len(s.products)]
        return np.array([p - a - b for p, a, b in zip(s.products, z, s.mask)], object)

    @step("lanes")
    def echo(s, lanes):
        s.turn(3), s.form(len(lanes) == len(s.products))
        s.kept, s.dg = s.mask + lanes, H("common", s.dg, lanes)
        return {j: s.mac(s.me, j) for j in range(s.M) if j != s.me}

    @step("macs")
    def passes(s, macs):
        s.turn(4), s.form(all(macs.get(j) == s.mac(j, s.me) for j in range(s.M) if j != s.me))
        return True

    @step("groups", "S", "nonces", "senders")
    def hand(s, groups, S, nonces, senders):
        if s.at != 5 or not rules(s.rec, groups, S, nonces, senders) or s.me not in senders or max(groups) >= s.draws // EACH or s.spent & set(groups):
            raise Refused("request")
        s.spent |= set(groups)
        lab, rows = H("label", s.kid, s.rid, groups, S, nonces, senders), {}
        for g in groups:
            v = s.out[g * EACH:(g + 1) * EACH]
            v = np.concatenate([v, [(s.rec["points"][i] * v[:NS + 1]).sum() for i in S]])
            rows[g] = v - sum(s.net.S(s.host, "hand-off", s.rec["holders"][j], len(v), s.me, j, g, *s.named("hand-off", "label kept", lab)) for j in S)
        return dict(rows=rows, macs={j: s.net.G(s.host, "mac", (s.rec["holders"][j],), s.me, j, lab, *s.named("mac")) for j in S})


EACH = 2 * NS + 1      # an attempt holds E, xi and m


def rules(rec, groups, S, nonces, senders):
    M, h = rec["M"], rec["h"]
    return (len(groups) and rising(groups) and groups[0] >= 0 and rising(S) and len(S) == len(nonces) == rec["T"] and set(S) <= set(range(rec["N"]))
            and rising(senders) and set(senders) <= set(range(M)) and len(senders) > 2 * h and 2 * len(senders) > M + h)
