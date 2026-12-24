"""Glaze with a count for each signer set, on messages: tests of Tables A and B of proofs/glaze-set-counts.md, moves against them, and the moves of its limits.

Run: python3 set_counts_inputs.py   (about three minutes)
1. At 3 of 6 and 4 of 7, a lying coordinator, the network, T - 1 cheaters, a false dealer and crashes play against the tests. Each play must fail under all rules
and work with the rule of its row dropped. Values are linear forms, a pool has 32 attempts and U is 600. The application approves each description, set, size and message that
a play names, unless the play is on approvals. 2. At 17 of 25, the same steps sign for stock verifiers, on a dealt key and on keys of runs. 3. At 17 of 25, 16 cheaters read the
key from two responses on sets that are one short or hold the honest party twice, and sign with it. Some plays also test the late key check of ideas/test-hidden/glaze-pooled-keys.md.
_set_counts_parties.py names the ideal parts.
"""
import hashlib

from _set_counts_parties import *
from _set_counts_parties import _mldsa, _steer

EARLY, LATE, NARROW, LESS, ALL, ALL_LATE, BETWEEN, SECOND, FIRST, FIRST2, LASTING = range(1, 12)      # rows, from the first number of a size


class Group:
    """The application, the network and the coordinator. They hold no secret but those of cheaters."""

    def __init__(g, net, size, C, rows, how="deal", sets=(), numbers=None, one_disk=(), builds={}, like=None, stop=False, skip=None):
        (g.T, g.N, g.at), g.net, g.C, g.size = size, net, set(C), size
        g.rows, g.good, g.count = tuple(g.at + r for r in rows), [i for i in range(g.N) if i not in C], 0
        disks = {i: Disk(net.rng.bytes(32)) for i in range(g.N)}
        disks.update({i: disks[one_disk[0]] for i in one_disk})
        g.p = {i: Host(net, like.p[i].disk if like else disks[i], net.rng.bytes(32), i in C, builds.get(i, TABLE)) for i in range(g.N)}
        g.d = dict(rows=g.rows, sets=tuple(sets), cd=TABLE.digest(g.rows), keys=tuple(p.vk for p in g.p.values())) | (dict(numbers=numbers) if numbers else {})
        g.row, g.kind, g.cert, g.alive = {}, "other" if like else "protected", None, False
        if not like:
            net.good, net.first, net.cls, net.sets = set(g.good), g.rows[0], TABLE.classes[TABLE.rows[g.rows[0]]["cls"]], sets_of(g.d, TABLE)
        try:
            g.dealer, g.liar = Dealer(net, g.d, kind=g.kind) if how == "deal" else None, net.keys("sig", net.rng.bytes(32))
        except Refused as e:
            net.refused.append(("dealer", "deal", e.args[0]))
            return
        [p.approve(g.d, how, g.liar[1], *([g.dealer.vk] if g.dealer else [])) for p in g.p.values()]
        if g.dealer:
            g.named(g.dealer.rec)
        if not stop:
            g.alive = (g.reserve(), g.hand(), g.load())[2] if g.dealer else g.run(skip)

    def named(g, rec):
        g.rec, g.kid = rec, H("id", rec)
        if g.kind == "protected":
            g.net.main = rec["salt"]

    def reserve(g, who=None, dealer=None):
        for i in range(g.N) if who is None else who:
            if m := g.p[i].reserve(**(dealer or g.dealer).reserve()):
                (dealer or g.dealer).confirm(**m)

    def hand(g, who=None, dealer=None):
        out = (dealer or g.dealer).out or (dealer or g.dealer).hand()
        return [g.p[i].take(**m) for (i, _), m in out.items() if who is None or i in who]

    def false(g, digest=None, **other):
        """A listed dealer that cheats, with the public record of the true deal."""
        x = Dealer(g.net, g.d, g.liar[0], corrupt=True, kind="other", record=g.rec | dict(lst=ZERO) | other)
        x.digest = digest or x.digest
        return x

    def run(g, skip=None):
        if not all([p.start(did=H(g.d), **({} if skip is None else dict(skip=skip))) for p in g.p.values()]):
            return False
        rec, bodies = made(g.net, g.d, g.net.rng.bytes(32), g.kind, all(g.p[i].run["skip"] for i in g.good))
        g.named(rec | dict(lst=H(rec)))
        [p.run.update(rec=g.rec, body=bodies[i]) for i, p in g.p.items()]
        g.kept = {i: copy.deepcopy(p.run) for i, p in g.p.items()}
        g.cert = [p.finish(rec=g.rec) for p in g.p.values()]
        return g.load()

    def load(g): return all([p.rec or p.load(kid=g.kid, cert=g.cert) for p in g.p.values()])

    def again(g, i, disk=None, end=True):
        """A new process of party i, after a restart, on another disk or beside the first."""
        old = g.p[i]
        if end:
            old.end()
        g.p[i] = Host(g.net, disk or old.disk, old.seed, old.corrupt, old.table)
        g.p[i].load(kid=g.kid, cert=g.cert)
        return old

    def swap(g, i, disk):
        """The key on the disk of party i is dropped, if there is one, and the sound copy comes. Then a new process starts."""
        p = g.p[i]
        p.rec or p.load(kid=g.kid, cert=g.cert), p.drop(), p.bring(files=disk.copy("store", "g").files), g.again(i)

    def true(g, i):
        """Party i holds its true entry."""
        x = g.p[i].disk.files.get(("store", g.kid, i))
        return bool(x) and all(g.p[j].disk.files["store", g.kid, j]["body"]["pair"][i] == k for j, k in x["body"]["pair"].items() if ("store", g.kid, j) in g.p[j].disk.files and j in g.good)

    def each(g, S, name, **m):
        out = {i: getattr(g.p[i], name)(**m) for i in dict.fromkeys(S)}
        return None if any(v is None for v in out.values()) else [out[i] for i in S]

    def listed(g, S, count, row, file=b"file", size=None, approve=True, **more):
        """Request, engine and step 2 up to the list. Gives the identifier and the list."""
        row += g.at
        sn = g.alive and g.each(S, "install", row=row, file=file)
        if sn and approve:
            [g.p[i].ok.add((S, count, sn[0])) for i in S]
        if sn and g.each(S, "keys", row=row, set=S, **(dict(size=size) if size else {})) and g.each(S, "request", set=S, count=count, sn=sn[0], **more):
            pid = g.net.engine([g.p[i] for i in dict.fromkeys(S)])
            g.row[pid] = row
            return pid and (pid, g.each(S, "pool1", pid=pid, set=S, count=count))

    def opened(g, S, pid, entries):
        secrets = g.each(S, "pool2", pid=pid, entries=entries)
        return secrets and g.each(S, "pool3", pid=pid, secrets=secrets) and g.each(S, "ready", pid=pid) and pid

    def pool(g, S, count, row, **more):
        x = g.listed(S, count, row, **more)
        return x and x[1] and g.opened(S, *x)

    def offer(g, S, pid, b, approve=True):
        g.count += 1
        msg, out = b"%d" % g.count, g.each(S, "commit", pid=pid, b=b)
        if approve:
            [g.p[i].ok.add((S, msg)) for i in S]
        return out and dict(pid=pid, b=b, msg=msg, cms=[x[0] for x in out], sums=sum(x[1] for x in out) % 2048)

    def scored(g, S, pid, b, **more):
        """Commit, Reveal and Score. Gives what the coordinator then knows."""
        m = pid and g.offer(S, pid, b)
        seeds = m and g.each(S, "reveal", **m, **more)
        o = seeds and g.each(S, "score", pid=pid, b=b, seeds=seeds)
        if o:
            row, alg = TABLE.rows[g.row[pid]], g.net.alg
            x = (m["sums"] - sum(g.p[S[0]].pad(pid, l, b, y, m["sums"].shape) for l, y in zip(S, seeds))) % 2048
            picks = [alg.steer(g.rec, len(S), alg.digest(g.rec, m["msg"]), w) for w in x]
            o = list(zip(*o))
            return dict(pid=pid, b=b, msg=m["msg"], row=row, picks=picks, o=o, good=[k for k, v in enumerate(o) if picks[k] and row["level"] <= sum(v) % P < row["level"] + row["window"]])

    def proved(g, S, pid, b, **more):
        x = g.scored(S, pid, b, **more)
        if x and x["good"]:
            k = x["good"][0]
            r = g.each(S, "prove", pid=pid, b=b, k=k, scores=x["o"][k])
            return r and x | dict(k=k, pick=x["picks"][k], replies=r)

    def answered(g, S, x, who=None, **more):
        return [g.p[i].answer(pid=x["pid"], b=x["b"], replies=[r for l, r in zip(S, x["replies"]) if l != i], **more) for i in dict.fromkeys(who or S)]

    def sign(g, S, pid, b, **more):
        """One block. Gives None if no attempt passes, False at a refusal, and else the message and what Combine gives."""
        x = g.proved(S, pid, b)
        if not x:
            return None
        z = g.answered(S, x, **more)
        return all(v is not None for v in z) and (x["msg"], g.net.alg.combine(g.net, g.rec, x["msg"], x["pick"], z, (pid, b * x["row"]["K"] + x["k"])))

    def use(g, S, count, row, answer={}, **more):
        pid = g.pool(S, count, row, **more)
        return [g.sign(S, pid, b, **answer) for b in range(count)] if pid else []

    def lone(g, h=None): return tuple(sorted(g.C | {g.good[0] if h is None else h}))


def crashing(net, p, point, f):
    """Runs f and ends the process p at this point of a step. Gives what f gives, or None after a crash."""
    def stop(): raise Crash
    net.hook, net.sent = (p, point, stop), None
    try:
        return f()
    except Crash:
        pass
    finally:
        net.hook = None


def nested(net, p, point, outer, inner):
    """Runs inner in the middle of outer, and again after it if it was refused."""
    got = []
    net.hook = p, point, lambda: got.append(inner())
    outer()
    if net.hook or got[0] is None:
        net.hook = None
        inner()


def twice(g, row, h=None):
    """One pool of the set with one honest signer. Two calls around a new life of the marks break Lemma 3 (a)."""
    g.use(g.lone(h), 1, row)
    return bool(g.net.bad & {"pools", "lists"})


def mixed(net, size, C, how):
    """A list with rows of two classes. For a size that is not served the request names the weights of T."""
    g = Group(net, size, C, dict(narrow=(EARLY, NARROW), level=(LATE, SECOND), size=(EARLY, BETWEEN))[how], "run")
    if how == "level":
        [g.pool(g.lone(), 16, SECOND) for _ in range(2)]
    else:
        g.use(g.lone() if how == "narrow" else tuple(sorted(g.good + sorted(g.C)[:g.T + 1 - len(g.good)])), 16, g.rows[1] - g.at, size=g.T)
    return dict(narrow="sum", level="lists", size="uncounted")[how] in net.bad


def numbers(net, size, C, how):
    """More pools for a set, from the description or from another build at one honest party."""
    h = min(set(range(size[1])) - set(C))
    g = Group(net, size, C, (LATE,), **(dict(numbers=dict(pools=9)) if how == "named" else dict(builds={h: Table(pools=9)})))
    g.alive = True
    return g.p[h].rec and twice(g, LATE) | twice(g, LATE)


def reborn(net, size, C, how, lose=()):
    """A copy of one run is led through its last round again, or a dealer repeats its bytes."""
    g = Group(net, size, C, (LATE,), how)
    h = g.good[0]
    twice(g, LATE)
    if lose == "drop" or how == "deal":
        g.p[h].drop()
    f = g.p[h].disk.files
    for k in [k for k in f if k[0] in lose or k[0] == "half"]:
        del f[k]
    g.again(h)
    if how == "deal":
        x = Dealer(net, g.d, g.dealer.sk, g.dealer.key, kind="other")
        x.bodies = {h: net.sealed[g.dealer.out[h, g.dealer.halves[h][0]]["ct"]][1]["body"]}
        g.reserve([h], x), g.hand([h], x)
    else:
        g.p[h].run = g.kept[h]
        g.p[h].finish(rec=g.rec)
    g.again(h)
    return twice(g, LATE)


def beside(net, size, C, how, way):
    """A second key on the same disks, or two honest parties on one disk. True if an honest party gets no key."""
    good = sorted(set(range(size[1])) - set(C))
    g = Group(net, size, C, (LATE,), way, one_disk=good[:2] if how == "party" else ())
    return not (g if how == "party" else Group(net, size, C, (LATE,), way, like=g)).alive


def read(net, size, C, how):
    """The network confirms for an honest party, with a half of its own."""
    g = Group(net, size, C, (LATE,), stop=True)
    (sk, pk), (x, vk), h, d = net.pair("kem"), net.pair("sig"), g.good[0], g.dealer
    net.tell(sk)
    d.confirm(i=h, half=pk, sig=net.sign(x, *d.said(H(g.d), d.vk, d.digest, h, pk)), **(dict(vk=vk) if how == "key" else {}))
    g.reserve(), g.hand()
    return net.shows() == 2


def barred(net, size, C, how):
    """Moves around the reservation. True if the honest party lacks its entry once all true messages have come."""
    g = Group(net, size, C, (LATE,), stop=True)
    h, c, d = g.good[0], min(C), g.dealer
    p, x = g.p[h], g.false()
    if how in ("old", "other list"):      # a confirmation for an earlier deal of this dealer
        old = Dealer(net, g.d if how == "old" else g.d | dict(sets=(g.lone(),)), d.sk, kind="other")
        p.approve(old.d, "deal")
        d.confirm(**p.reserve(**old.reserve()))
    if how == "copied":      # another listed dealer reserves the same digest
        d.confirm(**p.reserve(**x.reserve(d.digest)))
    if how == "early":      # it reserves first, under a digest that fits no key
        x = g.false(ZERO)
        g.reserve([h], x)
    if how == "crash":
        crashing(net, p, "half", lambda: p.reserve(**d.reserve()))
        d.confirm(**net.sent), g.again(h)
    if how in ("own half", "place"):      # a cheater signs the half of h as its own, or the confirmation of h goes to another place
        m = p.reserve(**d.reserve())
        d.confirm(**(dict(i=c, half=m["half"], sig=net.sign(g.p[c].sk, *d.said(H(g.d), d.vk, d.digest, c, m["half"]))) if how == "own half" else m | dict(i=g.good[1])))
    if how == "bent":      # the network changes did in the reservation
        p.approve(other := g.d | dict(sets=(g.lone(),)), "deal")
        p.reserve(dealer=d.vk, did=H(other), digest=d.digest, tag=ZERO)
    if how == "draws":      # two processes take the reservation at once, and the confirmation of the second comes first
        b = Host(net, p.disk, p.seed)
        nested(net, p, "draw", lambda: p.reserve(**d.reserve()), lambda: (m := b.reserve(**d.reserve())) and d.confirm(**m))
    g.reserve()
    out = d.hand()
    if how == "repeat":
        g.p[h].reserve(**d.reserve())
    if how == "own half":
        p.take(**out[c, m["half"]])
    if how == "network":
        p.take(dealer=d.vk, ct=net.seal(d.halves[h][0], ZERO, dict(rec=g.rec, i=h, body=x.bodies[h])), tag=ZERO)
    if how == "other link":
        p.take(**x.link(ct=net.seal(d.halves[h][0], ZERO, dict(rec=g.rec, i=h, body=x.bodies[h]))))
    if how == "late":
        g.reserve([h], x)
    if how in ("early", "late"):
        g.hand([h], x)
    if how == "torn":
        crashing(net, p, "birth", lambda: g.hand([h]))
        g.again(h)
    g.hand()
    return not all(g.true(i) for i in g.good)


def held(net, size, C, how):
    """The host holds the key of a run, and no process has loaded it. A false deal copies its public key, toward a seed for deals on this disk or toward the seed of the run.
    Outside the model: a copy of a dealt key has come with no g, and a false deal copies the record."""
    g = Group(net, size, C, (LATE,), "deal" if how == "copy" else "run")
    if how == "copy":
        h, x = g.good[0], g.false()
        g.again(h, g.p[h].disk.copy("desc", "dealers", "store")), g.p[h].end(), g.reserve([h], x)
        return any(g.hand([h], x))
    o, h = Group(net, size, C, (LATE,), like=g, stop=True) if how == "disk" else g, g.good[0]
    x = Dealer(net, o.d, o.liar[0], corrupt=True, kind="other", record=dict(pk=g.rec["pk"]))
    g.p[h].end(), o.reserve([h], x)
    return any(o.hand([h], x))


def freed(net, size, C, how):
    """One process drops a key while another lives on or loads, or while another party of the host keeps its string. Or nobody drops it, and the false record differs beside the public key.
    True if a false deal under g is taken beside the true share."""
    good = sorted(set(range(size[1])) - set(C))
    g = Group(net, size, C, (LATE,), "run" if how in ("run", "party", "names") else "deal", one_disk=good[:2] if how in ("party", "names") else ())
    h, o = g.good[0], g
    if g.dealer:      # a copy on a new disk
        g.again(h, g.p[h].disk.copy("desc", "dealers", "store", "g"))
        x = g.false(**dict(salt=H("other")) if how == "record" else {})
    else:
        o = Group(net, size, C, (LATE,), like=g, stop=True)
        x = Dealer(net, o.d, o.liar[0], corrupt=True, kind="other", record=dict(pk=g.rec["pk"]))
    p, took = Host(net, g.p[h].disk, g.p[h].seed), []
    o.reserve([h], x)
    move = lambda: (how == "record" or g.p[h].drop(), took.extend(o.hand([h], x)))[0]
    if how == "names":      # one process has loaded both parties and drops the second
        q = Host(net, p.disk, g.p[good[1]].seed)
        q.process = p.process
        g.p[good[1]].end(), p.load(kid=g.kid, cert=g.cert), q.load(kid=g.kid, cert=g.cert), q.drop(), move()
    elif how == "load":
        nested(net, p, "read", lambda: p.load(kid=g.kid, cert=g.cert), move)
    else:
        p.load(kid=g.kid, cert=g.cert) if how != "party" else g.p[good[1]].end()
        move()
    return any(took) and (how == "party" or p.rec)


class Closed(set):
    """Approvals to which the caller adds no more."""
    def add(s, x): pass


def lives(net, size, C, deal=True):
    """One process holds a copy on a new disk and drops it, and a false deal is then taken, or none comes. True if the process signs on with the true share, on approvals from before the drop."""
    g = Group(net, size, C, (LATE, ALL_LATE))
    h, S, row = g.good[0], tuple(range(g.N)), g.at + ALL_LATE
    g.again(h, g.p[h].disk.copy("desc", "dealers", "store", "g"))
    p, x = g.p[h], g.false()
    share = p.body["share"] * weight(S, h, PRIME)
    p.keys(row=row, set=S), p.ok.update([(S, 6, (row, H(b"file")))] + [(S, b"%d" % k) for k in range(1, 7)]), g.reserve([h], x), p.drop()
    took = not deal or any(g.hand([h], x))
    p.keys, p.ok = (lambda **m: True), Closed(p.ok)      # nobody asks for Keys again
    out = g.use(S, 6, ALL_LATE)
    return took and any(y and y[1] for y in out) and any(all(y["tested"]["share"] == share) for y in p.pools.values())


def planted(net, size, C, how, row=LATE):
    """On a new disk a false deal under the public record writes marks at zero. Then a sound copy of the store comes, after the drop of the false key or beside it."""
    g = Group(net, size, C, (row,))
    h = g.good[0]
    g.use(g.lone(), 16, row)
    old, x = g.again(h, g.p[h].disk.copy("desc", "dealers")), g.false(**{how: H("other")} if how in ("lst", "did") else {})
    g.reserve([h], x), g.hand([h], x)
    kid = H("id", x.rec)
    drop = lambda: (g.p[h].load(kid=kid, cert=[net.sign(q.sk, "certify", kid, l) if l in g.C else ZERO for l, q in g.p.items()]), g.p[h].drop())
    if how == "left":      # two processes load the false key, one drops it and the other ends
        b = Host(net, g.p[h].disk, g.p[h].seed)
        b.load(kid=kid, cert=None), drop(), b.end()
    if how in ("lst", "did"):      # the false record names a run, whose certificate the cheaters cannot form, or a description that the host lacks. So Load refuses, and no process can drop the key
        drop()
    if how in ("left", "lst", "did"):      # the copy is refused, and again after a new process has tried to load and drop the false key
        return not g.p[h].bring(files=old.disk.copy("store", "g").files) and (g.again(h), drop(), not g.p[h].bring(files=old.disk.copy("store", "g").files))[2]
    if how == "over":
        return g.p[h].bring(files=old.disk.copy("store", "g").files)
    g.swap(h, old.disk)
    g.use(g.lone(), 16, row)
    return net.bad & {"pools", "lists"}


def swapped(net, size, C, row, how):
    """A process lives on while another one drops the string on its new disk, and a false string yields to the sound copy or the copy to a false one. Or the drop and the taking come inside Keys.
    Outside the model: its marks are rolled back under it, with their tag. True if the true share serves a second pool."""
    g = Group(net, size, C, (row,))
    h, S = g.good[0], g.lone()
    share, early = g.p[h].body["share"] * weight(S, h, PRIME), g.p[h].disk.copy("marks").files
    g.use(S, 16, row)
    if how == "under":
        g.p[h].disk.files.update(early), g.use(S, 16, row)
        return net.bad & {"pools", "lists"}
    old, x = g.again(h, g.p[h].disk.copy("desc", "dealers", *["store", "g"] * (how != "false first"))), g.false()
    p = g.p[h]
    b = Host(net, p.disk, p.seed)
    keys = lambda: p.keys(row=g.at + row, set=S)
    g.reserve([h], x)
    if how == "true first":
        keys(), b.load(kid=g.kid, cert=None), b.drop()
    if how == "drop and a taking inside":
        nested(net, p, "check", keys, lambda: p.drop() and g.hand([h], x)[0])
    if how == "taking inside":
        nested(net, p, "check", keys, lambda: (b.load(kid=g.kid, cert=None), b.drop(), g.hand([h], x)[0])[2])
    if how != "false first":
        p.keys = lambda **m: True      # nobody asks for Keys again
    g.hand([h], x), p.load(kid=g.kid, cert=None)
    if how == "false first":
        b.load(kid=g.kid, cert=None), b.drop(), b.bring(files=old.disk.copy("store", "g").files)
    g.use(S, 16, row)
    return any(all(y["tested"]["share"] == share) for y in p.pools.values()) and net.bad & {"pools", "lists"}


def second(net, size, C, row, how):
    """A process loads a second key beside the first, once a set is spent or between two pools that were made side by side. True if the true share serves both pools."""
    g = Group(net, size, C, (row,))
    h, S = g.good[0], g.lone()
    p, x = g.p[h], Dealer(net, g.d, g.liar[0], corrupt=True, kind="other")
    share = p.body["share"] * weight(S, h, PRIME)
    g.reserve([h], x), g.hand([h], x)
    if how == "side":
        a, b = (g.offer(S, g.pool(S, 1, row), 0) for _ in range(2))
        p.reveal(**a), p.load(kid=H("id", x.rec), cert=None), p.reveal(**b)
    else:
        g.use(S, 16, row), p.load(kid=H("id", x.rec), cert=None), g.use(S, 16, row)
    return all(all(y["tested"]["share"] == share) for y in p.pools.values()) and net.bad & {"pools", "lists"}


def dropped(net, size, C, how):
    """A process drops its key, the sound copy comes back, and another process starts beside it. Outside the model: the holder of the lock forks."""
    g = Group(net, size, C, (LATE,))
    h = g.good[0]
    a = g.p[h]
    if how == "fork":
        g.p[h] = b = copy.copy(a)
        b.ok, b.tested, b.names, b.coins, b.pools, b.marks = set(), {}, set(), {}, {}, dict(a.marks)
    else:
        kept = a.disk.copy("store", "g").files
        a.drop(), a.bring(files=kept), g.again(h, end=False)
    twice(g, LATE)
    g.p[h] = a
    return twice(g, LATE)


def racing(net, size, C, how):
    """Two processes import at once, or one starts while the holder of the lock marks a set and ends."""
    g = Group(net, size, C, (LATE,), stop=how == "import")
    h = g.good[0]
    a = g.p[h]
    b = Host(net, a.disk, a.seed)
    if how == "start":
        nested(net, b, "start", lambda: b.load(kid=g.kid, cert=g.cert), lambda: (twice(g, LATE), a.end()))
        g.p[h] = b
        return twice(g, LATE)
    g.reserve(), g.hand(set(range(g.N)) - {h})
    m = g.dealer.out[h, g.dealer.halves[h][0]]

    def inner():
        g.p[h], took = b, b.take(**m)
        g.alive = g.load()
        twice(g, LATE), b.end()
        return took
    nested(net, a, "birth", lambda: a.take(**m), inner)
    g.again(h)
    return twice(g, LATE)


def moved(net, size, C, how):
    """A second disk: a spare with the lasting seed, a copy of what is left of the reservation, or a copy of the store with no marks."""
    g = Group(net, size, C, (LATE,), stop=True)
    h, d = g.good[0], g.dealer
    spare = Host(net, g.p[h].disk.copy("desc", "dealers"), g.p[h].seed)
    if how == "repeat":      # outside the model: the source repeats the bytes of the reservation
        spare.fresh = g.p[h].fresh = lambda: ZERO
    g.reserve()
    g.p[h].__dict__.pop("fresh", None)
    if how == "before":      # outside the model: the key for one use is copied before the import
        spare = Host(net, g.p[h].disk.copy("desc", "dealers", "half"), g.p[h].seed)
    if how == "spare":
        d.confirm(**spare.reserve(**d.reserve()))
    g.hand()
    g.alive = g.load()
    twice(g, LATE)
    if how in ("seed", "repeat"):
        spare.reserve(**d.reserve())
    if how in ("copy", "load"):
        spare = Host(net, g.p[h].disk.copy("desc", "dealers", "half", *["store", "g"] * (how == "load")), g.p[h].seed)
    if how != "load":
        [spare.take(**m) for (i, _), m in d.out.items() if i == h]
    g.again(h, spare.disk)
    return twice(g, LATE)


def torn(net, size, C):
    g = Group(net, size, C, (LATE,))
    twice(g, LATE)
    g.p[g.good[0]].disk.files["marks", g.p[g.good[0]].at]["n"].clear()
    g.again(g.good[0])
    return twice(g, LATE)


def rolled(net, size, C):
    """Outside the model: the marks are set back, with their tag, and a new process starts."""
    g = Group(net, size, C, (LATE,))
    disk = g.p[g.good[0]].disk
    early = disk.copy("marks").files
    twice(g, LATE), disk.files.update(early), g.again(g.good[0])
    return twice(g, LATE)


def wasted(net, size, C, how):
    """Limit 2, under all rules. True if the set has made no signature and gets no further pool."""
    row = LATE if how == "message" else EARLY
    g = Group(net, size, C, (row,))
    h, S = g.good[0], tuple(sorted(g.good[:g.T - 1] + [min(C) if how == "silent" else g.good[g.T - 1]]))
    if how == "silent":      # a cheater does not open its secret
        pid, entries = g.listed(S, 16, row)
        [g.p[i].pool2(pid=pid, entries=entries) for i in S if i not in g.C]
    else:
        pid = g.pool(S, 16, row)
    if how == "message":      # one member approves one message
        m = g.offer(S, pid, 0, False)
        g.p[h].ok.add((S, m["msg"])), g.p[h].reveal(**m)
    if how == "restart":
        g.again(h)
    return not g.pool(S, 1, row) and not net.out and {r for *_, r in net.refused} == {"unspent"} and (how != "restart" or not g.p[h].pools)


def two(net, size, C, how):
    """Two processes on one disk. The second starts at once, or after a write of the first."""
    g = Group(net, size, C, (LATE,))
    h = g.good[0]
    if how == "write":
        g.use(tuple(sorted(g.good[:2] + sorted(C)[1:])), 1, LATE)
    first = g.again(h, end=False)
    twice(g, LATE)
    g.p[h] = first
    return twice(g, LATE)


def sets(net, size, C, how):
    """A set in another order, with a cheater or the honest party twice, one short or one over, where the request names the weights of T. Or a large set on the row of T."""
    g, c = Group(net, size, C, (EARLY, ALL) if how == "large" else (LATE,)), sorted(C)
    h = g.good[0]
    if how == "large":
        [g.pool(tuple(range(g.N)), 16, EARLY) for _ in range(2)]
        return "lists" in net.bad
    if how == "order":
        twice(g, LATE)
    g.use(dict(order=g.lone()[::-1], twice=(h, *c[1:], c[-1]), own=tuple(sorted([h, h] + c[1:])), short=tuple(sorted([h] + c[1:])), over=tuple(sorted(g.good + c[:g.T + 1 - len(g.good)])))[how], 6, LATE, size=g.T)
    return dict(order="pools" in net.bad, over="uncounted" in net.bad, twice=net.shows() or net.bad & {"pools", "uncounted"}).get(how, net.shows() == 2)


def asked(net, size, C, how):
    """The request names the weights, the kind of set, the form, the size of the pool, another file or another row."""
    g = Group(net, size, C, (EARLY, ALL, SECOND))
    S = g.lone()
    if how == "weights":
        g.use(tuple(range(g.N)), 6, ALL, size=g.T)
    for n in range(2 * (how != "weights")):
        g.pool(S, 32 if how == "size" else 16, SECOND if how == "row" and n else EARLY, **dict(kind=dict(large=True), form=dict(form="late"), file=dict(file=bytes(n))).get(how, {}))
    return ("uncounted" if how == "weights" else "lists") in net.bad


def marks(net, size, C, row, how):
    """Two pools of one set that are made side by side, a crash between reply and write, or two steps at once."""
    g = Group(net, size, C, (row,))
    S, p = g.lone(), g.p[g.good[0]]
    if how == "crash":
        for _ in range(2):
            crashing(net, g.p[p.i], "mark", lambda: g.use(S, 16 if row == EARLY else 1, row))
            g.again(p.i)
    elif row == EARLY:
        a, b = ([dict(pid=x[0], entries=x[1]) for x in [g.listed(S, 16, row)]][0] for _ in range(2))
        nested(net, p, "mark" if how == "race" else None, lambda: p.pool2(**a), lambda: p.pool2(**b))
    else:
        a, b = (g.offer(S, g.pool(S, 1, row), 0) for _ in range(2))
        nested(net, p, "mark" if how == "race" else None, lambda: p.reveal(**a), lambda: p.reveal(**b))
    return ("lists" if row == EARLY else "pools") in net.bad


def spent(net, size, C, how):
    """A Reveal with no approval, or an honest run of several blocks."""
    g = Group(net, size, C, (LATE,))
    S = g.lone()
    if how == "pool":
        g = Group(net, size, C, (EARLY,))
        g.pool(g.lone(), 1, EARLY, approve=False)
        return g.p[g.good[0]].marks
    if how == "blocks":
        return g.use(S, 3, LATE) and any(r == "mark" for *_, r in net.refused)
    pid = g.pool(S, 4, LATE)
    if how == "drop":
        x = g.proved(S, pid, 0)
    g.each(S, "reveal", **g.offer(S, pid, 2, False))
    return (x and g.answered(S, x), net.bad)[1] if how == "drop" else g.p[g.good[0]].marks


def lanes(net, size, C, how):
    """Blocks of one lane that stay unanswered."""
    g = Group(net, size, C, (EARLY,))
    S = g.lone() if how != "pair" else tuple(sorted(g.good[:2] + sorted(C)[1:]))
    pid, p = g.pool(S, 16, EARLY), g.p[g.good[0]]
    q, kept = Host(net, p.disk, p.seed), p.disk.copy("store", "g").files
    back = lambda: (p.disk.files.pop(("store", g.kid, p.i), None), q.bring(files=kept))[1]      # outside the model: the entry is lost, and another process takes the sound copy
    for b in range(0, 12, 4):
        if how in ("prove", "answer", "key", "taking"):      # another step of this pool, a drop of the key or a taking comes in the middle of Prove or Answer
            x, m = g.scored(S, pid, b) if how == "prove" else g.proved(S, pid, b), g.offer(S, pid, b + 2)
            if x and how == "prove" and x["good"]:
                nested(net, p, how, lambda: p.prove(pid=pid, b=b, k=x["good"][0], scores=x["o"][x["good"][0]]), lambda: p.reveal(**m))
            elif x and how != "prove":
                nested(net, p, "answer", lambda: g.answered(S, x), dict(key=p.drop, taking=back).get(how) or (lambda: p.retire(pid=pid, b=b)))
        else:
            (g.proved if how == "proved" else g.scored)(S, pid, b, **(dict(lane=b) if how == "named" else {}))
    return ("late" if how in ("answer", "key", "taking") else "lanes") in net.bad


def ledger(net, size, C, how):
    """The coordinator calls all that pass, names another challenge for the charge, or runs two answers at once where each fits alone."""
    g = Group(net, size, C, (EARLY,))
    S, flat = g.lone(), np.eye(256, dtype=np.int64)[0]
    if how != "race":
        g.use(S, 16, EARLY, answer=dict(c=flat) if how == "named" else {})
        return "sum" in net.bad
    pid, p, now, top, free = g.pool(S, 16, EARLY), g.p[g.good[0]], 0, net.cls["U"] << 16, [list(range(14, -1, -2)), list(range(15, 0, -2))]
    x = [None, None]
    while True:
        for a in (0, 1):
            while free[a] and not (x[a] and (now + charge(x[a]["pick"][3]) <= top).all()):
                x[a] = g.proved(S, pid, free[a].pop())
        if not (x[0] and x[1] and all((now + charge(y["pick"][3]) <= top).all() for y in x)):
            return False
        if (now + charge(x[0]["pick"][3]) + charge(x[1]["pick"][3]) > top).any():
            nested(net, p, "answer", lambda: g.answered(S, x[0], [p.i]), lambda: g.answered(S, x[1], [p.i])[0])
            return "sum" in net.bad
        g.answered(S, x[0])
        now, x[0] = now + charge(x[0]["pick"][3]), None


def unproved(net, size, C, row):
    """An attempt that fails the test is called with a false score: of a cheater, or in a large set at a place that the party does not check."""
    g = Group(net, size, C, (EARLY, ALL))
    S = g.lone() if row == EARLY else tuple(range(g.N))
    pid = g.pool(S, 8, row)
    for b in range(8):
        x = g.scored(S, pid, b)
        for k in set(range(2)) - set(x["good"] if x else range(2)):
            o, at = x["o"][k], {i: S.index(min(C)) if row == EARLY else (a + 1) % len(S) for a, i in enumerate(S)}
            lists = {i: [(v - sum(o)) % P if a == at[i] else v for a, v in enumerate(o)] for i in S}
            r = {i: g.p[i].prove(pid=pid, b=b, k=k, scores=lists[i]) for i in S}
            for i in set(S) - g.C:
                g.p[i].answer(pid=pid, b=b, replies=[r[l] | dict(view=r[l]["view"][:2] + (lists[i][a],)) for a, l in enumerate(S) if l != i])
            break
    return "untested" in net.bad


def late(net, size, C, how, point="stop"):
    """Rests of the weak parties fail one check in three, unless key generation ran the check."""
    T, N, _ = size
    h = min(set(range(N)) - set(C))
    every = [S for S in combinations(range(N), T) if h in S]
    net.weak = set(range(N)) if how == "skip" else {h}
    g = Group(net, size, C, (LASTING,) if how == "skip" else (FIRST, FIRST2), "deal" if how in ("back", "move", "planted", "cleared") else "run", sets=every[:3] if how == "unlisted" else (), skip=how == "skip" or None)
    ask, kept = (lambda p, S, r=g.rows[0]: p.keys(row=r, set=S)), g.p[h].disk.copy("desc", "dealers", "store", "g")
    for n, S in enumerate(every if how != "skip" else combinations(range(N), T)):
        p = g.p[h]
        if how == "skip":
            [ask(g.p[i], S) for i in S]
        elif how == "crash":      # the time shows a failure, and the crash comes before the erasure
            crashing(net, p, "failed", lambda: ask(p, S))
            g.again(h)
        elif how == "race":
            nested(net, p, "begin", lambda: ask(p, S), lambda: [ask(p, R) for R in every[n + 1:n + 4]] and None)
        elif how == "unlisted":
            ask(p, every[-1 - n])
        elif how == "rows":
            ask(p, S), ask(p, S, g.rows[1])
        elif not crashing(net, p, point, lambda: ask(p, S)):      # a crash comes before the stop, and the entry comes back: on this disk, as a copy on another, by a replay of the deal on another, or after a false deal
            if how == "cleared":      # the second time has passed
                [p.disk.files.pop(k) for k in list(p.disk.files) if k[0] == "half"]
            g.again(h, None if how in ("back", "cleared") else kept.copy("desc", "dealers", *["store", "g"] * (how == "copy")))
            if how == "back":
                g.p[h].bring(files=kept.copy("store", "g").files), g.again(h)
            if how == "move":
                g.p[h].reserve(**g.dealer.reserve()), g.hand([h]), g.again(h)
            if how in ("planted", "cleared"):
                g.reserve([h], x := g.false()), g.hand([h], x), g.swap(h, kept)
    return net.bad & ({"two verdicts"} if how == "rows" else {"unlisted"} if how == "unlisted" else {"two refusals"})


def first(net, size, C, how):
    """An honest run of the first checks, with a crash inside each."""
    g = Group(net, size, (), (FIRST, FIRST2), how)
    for S in list(combinations(range(g.N), g.T))[::3]:
        crashing(net, g.p[S[0]], "check", lambda: g.p[S[0]].keys(row=g.rows[0], set=S))
        g.again(S[0])
        out = g.use(S, 4, FIRST) + g.use(S, 4, FIRST2)
        if not (any(out) and all(x[1] for x in out if x)):
            return False
    return not net.bad and not net.shows() and not net.refused


def honest(net, size, C, row, how):
    """All parties follow the tables. Each set of T signs until its ledger or its pool ends, and gets no second pool. A restart keeps the marks, and a new disk serves large sets."""
    big = ALL if row == EARLY else ALL_LATE
    g = Group(net, size, (), (row, LESS, big) if row == EARLY else (row, big), how)
    net.good -= set(C)      # the judge watches m parties, as the proof does
    for S in list(combinations(range(g.N), g.T))[::5]:
        out = g.use(S, 16, row)
        if not (any(out) and all(x[1] for x in out if x)) or g.use(S, 1, row):
            return False
        [g.again(i) for i in S]
        if g.use(S, 1, row):
            return False
    g.again(0, g.p[0].disk.copy("desc", "store", "g"))
    out = g.use(tuple(range(g.N)), 24, big) + (g.use(tuple(range(g.N - 1)), 8, LESS) if row == EARLY else g.use(tuple(range(g.N)), 8, big))
    return sum(map(bool, out)) > 12 and all(x[1] for x in out if x) and not g.use((0, *range(g.N - g.T + 1, g.N)), 1, row) and not net.bad and not net.shows() and {r for *_, r in net.refused} <= {"ledger", "unspent", "marks held"}


def inverse(c, p):
    """The matrix that undoes a product by c modulo the prime p, or None."""
    eye = np.eye(256, dtype=np.int64)
    m = np.c_[np.array([_mldsa.times(c, e) for e in eye]).T % p, eye]
    for k in range(256):
        at = np.flatnonzero(m[k:, k])
        if not len(at):
            return None
        m[[k, k + at[0]]] = m[[k + at[0], k]]
        m[k] = m[k] * pow(int(m[k, k]), -1, p) % p
        f = m[:, k].copy()
        f[k] = 0
        m = (m - np.outer(f, m[k])) % p
    return m[:, 256:]


def stolen(net, how):
    """All sets serve, and party 0 signs beside cheaters among 9 to 24. Each of two sets leaves out the cheater at the point b, 23 or 19, and is one short or holds party 0 twice.
    Less what the cheaters know, its response is a nonce plus c times (b - 1)/b of the key, which shows the key modulo b. The move reads messages and the state of cheaters.
    Gives the number of responses, the number of true coefficients of s1, and the verdict of a stock verifier on a message that nobody approved."""
    C, found, count = range(9, 25), {}, 0
    g = Group(net, (17, 25, 0), C, (113,), "run")
    known = sum(weight((0, *C), j, Q) * g.p[j].body["share"] % Q for j in C) % Q
    for b in (23, 19):
        S = (0,) * (1 + (how == "twice")) + tuple(j for j in C if j != b - 1)
        pid = g.pool(S, 8, 113, size=17)
        for block in range(8 if pid else 0):
            x = g.proved(S, pid, block)
            z = x and g.answered(S, x, [0])[0]
            if z is not None:
                count, c, label = count + 1, x["pick"][3], (g.p[9].pools[pid]["blocks"][block]["content"], block * x["row"]["K"] + x["k"])
                seen = (z - sum(rng_of(g.p[j].body["pair"][0], label).integers(0, Q, len(z)) for j in S if j) + _mldsa.times(c, known * (b - 1) % Q * pow(b, -1, Q) % Q)) % Q
                if (m := inverse(c, b)) is not None:
                    found[b] = (m @ (-np.rint(seen * b / Q).astype(np.int64) * Q * pow(b - 1, -1, b) % b).reshape(-1, 256).T % b).T.ravel()
                    break
    if len(found) < 2:
        return count, 0, False
    s1, ps, r = (found[23] * 19 * pow(19, -1, 23) + found[19] * 23 * pow(23, -1, 19) + 218) % 437 - 218, net.alg.ps, rng_of("forge")
    ahat, t1, mu = _mldsa.expand_a(ps, g.rec["seed"]), _mldsa.power2round(np.frombuffer(g.rec["t"], np.int64))[0], _mldsa.message_hash(g.rec["pk"], b"", b"not approved")
    for _ in range(100):
        y = r.integers(-2 ** 18, 2 ** 18, ps.n1)
        w1 = _mldsa.decompose(ps, _mldsa.mat_vec(ahat, y, _mldsa.ZETAS))[0]
        ct = hashlib.shake_256(mu + _mldsa.w1_encode(ps, w1)).digest(ps.ctilde)
        c = _mldsa.sample_in_ball(ps, ct)
        if sig := _steer.combine(ps, ahat, t1, w1, ct, c, (y + _mldsa.times(c, s1)) % Q):
            break
    return count, int((s1 == net.whole[g.rec["salt"]][:ps.n1]).sum()), bool(sig) and _mldsa.stock_verify(ps, g.rec["pk"], b"", b"not approved", sig)


SIZES = (((3, 6, 10), (0, 1)), ((3, 6, 10), (3, 5)), ((4, 7, 30), (0, 1, 2)), ((4, 7, 30), (1, 4, 6)))
all_ = lambda f, *a: [lambda net, s=s, C=C: f(net, s, C, *a) for s, C in SIZES]
again, lost = "a second pool", "an honest party gets no key"
TESTS = (
    ("one class", "one class in a list, a narrower row: the sum at a root passes its part", all_(mixed, "narrow")), ("one class", "the same, an early level under a late mark: more tossed attempts", all_(mixed, "level")),
    ("one class, own weights", "the same and the weights for the size of the set, a size that is not served: releases with no count", all_(mixed, "size")),
    ("own numbers", "numbers from the code: " + again, all_(numbers, "named")), ("digest", "the digest holds the counts, another build: " + again, all_(numbers, "build")),
    ("no marks, no trace", "one birth, a resumed run: " + again, all_(reborn, "run")), ("no marks, no trace", "the same, a dealer that repeats its bytes", all_(reborn, "deal")),
    ("no trace", "no trace, after lost marks: " + again, all_(reborn, "run", ("marks",)) + all_(reborn, "deal", ("marks",))), ("no marks", "no marks, after a lost trace: " + again, all_(reborn, "run", ("trace",))),
    ("drop keeps", "a drop keeps marks and trace: " + again, all_(reborn, "run", "drop")), ("whole birth", "birth in one act, a crash: " + lost, all_(barred, "torn")),
    ("name key", "marks name the key: " + lost, all_(beside, "key", "run") + all_(beside, "key", "deal")), ("name party", "marks name the party: " + lost, all_(beside, "party", "run") + all_(beside, "party", "deal")),
    ("half for each", "one half for each party: " + lost, all_(beside, "party", "deal")), ("same half", "a repeat gets the same half: " + lost, all_(barred, "repeat")),
    ("half stored", "the half is stored first: " + lost, all_(barred, "crash")), ("fresh half", "a half from fresh bytes: " + again, all_(moved, "seed")),
    ("signed half", "the signature on a half: the key shows", all_(read, "bare")), ("listed key", "its key from the description: the key shows", all_(read, "key")),
    ("names digest", "it names the digest: " + lost, all_(barred, "old")), ("names dealer", "it names the dealer: " + lost, all_(barred, "copied")), ("seal once", "one seal, a spare machine: " + again, all_(moved, "spare")),
    ("link", "the link of the dealer: " + lost, all_(barred, "network")), ("own number", "the own number: " + lost, all_(barred, "own half")), ("refusal keeps", "a refusal keeps the key for one use: " + lost, all_(barred, "own half")),
    ("fits", "the key fits the digest of this half: " + lost, all_(barred, "early")), ("oldest", "no older digest fits: " + lost, all_(barred, "late")), ("one g", "one key under g: a false deal is taken", all_(held, "disk")),
    ("one g", "the same, a copy is taken beside a false key", all_(planted, "over")),
    ("deal name", "the name of a deal holds the dealer: a false deal is taken beside the true share", all_(freed, "record")),
    ("g stays", "g stays while another party keeps a string: the same", all_(freed, "party")), ("host lock", "the lock of the host, a drop inside Load: the same", all_(freed, "load")),
    ("g lock, taking ends", "the lock on g and the end at a taking, a drop in one process: the same", all_(freed, "copy") + all_(freed, "run")),
    ("lock each, taking ends", "one lock on g for each name, and the end at a taking: the same", all_(freed, "names")),
    ("drop clears, taking ends", "a drop clears the process, and the end at a taking: the same, and the true share signs on", all_(lives)),
    ("drop clears", "a drop clears the process: the dropped key signs on older approvals", all_(lives, False)),
    ("free first", "a copy first frees g: the sound copy is refused, also after a new process", all_(planted, "left")), ("lst zero", "lst zero at the import: the same", all_(planted, "lst")),
    ("same did", "did as stored at the import: the same", all_(planted, "did")),
    ("no string", "no string under kid and the number, a copy with no g: a false deal is taken over the string", all_(held, "copy")),
    ("reserve link", "the link covers a reservation: " + lost, all_(barred, "bent")), ("link name", "keys for one use are looked up under the name of the link: " + lost, all_(barred, "other link")),
    ("host lock", "one lock for reserve and birth, two imports: " + again, all_(racing, "import")), ("host lock", "the same, two halves: " + lost, all_(barred, "draws")),
    ("bound marks", "the tag of the marks covers the string: " + again, all_(planted, "drop", EARLY) + all_(planted, "drop")), ("lock first", "the lock comes before the read: " + again, all_(racing, "start")),
    ("load once, g lock, taking ends", "one Load for a name, the lock on g and the end at a taking: " + again, all_(swapped, EARLY, "true first") + all_(swapped, LATE, "true first")),
    ("same string, g lock, taking ends", "Keys reads the string that passed Load, the lock on g and the end at a taking: " + again, all_(swapped, EARLY, "false first") + all_(swapped, LATE, "false first")),
    ("serial, load once", "one step at a time and one Load for a name, a drop and then a taking inside Keys: " + again, all_(swapped, EARLY, "drop and a taking inside") + all_(swapped, LATE, "drop and a taking inside")),
    ("serial, load once, g lock", "the same and the lock on g, with the drop in another process: " + again, all_(swapped, EARLY, "taking inside") + all_(swapped, LATE, "taking inside")),
    ("read once", "the marks are read once, marks that are rolled back under the process: " + again, all_(swapped, EARLY, "under") + all_(swapped, LATE, "under")),
    ("one name", "marks under the name of the pool, a second key: " + again, all_(second, EARLY, "spent") + all_(second, LATE, "spent") + all_(second, LATE, "side")),
    ("lock stays, drop clears, taking ends", "a drop keeps the lock and clears the process, and the end at a taking: " + again, all_(dropped, "drop")),
    ("approved pool", "the caller approves a request: a set is spent with no word", all_(spent, "pool")),
    ("erase half", "the key for one use is erased: " + again, all_(moved, "copy")), ("load writes none", "Load writes no marks: " + again, all_(moved, "load")), ("marks held", "no marks, no set of T: " + again, all_(moved, "load")),
    ("whole marks", "torn marks count as none: " + again, all_(torn)), ("lock", "the lock: " + again, all_(two, "once")), ("lock object", "a lock that no write replaces: " + again, all_(two, "write")),
    ("rises", "a set rises, another order: " + again, all_(sets, "order")), ("rises", "the same, the honest party twice: the key shows, given the sum that the judge hands out", all_(sets, "own")),
    ("size", "the size of the row, a large set on the early row of T: more tossed attempts", all_(sets, "large")),
    ("size, own weights", "the same and the weights for the size of the set, one short: the key shows, given this sum", all_(sets, "short")), ("size, own weights", "the same, one over: releases with no count", all_(sets, "over")),
    ("own weights", "weights for the size of the set: releases with no count", all_(asked, "weights")), ("own kind", "the kind of set is formed: more tossed attempts", all_(asked, "kind")),
    ("own form", "the form is formed: the same", all_(asked, "form")), ("pool size", "the size of a pool: the same", all_(asked, "size")),
    ("by set", "a count is found from the set alone, another file: the same", all_(asked, "file")), ("by set", "the same, another row", all_(asked, "row")),
    ("mark", "the test of the count, early and late: " + again, all_(marks, EARLY, "side") + all_(marks, LATE, "side")), ("mark first", "the write before the reply: " + again, all_(marks, EARLY, "crash") + all_(marks, LATE, "crash")),
    ("one act", "test and write in one act: " + again, all_(marks, EARLY, "race") + all_(marks, LATE, "race")),
    ("approval first", "the late mark follows the approval: a set is spent with none", all_(spent, "mark")), ("mark once", "a pool is marked once: an honest pool ends at its second block", all_(spent, "blocks")),
    ("lanes", "lanes: two blocks wait on a lane", all_(lanes, "bound") + all_(lanes, "pair")), ("own lane", "the lane is formed: the same", all_(lanes, "named")), ("drop proved", "proved blocks drop too: the same", all_(lanes, "proved")),
    ("serial", "one step at a time, Reveal inside Prove: the same", all_(lanes, "prove")), ("serial", "the same, a drop of the block inside Answer: a release with no slot", all_(lanes, "answer")),
    ("serial", "the same, a drop of the key inside Answer", all_(lanes, "key")), ("serial", "the same, the end at a taking inside Answer, after a lost entry", all_(lanes, "taking")),
    ("serial", "the same, two answers: the sum at a root passes U", all_(ledger, "race")), ("ledger", "the test of the ledger: the same", all_(ledger, "all")),
    ("own pick", "the charge reads the kept pick: the same", all_(ledger, "named")), ("each root", "the charge reads each root: the same", all_(ledger, "all")),
    ("proofs", "all proofs in a set of T: an untested release", all_(unproved, EARLY)), ("proofs large", "all proofs in a large set: the same", all_(unproved, ALL)),
    ("late form", "the class names the late check: two refusals", all_(late, "skip")),
    ("one verdict", "all rows in one call: two verdicts on one rest", all_(late, "rows")), ("one check", "one check at a time: two refusals", all_(late, "race")),
    ("check marks", "no check without the marks, a copy on another disk: the same", all_(late, "copy")), ("fresh half", "the deal of Table A, a replay on another disk: the same", all_(late, "move")),
    ("bound marks", "the tag covers the string, a false deal on another disk and then a copy: the same", all_(late, "planted")),
    ("no marks, no trace, bound marks", "one birth and the tag, on this disk, a false deal and then a copy: the same", all_(late, "cleared")),
    ("pending", "the set is written before the check, a crash: the same", all_(late, "crash")), ("pending first", "a pending set is checked first: the same", all_(late, "crash")),
    ("pending stays", "it stays at a failure, a string that comes back: the same", all_(late, "back")))
IDLE = (("unspent", "the reading of the marks at the request", all_(lambda net, s, C: (lambda g: twice(g, LATE) | twice(g, LATE))(Group(net, s, C, (LATE,))))),
        ("charge stays", "the charge that stays", all_(ledger, "all")), ("drop last", "the drop on a lane after the tests", all_(spent, "drop")),
        ("names did", "the description in the signature", all_(barred, "other list")), ("names number", "the number in the signature", all_(barred, "place")),
        ("approved for", "the approval for a deal or for a run", all_(held, "seed")), ("lock stays, taking ends", "the lock that stays at a drop, and the end at a taking", all_(dropped, "drop")),
        ("rises", "a rising set, at a cheater twice", all_(sets, "twice")), ("size", "the size of the row, alone, at a set one short or one over", all_(sets, "short") + all_(sets, "over")),
        ("one class", "one class in a list, alone, at a size that is not served", all_(mixed, "size")),
        ("pending stays", "the pending set that stays, with no crash before the stop", all_(late, "back", None)),
        ("no marks, no trace, bound marks", "one birth and the tag, with no crash before the stop", all_(late, "cleared", None)),
        ("listed first", "the list before the first check, where the body holds no other rest", all_(late, "unlisted")),
        ("load once, taking ends", "one Load for a name, and the end at a taking", all_(swapped, LATE, "true first")),
        ("same string, taking ends", "the loaded string in Keys, and the end at a taking", all_(swapped, LATE, "false first")),
        ("g lock, taking ends", "the lock on g and the end at a taking, for the counts", all_(swapped, LATE, "true first") + all_(swapped, LATE, "false first")))
IDLE += tuple((rules, "[%s], at a %s Keys" % (rules, how), all_(swapped, EARLY, how) + all_(swapped, LATE, how)) for how, drops in (
    ("drop and a taking inside", ("serial", "load once")), ("taking inside", ("serial, load once", "serial, g lock", "load once, g lock"))) for rules in drops)
ENDS = [(rules.replace(", taking ends", ""), text, plays) for rules, text, plays in TESTS if "taking ends" in rules]
IDLE += (*((rules, "[%s], while a taking ends what is left" % rules, plays) for rules, _, plays in ENDS), ("taking ends", "the end at a taking, alone", [p for *_, plays in ENDS for p in plays]))

ok, clean = True, []


def check(text, good):
    global ok
    ok = ok and good
    print(("ok   " if good else "FAIL ") + text, flush=True)


def watched(play):
    """The same play. Under all rules it also notes whether the judge saw any breach or any sum on the key."""
    def run(net):
        out = play(net)
        if not net.drop:
            clean.append(not net.bad and not net.shows())
        return out
    return run


controls(check, *([(rules, text, [*map(watched, plays)]) for rules, text, plays in rows] for rows in (TESTS, IDLE)), [p for row in (EARLY, LATE) for how in ("deal", "run") for p in all_(honest, row, how)[::2]] + all_(first, "deal")[::2] + all_(first, "run")[::2], World)
check("under all rules the judge saw no breach of any kind and no sum on the key, in %d runs of these plays" % len(clean), all(clean))
worlds = [World(i, ("free first",)) for i in range(4)]
[setattr(n, "marked", True) for n in worlds]
check("a copy does not first free g, and a new process goes on with a drop that it finds marked: the copy is refused once and then taken, 4 of 4",
      not any(p(n) for p, n in zip(all_(planted, "left"), worlds)) and all([x[1:] for x in n.refused].count(("bring", "one g")) == 1 for n in worlds))
for text, plays in (("outside the model, a key for one use that is copied or restored before the import gives a second pool", all_(moved, "before")),
                    ("outside the model, so does a source that repeats the bytes of a reservation on a new disk", all_(moved, "repeat")),
                    ("outside the model, so does a holder of the lock that forks", all_(dropped, "fork")),
                    ("outside the model, so does a disk and a run that are restored to a time before step 13", all_(reborn, "run", ("marks", "trace", "store", "g"))),
                    ("outside the model, so do marks that are set back before a restart", all_(rolled)),
                    ("waste, early form: one approved request spends a set, with no approved message", all_(wasted, "request")),
                    ("waste, late form: one approved message at one member spends a set", all_(wasted, "message")),
                    ("waste: a restart loses the pool and spends the set", all_(wasted, "restart")),
                    ("waste: a cheater that is silent after the early mark wastes the pool", all_(wasted, "silent"))):
    worked = sum(bool(p(World(i))) for i, p in enumerate(plays))
    check("%s: %d of %d under all rules" % (text, worked, len(plays)), worked == len(plays))
print("rows %d, rules %d, plays %d" % (len(TESTS), len({r for x in TESTS for r in x[0].split(", ")}), sum(len(x[2]) for x in TESTS)))
for no, e, how, count in ((111, ROWS[10], "deal", 10), (112, ROWS[11], "run", 10), (113, ROWS[11], "run", 10)):
    net = World(no, (), Vectors(e))
    lists = sorted(tuple(sorted(net.rng.choice(25, 17, replace=False).tolist())) for _ in range(2))
    g, k, low, top = Group(net, (17, 25, 0), (), (no,), how, sets=lists), Counter(), 0, 0
    for S in lists:
        for x in g.use(S, count, no):
            k["blocks"] += 1
            if x and x[1]:
                k["signed"] += 1
                k["verified"] += _mldsa.stock_verify(net.alg.ps, g.rec["pk"], b"", *x)
                k["forged"] += _mldsa.stock_verify(net.alg.ps, g.rec["pk"], b"", x[0] + b"x", x[1])
        led = [p["ledger"] / 2 ** 16 - net.sums[pid][:128] for pid, p in g.p[S[0]].pools.items() if p["set"] == S][0]
        low, top = min(low, led.min()), max(top, led.max())
        [g.again(i) for i in S]
        k["second"] += bool(g.pool(S, 1, no))
    check("17 of 25, ML-DSA-%d, %s, %s mark: %d blocks of %d attempts on two sets, %d signed, %d verified, %d on another message, %d second pools; the ledger lies over the true sums by under 0.001"
          % (net.alg.ps.name, how, net.cls["form"], k["blocks"], TABLE.rows[no]["K"], k["signed"], k["verified"], k["forged"], k["second"]),
          k["signed"] == k["verified"] > 3 and not k["forged"] + k["second"] and not net.bad and -1e-6 < low and top < 1e-3)
alg = Vectors(ROWS[11])
for how, text, drop in (("short", "sets of 16 on the weights for 17", ("size", "own weights")), ("twice", "sets that hold the honest party twice", ("rises",))):
    (kept, under), (_, gone) = ((net, stolen(net, how)) for net in (World(87, (), alg), World(87, drop, alg)))
    check("17 of 25, ML-DSA-87, %s: %d responses give %d of 1792 coefficients of s1, and a forgery verifies: %s; under all rules %d responses, refused at: %s"
          % (text, *gone, under[0], ", ".join(sorted({r for *_, r in kept.refused}))), gone == (2, 1792, True) and under == (0, 0, False))
print("all checks and controls hold" if ok else "FAILED")
