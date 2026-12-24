"""Parties of earned_names_inputs.py: the processes of the earned form with (N1) to (N3), the coordinator with its judge, and stores of sessions."""
from functools import lru_cache
from math import comb, inf, log

import numpy as np

from _earned_names_chain import EXTRA, LAM, PSI, after, before, both, chance, far, first, gap, ideal_of, phi, residue, value, variances
from _inputs_kit import H, Party, step
from _rime_capped_parts import Q, times
from _rime_earned_lead import Run, approve
from _rime_earned_parties import Process, World
from _rime_earned_public import ML, ONE, RHO, ROWS, Z, Key, centre, nonces, num

# rows of this toy, with K under M^T: low rates of keeps and of hints that fit (41), many waits (43), masks (42)
ROWS[41] = "earned", 65, 5, 5, (116000, 44000, 18500, 60000), 34, (5.19, 1.721), 0, 1.52, 8, 8, 32, (5, 4), 1
ROWS[43] = "earned", 65, 5, 5, (112000, 38000, 17000, 60000), 34, (5.19, 1.721), 0, 1.28, 3, 6, 24, (5, 4), 1
ROWS[42] = "earned", 87, 3, 5, (106000, 34000, 15000, 55000), 27, (1.0, 0.663), 0, 1.6, 4, 2, 24, (5, 4), 1


class Mine(set):
    """The rules of this toy begin with "n ". Those of the base stand in all plays."""
    def add(s, x): return x.startswith("n ") and set.add(s, x)


class Scene(World):
    full = True

    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.met, n.kappa, n.width, n.clock, n.public = Mine(), 20, 2 ** 18, 0, {}

    def tick(n):
        n.clock += 1
        return n.clock

    def start(n, i, keys, corrupt=False, kind=None, **how):
        p = (kind or Named)(n, i, n.disks.setdefault(i, dict(stores={}, approved=set(), credit={}, res={})), corrupt, **how)
        for k in keys:
            n.true[k.pk], p.disk["stores"][k.pk] = k, k.store[i]
            p.recover(desc=k.desc, pk=k.pk, certs=[n.sign(sk, k.gid) for sk, _ in n.ids[:k.row.N]])
        return p


class Held(Key):
    """A key with the images of its parts, or with the variances of the whole key, from the row. In kind 1 party long may hold a long second part."""

    def __init__(k, number, long=None):
        super().__init__(number)
        r, k.wide = k.row, (0.0, 0.0)
        if r.N > r.T:
            from rime_capped_any import sharing
            k.wide = tuple(comb(r.N, r.T - 1) * (sharing(r.T, r.N)[1] * d * d + 1 / 12) for d in r.dev)
            return
        if long is not None:
            k.store[long]["x"][r.n1:] *= 1800
        k.t = [(k.image((x["x"] >> 10)[:r.n1]) + (x["x"] >> 10)[r.n1:]) % Q for x in k.store]
        k.t1, k.t0 = ML.power2round(sum(k.t) % Q)
        k.pk = ML.pk_encode(RHO, k.t1)
        k.gid, k.base, k.memo = H("gid", k.desc, k.pk), -(k.t1 << 13) % Q, {}


held = lru_cache(None)(Held)
def parts(account): return account if isinstance(account, tuple) else (account, 0)


class Named(Process):
    def __init__(s, *a, **how):
        super().__init__(*a, **how)
        s.boot, s.epochs = s.fresh(32), {}

    def seat(s, gid): return H("seat", gid, s.i, s.date * s.keeps("n date in the seat"), s.machine * s.keeps("n names in the seat"), s.boot * s.keeps("n bytes in the seat"))[:16]

    @step("gid", "st?")
    def commit(s, gid, st=None):
        s.taken = None
        s.base(gid in s.keys)
        s.need(n_seat_of_the_request=st in (None, s.seat(gid)))
        name, epoch = parts(s.net.caller)
        s.need(n_highest_epoch=epoch >= s.epochs.get(name, 0))
        stays = lambda e: e >= epoch if s.keeps("n only lower epochs are forgotten") else e == epoch
        s.epochs[name], s.credit = max(epoch, s.epochs.get(name, 0)), {a: x for a, x in s.credit.items() if parts(a[1])[0] != name or stays(parts(a[1])[1])}
        if s.keeps("n a higher epoch erases states"):      # a duty of the host, here in the act of Commit
            s.states = {cm: x for cm, x in s.states.items() if parts(x["account"])[0] != name or parts(x["account"])[1] >= epoch}
        return *Process.commit.__wrapped__(s, gid), s.seat(gid)

    @step("cm", "list", "total", "fd", "S?")
    def open(s, **msg):
        """The host answers a repeated request with the reply that it has stored."""
        asked = H("open", s.net.caller, msg)
        if asked not in s.stored:
            s.stored[asked] = Process.open.__wrapped__(s, **msg)
        return s.stored[asked]

    @step("cm", "seeds", "named")
    def refine(s, cm, seeds, named):
        out = Process.refine.__wrapped__(s, cm, seeds, named)
        return out, (sum(e is not None for e in named) - len(out)) * s.keeps("n filling")

    @step("gid")
    def fraction(s, gid):
        k = s.keys[gid]
        s.need(n_kind_one=k.row.N == k.row.T)
        return s.rest(k, tuple(range(k.row.T)))[0] % 1

    @step("cm", "seeds", "tags?")
    def sign(s, cm, seeds, tags=None):
        st = s.states.get(cm)
        if st and st["key"].row.N > st["key"].row.T and "last" in st and not s.corrupt and s.keeps("n a refusal names the sender"):
            bad = [l for l in st["S"] if l != s.i and (tags or {}).get(l) != H("tag", s.pair(st["key"], l), st["last"], (l, s.i))]
            if bad and s.net.caller == st["account"]:
                del s.states[cm]
                return "refused", bad[0]
        return Process.sign.__wrapped__(s, cm, seeds, tags)

    @step("cm", "js")
    def respond(s, cm, js):
        out = Process.respond.__wrapped__(s, cm, js)
        if out == "wait" or s.states[cm]["key"].row.N > s.states[cm]["key"].row.T:
            return out
        st = s.states[cm]
        z = {j: st["y"][j] + times(st["picks"][j][2] - ONE, s.rest(st["key"], st["S"])[1][:st["key"].row.n1]) for j in js}
        return {j: x if abs(x).max() < s.net.width * (2 if s.keeps("n twenty bits") or s.corrupt else 1) else None for j, x in z.items()}


class Stored(Named):
    """Keeps and flags each attempt and answers all, so that a store holds each reply. It notes the chances that an honest process would read. wide and push are moves of cheaters."""
    wide, push = 1, 0

    @step("gid", "st?")
    def commit(s, gid, st=None):
        cm, sw, seat = Named.commit.__wrapped__(s, gid, st)
        x, k = s.states[cm[0]], s.keys[gid]
        if s.wide > 1:
            r = k.row
            x["y"], x["u"], x["index"], x["err"] = nonces(num(H("wide", x["tk"])), r.K, k.ahat, Z, r.v1, r.va * s.wide, r.vw, r.step[-1], r.step[0], r.most, r.most0)
        x["coarse"] = x["err"].copy()
        return cm, k.padded(x["index"], s.i, x["sd"]), seat

    @step("cm", "seeds", "named")
    def refine(s, cm, seeds, named):
        out, fill = Named.refine.__wrapped__(s, cm, seeds, named)
        x, r = s.states[cm], s.states[cm]["key"].row
        x["keep"] = {j: chance(x["u"][j], x["coarse"][j], I, r.va, r.vb, r.fine, r.most2) for j, I in x["sets"].items()}
        return {j: (d + s.push * (np.arange(r.nb) % 2 == 0)) % r.nd for j, d in out.items()}, fill

    def alpha(s, cm, j):
        x, k = s.states[cm], s.states[cm]["key"]
        var = np.concatenate([np.full(k.row.n1, k.row.v1), variances(k.row, x["sets"][j])])
        y, v = np.concatenate([x["y"][j], x["err"][j]]), times(x["picks"][j][2] - ONE, s.rest(k, x["S"])[0])
        return min(1.0, np.exp(-(y * v / var).sum() - (v * v / var).sum() / 2) / k.row.M)


class Judge(Party):
    """The program of the coordinator. It reads messages, and public functions of them under their names in net.public."""

    def __init__(s, n, k, r=None):
        super().__init__(n, "judge")
        s.r, s.keep, s.pairs, s.under, s.sent, s.last, s.peak = r or k.row, ideal_of(k.row.number)[1], set(), {}, set(), {}, 0
        s.k, s.W, s.named, s.convicted, s.suspects, s.read, s.phi, s.log, s.seats, s.notes, s.closed, s.epoch = k, {}, set(), set(), set(), set(), {}, {}, {}, [], set(), 0

    def pointed(s): return s.named | s.convicted | s.suspects

    @step("sid", "msg", "seats")
    def filed(s, sid, msg, seats): s.under[sid] = msg, seats

    def charge(s, sid, kind, l, place, delta, v):
        """delta and v hold the values for U and for -R/4. A step enters the lists of the key, of its message and of its set and seats."""
        msg, seats = s.under[sid]
        step, rows = -np.outer(delta, LAM) - np.outer(v, PSI), 2 if s.keeps("n lists on requests") and s.k.row.N == s.k.row.T else 1
        for name in [()] + [("m", msg)] * (msg is not None and s.keeps("n list for a message")) + [("s", seats)] * s.keeps("n list for a set"):
            w = s.W.get((l, name), 0)
            s.W[l, name] = w = (np.maximum(w, 0) if s.keeps("n floor at zero") else w) + step
            s.peak = max(s.peak, w[:rows].max())
            if w[:rows].max() >= s.net.kappa * log(2):
                s.named.add(l)
        s.notes.append((kind, place, *delta, *v))

    def enter(s, *name):
        s.need(n_once=name not in s.read)
        s.read.add(name)

    @step("l", "phi")
    def fraction(s, l, phi):
        if s.keeps("n range of the fraction") and not ((0 <= phi) & (phi < 1)).all():
            return s.convicted.add(l)
        if l not in s.phi or not s.keeps("n first fraction"):
            s.phi[l] = phi

    def centres(s, S): return [s.phi[l] if s.k.row.N == s.k.row.T and s.keeps("n fraction") else np.zeros(s.k.row.n1 + s.k.row.n2) for l in S]

    @step("sid", "l", "place", "bits")
    def kept(s, sid, l, place, bits):
        """The keep bits of one party, on the attempts that were named and met the bound on scores."""
        s.enter(sid, "keep", l)
        r, d = s.r, s.r.K * (1 - s.keep)
        if s.keeps("n keeps alone") and s.keeps("n chain on keeps"):
            s.charge(sid, "keep", l, place, [(d - bits.count(False)) / r.M ** r.T, 0], [d * (1 + d) / r.M ** (2 * r.T), 0])

    @step("sid", "S", "names", "keeps")
    def refined(s, sid, S, names, keeps):
        """The first value, with no drop, and U after the keep bits and after the digits."""
        s.enter(sid, "refine")
        r, alone = s.r, s.keeps("n keeps alone")
        g = np.array([s.net.public[x]["g"] for x in names]).reshape(len(names), r.T + 1) / r.M ** r.T
        start, g = value(g[:, 0]), g * (1 if alone else s.keep ** (r.T - np.arange(r.T + 1)))
        keeps = np.array(keeps, bool).reshape(r.T, len(names))
        alive = keeps.all(0) if alone else np.ones(len(names), bool)
        u = [value(g[:, 0] * alive)]
        for a, l in enumerate(S):
            alive = alive & keeps[a]
            u.append(value(g[:, a + 1] * alive))
            if s.keeps("n chain on digits"):
                s.charge(sid, "digits", l, a, [u[-1] - u[-2], 0], [r.K / r.M ** (2 * r.T) / 4, 0])
        return start, u[0], u[-1]

    @step("sid", "S", "names", "flags", "came?")
    def flagged(s, sid, S, names, flags, came=None):
        """U before and after the flags, and the attempts that U then counts, by falling value. came is the order in which the replies arrived."""
        s.enter(sid, "sign")
        r, p = s.r, np.array([s.net.public[x]["pi"][0] for x in names])
        by, cap = np.argsort(-p, kind="stable"), 4 if s.keeps("n four in the value") else max(len(names), 1)
        p, flags, alive = p[by], np.array(flags, bool).reshape(r.T, len(names))[:, by], p[by] > 0
        order = range(r.T) if s.keeps("n order reads no arrival") or came is None else came
        order = order if s.keeps("n order reads no flags") else sorted(order, key=lambda a: -flags[a].sum())
        u = [first(p, alive, r.M ** -r.T, 1.0, cap)[0]]
        for place, a in enumerate(order):
            q = r.M ** (place + 1 - r.T)
            v = first(p, alive, q, 1 / r.M, cap)[1]
            alive = alive & flags[a]
            u.append(first(p, alive, q, 1.0, cap)[0])
            if s.keeps("n chain on flags"):
                s.charge(sid, "flags", S[a], place, u[-1] - u[-2], v)
        return u[0][0], u[-1][0], by[alive][:cap].tolist()

    @step("sid", "S", "name", "at", "p")
    def answered(s, sid, S, name, at, p):
        """p holds the values of the counted attempts. Gives the last step, which belongs to no party."""
        s.enter(sid, "respond", at)
        x, one = s.net.public[name], np.arange(len(p)) == at
        slope = both(np.where(one, 1, p)) - both(np.where(one, 0, p))
        s.convicted |= {l for l, bad in zip(S, x["far"]) if bad and s.keeps("n test of a response")}
        for a, l in enumerate(S):
            if s.keeps("n chain on responses"):
                s.charge(sid, "responses", l, a, slope * (x["pi"][a + 1] - x["pi"][a]), min(x["pi"][a] * (1 - x["pi"][a]), 1 / (2 * np.pi * (len(S) - a - 1 + EXTRA))) * np.array([1, 9 / 16]))
        return slope[0] * (x["ok"] - x["pi"][-1])

    # seats and credits
    @step("l", "st", "cm", "who")
    def seated(s, l, st, cm, who):
        """The seat of a reply meets the last one of this party under this name, also if the Commit named none. A new seat ends the session."""
        new = st != s.last.get((parts(who)[0], l), st) and s.keeps("n seat of the reply")
        if new:
            s.timer(l, who, "n a new seat raises the epoch")
        s.last[parts(who)[0], l] = st
        s.seats[cm] = l, st if s.keeps("n count for each seat") else None, who if s.keeps("n count for each account") else None
        return new

    def timer(s, l, who, rule="n a new epoch after a lost reply"):
        """A Respond has no reply, or a seat has ended. Nothing more leaves under this epoch, and no reply under it is read."""
        s.suspects.add(l)
        if s.keeps(rule):
            s.close(who)

    def close(s, who):
        s.closed.add(who)
        s.epoch += 1

    @step("cm", "kind", "js")
    def leaves(s, cm, kind, js):
        s.need(n_a_request_leaves_once=(cm, kind, js) not in s.sent)
        s.sent.add((cm, kind, js))
        return True

    def note(s, cm, kind, sent, came, size=0, seed=True):
        """A request of the coordinator. A state rises once, and only if its seed came."""
        log = s.log.setdefault(s.seats[cm], [])
        if kind == "open" and (not seed and s.keeps("n a rise needs its seed") or any(e["kind"] == "open" and e["cm"] == cm for e in log) and s.keeps("n a state rises once")):
            return
        log.append(dict(cm=cm, kind=kind, sent=sent, came=came, size=size))

    def least(s, cm, now):
        """The replay: rises at the time of their requests, and charges at the time of their replies, or last."""
        r, cr, ev = s.k.row, 0, []
        for e in s.log.get(s.seats[cm], ()):
            if e["kind"] == "open" and (e["came"] < now or not s.keeps("n a rise needs its seed")):
                ev.append((e["sent"] if s.keeps("n rises early") else e["came"], r.K))
            late = e["came"] is None or e["came"] > now
            if e["kind"] == "respond" and (not late or s.keeps("n open requests are charged")):
                ev.append((inf if late else e["came"], -e["size"] * r.D))
        for _, x in sorted(ev):
            cr = min(r.cap, cr + x)
        return cr

    @step("cm", "who?")
    def waited(s, cm, who=None):
        s.need(n_old_epochs_are_not_read=who not in s.closed)
        if s.keeps("n test of a wait"):
            s.convicted.add(s.seats[cm][0])
        s.close(who)


class Led(Run):
    """One session under the judge J. want names a seat for each party."""

    def __init__(x, n, P, k, J, want=None, who="lead"):
        super().__init__(n, P, k, who=who)
        x.J, x.want, x.u, x.lost, x.paced = J, want if want is not None else {}, [], set(), True
        for p in P:
            if k.row.N == k.row.T and p.i not in J.phi:
                J.fraction(l=p.i, phi=p.fraction(gid=k.gid))

    def refusal(x, out):
        x.J.suspects |= {p.i for p, o in zip(x.P, out) if o is None}
        return any(o is None for o in out)

    def commit(x, to=None):
        x.n.caller = x.who
        if x.who in x.J.closed:
            return False
        out = [p.commit(gid=x.k.gid, **({"st": x.want[p.i]} if p.i in x.want else {})) for p in x.P]
        ends = False
        for p, o in zip(x.P, out):
            if x.who in x.J.closed:
                return False      # no reply under a closed epoch is read
            if o is None:
                x.J.suspects.add(p.i)
                if x.want.pop(p.i, None) is not None:      # the next Commit names none
                    x.J.timer(p.i, x.who, "n a refused seat raises the epoch")
            else:
                x.want[p.i] = o[2]
            ends |= o is None or x.J.seated(l=p.i, st=o[2], cm=o[0][0], who=x.who)
        if ends:
            return False
        x.cms, x.sw, x.st = map(list, zip(*out))
        x.list, x.total, x.sid = list(x.cms), sum(x.sw) % (16 * x.r.n), H(x.cms)
        x.J.filed(sid=x.sid, msg=None, seats=(x.S, tuple(x.st)))
        return x.who not in x.J.closed

    def seeds(x, w, got):
        bad = {l for l, sd, c in zip(x.S, got, x.list) if x.n.digest(x.k, w, l, sd) != c[w - 1] and x.J.keeps("n test of seeds")}
        x.J.convicted |= bad
        return not bad

    def open(x, to=None, sent=None, came=None):
        t = sent or x.n.tick()
        if not super().open(to):
            return False
        for c in x.cms:
            x.J.note(c[0], "open", t, came or x.n.tick())
        return x.seeds(1, x.first)

    def steer(x):
        x.vw = H("view", x.k.gid, x.S, x.list, x.total, x.fd)
        x.low = x.k.low(x.total, x.n.owned(x.S, x.first))
        got = [x.k.scored(x.file, y) for y in x.low]
        x.named = [int(g.argmin()) if g.min() <= x.r.s0 else None for g in got]
        return True

    def send(x, name, to, **msg):
        x.n.caller = x.who
        if x.who in x.J.closed or not all([x.J.leaves(cm=c[0], kind=name, js=()) for c in x.cms]):
            return None
        out = [getattr(p, name)(**{**msg, "cm": c[0], **(to or {}).get(p.i, {})}) for p, c in zip(x.P, x.cms)]
        return None if x.refusal(out) else [o[0] for o in out] if name == "refine" else out

    def reveal(x, msg, ctx=b"", to=None):
        x.J.filed(sid=x.sid, msg=(ctx, msg), seats=(x.S, tuple(x.st)))
        for a, (l, f) in enumerate(zip(x.S, x.fines)):
            x.J.kept(sid=x.sid, l=l, place=a, bits=[j in f for j in sorted(x.sets)])
        return super().reveal(msg, ctx, to) and x.seeds(2, x.second)

    def points(x, j):
        """The point and the digits of each party, from its own replies and seeds."""
        out = []
        for l, sw, a, b, f in zip(x.S, x.sw, x.first, x.second, x.fines):
            top, pad = x.k.pads(2, l, b)
            d, p = centre(f[j] - pad[j], x.r.nd) if j in f else None, (sw[j] - x.k.pads(1, l, a)[j] - x.r.n * top[j]) % (16 * x.r.n) * x.r.step
            if d is not None:
                p[x.sets[j]] += d * x.r.fine
            out.append((p, d))
        return out

    def sign(x, to=None):
        """The stage of digits, then Sign and the stage of flags. Each attempt gets a name for its public values."""
        picks, top = x.picks() if x.live else {}, sum(x.k.pads(2, l, b)[0] for l, b in zip(x.S, x.second))
        x.pick, x.part = picks, {}
        for j in x.sets:
            u, o = x.k.off(x.file, x.named[j], x.low[j])
            pts, e = x.points(j), dict(pi=[0.0])
            e["g"] = before(x.k, (x.low[j] - x.r.n * top[j]) % (16 * x.r.n) * x.r.step + o, u, x.sets[j], [d for _, d in pts])
            if j in picks:
                x.part[j] = u, gap(x.k, o, [p for p, _ in pts], picks[j][0], picks[j][2]), [p for p, _ in pts]
                e["pi"] = after(x.k, u, x.part[j][1], x.sets[j], picks[j][2], x.J.centres(x.S), [])
            x.n.public[x.sid, j] = e
        js = sorted(x.sets)
        x.u = list(x.J.refined(sid=x.sid, S=x.S, names=[(x.sid, j) for j in js], keeps=[[j in f for j in js] for f in x.fines]))
        if not super().sign(to):
            return False
        for l, f in x.flags.items():
            if isinstance(f, tuple):
                x.J.pairs.add((l, f[1]))
                return False
        a, b, counted = x.J.flagged(sid=x.sid, S=x.S, names=[(x.sid, j) for j in x.live], flags=[[j in x.flags[l] for j in x.live] for l in x.S])
        x.u, x.last_steps = x.u + [a, b], []
        x.counted = [x.live[i] for i in counted]
        x.good, x.p = x.counted[:4], np.array([x.n.public[x.sid, j]["pi"][0] for j in x.counted])
        return True

    def ask(x, js, sent=None, came=None):
        """True once all have answered, and False if the replay holds the request back."""
        x.n.caller, t = x.who, sent or x.n.tick()
        if x.who in x.J.closed or x.paced and x.J.keeps("n replay before a Respond") and any(x.J.least(c[0], t) < len(js) * x.r.D for c in x.cms):
            return False
        for p, c in zip(x.P, x.cms):
            if (p.i, *js) not in x.got and x.J.leaves(cm=c[0], kind="respond", js=tuple(js)):
                out = p.respond(cm=c[0], js=js)
                if out == "wait":
                    x.J.waited(cm=c[0], who=x.who)
                    continue
                gone = out is None or p.i in x.lost
                x.J.note(c[0], "respond", t, None if gone else came or x.n.tick(), len(js))
                if gone:
                    x.J.timer(p.i, x.who)
                    return None
                x.got[p.i, *js] = out
        return [p for p in x.P if (p.i, *js) not in x.got] or True

    def values(x, js, j, claimed=None):
        """The tests and values of an answered attempt in kind 1. claimed holds points that another party sent."""
        (u, delta, pts), (_, _, c), zs = x.part[j], x.pick[j], [x.got[p.i, *js][j] for p in x.P]
        pts = [pts[a] if x.J.keeps("n own points") else (claimed or {}).get(l, pts[a]) for a, l in enumerate(x.S)]
        rho = [residue(x.k, p, x.k.t[l], c, z) for l, p, z in zip(x.S, pts, zs)]
        zbar = [np.concatenate([z, y]).astype(float) for z, y in zip(zs, rho)]
        x.n.public[x.sid, j].update(pi=after(x.k, u, delta, x.sets[j], c, x.J.centres(x.S), zbar), far=[far(x.k, x.sets[j], z, y) for z, y in zip(zs, rho)])
        return zbar

    def combine(x, js, j, claimed=None):
        empty = {p.i for p in x.P if x.got[p.i, *js][j] is None}
        if x.J.keeps("n test of a response"):
            x.J.convicted |= empty
        if empty:      # the Respond got no response
            x.J.close(x.who)
        sig, at = super().combine(js, j, x.pick[j]), x.counted.index(j)
        if x.r.N == x.r.T and not empty:      # the chain has no value for an empty string
            x.values(js, j, claimed)
            x.n.public[x.sid, j]["ok"] = sig is not None
            x.last_steps.append(x.J.answered(sid=x.sid, S=x.S, name=(x.sid, j), at=at, p=x.p))
        x.p[at] = sig is not None
        return sig


@lru_cache(None)
def store(number, count, wide=1, push=0, long=None, claim=False, honest=2):
    """Attempts of full sessions in which all keep, flag and answer: their public values, and the chances of each party. Cheaters are all parties but honest."""
    n, k, out = Scene(number + count), held(number, long), []
    P, J = [n.start(i, [k], True, Stored) for i in range(k.row.T)], Judge(n, k)
    for p in P:
        p.wide, p.push = (wide, push) if p.i != honest else (1, 0)
    if claim:
        J.phi[long] = -(k.store[long]["x"] >> 10) * np.repeat([0.0, 1.0], [k.row.n1, k.row.n2])
    approve(P, k, b"m")
    for _ in range(count):
        x = Led(n, P, k, J)
        x.ahead() and x.reveal(b"m") and x.sign()
        x.paced = False
        for j in x.sets:
            e = dict(n.public[x.sid, j], keep=[p.states[c[0]]["keep"][j] for p, c in zip(P, x.cms)], alpha=[0.0] * len(P), ok=False, own=(0.0, 0.0))
            if j in x.pick:
                x.ask([j])
                e.update(alpha=[p.alpha(c[0], j) for p, c in zip(P, x.cms)], ok=Run.combine(x, [j], j, x.pick[j]) is not None)
                if k.row.N == k.row.T:
                    zbar = x.values([j], j)
                    rest = sum(z for a, z in enumerate(zbar) if a != honest)
                    e.update(n.public[x.sid, j], own=tuple(phi(k, *x.part[j][:2], x.sets[j], rest, s) for s in (1 + EXTRA, 1)))
            out.append(e)
        for p in P:
            p.states.clear(), p.stored.clear()
        n.public.clear()
    return k, out
