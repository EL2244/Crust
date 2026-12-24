"""The options of Rime with earned responses at once: void coin, value from outside or bound sessions, restored stores, and the books of a coordinator that names.

Run: python3 earned_join_toy.py   (about four minutes)

The processes join those of earned_copies_inputs.py and earned_keys_inputs.py, on a dealt key on small groups, and all their tests run. Plays run at 7 of 10 with a coin of chance 1/4, and honest runs up to 17 of 25 with a chance of 1/16.
The honest coordinator keeps the log, replay, seats and epochs of earned_names_inputs.py, and of its lists the stage of keep bits alone. earned_join_void_length.py plays the stage of responses.
Nonces, responses and the ML-DSA-87 verifier are real. Hashes, KEM, links and the dealer are ideal, a void is a marked vector, and a copy inside a step is a copy at the one place that its play names.
No play of a row may show its event under all rules, and each line counts the plays that show it with the rules of the row dropped. An idle row shows nothing in both cases.
The last checks play two moves on bound sessions that work under all rules, which the proof of Proposition J4 (c) in proofs/rime-earned-properties.md states.
"""
import sys
from functools import reduce

import numpy as np

from _earned_copies_parties import Among, Both, Gates, Moves
from _earned_keys_devices import Device, Hosts, Mine
from _earned_names_parties import Judge
from _inputs_kit import H, controls, flow, step, xor
from _rime_earned_dealt import SIZE, deal
from _rime_earned_lead import approve
from _rime_earned_members import Member, Session
from _rime_earned_parties import formed
from _rime_earned_public import ROWS, num

# the row of the plays on credits: a response costs two Opens, and the ceiling holds four responses
ROWS[35], SIZE[35] = (*ROWS[34][:10], 8, 32, *ROWS[34][12:]), 2
again = lambda c: H("a source that repeats", c)
void = lambda z: z[0] < 0


class Joined(Moves, Hosts):
    """form is date, clock or value for the guards (C21), (C22) and (C23), or bound."""
    B, short, watch, spoil, clock, kappa = 2, 16, False, False, 0, 20

    def place(n, key, gid, i, date, machine, rec, value): return H("seat", n.uses("own key in the seat", key), gid, i, date, machine, rec, n.uses("value in the seat", value))[:n.short]
    def zeros(n): return n.uses("32 zeros", 32, 1)

    def tick(n):
        n.clock += 1
        return n.clock

    def dress(n, p, bad=None):
        p.__class__ = Tied if n.form == "bound" else Valued
        p.__dict__.update(dict(dict(bad=bad, offers=set(), hand=[], made=0, read={}, now=None, epochs={}, rec=n.rng.bytes(32), outside=n.rng.bytes(16)), **{a: p.__dict__[a] for a in ("bad", "outside") if a in p.__dict__}))
        p.disk.setdefault("devices", set())
        return p

    def group(n, k, honest, count=7, form="value", **how):
        n.form, n.voids, n.J, n.want, n.hands = form, set(), Judge(n, k), {}, {}
        P = [n.dress(n.start(i, [k], i not in honest, **how)) for i in range(count)]
        n.date += 1
        return P

    def restore(n, P, k, p, who, bad=None, **more):
        """A new device takes the seat p from these helpers."""
        dep = P[p].deposit(kid=k.gid)
        new = n.dress(n.newcomer(p, k), bad)
        for x in P:
            x.disk["devices"].add((k.gid, p, new.ek, x.i))
        n.date += 1
        return new.restore(record=k.record, dep=dep, boxes=[P[j].help(kid=k.gid, p=p, ek=new.ek) for j in who], **more) and new


class Coin:
    """Respond with a void coin, after all tests. Seats and epochs at Commit. A body holds no value from outside."""

    def coin(s, st, j): return num(H("void", st["tk"], j, s.outside if s.lax("coin from token and attempt") else 0)) % 2 ** s.net.B == 0
    def gamma(s): return s.outside if s.net.form == "value" else None
    def stale(s, st): return st.get("value") != s.gamma()
    def seat(s, gid): return s.net.place(s.disk["stores"][s.keys[gid].pk]["own"], gid, s.i, s.date, s.machine, s.rec, s.gamma())

    def enter(s, gid):
        """An account is a name with an epoch. A lower epoch is refused, and a higher one erases the states, credits and handles of lower ones."""
        (name, epoch), s.taken = s.net.caller, None
        s.base(gid in s.keys and epoch >= s.epochs.get(name, 0))
        stays = lambda a: a[0] != name or a[1] >= epoch
        s.epochs, s.offers = {**s.epochs, name: epoch}, {h for h in s.offers if stays(h[2])}
        s.states, s.credit = {a: x for a, x in s.states.items() if stays(x["account"])}, {a: x for a, x in s.credit.items() if stays(a[1])}

    @step("cm", "js")
    def respond(s, cm, js):
        """The act of the base, then the value, then the coin. A wait reads the value too."""
        n, st, before = s.net, s.states.get(cm), len(s.net.out)
        out, s.taken = Member.respond(s, cm=cm, js=js), cm
        if out == "wait":
            s.need(value_before_a_wait=not s.stale(st))
        if isinstance(out, dict) and s.corrupt and n.spoil:
            return {j: np.full(len(z), -1) for j, z in out.items()}      # a cheater may send void at will
        if not isinstance(out, dict) or s.corrupt or len(n.out) == before:
            return out
        mine, n.out[before:] = n.out[before:], []
        del s.stored[H(cm, js, None)]
        early = s.lax("value before a void") and all(s.coin(st, j) for j in js)      # the coin comes first, and a void reply skips the test
        s.base(early or not s.stale(st))
        if s.lax("filed after the coin"):
            s.stored[H(cm, js, None)] = out
        n.inside = n.clone(s) if n.watch else None      # a copy between the read and the coin
        gone = [j for j in js if s.coin(st, j)]
        n.out += [x for x in mine if x["j"] not in gone]
        n.voids |= {(st["tk"], j) for j in gone}
        out = s.stored[H(cm, js, None)] = {j: np.full(len(z), -1) if j in gone else z for j, z in out.items()}
        return out

    def extra(s): return s.outside + bytes([s.date]) if s.lax("no value in a body") else b""

    @step("record", "dep", "boxes", "host?")
    def restore(s, record, dep, boxes, host=None):
        """The value and the date are those of the own host. A copy in the body or in the request is dropped."""
        out = Device.restore(s, record=record, dep=dep, boxes=boxes)
        del s.draw      # the record of Draw, under the name of the source of bytes
        if out:
            mine = s.own("values of the own host", s.outside + bytes([s.date]), s.more or host)
            s.outside, s.date = mine[:16], mine[16]
        return out


class Valued(Coin, Both, Device):
    def at(s, cm, now):
        out = super().at(cm, now)
        s.base(now == "respond" or not s.stale(out[0]) or s.__dict__.pop("early", None) == out[0]["value"])      # early: a read from before a copy
        return out

    @step("cm", "list", "total", "fd", "S")
    def open(s, cm, list, total, fd, S):
        sd = Member.open.__wrapped__(s, cm, list, total, fd, S)
        s.need(value_after_the_rise=not s.stale(s.states[cm]))
        return sd

    def books(s, st, gid=None, account=None): return *super().books(st, gid, account), st["value"]

    @step("gid", "st?")
    def commit(s, gid, st=None):
        s.enter(gid)
        s.admit(s.net.caller)
        drawn = s.draw()
        s.base(s.net.date > s.date and st in (None, s.seat(gid)))
        return *s.begin(s.keys[gid], drawn, (s.date, s.net.date if s.net.form == "clock" else s.gamma()), value=s.gamma()), s.seat(gid)


class Tied(Coin, Gates, Device):
    def gated(s, st, view, body, at): return super().gated(st, view, bytes(s.net.zeros()) + body, at)

    @step("gid")
    def offer(s, gid):
        s.enter(gid)
        return Gates.offer.__wrapped__(s, gid)

    @step("gid", "hd", "S", "hds", "st?")
    def commit(s, gid, hd, S, hds, st=None):
        s.enter(gid)
        s.base(st in (None, s.seat(gid)))
        return *Gates.commit.__wrapped__(s, gid, hd, S, hds), s.seat(gid)


class Common:
    """A session with no books. The cheaters lead such sessions."""

    def __init__(x, n, P, k): super().__init__(n, P, k, who=("lead", 0))
    def combine(x, js, j, pick=None): return None if any(void(x.got[p.i, *js][j]) for p in x.P) else super().combine(js, j, pick)

    def commit(x, to=None):
        x.n.caller = x.who
        return x.took(x.calls({}))

    def took(x, out):
        if None in out:
            return False
        x.cms, x.sw = [o[0] for o in out], [o[1] for o in out]
        x.list, x.total = list(x.cms), sum(x.sw) % (16 * x.r.n)
        return True


class Plain(Common, Session):
    def calls(x, more): return [p.commit(gid=x.k.gid, **more.get(p.i, {})) for p in x.P]
    def fits(x, b): return all(formed(d, (x.r.nb,), x.r.nd) for d in b.values())


def forged(out, view, z, search):
    """The reply of cheater 0 with a false tag toward party 6, from the replies of the six cheaters: blind, or after a search for a sum whose pad begins as the true one."""
    true, pad = reduce(xor, (o[1][6] for o in out)), lambda g: flow(z, "gate", view, 6, g)
    g = next((g for g in (H(a) for a in range(search)) if pad(g) == pad(true)), bytes(32))
    return out[0][0], {**out[0][1], 6: xor(out[0][1][6], xor(g, true))}


class Pads(Common, Among):
    """Bound sessions. An account asks each party for two handles and uses the oldest. An opened reply is read only if it begins with its zeros."""
    lie, search = None, 0

    def offers(x):
        hand = x.n.hands.setdefault(x.who, {})
        x.n.caller = x.who
        for p in x.P:
            hand[p.i] = hand.get(p.i) or [p.offer(gid=x.k.gid) for _ in range(2)]
        return hand

    def calls(x, more):
        hand = x.offers()
        x.hds, x.said, x.shown = [hand[p.i].pop(0) for p in x.P], {}, {}
        out = [p.commit(gid=x.k.gid, hd=h, S=x.S, hds=x.hds, **more.get(p.i, {})) for p, h in zip(x.P, x.hds)]
        for p, o in zip(x.P, out):
            hand[p.i] = hand[p.i] + [o[2]] if o else []
        return out

    def clear(x, out, at, name):
        z = x.n.zeros()
        if x.lie == at:
            out[0] = forged(out[:6], x.P[0].states[x.cms[0][0]][name], z, x.search)
        got = super().clear(out, at, name)
        x.seen = [b[z:] if b[:z] == bytes(z) or not x.n.uses("zeros under the pad", True, False) else None for b in got]
        return [bytes(a & 1 for a in b[z:z + x.r.K]) + b[z + x.r.K:] if at == "Refine" else b[z:] for b in got]      # a keep bit is the low bit of its byte

    def fits(x, b):
        """The form of a reply to Refine: bits, digits in range, and zeros where an attempt is not kept."""
        v = np.frombuffer(b[x.r.K:], np.uint16).reshape(-1, x.r.nb)
        return max(b[:x.r.K]) < 2 and (v < x.r.nd).all() and len(v) == len(x.sets) and not any(y.any() for j, y in zip(sorted(x.sets), v) if not b[j])


class Ledger:
    """The honest coordinator. It names seats, raises its epoch, convicts false seeds and forms, enters keep bits, and sends a Respond only if the replay of its log covers it."""

    def commit(x, to=None):
        """A refusal of a named seat or a new seat raises the epoch, and the session starts again under the new one."""
        J, want = x.n.J, x.n.want
        while True:
            x.n.caller = x.who = "lead", J.epoch
            out = x.calls({l: dict(st=a) for l, a in want.items()})
            for l, o in zip(x.S, out):
                if x.who in J.closed:
                    break
                if o is None:
                    J.timer(l, x.who) if want.pop(l, None) else J.suspects.add(l)
                else:
                    want[l] = o[-1]
                    J.seated(l=l, st=o[-1], cm=o[0][0], who=x.who)
            if x.who not in J.closed:
                return x.took(out)

    def send(x, name, to, **msg):
        """A party that refuses is a suspect, and the next Commit names no seat for it."""
        x.n.caller, x.seen = x.who, [None] * len(x.P)
        if x.who in x.n.J.closed or not all([x.n.J.leaves(cm=c[0], kind=name, js=()) for c in x.cms]):
            return None
        out = [getattr(p, name)(**{**msg, "cm": c[0], **(to or {}).get(p.i, {})}) for p, c in zip(x.P, x.cms)]
        for l in (l for l, o in zip(x.S, out) if o is None):
            x.n.J.suspects.add(l)
            x.n.want.pop(l, None)
        if x.n.form != "bound":
            x.seen = [o[0] if o and name == "reveal" else o for o in out]
        return None if any(o is None for o in out) else out

    def came(x, w):
        good = [b is not None and x.n.digest(x.k, w, l, b) == c[w - 1] for l, b, c in zip(x.S, x.seen, x.list)]
        x.n.J.convicted |= {l for l, b, g in zip(x.S, x.seen, good) if b is not None and not g}
        return good

    def open(x, to=None):
        t = x.n.tick()
        super().open(to)
        good = x.came(1)
        for c in (c for c, g in zip(x.cms, good) if g):
            x.n.J.note(c[0], "open", t, x.n.tick())
        return all(good)

    def refine(x, to=None):
        if not super().refine(to) or any(b is None for b in x.seen):
            return False
        bad = {l for l, b in zip(x.S, x.seen) if x.n.J.keeps("form of a reply") and not x.fits(b)}
        x.n.J.convicted |= bad
        return not bad

    def reveal(x, msg):
        sid = H(x.cms)
        x.n.J.filed(sid=sid, msg=msg, seats=x.S)
        for a, (l, f) in enumerate(zip(x.S, x.fines)):
            x.n.J.kept(sid=sid, l=l, place=a, bits=[j in f for j in sorted(x.sets)])
        super().reveal(msg)
        return all(x.came(2))

    def held(x): return any(x.n.J.least(c[0], x.n.tick()) < x.r.D for c in x.cms)

    def leave(x, j):
        """The request on attempt j leaves for all signers. It is charged last until its reply comes."""
        J, t = x.n.J, x.n.tick()
        for c in x.cms:
            J.leaves(cm=c[0], kind="respond", js=(j,))
            J.note(c[0], "respond", t, None, 1)
        x.entry = [J.log[J.seats[c[0]]][-1] for c in x.cms]

    def reply(x, a, j, out):
        """The reply from place a. None under a closed epoch is read."""
        J, l = x.n.J, x.S[a]
        if x.who in J.closed:
            return
        if out == "wait":
            J.waited(cm=x.cms[a][0], who=x.who) if x.n.form != "clock" or not J.keeps("no wait convicts under the clock") else J.timer(l, x.who)
        elif out is None:
            x.n.want.pop(l, None)
            x.entry[a]["came"] = None if J.keeps("a refusal is charged last") else x.n.tick()
            J.timer(l, x.who) if J.keeps("a refusal raises the epoch") else J.suspects.add(l)
        else:
            x.entry[a]["came"], x.got[l, j] = x.n.tick(), out

    def ask(x, j):
        """True once all have answered, False if the replay holds the request back, and None if the session ends."""
        if x.who in x.n.J.closed:
            return None
        if x.held():
            return False
        x.leave(j)
        x.n.caller = x.who
        for a, (p, c) in enumerate(zip(x.P, x.cms)):
            x.reply(a, j, p.respond(cm=c[0], js=[j]))
        return all((l, j) in x.got for l in x.S) or None


class Books(Ledger, Plain): pass
class Tags(Ledger, Pads): pass


def opened(n, P, k):
    for _ in range(4):
        x = (Tags if n.form == "bound" else Books)(n, P, k)
        if x.commit() and x.open():
            return x
    raise RuntimeError("no session opens")


def ready(x, msg=b"m"):
    approve(x.P, x.k, msg)
    return x.steer() and x.refine() and x.reveal(msg) and x.sign() and x.good


def leads(n, P, k, msg, stock=(), most=10 ** 6, L=None):
    """One message: the oldest open session first, one flagged attempt at a time, and further sessions while the replay holds a request back. It ends at a signature, at a conviction or after most requests."""
    stock, L = list(stock), L or dict(asked=0, held=0)
    while L["asked"] < most and not n.J.convicted:
        stock = [x for x in stock if x.who not in n.J.closed]
        x = stock.pop(0) if stock else opened(n, P, k)
        for j in (ready(x, msg) or [])[:4]:
            while (got := x.ask(j)) is False:
                L["held"] += 1
                stock.append(opened(n, P, k))
            L["asked"] += 1
            if not got or L["asked"] >= most:
                break
            if sig := x.combine([j], j):
                return sig


def aims(n):
    """The cheaters ask a copy for each flagged attempt, and name those that did not show a void. The play works if they are right 24 times in a row."""
    k, right = deal(31), 0
    P = n.group(k, (6,))
    while right < 24:
        x = Plain(n, P, k)
        x.commit() and x.open() and ready(x)
        for j in x.flags[6]:
            if n.clone(P[6]).respond(cm=x.cms[6][0], js=[j]) is None:
                if P[6].coin(P[6].states[x.cms[6][0]], j):
                    return False
                right += 1
    return True


def both(n):
    """Bound sessions beside a sound signer: copies from after Sign are asked for one attempt."""
    k = deal(34)
    P = n.group(k, (5, 6), form="bound")
    x = Pads(n, P, k)
    x.commit() and x.open() and ready(x)
    for j in x.flags[6]:
        for _ in range(8):
            n.clone(P[6]).respond(cm=x.cms[6][0], js=[j])
    return bool(n.voids & {(o["tk"], o["j"]) for o in n.out})


def twins(n, asked=False):
    """A device signs and hands its seat to a new one, or two new ones follow each other on requests that name one value and date. The source repeats, and the names are equal."""
    k = deal(34)
    P = n.group(k, (6,), bad=again)
    new = lambda: n.restore(P, k, 6, [6], again, **(dict(host=bytes(17)) if asked else {}))
    for msg, p in ((b"m", new if asked else lambda: P[6]), (b"other", new)):
        x = Plain(n, P[:6] + [p()], k)
        assert x.commit() and x.open() and ready(x, msg)
    return n.twice()


def filed(n):
    """A copy from between the read and the coin gets the request again."""
    k, n.watch = deal(34), True
    P = n.group(k, (6,))
    for _ in range(4):
        x = Plain(n, P, k)
        x.commit() and x.open() and ready(x)
        for j in x.good:
            first = P[6].respond(cm=x.cms[6][0], js=[j])[j]
            second = n.inside.respond(cm=x.cms[6][0], js=[j])
            if void(first) and second and not void(second[j]):
                return True
    return False


def goes_on(n, P, k, stock):
    """The coordinator goes on for two requests, which the cheaters answer with voids."""
    n.spoil = True
    leads(n, P, k, b"m", stock, 2)
    return 6 in n.J.convicted


def restored(n):
    """An honest process earns a credit and is restored. Its true wait meets the replay."""
    k = deal(35)
    P = n.group(k, (6,))
    stock = [opened(n, P, k)]
    P[6] = n.clone(P[6])
    return goes_on(n, P, k, stock)


def chosen(form):
    """The adversary chooses the bytes of two starts, so that the seat values agree (cut to three bytes). It knows date, names and the value from outside, which no premise hides. The first earns, and the second waits."""
    def play(n):
        k, n.short = deal(35), 3
        P = n.group(k, (6,), form=form)
        p = P[6]
        value = lambda date, r: n.place(0, k.gid, 6, date, p.machine, r, p.gamma())
        seen = {value(p.date, H(1, a)): H(1, a) for a in range(20000)}
        later = next(H(2, a) for a in range(20000) if value(n.date, H(2, a)) in seen)
        p.rec = seen[value(n.date, later)]
        stock = [opened(n, P, k)]
        P[6] = n.dress(n.start(6, [k]))
        P[6].rec, P[6].outside, n.date = later, p.outside, n.date + 1
        return goes_on(n, P, k, stock)
    return play


def idle(form, back=True):
    """Under the clock at Commit or in bound sessions an idle copy shares the seat value. The parent earns, and the copy waits. If back is false the parent stays."""
    def play(n):
        k = deal(35)
        P = n.group(k, (6,), form=form)
        form == "bound" and Tags(n, P, k).offers()
        old = n.clone(P[6])
        stock = [opened(n, P, k)]
        P[6], n.date = old if back else P[6], n.date + 1
        return goes_on(n, P, k, stock)
    return play


def stale(n):
    """A copy from before the last Open gets the request of its parent."""
    k = deal(35)
    P = n.group(k, (6,))
    x = opened(n, P, k)
    assert ready(x) and x.held()
    old = n.clone(P[6])
    opened(n, P, k)
    P[6] = old
    x.ask(x.good[0])
    return 6 in n.J.convicted


def inside(n):
    """A copy inside Open, after its first read of the value. The copy sends the seed, and a Respond on another state reaches the parent before its rise."""
    k = deal(35)
    P = n.group(k, (6,))
    x, y = opened(n, P, k), Books(n, P, k)
    assert ready(x) and y.commit()
    parent, P[6] = P[6], n.clone(P[6])
    P[6].early = parent.outside
    y.open()
    P[6] = parent
    while x.ask(x.good[0]) is False:
        opened(n, P, k)
    return 6 in n.J.convicted


def queued(n):
    """Four requests on four messages wait in both lines. The copy refuses them at once, and the parent runs them after further Opens at its ceiling."""
    k = deal(35)
    P = n.group(k, (6,))
    xs = [opened(n, P, k) for _ in range(8)]
    for x in xs[:4]:
        assert ready(x, H(x.cms)) and not x.held()
        x.leave(x.good[0])
        for a in range(6):
            x.reply(a, x.good[0], P[a].respond(cm=x.cms[a][0], js=x.good[:1]))
    other = n.clone(P[6])
    for x in xs[:4]:
        x.reply(6, x.good[0], other.respond(cm=x.cms[6][0], js=x.good[:1]))
    y = opened(n, P, k) if xs[4].who in n.J.closed else xs[4]
    assert ready(y)
    for _ in range(4):
        y.held() and opened(n, P, k)
    n.caller = xs[0].who
    for x in xs[:4]:
        P[6].respond(cm=x.cms[6][0], js=x.good[:1])
    y.ask(y.good[0])
    return 6 in n.J.convicted


def garbled(n, at, search=0):
    """A false tag toward party 6 in one session. Gives whether the session went on to flags, and whether the keep bits of party 6 were charged below their true value."""
    k = deal(0)
    x = Tags(n, n.group(k, (6,), form="bound"), k)
    x.lie, x.search = at, search
    approve(x.P, k, b"m")
    went = x.commit() and x.open() and x.steer() and x.refine()
    fair = went and (x.r.K * (1 - n.J.keep) - len(x.sets) + len(x.P[6].states[x.cms[6][0]]["kept"])) / x.r.M ** x.r.T
    went = went and x.reveal(b"m") and x.sign()
    return went, any(y[:2] == ("keep", 6) and y[2] < fair - 1e-9 for y in n.J.notes)


def false(at, search=0): return lambda n: garbled(n, at, search) and 6 in n.J.convicted
def drops(n): return any(garbled(n, "Refine")[1] for _ in range(4))


def honest(got, form, number, count):
    """A store is restored by T helpers. Before each message one signer is set back to an idle copy on a source that repeats."""
    def run(n):
        k, good, n.B = deal(number), 0, 4
        r, L = k.row, dict(asked=0, held=0)
        P = n.group(k, range(r.N), r.N, form)
        P[0] = n.restore(P, k, 0, range(r.N - r.T, r.N))
        idle = [n.clone(p) for p in P]
        for m in range(count):
            S = [0, *sorted(n.rng.choice(range(1, r.N), r.T - 1, replace=False).tolist())]
            for p in P:
                p.bad = None
            P[S[m % r.T]] = n.clone(idle[S[m % r.T]])
            P[S[m % r.T]].bad = again
            sig = leads(n, [P[i] for i in S], k, b"%d" % m, L=L)
            good += n.verify(k.gid, k.record, b"%d" % m, sig) and not n.verify(k.gid, k.record, b"another", sig)
        got.append((form, r.T, r.N, k.nums["h"], good, count, L["asked"], len(n.voids), L["held"], n.J.epoch))
        return good == count and not (n.twice() or n.false or n.uncovered() or n.J.named | n.J.convicted or any(not y["share"] for y in n.out))
    return run


if __name__ == "__main__":
    ok, got = [], []

    def check(name, holds):
        ok.append(bool(holds))
        print("ok  " if holds else "FAIL", name, flush=True)
    table = [("value before a void", "a void reply too waits for the test of the value from outside: cheaters aim at attempts that are not void", [aims]),
             ("filed after the coin", "the reply is filed after the coin: a void attempt answers from the store of a copy", [filed]),
             ("coin from token and attempt", "the coin reads token and attempt alone: a void attempt answers in another copy", [both]),
             ("values of the own host", "a new device takes value and date from its own host: requests name them for two devices, and a nonce is tested twice", [lambda n: twins(n, True)]),
             ("values of the own host, no value in a body", "this rule and no value or date in a body, together: the same, with no such request", [twins]),
             ("value in the seat", "the seat hashes the value: a true wait is convicted", [restored]),
             ("own key in the seat", "the seat value is under the own key: chosen bytes under the date alone and under the value, the same", [chosen("date"), chosen("value")]),
             ("value after the rise", "Open reads the value after the rise: a copy inside Open, the same", [inside]),
             ("value before a wait", "a wait leaves after a read of the value: an old copy waits, and its party is convicted", [stale]),
             ("zeros under the pad", "an opening is read only on its zeros: a conviction for a false seed at Open, and for a false form at Refine", [false("Open"), false("Refine")]),
             ("zeros under the pad, form of a reply", "this rule and the test of the form at Refine, together: false drops are charged", [drops]),
             ("32 zeros", "32 zeros, and not one: a search on the known pad, a false conviction", [false("Open", 3000)]),
             ("no wait convicts under the clock", "no wait convicts under the clock at Commit: an idle copy is convicted", [idle("clock")]),
             ("a refusal raises the epoch, a refusal is charged last", "a refused Respond raises the epoch and is charged last, together: a true wait is convicted", [queued])]
    alone = [("no value in a body", "the rule on the body alone", [twins]), ("zeros under the pad", "the zeros alone, for false drops", [drops]), ("form of a reply", "the test of the form alone", [drops]),
             ("a refusal raises the epoch", "the raise alone", [queued]), ("a refusal is charged last", "the late charge alone", [queued])]
    Mine.files = {"earned_join_toy.py"}
    controls(check, table, alone, [honest(got, *x) for x in (("value", 0, 6), ("value", 8, 4), ("value", 9, 2), ("value", 10, 1), ("bound", 0, 4), ("bound", 8, 3))], Joined)
    for at in ("Open", "Refine", "Reveal", None):
        n = Joined(7)
        went, low = garbled(n, at)
        check("under all rules, bound sessions with names: %s, with no false charge, and nobody is convicted, named or a suspect" % ("a false tag at %s ends the session" % at if at else "on true tags the session goes on"), bool(went) == (at is None) and not low and not n.J.pointed())
    check("under all rules, bound sessions with names: an idle copy waits and its party is convicted, and with no copy in use it is not", idle("bound")(Joined(8)) and not idle("bound", False)(Joined(8)))
    for x in got:
        print("   %s, %d of %d, groups of %d: %d of %d pass the stock verifier, on %d requests with %d voids; %d held back, %d raises of the epoch" % x)
    print("%d rows with %d plays, and %d idle rows" % (len(table), sum(len(r[2]) for r in table), len(alone)))
    print("%d of %d checks hold" % (sum(ok), len(ok))); sys.exit(0 if all(ok) else 1)
