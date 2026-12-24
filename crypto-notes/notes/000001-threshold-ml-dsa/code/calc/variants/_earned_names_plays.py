"""Plays and honest runs of earned_names_inputs.py. Long plays draw attempts from a store of full sessions, and draw the coins to keep and to flag again."""
from copy import copy
from functools import lru_cache

import numpy as np

from _earned_names_chain import ideal_of
from _earned_names_parties import Judge, Led, Named, Scene, held, store
from _inputs_kit import step
from _rime_earned_lead import approve
from _rime_earned_public import ML

A = lambda **how: store(41, 30 if not how else 8, **how)
B = lambda: store(42, 16, honest=1)


def light(n, base, count, honest=2, K=8, M=1.52, keep=None, balk=None, hold=None, flag=None, skip=None, again=None, mute=None, came=None, under=None, until=None, log=None):
    """Sessions on stored attempts. No message travels here. The moves keep, balk, hold, flag, mute, came, skip and again are those of all parties but honest.
    A move sees the live set and whether a request follows. It sees other values of the honest party only where a rule on links, lengths or acts is dropped. With no move these parties draw ideal coins."""
    (k, recs), signed, rng = base, 0, n.rng
    r = copy(k.row)
    r.K, r.M, T = K, M, r.T
    J, bad, n.public = Judge(n, k, r), [a for a in range(T) if a != honest], dict(enumerate(recs))
    J.asked, J.done = 0, []
    for sid in range(count):
        if (until or (lambda J: J.named | J.convicted))(J):
            return signed, sid, J
        js = rng.integers(len(recs), size=K).tolist()
        keeps = rng.random((T, K)) < np.array([recs[j]["keep"] for j in js]).T
        if keep:
            keeps[bad] = keep(n, sid)
        if balk and balk(n, n.uses("n private at Refine", n.uses("n filling", None, keeps[honest].sum()), keeps[honest].sum())):
            J.suspects.add(bad[0])
            continue
        msg, seats = under(sid) if under else (signed, 0)
        J.filed(sid=sid, msg=msg, seats=seats)
        for a in range(T):
            J.kept(sid=sid, l=a, place=a, bits=keeps[a].tolist())
        if hold and hold(keeps.all(0)):
            J.suspects.add(bad[0])
            continue
        u = list(J.refined(sid=sid, S=list(range(T)), names=js, keeps=keeps.tolist()))
        live = [j for j, x in zip(js, keeps.all(0)) if x]
        own = np.array([recs[j]["alpha"][honest or 0] for j in live]) * k.row.M / M
        flags = rng.random((T, len(live))) < (np.array([recs[j]["alpha"] for j in live]).reshape(-1, T).T * k.row.M / M if honest is None else 1 / M)
        if honest is not None:
            flags[honest] = rng.random(len(live)) < own
        if flag:
            val = np.array([recs[j]["pi"][0] for j in live])
            early = val <= val[flags[honest]].max(initial=-1)      # An early request names the best attempt that the honest party flagged, so it refused all that rank higher.
            flags[bad] = flag(n, sid, [recs[j] for j in live], n.uses("n private at Sign", n.uses("n all replies in", None, n.uses("n acts read no open stage", None, early)), flags[honest]))
        if mute and mute(n, n.uses("n acts read no open stage", None, not (flags[honest] & flags[bad[0]]).any())):
            J.suspects.add(bad[-1])
            continue
        a, b, counted = J.flagged(sid=sid, S=list(range(T)), names=live, flags=flags.tolist(), came=came(flags[bad]) if came else None)
        for _ in range(again(counted) if again else 0):
            J.flagged(sid=sid, S=list(range(T)), names=live, flags=flags.tolist())
        p, done, last = np.array([recs[live[i]]["pi"][0] for i in counted]), False, 0
        for at, e in enumerate(recs[live[i]] for i in counted[:4]):
            if skip and skip(n, n.uses("n private at Respond", None, e["pi"][honest + 1] - e["pi"][honest])):
                J.suspects.add(bad[0])
                break
            J.asked += 1
            if k.row.N == T:
                last += J.answered(sid=sid, S=list(range(T)), name=live[counted[at]], at=at, p=p)
            p[at] = done = e["ok"]
            if done:
                break
        signed += done
        J.done.append(done)
        if log is not None:
            log.append(u + [a, b, last, done])
    return signed, count, J


@lru_cache(None)
def usual(kind, K, M):
    """The share of honest sessions that sign."""
    signed, count, _ = light(Scene(7), kind(), 1500, None, K, M, until=lambda J: False)
    return signed / count


def framed(count, honest=4, **moves):
    """Party 4 is honest and last in the order, unless said. The play works if the honest party is named, and it goes on after other names."""
    def play(n): return honest in play.run(n)[2].named
    play.honest, play.run = honest, lambda n: light(n, A(), count, honest, until=lambda J: honest in J.named, **moves)
    return play


def hidden(count, under, base=A, kind=A, start=lambda n, k: False, K=8, M=1.52, **moves):
    """The play works if under this share of the usual sessions sign and nobody is named, convicted or a suspect."""
    def play(n):
        if start(n, base()[0]):
            return False
        signed, done, J = light(n, base(), count, K=K, M=M, **moves)
        return done == count and not J.pointed() and signed < under * usual(kind, K, M) * count
    return play


# moves on stored attempts
def against(n, sid, recs, seen): return n.rng.random(len(recs)) < .4 if seen is None else ~seen
def few(count): return lambda n, sid, recs, seen: np.arange(len(recs)) < count
def by_one(flag): return lambda n, sid, recs, seen: flag(n, sid, recs, seen)[None] | (np.arange(4)[:, None] != sid % 4)      # One cheater refuses, in turns.
def keep_all(*a): return True
def always(*a): return True
def turns(n, sid, *seen): return (np.arange(8)[None] + sid) % 4 != np.arange(4)[:, None]
def unless_few(n, count): return n.rng.random() < .5 if count is None else count > 6


def arcs(f, M):
    def flag(n, sid, recs, seen):
        x, r = n.rng.random(len(recs)), 1 - 1 / M
        return (x[None] - r * np.arange(f)[:, None]) % 1 >= r
    return flag


def choosy(n, sid, recs, seen, f=4, M=1.52):
    """All flag where their own noise lowers the chance most, on the share 1 / M^f of attempts. Elsewhere they draw honest coins, given that one refuses."""
    edge, out = np.quantile([e["own"][0] - e["pi"][0] for e in A()[1]], M ** -f), np.ones((f, len(recs)), bool)
    for j, e in enumerate(recs):
        while e["own"][0] - e["pi"][0] > edge and out[:, j].all():
            out[:, j] = n.rng.random(f) < 1 / M
    return out


def blocks(M):
    """One cheater refuses all, in turns, and the others draw ideal coins."""
    return lambda n, sid, recs, seen: (n.rng.random((4, len(recs))) < 1 / M) & (np.arange(4)[:, None] != sid % 4)


def banks(n):
    """Party 4 flags all for 600 sessions and none for 90."""
    (k, recs), turn = A(), 600
    flag = lambda n, sid, recs, seen: np.concatenate([n.rng.random((3, len(recs))) < 1 / 1.52, np.full((1, len(recs)), sid < turn)])
    _, done, J = light(n, (k, recs), turn + 90, 0, flag=flag, under=lambda sid: (sid, 0), until=lambda J: 4 in J.named)
    return done == turn + 90 and not J.pointed()


def drains(base):
    """Cheaters flag all and spoil most responses. The play works if a signature takes over three responses and nobody is pointed at."""
    def play(n):
        signed, done, J = light(n, base(), 700, flag=few(8))
        return done == 700 and not J.pointed() and J.asked > 3 * signed
    return play


def picky(under):
    """Party 4 refuses all in each fifth session and flags all in the others."""
    def play(n):
        flag = lambda n, sid, recs, seen: np.concatenate([n.rng.random((3, len(recs))) < 1 / 1.52, np.full((1, len(recs)), sid % 5 > 0)])
        _, done, J = light(n, A(), 800, 0, flag=flag, under=under)
        return done == 800 and not J.pointed() and not any(J.done[::5])
    return play


def claims(n, k):
    J = Judge(n, k)
    J.fraction(l=3, phi=-(k.store[3]["x"] >> 10) * np.repeat([0.0, 1.0], [k.row.n1, k.row.n2]))
    return J.convicted


# moves in full sessions
class Liar(Named):
    """Keeps and flags all attempts, or, if careful, draws ideal coins for both."""
    lie, careful = None, False

    @step("gid", "st?")
    def commit(s, gid, st=None):
        cm, sw, seat = Named.commit.__wrapped__(s, gid, st)
        return (cm[0], s.fresh(32)) if s.lie == "second digest" else cm, sw, s.fresh(16) if s.lie == "seat" else seat[::-1] if s.lie == "moved" else seat

    @step("cm", "list", "total", "fd", "S?")
    def open(s, **msg):
        sd = Named.open.__wrapped__(s, **msg)
        return s.fresh(32) if s.lie == "seed" else sd

    @step("cm", "seeds", "named")
    def refine(s, cm, **msg):
        out, fill = Named.refine.__wrapped__(s, cm, **msg)
        return {j: d for j, d in out.items() if not s.careful or s.net.rng.random() < ideal_of(s.states[cm]["key"].row.number)[1]}, fill

    @step("cm", "ctx", "msg", "live", "fine")
    def reveal(s, **msg):
        sd, tags = Named.reveal.__wrapped__(s, **msg)
        return sd, {l: s.fresh(32) if s.lie == "tag" else t for l, t in tags.items()}

    @step("cm", "seeds", "tags?")
    def sign(s, cm, **msg): return [j for j in Named.sign.__wrapped__(s, cm, **msg) if not s.careful or s.net.rng.random() < 1 / s.states[cm]["key"].row.M]

    @step("cm", "js")
    def respond(s, cm, js):
        out = Named.respond.__wrapped__(s, cm, js)
        if s.lie == "empty":
            return dict.fromkeys(js)
        return "wait" if s.lie in ("wait", "seat") else {j: (z + 1000) % 2 ** 20 if s.lie == "mask" else z + 1000 for j, z in out.items()} if s.lie in ("far", "mask") else out


def group(n, number=41, lie=None, S=None, **how):
    """Party 0 is honest, and the last one lies."""
    k = held(number)
    P = [n.start(i, [k], i > 0, Liar if i else Named, **(how if i == 0 else {})) for i in S or range(k.row.T)]
    P[-1].lie = lie
    approve(P, k, b"m")
    return k, P, Judge(n, k)


def session(n, P, k, J, want=None, who="lead"):
    x = Led(n, P, k, J, want, who)
    x.ready = x.ahead() and x.reveal(b"m") and x.sign()
    return x


def opened(n, count):
    """New processes on row 43 and a new coordinator, with count sessions. Each has an attempt that all flagged."""
    while True:
        k, P, J = group(n, 43)
        xs = [session(n, P, k, J) for _ in range(count)]
        if all(x.good for x in xs):
            return k, P, J, *xs


def spend(*xs):
    """Asks for the first attempt of each session. On row 41 a session earns one response, and on row 43 two sessions do."""
    for x in xs:
        x.good and x.ask(x.good[:1])


def lying(lie, count=1, number=41, S=None, works=None, turns=False):
    """With no other test the cheaters are careful, and the play works if ten or more requests were due, none signed and nobody is pointed at."""
    def play(n):
        k, P, J = group(n, number, lie, S)
        want, sigs = {}, []
        for i in range(count):
            if J.pointed():
                break
            for p in P[1:]:
                p.careful, p.lie = not works, (lie if p.i == 1 + i % 4 else None) if turns else p.lie
            x = session(n, P, k, J, want, ("lead", J.epoch) if J.epoch else "lead")
            want.update(zip(x.S, getattr(x, "st", ())))
            sigs += [x.ask([j]) is True and x.combine([j], j) for j in x.good[:1]] if x.ready else []
        return works(J, P, sigs) if works else len(sigs) >= 10 and not any(sigs) and not J.pointed()
    return play


def full(n):
    """The credit stands at its ceiling. An Open and a Respond cross, and four more requests follow."""
    k, P, J = group(n)
    xs, y = [session(n, P, k, J) for _ in range(4)], Led(n, P, k, J)
    y.commit()
    t = n.tick()
    y.open(sent=t, came=t + 3)
    xs[0].ask(xs[0].good[:1], sent=t + 1, came=t + 2)
    n.clock += 4
    y.steer() and y.refine() and y.reveal(b"m") and y.sign()
    spend(*xs[1:], y)
    return 0 in J.convicted


def crossed(n):
    """An Open has left and has not yet run."""
    k, P, J, x = opened(n, 1)
    y = Led(n, P, k, J)
    y.commit()
    for c in y.cms:
        J.note(c[0], "open", n.tick(), n.clock + 99)
    spend(x)
    return 0 in J.convicted


def hasty(n):
    k, P, J, x = opened(n, 1)
    spend(x)
    return 0 in J.convicted


def flying(n):
    """A Respond has run, and its replies are on the way when another session asks."""
    k, P, J, x, y = opened(n, 2)
    x.ask(x.good[:1], came=n.clock + 99)
    spend(y)
    return 0 in J.convicted


def twice(n):
    """The coordinator tries to send Open again. The hosts would answer with their stored replies."""
    k, P, J, x = opened(n, 1)
    x.open()
    spend(x)
    return 0 in J.convicted


def refused(n):
    """The host has let a state expire, and Open meets a refusal."""
    k, P, J, x = opened(n, 1)
    y = Led(n, P, k, J)
    y.commit() and P[0].expire(cm=y.cms[0][0])
    t = n.tick()
    y.open() or [J.note(c[0], "open", t, n.tick(), seed=c is not y.cms[0]) for c in y.cms]
    spend(x)
    return 0 in J.convicted


def moved(n):
    """The coordinator takes a new epoch."""
    k, P, J = group(n, 43)
    session(n, P, k, J)
    spend(session(n, P, k, J, who=("lead", 1)))
    return 0 in J.convicted


def late(step):
    """A request of the old epoch arrives after a session of the new one has opened."""
    def play(n):
        k, P, J = group(n)
        x = session(n, P, k, J)
        J.timer(0, x.who)
        y = session(n, P, k, J, who=("lead", 1))
        n.caller = x.who
        if step == "commit":
            P[0].commit(gid=k.gid)
            spend(y)
        elif P[0].respond(cm=x.cms[0][0], js=x.good[:1]) == "wait":
            J.waited(cm=x.cms[0][0], who=x.who)
        return 0 in J.convicted
    return play


def kept_back(l):
    """The replay holds a Respond back. Then party 0 starts again and refuses a Commit that names its old seat, or the liar 4 answers it with a new seat, which it keeps.
    The play works if four more sessions open, the held Respond does not leave, and this party is only a suspect. After a raise the request goes to a session of the new epoch."""
    def play(n):
        for _ in range(20):
            k, P, J = group(n, 43)
            x = session(n, P, k, J)
            if x.good and x.ask(x.good[:1]) is False:
                break
        if l:
            P[l].lie = "moved"
        else:
            P[0] = n.start(0, [k], False, Named, machine=1)
        Led(n, P, k, J, dict(zip(x.S, x.st))).commit()
        opened = 0
        for _ in range(5):
            y = session(n, P, k, J, who=("lead", J.epoch) if J.epoch else "lead")
            if y.ready:
                opened, x = opened + 1, x if x.good and x.who not in J.closed else y
                if x.good and x.ask(x.good[:1]) is not False:
                    return False
        return opened >= 4 and J.suspects == {l} and not J.named | J.convicted
    return play


def new_log(n):
    """The coordinator starts again with no log, and Responds of the old log arrive late."""
    k, P, J = group(n)
    xs, J = [session(n, P, k, J) for _ in range(4)], Judge(n, k)
    y = session(n, P, k, J, who=("lead", 1) if J.keeps("n a start raises the epoch") else "lead")
    n.caller = "lead"
    for x in xs:
        P[0].respond(cm=x.cms[0][0], js=x.good[:1])
    spend(y)
    return 0 in J.convicted


def resent(more, works):
    """The response of party 0 is on the way, its host drops the stored reply, and the coordinator tries to ask again, through its replay and log. more further sessions have opened."""
    def play(n):
        k, P, J = group(n)
        x = [session(n, P, k, J) for _ in range(1 + more)][0]
        x.ask(x.good[:1], came=n.clock + 99)
        del x.got[0, x.good[0]]
        P[0].stored.clear()
        x.ask(x.good[:1])
        return works(J)
    return play


def dry(n):
    """Replies of the liar are lost. The play works if six more sessions open, no request leaves, and the liar is only a suspect."""
    k, P, J = group(n)
    for x in [session(n, P, k, J) for _ in range(4)]:
        x.lost = {4}
        x.ask(x.good[:1])
    more = [session(n, P, k, J, who=("lead", J.epoch) if J.epoch else "lead") for _ in range(6)]
    return all(x.ready and x.ask(x.good[:1]) is False for x in more) and J.suspects == {4} and not J.named | J.convicted


def second(stopped, machine):
    """Party 0 starts again after two sessions, in which it has earned more than the new process. Commits name the last seats. A session of the stock meets a refusal at Refine, so the next Commit names none."""
    def play(n):
        n.stopped = stopped
        k, P, J = group(n, 43)
        want = {}
        session(n, P, k, J, want), session(n, P, k, J, want)
        y = Led(n, P, k, J, want)
        y.commit() and y.open()
        P[0] = n.start(0, [k], machine=machine)
        y.steer() and y.refine() or want.pop(0)
        x = session(n, P, k, J, want)
        spend(x if x.ready else session(n, P, k, J, want, ("lead", J.epoch) if J.epoch else "lead"))
        return 0 in J.convicted
    return play


def narrow(n):
    n.width = 2 ** 17.5
    k, P, J = group(n)
    for _ in range(3):
        x = session(n, P, k, J, who=("lead", J.epoch) if J.epoch else "lead")
        x.ask(x.good[:1]) is True and x.combine(x.good[:1], x.good[0])
    return 0 in J.convicted


def points(n):
    k, P, J = group(n)
    x = session(n, P, k, J)
    x.ask(x.good[:1])
    x.combine(x.good[:1], x.good[0], {0: x.part[x.good[0]][2][0] + 400000})
    return 0 in J.convicted


def parity(n):
    """The cheaters 1 and 3 at 3 of 5 ask party 0 for a fraction, which it forms on the set of the first three. They take off their own pieces, and the estimates that the game hands out."""
    k, P, J = group(n, 42, S=(0, 1, 3))
    got, S, hidden = P[0].fraction(gid=k.gid), {0, 1, 2}, k.store[0]["pieces"][1, 3]
    pieces, est = {**k.store[1]["pieces"], **k.store[3]["pieces"]}, {G: e for x in k.store for G, e in x["est"].items()}
    known = sum(x / len(S - set(U)) for U, x in pieces.items() if 0 not in U) - sum(e * (k.w.get((len(G), len(set(G) & S) - 1), 0) / 2 ** 16) for G, e in est.items() if 0 in G)
    return got is not None and bool(((np.rint((got - known / 1024) * 2048).astype(np.int64) + 512 >> 10) % 2 == (hidden + 512 >> 10) % 2).all())


def routed(n):
    """The host hands a Commit to another process of party 0."""
    k, P, J = group(n)
    x = session(n, P, k, J)
    y = session(n, [n.start(0, [k], machine=1)] + P[1:], k, J, dict(zip(x.S, x.st)))
    return 0 in J.convicted or y.ready and not J.suspects


def short(change):
    def play(n):
        k, P, J = group(n)
        for _ in range(3):
            x = session(n, P, k, J)
            change and J.fraction(l=4, phi=n.rng.random(k.row.n1 + k.row.n2))
            x.ask(x.good[:1]) is True and x.combine(x.good[:1], x.good[0])
        return 0 in J.named | J.convicted
    return play


def rows():
    wide, wider, push, long, claim = (lambda how=how: A(**how) for how in (dict(wide=1.6), dict(wide=4), dict(push=5), dict(long=3), dict(long=3, claim=True)))
    table = [
        ("n private at Sign", "named: cheaters flag where the honest party refused", [framed(300, flag=by_one(against))]),
        ("n all replies in, n acts read no open stage", "named: the same, above the attempt of an early request, with both rules dropped", [framed(600, flag=by_one(against))]),
        ("n private at Respond", "named: cheaters answer only where the honest response lowers the value", [framed(12000, keep=keep_all, skip=lambda n, seen: n.rng.random() < .5 if seen is None else seen > -.05)]),
        ("n private at Refine", "named: cheaters refine only where the honest party dropped, and then keep their second seeds", [framed(1500, keep=keep_all, balk=unless_few, hold=always)]),
        ("n filling", "named: the same, by the length of its reply", [framed(1500, keep=keep_all, balk=unless_few, hold=always)]),
        ("n keeps alone", "named: cheaters keep their second seeds where the honest party kept seven or more, and else their flags", [framed(3000, keep=keep_all, hold=lambda live: live.sum() > 6, mute=always)]),
        ("n once", "named: flags come again where no request followed", [framed(300, flag=by_one(few(1)), again=lambda counted: 3 * (not counted))]),
        ("n order reads no flags", "named: the order follows the counts of flags, at K 3 with no move, and at K 8 where cheaters set four and do not respond", [framed(4000, 0, K=3), framed(4000, keep=keep_all, flag=few(4), skip=always)]),
        ("n acts read no open stage", "named: the coordinator moves on once no attempt can pass, and a cheater answers only then", [framed(600, flag=few(1), mute=lambda n, seen: n.rng.random() < .5 if seen is None else not seen)]),
        ("n a state rises once, n a request leaves once", "convicted: a repeated Open, with both rules dropped", [twice]),
        ("n a rise needs its seed", "convicted: a refused Open, and one that has not yet run", [refused, crossed]),
        ("n replay before a Respond", "convicted: a request beyond the credit", [hasty]),
        ("n rises early", "convicted: a rise that the ceiling took", [full]),
        ("n open requests are charged", "convicted: a reply on the way", [flying]),
        ("n a request leaves once", "the honest party alone is pointed at: it refuses a copy after its host dropped the stored reply", [resent(1, lambda J: J.pointed() == {0})]),
        ("n highest epoch, n only lower epochs are forgotten", "convicted: a late Commit of the old epoch takes the credit of the new one, with both rules dropped", [late("commit")]),
        ("n a start raises the epoch", "convicted: late Responds beside a new log", [new_log]),
        ("n a refused seat raises the epoch, n a new seat raises the epoch", "held back beside a suspect: a request from before a restart, with both rules dropped", [kept_back(0)]),
        ("n a new seat raises the epoch", "held back beside a suspect: a request from before a claimed restart", [kept_back(4)]),
        ("n old epochs are not read, n a higher epoch erases states", "convicted: a late Respond of the old epoch meets its state, with both rules dropped", [late("respond")]),
        ("n count for each account", "convicted: the rises of an old epoch", [moved]),
        ("n a new epoch after a lost reply", "held back beside a suspect: all requests after lost replies", [dry]),
        ("n count for each seat, n a new seat raises the epoch", "convicted: one count for two processes, with both rules dropped", [second(False, 0)]),
        ("n bytes in the seat", "convicted: a restart on a stopped clock", [second(True, 0)]),
        ("n bytes in the seat, n date in the seat", "convicted: a restart, with both rules dropped", [second(False, 0)]),
        ("n bytes in the seat, n names in the seat", "convicted: two machines at one date, with both rules dropped", [second(True, 1)]),
        ("n twenty bits", "convicted: a response in the shorter field, with both fields cut", [narrow]),
        ("n own points", "convicted: a point that another party sent", [points]),
        ("n a refusal names the sender", "the honest party alone is pointed at after a false tag", [lying("tag", 1, 42, (0, 1, 3), lambda J, P, s: J.pointed() == {0} and not J.pairs)]),
        ("n chain on keeps", "hidden: drops in turns", [hidden(300, .1, keep=turns)]),
        ("n chain on digits", "hidden: digits that wrap", [hidden(300, .3, push)]),
        ("n chain on flags", "hidden: refusals on arcs at the honest rate, at 5 of 5 and under masks at 3 of 5", [hidden(600, .1, flag=arcs(4, 1.52)), hidden(800, .85, B, B, K=4, M=1.6, honest=1, flag=arcs(2, 1.6))]),
        ("n chain on responses", "hidden: flags where own noise spoils, wide noise, a long key part", [hidden(2200, .8, flag=choosy), hidden(1400, .8, wide), hidden(400, .8, long)]),
        ("n four in the value, n lists on requests", "hidden: cheaters flag all and spoil the four responses, with both rules dropped", [hidden(200, .5, wider, K=14, M=1.7, keep=keep_all, flag=few(14))]),
        ("n lists on requests", "hidden: cheaters flag all and spoil most responses", [drains(wide)]),
        ("n list for a message", "hidden: one message is blocked", [picky(lambda sid: (sid % 5 and sid, 0))]),
        ("n list for a set", "hidden: one set of seats is blocked", [picky(lambda sid: (sid, sid % 5 == 0))]),
        ("n floor at zero", "hidden: 90 sessions blocked after 600 with all flags set", [banks]),
        ("n range of the fraction", "hidden: a long key part, given out as a fraction", [hidden(400, .8, claim, start=claims)]),
        ("n test of a response", "hidden: empty strings, which enter no list, and far responses in turns, each in 150 sessions", [lying("empty", 150), lying("far", 150, turns=True)]),
        ("n test of a wait", "hidden: false waits in 150 sessions", [lying("wait", 150)]),
        ("n seat of the reply", "hidden: a new seat at each of 60 Commits, so that no request leaves", [lying("seat", 60, 43)]),
        ("n test of seeds", "the honest party alone is pointed at: it refuses a first or second seed that does not give its digest", [lying(x, works=lambda J, P, s: J.pointed() == {0}) for x in ("seed", "second digest")]),
        ("n kind one", "the parity of the hidden piece shows, given the estimates", [parity])]
    idle = [("n highest epoch", "the test of the epoch alone", [late("commit")]), ("n only lower epochs are forgotten", "the rule on forgetting alone", [late("commit")]),
            ("n old epochs are not read", "the rule on replies of old epochs alone, if the host erases states in the act of Commit", [late("respond")]),
            ("n a higher epoch erases states", "the erasure alone, since the wait is not read", [late("respond")]),
            ("n order reads no arrival", "the rising order, if the network sets the order by the flags of cheaters", [framed(4000, K=3, came=lambda f: [0, 1, 2, 3, 4] if f.all(0).any() else [4, 0, 1, 2, 3])]),
            ("n test of a response", "the test of far responses, over 400 sessions of one liar, since the chain names it", [lying("far", 400)]),
            ("n all replies in", "the wait for all replies alone, since a request then reads no flag", [framed(600, flag=by_one(against))]),
            ("n lists on requests", "the lists on requests alone, where all four responses are spoiled, since the cap backs them up", [hidden(200, .5, wider, K=14, M=1.7, keep=keep_all, flag=few(14))]),
            ("n a refused seat raises the epoch", "the raise at a refused Commit alone, since the next Commit shows the new seat", [kept_back(0)]),
            ("n count for each seat", "the count for each seat alone, since a new seat raises the epoch", [second(False, 0)]),
            ("n a state rises once", "the single rise alone, since no second Open leaves", [twice]),
            ("n a request leaves once", "the single request alone, for a conviction, since the single rise and the replay back it up", [twice] + [resent(more, lambda J: 0 in J.convicted) for more in (0, 1)]),
            ("n seat of the request", "the test of the named seat at the party", [routed]),
            ("n date in the seat", "the date in the seat alone", [second(False, 0)]), ("n names in the seat", "the names in the seat alone", [second(True, 1)]),
            ("n four in the value", "the cap of four in the value alone, since the lists on requests back it up", [hidden(200, .5, wider, K=14, M=1.7, keep=keep_all, flag=few(14))]),
            ("n fraction", "fractions as centres (three sessions)", [short(False)]), ("n first fraction", "one fraction for a key (three sessions)", [short(True)])]
    return table, idle


def runs(got, plan):
    """Honest runs: two processes for each party, each under a name of its own, and a restart at each third signature. The coordinator names the last seats. A restart makes suspects and raises the epoch."""
    def run(number, count):
        def play(n):
            k, good, waits, log = held(number), 0, 0, []
            r, J = k.row, Judge(n, k)
            pool, spare, want = [[n.start(i, [k], machine=a) for i in range(r.N)] for a in range(2)], {}, [{}, {}]
            who = [("first", 0), ("second", 0)]
            for m in range(count):
                side, S, msg, sig = m % 2, tuple(sorted(n.rng.choice(r.N, r.T, replace=False).tolist())), b"message %d" % m, None
                if m % 3 == 2:
                    pool[side], spare = [n.start(i, [k], machine=side) for i in range(r.N)], {a: b for a, b in spare.items() if a[0] != side}
                P, stock = [pool[side][i] for i in S], spare.setdefault((side, S), [])
                stock[:] = [x for x in stock if x.who not in J.closed]
                approve(P, k, msg)

                def fresh():
                    while not ((x := Led(n, P, k, J, want[side], who[side])).commit() and x.open()):
                        who[side] = who[side][0], J.epoch
                    want[side].update(zip(x.S, x.st))
                    return x
                while not sig:
                    x = stock.pop(0) if stock else fresh()
                    x.steer() and x.refine() and x.reveal(msg) and x.sign()
                    for j in x.good:
                        while x.ask([j]) is False:
                            waits += 1
                            stock.append(fresh())
                        if sig := x.combine([j], j):
                            break
                    log.append(x.u + [bool(sig)])
                good += ML.stock_verify(r.ps, k.pk, b"", msg, sig) and not ML.stock_verify(r.ps, k.pk, b"", b"another", sig)
            got.append((r.ps.name, r.T, r.N, r.M, r.K, r.D, good, count, waits, len(log), J.epoch, *np.mean(log, 0), J.peak / np.log(2)))
            return good == count and not J.named | J.convicted and J.epoch and not any(n.over(i, k) for i in range(r.N))
        return play
    return [run(*x) for x in plan]


def masked(n):
    """Under all rules: false masked responses at 3 of 5 spoil three sessions, and nobody is pointed at."""
    return lying("mask", 3, 42, (0, 1, 3), lambda J, P, s: len(s) == 3 and not any(s) and not J.pointed() and not J.pairs)(n)
