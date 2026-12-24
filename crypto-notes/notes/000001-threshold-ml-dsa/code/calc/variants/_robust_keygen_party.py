"""Hosts, processes and users that take messages, for robust_keygen_inputs.py. A signature on a statement stands for each tag."""
from _robust_keygen_parts import *


class Role(Party):
    def base(s, name, holds):
        """A test of the base, which no play drops."""
        if not (holds or s.corrupt):
            raise Refused(name)

    def own(s, rule, mine, copy): return mine if s.keeps(rule) or copy is None else copy

    def count(s, rule, x, word, sigs, told):
        """Signatures for accept or dead on the fields of x."""
        r, text = x["task"]["record"], outcome(s.net, word, x)
        good = [i for i, g in sigs if 1 <= i <= len(r["vks"]) and (i in x["D"] or not s.keeps(word + " from D")) and s.net.valid(r["vks"][i - 1], g, *text)]
        good = set(good) if s.keeps(word + " distinct") else good
        if len(good) < s.own(rule, r["T"], told):
            raise Refused(rule)


def outcome(net, word, x):
    return (word if net.uses("word") else "outcome",) + tuple(x[k] if net.uses(k + " in the fields") else 0 for k in ("task", "sid", "V", "table"))


class Host(Role):
    """A disk with its caller. tasks are the words of the caller."""

    def __init__(s, net, name, corrupt=False):
        super().__init__(net, name, corrupt)
        s.seeds, s.procs, s.tasks, s.build, s.bad_disk, s.slow, s.signed = {}, [], [], None, False, None, []

    def seed(s, purpose):
        if purpose not in s.seeds:
            raise Refused("seed")
        return s.seeds[purpose]

    def end(s, seed, but=None):
        for p in s.procs:
            p.ended |= p.seed is seed and p is not but

    @step("via", "task")
    def hello(s, via, task):
        r, U = task["record"], task["U"]
        s.need(one_channel=via == "coordinator", task_approved=task in s.tasks, purpose=r["old"] is None)
        seed = s.seed(purpose_of(r))
        s.base("record", 1 <= r["f"] and 2 * r["f"] + 1 <= r["T"] <= len(r["vks"]) and len(set(r["vks"])) == len(r["vks"]) and all(1 <= j <= len(r["vks"]) for j in U))
        s.need(no_name_at_the_hello=seed["rec"] is None, count_of_uploaders=len(U) == r["f"] + 1, distinct_uploaders=rising(U))
        s.procs.append(Proc(s, seed, task))
        return s.procs[-1].hello

    def load(s, x):
        s.base("load", x["entries"][x["i"] - 1] == entry_of(x) != ZERO and name_of(x) == x["name"])
        return x

    def record(s, purpose):
        if not s.seed(purpose)["rec"]:
            raise Refused("record")
        s.need(a_failed_write_serves_nothing=not s.seeds[purpose].get("unsure"))
        return s.seeds[purpose]["rec"]

    @step("purpose", "sigs", "count?")
    def mark(s, purpose, sigs, count=None):
        x = s.load(s.record(purpose))
        s.count("accept count", x, "accept", sigs, count)
        x["mark"] = sigs
        for p in s.procs:
            if p.seed is s.seeds[purpose] and p.sid == x["sid"]: p.inp = None
        return dict(marked=1)

    @step("purpose")
    def report(s, purpose):
        x = s.load(s.record(purpose))
        s.need(report_after_the_mark=x["mark"] is not None)
        body = {k: x[k] for k in ("task", "pk", "table", "name")}
        return dict(body, i=x["i"], sig=s.net.sign(s.seeds[purpose]["sk"], "report", body))

    @step("purpose")
    def stored(s, purpose):
        x = s.load(s.record(purpose)) if s.keeps("sends from a whole record") else s.record(purpose)
        return dict(accept=x["accept"], mark=x["mark"])

    @step("purpose", "sigs", "count?")
    def lift(s, purpose, sigs, count=None):
        s.count("dead count", s.record(purpose), "dead", sigs, count)
        s.seeds[purpose].update(rec=None, dead=True)
        return dict(lifted=1)

    def wipe(s, purpose):
        if s.keeps("erasure ends processes"): s.end(s.seeds[purpose])
        del s.seeds[purpose]
        return dict(gone=1)

    @step("purpose")
    def timer(s, purpose):
        s.base("dead run", s.seed(purpose)["dead"])
        s.need(erasure_tests_the_name=s.seeds[purpose]["rec"] is None)
        return s.wipe(purpose)

    @step("purpose")
    def give_up(s, purpose):
        s.need(no_word_ends_a_record=s.seed(purpose)["rec"] is None)
        return s.wipe(purpose)

    def restart(s):
        for p in s.procs: p.ended = True
        for d in s.seeds.values(): d.update(dead=False, unsure=d.get("unsure") and s.bad_disk == "cached" and s.keeps("durable after a restart"), rec=None if d.get("unsure") and s.bad_disk == "lost" else d["rec"])


def line(*fields):
    """A step of a process. The field via stands for the channel on which the message came."""
    def mark(f):
        @functools.wraps(f)
        def inner(s, via, **m):
            s.need(one_channel=via == "coordinator")
            return f(s, **m)
        return step("via", *fields)(inner)
    return mark


class Proc(Role):
    """One process of a member. It serves one run."""

    def __init__(s, host, seed, task):
        super().__init__(host.net, host.name, host.corrupt)
        s.host, s.seed, s.task, r = host, seed, task, task["record"]
        s.T, s.f, s.i, s.U, s.vks, s.v = r["T"], r["f"], seed["i"], task["U"], r["vks"], s.fresh(64)
        nonce = flow(32, "nonce", seed["link"], s.v, task)
        s.hello = dict(i=s.i, nonce=nonce, sig=s.net.sign(seed["sk"], "hello", task, s.i, nonce))
        s.sid = s.D = s.V = s.call = s.inp = s.sent = s.shown = s.coin2 = s.x = None
        s.ended = s.locked = s.closed = s.begun = s.accepted = s.said_dead = s.ready = False
        s.agreed, s.calls = ZERO, 0

    def alive(s, ok=True):
        if s.ended or not ok: raise Refused("turn")
    def statement(s, name, body): return H("statement", name, s.sid, s.V, H(body))
    def say(s, name, body): return dict(name=name, body=body, sig=s.net.sign(s.seed["sk"], "statement", s.statement(name, body)))
    def quorum(s, name, body, sigs, need): s.base(name[0], 1 + len({i for i, g in sigs if i != s.i and i in s.D and s.net.valid(s.vks[i - 1], g, "statement", s.statement(name[1], body(i)))}) >= need)
    def fields(s): return dict(task=s.task, sid=s.sid, V=s.V, table=s.agreed, D=s.D)

    @line("M", "hellos")
    def start(s, M, hellos):
        s.alive(s.sid is None)
        s.need(short_list=len(M) >= s.T, long_list=len(M) <= s.T + s.f)
        s.base("list", rising(M) and s.hello in hellos and [h["i"] for h in hellos] == M and all(1 <= h["i"] <= len(s.vks) and s.net.valid(s.vks[h["i"] - 1], h["sig"], "hello", s.task, h["i"], h["nonce"]) for h in hellos))
        s.M, s.sid = M, H("sid", s.task, [(h["i"], h["nonce"]) for h in hellos])
        sigma, lasting = flow(32, "sigma", s.seed["link"], s.v, s.sid, s.i), flow(32, "lasting", s.seed["link"], s.task)
        if s.i in s.U:
            key = lambda what: (sigma if s.keeps(what + " from sigma") else lasting, (s.sid, s.i) if s.keeps(what + " name the run") else ())
            s.net.dealt[s.sid, s.i] = draw_inputs(s.net, key("inputs"))
            s.ekey = flow(32, "errors", key("errors"))
        return dict(dealt=1)

    @line("D")
    def test(s, D):
        s.alive(s.sid and s.D is None)
        s.base("dealers", rising(D) and set(D) <= set(s.M) and s.i in D and len(D) >= s.T)
        s.need(uploaders_in_D=set(s.U) <= set(D))
        s.D, s.V = D, H("view", s.sid, D)
        s.box, s.inp = s.net.points(s.sid, D, s.f, s.i)
        if s.i in s.U: s.mine = small(centred(s.net.dealt[s.sid, s.i]["m"], PM))
        return s.say("echo", ZERO)

    @line("sigs")
    def echoed(s, sigs):
        s.alive(s.V and not s.locked)
        s.quorum(("lock", "echo"), lambda i: ZERO, sigs, s.T)
        s.locked, s.prog = True, s.program()
        return s.go(None)

    def go(s, value):
        s.call = None
        try: s.call = s.prog.send(value)
        except StopIteration as e: return e.value
        return dict(wait=s.call[1]) if s.call[0] == "wait" else s.say(*s.call[1:])
    def due(s, kind, name=None): s.alive(s.call and s.call[0] == kind and name in (None, s.call[1]) and not s.closed)

    @line("sigs")
    def passed(s, sigs):
        s.due("agree")
        s.quorum(s.call[:2], lambda i: s.call[2], sigs, s.T)
        return s.go(None)

    @line("senders", "vectors", "sigs")
    def take(s, senders, vectors, sigs):
        s.due("open")
        s.base("vectors", len(senders) == len(vectors) == s.f and len(set(senders) | {s.i}) == s.f + 1 and set(senders) <= set(s.D) and all(v.keys() == s.call[2].keys() and all(len(v[F]) == len(s.call[2][F]) for F in v) for v in vectors))
        xs, ys = [s.i] + senders, [s.call[2]] + vectors
        s.quorum(s.call[:2], lambda i: at(xs, ys, i), sigs, 2 * s.f + 1)
        return s.go(at(xs, ys, 0))

    def sum(s, F, part): return sum((s.inp[j][F][part] for j in s.U if j in s.inp), big(np.zeros(part.stop - part.start))) % MOD[F]

    def program(s):
        n, coin = s.net, lambda k: s.box[NX + 2 + 3 * k:NX + 5 + 3 * k]
        got = (yield "open", "masked", dict(m=np.r_[(s.box[:NX] - s.sum("m", A_)) % PM, s.box[NX:NX + 2], coin(0)]))["m"]
        s.need(key_bit=got[NX] == 1, norm_bit=got[NX + 1] == 1)
        s.o, s.rho, s.tseed = small(centred(got[:NX], PM)), H("rho", got[-3:]), H("seed", got[-3:])
        s.Mx, s.A, s.ready = halves(s.tseed), matrix(s.rho, s.host.build), True
        rows = yield "wait", "rows"
        s.tab = (table(s.Mx, s.o) + rows) % np.array(PR)[:, None]
        s.pts = {F: (big(s.o[128:208 if F == "q" else 192]) + s.sum(F, slice(0, 80 if F == "q" else 64))) % MOD[F] for F in "qab"}
        t = dict(q=s.A.astype(object) @ s.pts["q"][64:] % q)
        early = not n.uses("t after the agreement")
        if early: s.t = (yield "open", "t", t)["q"]
        if n.uses("agreement on the table"): yield "agree", "table", H(s.tseed, s.tab, s.A if n.uses("matrix in the agreement") else 0)
        s.agreed = H("table", s.tseed, s.tab)
        got = yield "open", "coin 2", dict(m=coin(1), **({} if early else t))
        s.t, s.coin2 = s.t if early else got["q"], H(got["m"])
        Pi = projection(s.sid, s.coin2)
        s.pr = yield "wait", "sums"
        if n.uses("agreement on the projections"): yield "agree", "projections", H(s.pr)
        mixed = sum((s.inp[j]["m"][M_][at_] * sign for j in s.U if j in s.inp for at_, sign in [shuffle(n, s.sid, s.coin2, j)]), big(np.zeros(3 * KR))) % PM
        got = (yield "open", "coin 3", dict(m=np.r_[(big(Pi @ small(mixed)) + s.sum("m", M2_)) % PM, coin(2)]))["m"]
        s.need(K2=max(abs(centred(got[:KR], PM))) <= 7.5 * (s.f + 1) * W2 * 1.01)
        s.coin3 = H(got[KR:])
        V, rest = weights(n, s.sid, s.coin3, s.Mx, s.tab, s.pr, Pi)
        y = {F: big((w @ s.sum(F, slice(0, len(w))) + s.sum(F, slice(len(w) + c % 2, len(w) + c % 2 + 1))[0]) % MOD[F] for c, w in enumerate(rest) if CLAIMS[c][0] == F) for F in "qab"}
        got = yield "open", "sums", dict(m=(big(V @ small(np.r_[s.box[:NX], mixed if n.uses("permuted masks in the claims") else s.sum("m", M_)])) + s.sum("m", N_)) % PM, **y)
        J = centred(got["m"], PM)
        total = lambda c: join(J[CUT[c]:CUT[c + 1]])
        s.need(K4=max(abs(J)) <= 7.5 * (s.f + 1) * MASK * 1.01,
               totals_on_rows=all((total(c) - rest[c]) % p == 0 for c, (kind, p) in enumerate(CLAIMS) if kind == "rows" and (p == PR[0] or s.keeps("claims at each prime"))),
               claims_across_fields=all((total(c) - rest[c] @ big(s.o[128:128 + len(rest[c])]) - got[kind][c % 2]) % p == 0 for c, (kind, p) in enumerate(CLAIMS) if kind != "rows" and (kind == "q" or s.keeps("claims in each field"))))
        x = s.x = dict(s.fields(), pk=(s.rho, s.t), t=s.t, i=s.i, salt=s.fresh(), pts=dict(s.pts, q=s.pts["q"][:72]), mark=None)
        s.host.signed.append(entry_of(x))
        x["entries"] = yield "wait", "list"
        x["name"] = name_of(x)
        if n.uses("agreement on the name"): yield "agree", "name", x["name"]
        return s.store(x)

    @line()
    def upload(s):
        s.alive(s.ready and s.i in s.U and s.ekey)
        if s.sent is None or not s.keeps("one upload"):
            s.err = np.array([gauss(SIG, 64, s.ekey, r if s.keeps("a stream for each row") else 0, s.calls) for r in range(3)])
            s.part = table(s.Mx, s.mine) if s.sent is None else s.part
            s.sent, s.calls = (s.part + s.err[:, None]) % np.array(PR)[:, None], s.calls + 1
        return dict(rows=s.sent, sig=s.net.sign(s.seed["sk"], "rows", s.sid, s.V, s.sent))

    @line("rows")
    def rows(s, rows):
        s.due("wait", "rows")
        s.base("form", rows.shape == (3, 2, 64))
        return s.go(rows)

    @line("coin?")
    def project(s, coin=None):
        coin = s.own("projections on the own coin", s.coin2, coin)
        s.alive(coin and s.sent is not None)
        if s.shown is None or not s.keeps("one projection") and s.ekey:
            at_, sign = shuffle(s.net, s.sid, coin, s.i)
            s.shown = s.err @ projection(s.sid, coin)[:, :64].T + (s.mine[M_][at_] * sign).reshape(3, KR)
            if s.keeps("erases after the projection"): s.mine = s.err = s.ekey = None
        return dict(pr=s.shown, sig=s.net.sign(s.seed["sk"], "projections", s.sid, s.V, s.shown))

    @line("pr")
    def sums(s, pr):
        s.due("wait", "sums")
        s.base("form", pr.ndim == 2 and pr.shape[1] == KR and len(pr) <= 3 and abs(pr).max() < 2**24)
        s.need(all_groups=len(pr) == 3)
        if s.keeps("K1") and ((pr * pr).sum(1) > K1).any():
            s.closed = s.keeps("a failed test closes")
            raise Refused("K1")
        return s.go(pr)

    @line()
    def entry(s):
        s.due("wait", "list")
        return dict(entry=entry_of(s.x), sig=s.net.sign(s.seed["sk"], "entry", base_of(s.x), entry_of(s.x)))

    @line("entries", "sigs")
    def take_list(s, entries, sigs):
        s.due("wait", "list")
        s.base("form", len(entries) == len(sigs) == len(s.vks))
        s.need(T_entries=len(entries) - entries.count(ZERO) >= s.T, own_entry=entries[s.i - 1] == entry_of(s.x),
               entries_signed=all(e == ZERO or s.net.valid(v, g, "entry", base_of(s.x), e) for v, e, g in zip(s.vks, entries, sigs)))
        return s.go(entries)

    def store(s, x):
        early = s.said_dead
        if s.host.slow: s.host.slow()      # a request that comes while the table is written
        s.need(no_accept_after_dead=not (s.said_dead if s.keeps("dead is tested in the write") else early), seed_stands=any(d is s.seed for d in s.host.seeds.values()), no_name_at_the_write=s.seed["rec"] is None)
        x["accept"], s.begun = s.net.sign(s.seed["sk"], *outcome(s.net, "accept", x)), True
        s.seed["rec"] = x
        if s.keeps("a store ends processes"): s.host.end(s.seed, s)
        if s.host.bad_disk:      # the write reports a failure, and it may or may not have reached the disk
            s.seed["unsure"] = True
            raise Refused("write")
        s.accepted = True
        return dict(accept=x["accept"])

    @line("fields?")
    def dead(s, fields=None):
        s.alive()
        x = s.own("listed process", None, fields) or s.fields()
        s.need(listed_process=s.locked, no_dead_after_accept=not s.accepted, a_failed_write_bars_dead=s.accepted or not s.begun)
        s.said_dead = True
        return dict(dead=s.net.sign(s.seed["sk"], *outcome(s.net, "dead", x)))

    @line("sigs")
    def yields(s, sigs):
        """A member that has stored nothing erases its seeds on T signatures for accept."""
        s.alive(s.locked and not s.begun)
        s.count("accept count", s.fields(), "accept", sigs, None)
        s.need(erasure_tests_the_name=s.seed["rec"] is None)
        return s.host.wipe(purpose_of(s.task["record"]))

    @line("sigs", "count?")
    def opened(s, sigs, count=None):
        s.alive(s.locked and s.inp is not None)
        s.count("dead count", s.fields(), "dead", sigs, count)
        rec = s.seed["rec"]
        if rec and (rec["sid"] == s.sid or not s.keeps("only the record of these fields")): s.seed["rec"] = None
        s.seed["dead"], s.ended = True, True
        return dict(points={j: s.inp[j] for j in s.U if j in s.inp})


class User(Role):
    """It knows the purpose of one committee."""

    def __init__(s, net, record):
        super().__init__(net, "user")
        s.record = record

    @step("reports", "count?")
    def trust(s, reports, count=None):
        first = reports[0]
        r = first["task"]["record"]
        s.need(known_purpose=purpose_of(r) == purpose_of(s.record))
        body = lambda x: {k: x[k] for k in ("task", "pk", "table", "name")}
        good = [x["i"] for x in reports if 1 <= x["i"] <= len(r["vks"]) and s.net.valid(r["vks"][x["i"] - 1], x["sig"], "report", body(x)) and (same(body(x), body(first)) or not s.keeps("one key"))]
        good = set(good) if s.keeps("distinct reports") else good
        if len(good) < s.own("count of reports", r["f"] + 1, count): raise Refused("count of reports")
        return dict(pk=first["pk"], name=first["name"])
