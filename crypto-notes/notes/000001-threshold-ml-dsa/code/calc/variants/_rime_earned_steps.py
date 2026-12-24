"""Plays of rime_earned_inputs.py on the steps of the base: one honest party beside four cheaters at 5 of 5 or sixteen at 17 of 17, and one or two beside cheaters at 3 of 5."""
import numpy as np

from _inputs_kit import H
from _rime_earned_counts import group, session, take
from _rime_earned_lead import Run, approve
from _rime_earned_public import ML, ONE, Q, Z, key, nonces, num, true_file, values

A, B, ANY, SAME = key(12), key(12, 1), key(14), bytes(range(1, 49))
def other_file(): return dict(centred=True, v=2 * true_file()["v"])
def shift(k, ct): return ML.sample_in_ball(k.row.ps, ct) - ONE


def part(k, x, c):
    """Does x over c give the first key part of party 0?"""
    inv = np.array([pow(int(a), Q - 2, Q) for a in ML.ntt(c % Q, Z)])
    got = np.concatenate([ML.intt(ML.ntt(p % Q, Z) * inv % Q, Z) for p in x.reshape(-1, 256)])
    return (ML.centred(got) == k.store[0]["x"][:k.row.n1] >> 10).all()


def pairs(k, seen):
    """Two responses (value, z) that the adversary took for one nonce."""
    return any(a != b and part(k, y - z, shift(k, a) - shift(k, b)) for a, y in seen for b, z in seen)


def seen(x, js=None): return [(x.picks()[j][1], x.got[0, j][j]) for i, j in x.got if js is None or j in js]


def moved(event, k=A, S=None, honest=(0,), tries=1, at=0, more=(), **move):
    """Sessions in which the move named for a step runs in its place. A move takes the session and gives False to end it."""
    def play(n):
        P = group(n, k, more, honest, S)
        approve(P, k, b"other")
        for _ in range(tries):
            x = Run(n, P, k, S)
            for name, plain in dict(commit=x.commit, open=x.open, steer=x.steer, refine=x.refine, reveal=lambda: x.reveal(b"m"), sign=x.sign, respond=lambda: take(x, at=at)).items():
                if not (move[name](x) if name in move else plain()):
                    break
            if event(n, x):
                return True
    return play


def put(x, **fields):
    x.__dict__.update(fields)
    return True


def swap(xs, at, value): return [value if a == at else y for a, y in enumerate(xs)]
off, bare, twice, split, wide = (lambda n, x, f=f: getattr(n, f)() for f in ("off", "uncovered", "twice", "split", "wide"))


# the key part
def same_bytes(how):
    """Two sessions on equal bytes: from the request, from a source that sticks, or from one that starts again in a new process, on this machine, at the same date on another, or at the same date on this one."""
    def play(n):
        got, P = {}, None
        n.source, n.stopped = {"asked": None, "stuck": lambda c: SAME}.get(how, lambda c: H(c)), how in ("beside", "twin")
        for a, msg in enumerate((b"m", b"other")):
            P = P if P and how == "stuck" else group(n, A, msg=msg, machine=a * (how == "beside"))
            approve(P, A, msg)
            x = Run(n, P, A)
            x.commit({0: dict(bytes=SAME)} if how == "asked" else None), x.open(), x.steer(), x.refine(), x.reveal(msg), x.sign(), take(x, size=1 + a)
            for j in (j for _, j in x.got):
                got.setdefault(j, []).extend(seen(x, [j]))
        return any(pairs(A, y) for y in got.values())
    return play


def from_seed(n, x):
    r = A.row
    y = nonces(num(x.first[0]), r.K, A.ahat, Z, r.v1, r.va, r.vw, r.step[-1], r.step[0], r.most, r.most0)[0]
    return any(part(A, x.got[0, j][j] - y[j], shift(A, x.picks()[j][1])) for _, j in x.got)


def both(x):
    """A response, then Reveal, Sign and Respond again on another message."""
    take(x, 1)
    (_, j), = x.got
    x.was = seen(x)
    if x.reveal(b"other") and x.sign() and j in x.flags[0] and len(x.flags[0]) > 1:
        out = x.P[0].respond(cm=x.cms[0][0], js=sorted({j, min(set(x.flags[0]) - {j})}))
        x.was += [(x.picks()[j][1], out[j])] if out else []


# inputs known ahead
def cloned(n):
    """The coordinator plays party 0 up to Reveal, on an own key that it makes up, names the values, and shows the honest party this session."""
    P = group(n, A)
    actor = type(P[0])(n, 0, dict(stores={A.pk: dict(own=n.rng.bytes(32))}, approved=set(), credit={}, res={}, desc={A.pk: A.desc}), True)
    actor.recover(**n.data(0, A))
    v = Run(n, [actor] + P[1:], A)
    v.ahead(), v.reveal(b"m")
    ahead, cm = {x[1] for x in v.picks().values()}, P[0].commit(gid=A.gid)[0][0]
    if P[0].file(gid=A.gid, body=v.file) and P[0].open(cm=cm, list=v.list, total=v.total, fd=v.fd):
        kept = P[0].refine(cm=cm, seeds=v.first, named=v.named)
        P[0].reveal(cm=cm, ctx=b"", msg=b"m", live=sorted(set(kept) & set(v.live)), fine=v.fine)
        P[0].respond(cm=cm, js=P[0].sign(cm=cm, seeds=v.second)[:1])
    return any(x["ct"] in ahead for x in n.out)


def guess(x):
    """Before Reveal, with the first seed of party 0 read as its second."""
    x.second, x.last = [x.first[0]] + [p.states[c[0]]["sd"][1] for p, c in zip(x.P[1:], x.cms[1:])], x.vw
    x.ahead_ = {y[1] for y in x.picks(x.k.mu(b"", b"m")).values()}
    return x.reveal(b"m")


def copies(x):
    """Fifteen cheaters list the second digest of party 0 as their own."""
    x.list = [(c[0], x.cms[0][1] if l < 16 else c[1]) for l, c in enumerate(x.cms)]
    return x.open()


def top(x):
    k, r, last = x.k, x.r, x.P[16].states[x.cms[16][0]]["sd"][1]
    index = (x.low - r.n * k.pads(2, x.n.uses("owner", 16), last)[0]) % (16 * r.n)
    x.high = {j: (k.point(x.file, index[j], x.fine[j], x.sets[j], x.named[j]) + 261888) % (Q - 1) // 523776 for j in x.live}
    return x.reveal(b"m") and put(x, second=[x.second[0]] * 16 + x.second[16:])


def named_top(n, x): return bool(n.out) and all(np.isin(np.flatnonzero(x.high[j] != x.picks()[j][0]), x.sets[j]).all() for _, j in x.got)
def ranks(n, x): return len(n.tests) > 4 and all(x.picks(u=x.early)[j][1] == ct for _, j, ct, *_ in n.tests)


def late_file(x):
    x.file = other_file()
    x.fd = x.n.name(x.k, x.file)
    return all(p.file(gid=x.k.gid, body=x.file) for p in x.P) and x.steer()


def dropped(x):
    """Calls live an attempt that the honest party dropped."""
    x.refine()
    x.live = sorted(x.sets.keys() - x.fines[2].keys())
    return x.live


def unflagged(x): return x.P[0].respond(cm=x.cms[0][0], js=sorted(x.picks().keys() - set(x.flags[0]))[:1])


# forgeries
def forged(how):
    def play(n):
        ctx, msg, aim = (bytes(259), b"m", (bytes(3), bytes(256) + b"m")) if how == "context" else (b"", b"m", (b"", b"aim"))
        P = [n.start(i, [A, B], i > 0) for i in range(5)]
        approve(P, A, msg, ctx)
        approve(P, B, b"aim")
        mu = A.mu(*aim)
        for _ in range(8):
            x = Run(n, P, A)
            if not (x.ahead() and x.reveal(aim[1] if how == "asked" else msg, ctx, {i: dict(mu=mu) for i in range(5)} if how == "mu" else None) and x.sign()):
                return False
            for j, pick in x.picks(mu).items():
                if j in x.good[:4] and x.ask([j], **(dict(ct=pick[1]) if how == "value" else {})) is True and (sig := x.combine([j], j, pick)):
                    return ML.stock_verify(A.row.ps, A.pk, *aim, sig)
    return play


def unapproved(n):
    n.disks[0] = dict(stores={}, approved=type("Deaf", (set,), dict(add=lambda s, x: s.update([x]) if x[2] != b"aim" else None))(), credit={}, res={})
    return forged("asked")(n)


# masks, beside two holders
def stripped(n, x, j, S=None):
    """The response of party 2 less the masks that the cheaters know."""
    label = H("mask", n.uses("mask view", x.last), n.uses("mask attempt", j), n.uses("mask value", x.picks()[j][1]))
    return (x.got[2, j][j] + sum(n.uses("masks", values(2 ** 20, x.r.n1, x.k.store[l]["pair"][2], label)) for l in S or x.S if l < 2)) % 2 ** 20


def true(n, x, j): return next(y["bare"] for y in n.out if y["j"] == j and n.log[y["tk"]]["cm"] == x.cms[1])
def clear(S=None): return lambda n, x: any(((stripped(n, x, j, S) - true(n, x, j)) % 2 ** 20 == 0).all() for _, j in x.got)


def differences(sessions):
    def play(n):
        P = group(n, ANY, [], (2, 3), (0, 2, 3))
        xs = [session(n, P, ANY) for _ in range(sessions)]
        [take(x, at=1) for x in xs]
        left = [(stripped(n, x, j) - true(n, x, j)) % 2 ** 20 for x in xs for _, j in x.got]
        return len({y.tobytes() for y in left}) < len(left)
    return play


def two(event=split, tries=2, **move): return moved(event, ANY, (0, 2, 3), (2, 3), tries, 1, **move)
def message(x): return x.reveal(b"m", to={3: dict(msg=b"other")})
def mirror(x): return message(x) and put(x, tags=[x.tags[0], {**x.tags[1], 3: x.tags[2][2]}, {**x.tags[2], 2: x.tags[1][3]}])


def made(step):
    """The cheater makes its tag for the view of each holder. The toy reads these public views from the states."""
    def move(x):
        if not step(x):
            return False
        x.tags[0] = {p.i: H("tag", x.k.store[0]["pair"][p.i], p.states[c[0]]["last"], x.n.uses("tag roles", (0, p.i))) for p, c in zip(x.P[1:], x.cms[1:])}
        return True
    return move


def files(named):
    """Party 3 holds another file, under its own name or under that of the true file."""
    def move(x):
        body = other_file()
        fd = x.fd if named else x.n.name(x.k, body)
        x.P[2].file(gid=x.k.gid, body=body, **(dict(name=fd) if named else {}))
        return x.open({3: dict(fd=fd)})
    return dict(open=move, steer=lambda x: x.steer(also=other_file()) and any(e is not None for e in x.named), reveal=made(lambda x: x.reveal(b"m")), tries=40)


def faces(x):
    """The cheater shows party 3 another first digest."""
    x.alt = H("alt")
    return x.open({3: dict(list=swap(x.list, 0, (x.n.digest(x.k, 1, 0, x.alt), x.list[0][1])))})


def second_face(x):
    x.alt = H("alt")
    return x.open({3: dict(list=swap(x.list, 0, (x.list[0][0], x.n.digest(x.k, 2, 0, x.alt))))})


def shifted(x):
    """One list of two sums, which party 2 reads for the attempts a and b, and party 3 for b and c."""
    if len(x.live) < 3:
        return False
    (a, b, c), fine = x.live[:3], np.zeros_like(x.fine)
    fine[b], fine[c] = x.fine[a], x.fine[b]
    x.live = [a, b]
    return x.reveal(b"m", to={3: dict(live=[b, c], fine=fine)})


def retried(x):
    x.P[0].sign(cm=x.cms[0][0], seeds=swap(x.second, 1, bytes(32)))
    return x.sign()


def limits():
    """A move that no rule stops. It must work under all rules."""
    return [("two processes on equal bytes, date and machine give the key part", same_bytes("twin"))]


def rows():
    tagged, any_event = made(lambda x: x.reveal(b"m")), lambda n, x: n.off() or n.uncovered() or n.twice()
    other = dict(reveal=lambda x: x.reveal(b"m") and x.reveal(b"other"))
    table = [("approval", "(C6) approval: a forgery", [unapproved]),
             ("approval names gid", "an approval names gid: a forgery", [forged("asked")]),
             ("form mu", "mu is formed: a forgery", [forged("mu")]),
             ("context", "a context has 255 bytes at most: a forgery", [forged("context")]),
             ("kept pick", "Respond reads the pick of Sign: a forgery", [forged("value")]),
             ("fresh bytes, date in the token", "Commit draws its own bytes, and the date in the token, together: the key part", [same_bytes("asked")]),
             ("count in the token", "the count of Commits in the token (a source that sticks): the key part", [same_bytes("stuck")]),
             ("date in the token", "the date in the token (a source that repeats after a restart): the key part", [same_bytes("restart")]),
             ("machine in the token", "the machine in the token (equal source and date): the key part", [same_bytes("beside")]),
             ("draws from the token", "draws read the token and no seed that opens: the key part", [moved(from_seed)]),
             ("attempt in draws", "draws hold the attempt: the key part", [moved(lambda n, x: pairs(A, seen(x)))]),
             ("reveal once, sign once, erased", "Reveal and Sign come once, and (C8') erased, together: the key part", [moved(lambda n, x: pairs(A, x.was), tries=3, respond=both)]),
             ("reveal once, sign once", "Reveal and Sign come once, together: a nonce is tested twice", [moved(twice, respond=both)]),
             ("own pair", "(C1) the own pair: an input known before Commit", [cloned]),
             ("two seeds", "the second seed is apart: an input known before Reveal", [moved(lambda n, x: any(y["ct"] in x.ahead_ for y in n.out), reveal=guess)]),
             ("owner", "digests and pads hold their party, at 17 of 17: top bits known before Reveal", [moved(named_top, key(15), open=copies, reveal=top)]),
             ("pick seeds", "the pick reads the second seeds: ranks known before Reveal", [moved(ranks, reveal=lambda x: put(x, early=x.n.ranks(x.k, x.vw, 0)) and x.reveal(b"m"))]),
             ("reveal once", "(V11) Reveal comes once: a response off the choice", [moved(off, **other)]),
             ("first seeds", "(C3): the same", [moved(off, steer=lambda x: put(x, first=swap(x.first, 1, bytes(32))) and x.steer())]),
             ("second seeds", "(C7): the same", [moved(off, sign=lambda x: put(x, second=swap(x.second, 1, bytes(32))) and x.sign())]),
             ("score", "(C4): the same", [moved(off, steer=lambda x: x.steer(worst=True))]),
             ("range", "an index is under J: the same", [moved(off, steer=lambda x: x.steer(1))]),
             ("form ties", "keys of the order are formed: the same", [moved(off, refine=lambda x: x.refine({0: dict(ties=values(2 ** 32, x.r.K * x.r.n2).reshape(x.r.K, -1))}))]),
             ("form pick", "the rank is formed: the same", [moved(off, sign=lambda x: x.sign({0: dict(u={j: (u + 1) % 4 for j, u in x.n.ranks(x.k, x.last, x.second).items()})}))]),
             ("kept file", "(C1') the state keeps its file: the same", [moved(off, steer=late_file, refine=lambda x: x.refine({p.i: dict(fd=x.fd) for p in x.P}))]),
             ("refine once", "(V11) Refine comes once: a response that no test covers", [moved(bare, refine=lambda x: x.refine() and put(x, named=x.second_best) and x.refine())]),
             ("kept", "(C5): the same", [moved(bare, ANY, (0, 1, 2), (2,), 12, 2, refine=dropped)]),
             ("flag", "(C8') the flag: the same", [moved(bare, tries=4, respond=unflagged)]),
             ("size", "(C1) the set has T members: a rest wider than the row's", [moved(wide, ANY, (2,), (2,))]),
             ("distinct", "(C1) they differ: the same", [moved(wide, ANY, (0, 0, 2), (2,), at=2)]),
             ("masks", "masks: a response shows beside a second holder", [two(clear())]),
             ("kept set", "Respond reads the set of the state: the same", [two(clear((0, 1, 2)), respond=lambda x: take(x, at=1, S=(0, 1, 2)))]),
             ("mask view, mask value", "view and value in the label of a mask, together: a difference of responses shows", [differences(2)]),
             ("mask attempt, mask value", "attempt and value, together: the same", [differences(1)]),
             ("tags", "(C9): two holders flag on unequal values", [two(reveal=message)]),
             ("tag roles", "a tag names sender and receiver: the same", [two(reveal=lambda x: mirror(x) and made(lambda y: True)(x))]),
             ("view message", "mu in the view: the same", [two(reveal=made(message))]),
             ("view fine", "the second sums in the view: the same", [two(reveal=made(lambda x: x.reveal(b"m", to={3: dict(fine=(x.fine + x.r.nd // 2) % x.r.nd)})))]),
             ("view live", "the live set in the view: the same", [two(reveal=made(shifted), tries=8)]),
             ("view offsets", "the indices in the view: the same", [two(refine=lambda x: x.refine({3: dict(named=x.second_best)}), reveal=tagged)]),
             ("view sum", "the first sum in the view: the same", [two(open=lambda x: x.open({3: dict(total=(x.total + x.r.n) % (16 * x.r.n))}), reveal=tagged)]),
             ("view list", "the list in the view: the same", [two(open=second_face, reveal=tagged, sign=lambda x: x.sign({3: dict(seeds=swap(x.second, 0, x.alt))}))]),
             ("view file", "the name of the file in the view: the same", [two(**files(False))]),
             ("own name", "(C1') the party names the file itself: the same", [two(**files(True))])]
    idle = [("fresh bytes", "own bytes alone", [same_bytes("asked")]), ("sign once", "single use at Sign alone", [moved(any_event, sign=lambda x: x.sign() and x.sign())]),
            ("erased", "the test of erasure alone", [moved(any_event, respond=lambda x: take(x, 1) and x.P[0].respond(cm=x.cms[0][0], js=x.flags[0][:2]))]),
            ("order", "the order of steps", [moved(any_event, refine=lambda x: put(x, live=[], fine=np.zeros((8, x.r.nb), int)) and x.reveal(b"m") and x.refine()), moved(any_event, reveal=lambda x: put(x, second=x.first))]),
            ("erase at a failure", "erasure at a failed check", [moved(any_event, sign=retried)]),
            ("member", "the party in the set", [moved(any_event, ANY, (0, 1, 2), (2,), at=2, open=lambda x: x.open({2: dict(S=(0, 1, 3))}))]),
            ("file of the key", "the gid of a file", [moved(any_event, more=[B], open=lambda x: all(p.file(gid=B.gid, body=x.file) for p in x.P) and put(x, fd=x.n.name(B, x.file)) and x.open())]),
            ("view set", "the set in the view", [two(open=lambda x: x.open({3: dict(S=(1, 2, 3))}))]),
            ("view seeds", "the first seeds in the view", [two(open=faces, refine=lambda x: x.refine({3: dict(seeds=swap(x.first, 0, x.alt))}), reveal=tagged)]),
            *[(a, "%s in the label of a mask alone" % a[5:], [differences(1), differences(2)]) for a in ("mask view", "mask attempt", "mask value")]]
    return table, idle
