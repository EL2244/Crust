"""Limits and reasons that specs/moulin-majority.md states in sections 6, 9 to 12 and 15, each played beside a control.

Run:  python3 moulin_spec_limits.py   (one to three minutes)

The plays on sections 6, 11 and 12 run on the hosts of moulin_hosts_inputs.py, at 3 of 5 with one cheater in each committee unless a play says
otherwise. There key runs, batches, phases, hashes and signatures are ideal, and an ML-KEM key is a name. The plays on section 15 run on the
processes of sealed_layer_inputs.py, at 3 of 3 with one cheater. There a run has six rounds on linear forms, the reply to round 5 comes before the
write, and hashes and KEM are ideal. Most moves work under all rules, as the specification says, and their control differs in one event. Two moves
need a rule to be dropped, and their control keeps it. In a third, on two readings of the clock, a write of the play stands for the dropped rule. Last,
Note and Choose of _moulin_lead_sets.py meet a search over silence, false tags and false lists of one coordinate, on up to 12
placements of the cheating and late parties at each size.
"""
import copy
import itertools
import sys

import _moulin_hosts_more as A
import _moulin_lead_sets as C
import sealed_layer_inputs as B

FORM = "majority"
files = lambda w, on, lines: [f for S in itertools.combinations(lines, on["desc"]["T"]) for f in [w.file(on, S=list(S))] if f]


def retired(net):
    """The key has moved, and the first committee has retired on the new key file. It also gives the stores of two old hosts from before."""
    w, on, f0 = A.start(net, FORM)
    kept = {m: copy.deepcopy({k: getattr(w.op[m].host, k) for k in ("keys", "share", "record", "marks", "files")}) for m in w.few}
    new = A.moved(w, on, f0)
    w.hand(w.file(new))
    return w, on, new, kept


def late_user(net, event):
    """Retired machines fall, so that T lines, or one fewer, report a key of the adversary to a user who keeps the rule for a first user."""
    w, on, _, _ = retired(net)
    d = on["desc"]
    rep = w.mine(d)[1][1]
    fallen = [(i, rep, net.sign(o.host.link, "report", rep)) for i, o in w.good(d, "ab" if event else "a")]
    return A.gone(w, d) and w.known(w.user(d).take(reports=fallen + w.lie(d, rep, w.I.bad(d))))


def one_write(net, event, kind):
    """The last reply before the write reaches one party, or none. A second run toward this description then fails."""
    w, on, f0 = A.start(net, FORM) if kind == "move" else (A.World(net, FORM), None, None)
    d = w.name(A.NEW[FORM], 3, 1, 2)
    run = lambda **how: (w.allow(on, d, f0), w.move(on, d, **how))[1] if on else w.make(d, **how)
    first = run(stores="e" if event else "", marks="")
    return bool(first) and not run()


def split(net, _):
    """Two resharings toward one description. The second one writes at two hosts after the old committee has retired."""
    w, on, f0 = A.start(net, FORM)
    new, runs = w.name(A.NEW[FORM], 3, 1, 2), []
    for _ in range(2):
        w.allow(on, new, f0)
        task, nonces = w.begin(new, on["desc"], on["name"], on["pub"], range(1, 6))
        runs.append((w.I.move(on["desc"], new, task, nonces, on["pub"]), nonces))
    told = w.finish(new, *runs[0], 128)
    w.hand(w.file(dict(desc=new, name=runs[0][0], pub=on["pub"], old=on["name"])))
    w.finish(new, *runs[1], 128, "ef", "")
    return len(told) == 4 and A.gone(w, on["desc"]) and w.thin()


def few_tags(net, event, kind, lines="efghY", T=3):
    """The cheater gives true tags in the echo stored to T - 1 honest parties, or to T, and then signs nothing."""
    w, on, f0 = A.start(net, FORM) if kind == "move" else (A.World(net, FORM), None, None)
    d, true = w.name(lines, T, 1, 2), w.I.tags
    w.I.tags = lambda name, senders, to: {j: t if to <= T - event else bytes(32) for j, t in true(name, senders, to).items()}
    got = (w.allow(on, d, f0), w.move(on, d))[1] if on else w.make(d)
    w.I.tags, found = true, files(w, got, range(1, len(lines)))
    if on:
        w.hand(found and found[0])
        return not A.gone(w, on["desc"])
    to = w.name("mnopZ", 3, 2, 2)
    w.allow(got, to, found[0] if found else (d, A.report(d, got["name"], got["pub"], b""), bytes(32)))
    w.approve(lines[:T], got, b"m")
    return bool(w.sign(got, A.M(b"m"), S=list(range(1, T + 1)))) and not w.move(got, to)


def given_up(net, event):
    """All honest parties of a target have stored, and two of them hold a mark, or one. With so few reports the operators give it up."""
    w, on, f0 = A.start(net, FORM)
    new = A.moved(w, on, f0, marks="ef" if event else "e")
    [o.give_up(new["desc"]) for o in w.op.values()]
    found = files(w, new, [1, 2, 3, 4, 5])
    w.hand(found and found[0])
    return A.gone(w, on["desc"])


def lower(net, event):
    """A committee of lower order gets its approvals after a higher one has signed its key file, which the old hosts have not seen, or have."""
    w, on, f0 = A.start(net, FORM)
    low = w.name(A.NEW[FORM], 3, 1, 2)
    words = w.words(low, on["desc"], on["pub"], "abcd")
    file = w.file(A.moved(w, on, f0, A.third(FORM), 2))
    event or w.hand(file)
    w.allow(on, low, f0, words=words)
    got = w.move(on, low)
    w.hand(file)
    return bool(got) and len(got["reports"]) == 4 and A.gone(w, low)


def no_kem_key(net, event, replaced):
    w, on, f0 = A.start(net, FORM)
    if event:
        w.op["a"].host.keys = {net.pair("kem")[1]: dict(order=0, bound={A.dh(on["desc"])})} if replaced else {}
    w.approve("abc", on, b"m")
    signs = w.sign(on, A.M(b"m"), S=[1, 2, 3])
    w.allow(on, new := w.name(A.NEW[FORM], 3, 1, 2), f0)
    return bool(signs) and not w.move(on, new, [1, 2, 3])


def restored(net, event):
    w, on, _, kept = retired(net)
    for m in w.few if event else ():
        vars(w.op[m].host).update(kept[m])
    w.approve(w.few, on, b"m")
    return bool(w.sign(on, A.M(b"m"), **w.sets))


def faulty(net, event):
    """The cheater stays away, and two new hosts lose their shares, or one."""
    w, on, new, _ = retired(net)
    [w.op[m].host.share.clear() for m in ("ef" if event else "e")]
    w.approve("efgh", new, b"m")
    return A.gone(w, on["desc"]) and not any(w.sign(new, A.M(b"m"), S=list(S)) for S in itertools.combinations([1, 2, 3, 4], 3))


def planted(net, event):
    """Two honest new parties have stored, and marks are written into their stores."""
    w, on, f0 = A.start(net, FORM)
    new = A.moved(w, on, f0, stores="ef", marks="")
    for m in "ef" if event else ():
        w.op[m].host.marks[A.dh(new["desc"])] = new["name"]
    w.hand(w.file(new, S=[1, 2, 5]))
    return A.gone(w, on["desc"]) and w.thin()


def other_form(net, event):
    """At 5 of 7 with two cheaters, three hosts are set to helped Moulin, and their shares are written again under this form with the same T and with f = 1, or with f = 2."""
    w = A.World(net, FORM)
    on = w.make(w.name("abcdeXY", 5, 0))
    d, w.form = dict(on["desc"], form="helped", f=1 if event else 2), "helped"
    for host in (w.op[m].host for m in "abc"):
        host.form, host.share[A.dh(d)] = "helped", dict(host.share[A.dh(on["desc"])], desc=d)
    assert w.batch(on, [1, 2, 3, 6, 7], None, d)
    return w.shows()


def two_names(n, event, kind):
    """The list of hashes in the reply before the write differs at party 2 of the committee that stores."""
    g = B.ready(n) if kind == "move" else B.Group(n, "K")
    to, at = (B.Group(n, "L"), B.NEW) if kind == "move" else (g, 0)
    r = g.move(to, 4) if kind == "move" else g.keygen(4)
    c = copy.copy(r)
    c.step(other=event, only={at + 2}), r.step(only={at + 1, at + 3})
    r.m = r.m | c.m
    r.step()
    return to.rec(2)["name"] != to.rec(3)["name"] and not any(to.p[i].store["marks"] for i in (2, 3))


def two_readings(n, event):
    """Copies of both honest parties are taken after the draw and wake after 100. The hosts read the clock once, so the play makes the second reading
    for a copy that wakes between the two: it sets the deadline from the time at hand."""
    g = B.ready(n)
    r = g.batch(0)
    c = r.fork(2, 3)
    r.steps(6), B.wait(n, 100, g.p)
    for j, p in c.P.items() if event else ():
        p.runs[c.h[j]]["until"] = p.clock() + p.runs[c.h[j]]["life"]
    c.nonces = r.nonces
    c.step(), c.end()
    return B.timely(g)


def old_reading(n, _):
    """The hosts last read the clock 15 before the task. An honest coordinator begins a phase in good time, and both honest signers are silent."""
    g = B.ready(n)
    B.wait(n, 15, g.p)
    r = g.batch()
    B.wait(n, 6, g.p), g.approve(b"A")
    P = r.begin(0, b"A")
    return r.ok and r.room(15) and P["m"][2] is None and P["m"][3] is None


def more_ciphertexts(n, event):
    """Eight key generations on one approval at each party, by copies of process and disk that are taken before the draw, or by the same processes."""
    g, made = B.Group(n, "K"), set()
    [p.make(g.d) for p in g.p.values()]
    for P in [{i: p.twin() if event or p.corrupt else p for i, p in g.p.items()} for _ in range(8)]:
        r = B.Run(n, dict(kind="make", desc=g.dh, S=(1, 2, 3), W=(1, 2, 3), form="sealed"), P)
        made |= {ct for i in (2, 3) if r.m[i] for ct in r.m[i]["cts"].values()}
        r.steps(6)
    lines = {}
    [lines.setdefault((x["who"], x["rid"]), []).append(x) for x in n.steps]
    return len(made) == 8 * 4 and not any(B.Judge(n).apart(steps) for steps in lines.values())


def worst(T, N, bad, late, beside=False, once=False):
    """The most sets that fail before one signs, or 99 if no set is left or the moves can go on for ever.
    Beside: a list is also judged in a round with a silent party. Once: a late party misses one deadline only."""
    f, seen, path = (T - 1) // 2, {}, set()
    some = lambda xs, least: itertools.chain(*(itertools.combinations(xs, k) for k in range(least, len(xs) + 1)))

    def go(p, late):
        key, q = repr((sorted(p.id), [sorted(x) for x in p.disp], p.late, sorted(p.susp), p.wide, p.stuck, sorted(late))), copy.deepcopy(p)
        got = None if key in path or key in seen else q.choose()
        if not got:
            return seen.get(key, 99)
        W, moves = got[0], []
        for silent in some([i for i in W if i in bad | late], 0):
            here = [i for i in W if i not in silent]
            moves += [dict(silent=silent)] * bool(silent)
            for liars in some([i for i in here if i in bad], 1) if beside or not silent else ():
                near = [{**dict.fromkeys(xs, 0), 0: 1} for xs in itertools.combinations([i for i in here if i not in liars], f)]
                for false in [lambda i: 7 * i**3 + 3] + [lambda i, g=g: C.at(g, i) for g in near]:
                    listed = {i: false(i) if i in liars else 0 for i in here}
                    moves += [dict(silent=silent, lists=[listed])] * (not C.fits(listed, f))
        moves += [dict(pairs=[frozenset((c, i))]) for c in W if c in bad for i in W if i != c]
        path.add(key)
        most = 0
        for move in moves:
            r = copy.deepcopy(q)
            r.note(dict(cheaters=[], pairs=[], silent=[], lists=[]) | move)
            most = min(99, max(most, 1 + go(r, late - set(move.get("silent", ())) if once else late)))
            if most == 99:
                break
        path.discard(key)
        seen[key] = most
        return most

    return go(C.Plan(Keeps(), N, T, f), late)


class Keeps:
    def keeps(s, rule): return True
    def __deepcopy__(s, memo): return s


ROWS = (
    (A.Net, None, "6, a later user takes a key of the adversary from reports of retired parties", late_user),
    (A.Net, None, "6, one stored share spends the description of a key generation", lambda n, e: one_write(n, e, "make")),
    (A.Net, None, "11, the same for the target of a resharing", lambda n, e: one_write(n, e, "move")),
    (A.Net, "no share at a write", "11, a second resharing splits a reported sharing, so that fewer than T honest hosts hold one", split),
    (A.Net, None, "11, true tags for too few parties block the key file, and the old shares stay", lambda n, e: few_tags(n, e, "move")),
    (A.Net, None, "11, the same toward 5 of 7", lambda n, e: few_tags(n, e, "move", "efghijY", 5)),
    (A.Net, None, "11, the same in a key generation: the key signs and cannot move", lambda n, e: few_tags(n, e, "make")),
    (A.Net, None, "11, a target that was given up signs its key file and retires the old committee", given_up),
    (A.Net, None, "11, a committee of lower order stores a whole sharing, until it is handed the file", lower),
    (A.Net, None, "11, a party that has lost its ML-KEM key signs and cannot deal", lambda n, e: no_kem_key(n, e, False)),
    (A.Net, None, "11, the same for a party that has replaced it", lambda n, e: no_kem_key(n, e, True)),
    (A.Net, None, "11, restored disks bring a retired committee back", restored),
    (A.Net, None, "11, N - T + 1 faulty new parties end the key", faulty),
    (A.Net, None, "12, planted marks give a key file while two honest hosts have stored, and the old committee ends", planted),
    (A.Net, None, "12, shares that are written again under helped Moulin with a lower f show the key", other_form),
    (B.View, None, "15, a varied list makes parties store under two names", lambda n, e: two_names(n, e, "make")),
    (B.View, None, "15, the same in a resharing", lambda n, e: two_names(n, e, "move")),
    (B.View, None, "15, copies between two readings of the clock give the key, with hits far apart (the play makes the second reading)", two_readings),
    (B.View, "read after input", "15, an earlier reading ends a batch before it is retired", old_reading),
    (B.View, None, "15, copies before the draw make eight times the honest ciphertexts, with nobody hit", more_ciphertexts))

if __name__ == "__main__":
    bad = 0
    for make, rule, text, play in ROWS:
        works, control = (sum(bool(play(make(seed, [rule] if rule and event else []), event)) for seed in range(5)) for event in (True, False))
        bad += (works, control) != (5, 0)
        print("ok  " if (works, control) == (5, 0) else "FAIL", "%s%s: %d of 5, control %d of 5" % (text, ", without the rule '%s'" % rule if rule else "", works, control))
    lines = lambda N, k: map(set, itertools.combinations(range(1, N + 1), k))
    most = lambda T, N, cheaters, slow, **how: max(worst(T, N, *x, **how) for xs in [[(b, l) for b in lines(N, cheaters) for l in lines(N, slow) if not b & l]] for x in xs[:: 1 + len(xs) // 12])
    for T, N, cheaters, slow in ((3, 5, 1, 1), (3, 6, 1, 2), (4, 6, 1, 1), (5, 7, 1, 1), (5, 8, 1, 2), (5, 8, 2, 1)):
        top, kept, gone = C.bound(T, N, (T - 1) // 2, cheaters + slow), most(T, N, cheaters, slow), most(T, N, cheaters, slow, beside=True)
        bad += not kept == gone <= top
        print("ok  " if kept == gone <= top else "FAIL", "9, %d of %d, %d cheating and %d late, bound %d: at most %d failed sets, and %d if a list is judged beside a silent party" % (T, N, cheaters, slow, top, kept, gone))
    for T, N, f in ((3, 4, 1), (5, 7, 2)):
        top, alone, more = C.bound(T, N, f, f), most(T, N, f, 0), most(T, N, f, 1, once=True)
        bad += not alone <= top < more
        print("ok  " if alone <= top < more else "FAIL", "10, %d of %d, f = e = %d, bound %d: at most %d failed sets, and %d beside an honest party that is late once" % (T, N, f, top, alone, more))
    sys.exit(1 if bad else 0)
