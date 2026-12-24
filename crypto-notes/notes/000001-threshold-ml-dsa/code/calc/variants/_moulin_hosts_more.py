"""Plays on batches, stores, key files and starts, honest runs and walks for moulin_hosts_inputs.py."""
from _moulin_hosts_plays import *

third = lambda form: "ijk" + NEW[form][3:].replace("h", "l")


def lower(net, form, how):
    """A committee of lower order stores at hosts that have taken a file of higher order."""
    w, on, f0 = start(net, form)
    low = w.name(NEW[form], 3, 1, 2)
    olds = [o.name for i, o in w.good(on["desc"])]
    words = w.words(low, on["desc"], on["pub"], olds)
    if how == "open":
        w.allow(on, low, f0, words=words)
        task, nonces = w.begin(low, on["desc"], on["name"], on["pub"], range(1, 6))
        name = w.I.move(on["desc"], low, task, nonces, on["pub"])
    high = moved(w, on, f0, third(form) if how == "open" else None, 2)
    w.hand(w.file(high), "efgh")
    how == "swap" and w.hand(f0, "efgh")
    if how == "open":
        w.finish(low, name, nonces, 128)
    else:
        w.allow(on, low, f0, words=words), w.move(on, low)
    return late(w)


def dropped(net, form):
    """A run toward a target that was given up writes its share."""
    w, on, f0 = start(net, form)
    new = w.name(NEW[form], 3, 1, 2)
    w.allow(on, new, f0)
    task, nonces = w.begin(new, on["desc"], on["name"], on["pub"], range(1, 6))
    name = w.I.move(on["desc"], new, task, nonces, on["pub"])
    [o.give_up(new) for i, o in w.good(new)]
    w.finish(new, name, nonces, 128)
    return not gone(w, new)


def restored(net, form):
    """One attempt meets two messages, with a start between them."""
    w, on, _ = start(net, form)
    bid = w.batch(on, **w.sets)
    for m in (b"one", b"two"):
        w.approve(w.few, on, m), w.sign(on, M(m), bid)
        [w.op[x].host.start() for x in w.few]
    return w.shows()


def current(net, form, play, *a):
    """The same play on stores that follow each step."""
    net.current = True
    return play(net, form, *a)


def parts(net, form):
    """The coordinator hands a public part with a lower bound, at 5 of 7 with two cheaters in majority Moulin."""
    w = World(net, form)
    on = w.make(w.name("abcdeXY", 5, 0) if form == "majority" else w.name(OLD[form], 3, 0, 2))
    d = dict(on["desc"], T=3) if form == "majority" else dict(on["desc"], T=2, f=1)
    w.batch(on, [1, 6, 7] if form == "majority" else [1, 4, 5], None, d, parts=d)
    return w.shows()


def unapproved(net, form, how):
    w, on, _ = start(net, form)
    how == "other" and w.approve(w.few, on, b"another")
    return w.forged(on, w.sign(on, M(b"m"), **w.sets), b"m")


def sets(net, form):
    w, on, _ = start(net, form)
    [w.approve(m, on, b"m", set=[i + 1, 3, 4] if form == "majority" else [1, 2, 3]) for i, m in enumerate(w.few)]
    return bool(w.sign(on, M(b"m"), **w.sets))


def withdrawn(net, form, how):
    w, on, _ = start(net, form)
    w.approve(w.few, on, b"m")
    back = lambda: [w.op[m].take_back(M(b"m")) for m in w.few]
    if how == "start":
        back(), [w.op[m].host.start() for m in w.few]
    return bool(w.sign(on, M(b"m"), between=back if how == "live" else None, **w.sets))


def torn(net, form, how):
    """Only T new parties store, one of them a cheater, and they sign the key file. The new committee has f = 1 in both forms. In the case crash two hosts stop at the write."""
    w, on, f0 = start(net, form)
    new = w.name("abefY" if how == "name" else "ghefY", 3, 1, 1)
    w.allow(on, new, f0)
    if how == "crash":
        w.op["e"].host.crash = w.op["f"].host.crash = "write"
    got = w.move(on, new, **({} if how == "crash" else {"stores": "abgh"}))
    w.hand(w.file(got, S=[1, 2, 5]))
    return w.thin()


def unmarked(net, form):
    w = World(net, form)
    d = w.name(OLD[form], 3, 0, 2)
    on = w.make(d, stores="ab" if form == "majority" else "a")
    told = [(i, *r) for i, o in w.good(d) for r in [o.host.report_again(desc=dh(d))] if r]
    took = w.user(d).take(reports=told + w.lie(d, report(d, on["name"], on["pub"], b""), w.I.bad(d)))
    return bool(took) and w.thin()


def impostor(net, form):
    """A list beyond its bound ends its key generation at the public key."""
    w, on, f0 = start(net, form)
    far = w.make(unfit(w, 3), pub=on["pub"])
    w.hand(w.file(on, of=far, **w.sets))
    return w.lost()


def retired(net, form):
    w, on, f0 = start(net, form)
    w.approve(w.few, on, b"m")
    bid = w.batch(on, **w.sets)
    w.hand(w.file(moved(w, on, f0)))
    return bool(w.sign(on, M(b"m"), bid))


def open_phase(net, form):
    """A phase on the own key file begins before the retirement and ends after it."""
    w, on, f0 = start(net, form)
    bid, file = w.batch(on), w.file(moved(w, on, f0))
    sig = w.phase(on, bid, 0, filed(f0[1]), lambda h: h.sign_file(bid=bid, a=0, desc=dh(on["desc"])), between=lambda: w.hand(file))
    return gone(w, on["desc"]) and w.I.verify(on["pub"], filed(f0[1]), sig)


def cut(net, form):
    """A host crashes between the write of the key file and the erasure."""
    w, on, f0 = start(net, form)
    new = moved(w, on, f0)
    w.op["a"].host.crash = "retire"
    w.hand(w.file(new))
    return late(w)


def abandoned(net, form):
    """The operators give up the committee that serves."""
    w, on, f0 = start(net, form)
    new = moved(w, on, f0)
    w.hand(w.file(new))
    [o.give_up(new["desc"]) for i, o in w.good(new["desc"])]
    return w.lost()


def seen(net, form):
    """Members of the first committee see the file of the second one at an approval to join the third."""
    w, on, f0 = start(net, form)
    mid = moved(w, on, f0)
    w.allow(mid, w.name(OLD[form], 3, 2, 2), w.file(mid))
    return late(w)


def behind(form):
    """False descriptions are shown first, and some operators miss five targets that fail. The key still moves."""
    def run(net):
        w, on, f0 = start(net, form)
        for k in range(1, 6):
            w.allow(on, new := w.name(NEW[form], 3, k, 2), f0, gives=w.few)
            [o.give_up(new) for m, o in w.op.items() if m in w.few + NEW[form]]
        new = w.name(NEW[form], 3, 6, 2)
        named = dict(w.names[dh(new)], tr=tr(on["pub"]))
        for o in w.op.values():
            o.describe(named=named, keys=[(w.stray(), bytes(32))] * 5), o.word(named=named, old=dh(on["desc"]))
        w.allow(on, new, f0)
        return bool(w.file(w.move(on, new)))
    return run


SIGNED = []


def honest(form, plan, f=None):
    """The key goes through the lists of the plan, with a failed target, a retry and restarts. Each list signs, and the old ones retire."""
    def run(net):
        w = World(net, form)
        on = w.make(w.name(*plan[0], 0, f))
        lie = w.lie(on["desc"], w.mine(on["desc"])[1][1], w.I.bad(on["desc"]))
        ok = w.user(on["desc"]).take(reports=lie + on["reports"], file=w.file(on)) == on["pub"]
        for k, (lines, T) in enumerate(plan[1:] + [(None, None)]):
            who = [o.name for i, o in w.good(on["desc"])]
            for kind, ctx in ((0, b""), (1, b"x" * 255)):
                bid = w.batch(on)
                w.approve(who, on, b"m%d" % k, kind, ctx, set=w.I.batches[bid]["W"] if kind else ())
                SIGNED.append(w.user(on["desc"]).verify(pub=on["pub"], form=kind, ctx=ctx, msg=b"m%d" % k, sig=w.sign(on, M(b"m%d" % k, ctx, kind), bid)))
                ok = ok and SIGNED[-1]
            if lines:
                file, old = w.file(on), on["desc"]
                failed = w.name(lines, T, 2 * k + 1, f)
                w.allow(on, failed, file), w.move(on, failed, stores="", marks="")
                [o.give_up(failed) for o in {o.name: o for d in (old, failed) for i, o in w.good(d)}.values()]
                new = w.name(lines, T, 2 * k + 2, f)
                w.allow(on, new, file), w.move(on, new, stores="", marks="")
                [o.host.start() for o in w.op.values()]
                w.allow(on, new, file)
                on = w.move(on, new)
                [o.host.start() for o in w.op.values()]
                w.hand(w.file(on))
                ok = ok and gone(w, old) and gone(w, failed) and all(o.host.report_again(desc=dh(new)) for i, o in w.good(new))
        return ok and not (w.shows() or w.thin(True) or late(w) or false_share(w))
    return run


def walk(seed, form, count, drop=()):
    """Random acts of operators within their bounds, of a lying coordinator and of lists beyond their bound, with crashes and restarts. It gives the first claim that fails."""
    net = Net(seed, drop)
    w, on, f0 = start(net, form)
    r, pick = net.rng, lambda xs: xs[int(net.rng.integers(len(xs)))]
    far = w.make(unfit(w, 0), protect=False)
    true, files, others, targets, bids, order, signed = [(on, f0)], [f0, w.file(far)], [far, w.make(unfit(w, 3), pub=on["pub"])], [], [], 0, set()
    some = lambda: None if r.random() < 0.5 else "".join(m for m in "abcdefgh" if r.random() < 0.6)
    for _ in range(160):
        serving = max((t for t in true if t[1]), key=lambda t: t[0]["desc"]["order"])  # it stays a source, also after runs that tore
        act, (src, file) = int(r.integers(10)), pick(true[-2:] + [serving])
        if act == 0:
            order += 1
            good = list(r.permutation(list("abcdefgh")))[: 4 if form == "majority" else 3]
            targets.append(new := w.name("".join(good) + NEW[form][len(good):], 3, order, 2, swap=pick([(), (), (), (0,)])))
            file and w.allow(src, new, file, takes=int(r.integers(1, 3)))
        elif act == 1 and targets:
            new = pick(targets)
            file and r.random() < 0.5 and w.allow(src, new, file)
            got = w.move(src, new, pick([None, [1, 4, 5], [1, 2, 5]]), stores=some(), marks=some())
            if got:
                true.append((got, None))
                count["runs"] += 1
                count["marked"] += bool(got["reports"])
        elif act == 2:
            of = pick([src, src, pick(true)[0], pick(others)])
            got = w.file(src, of=of, **pick([{}, w.sets]))
            if got:
                files.append(got)
                count["moves"] += any(x is of and not y for x, y in true)
                true = [(x, got if x is of else y) for x, y in true]
                count["files"] += 1
        elif act == 3:
            w.hand(pick(files + [w.mine(evil(w, order + 1), pick([far["pub"], None]), src["name"])[1]]), some())
        elif act == 4:
            o = pick(list(w.op.values()))
            o.host.crash = pick(["write", "retire", ""])
            o.host.crash or o.host.start()
            [getattr(o.host, a)(**msg) for a, msg in o.heard[-3:]]
        elif act == 5 and targets:
            new = pick(targets)
            [o.give_up(new) for m, o in w.op.items() if m in (some() or "abcdefgh")]
        elif act == 6:
            x = pick([src, far])
            w.approve([o.name for i, o in w.good(x["desc"], some())], x, pick([b"m", b"n"]), name=src["name"])
        elif act == 7:
            bids.append((src, w.batch(src, **pick([{}, w.sets]))))
        elif act == 8 and bids:
            (x, bid), m = pick(bids[-2:]), pick([b"m", b"n"])
            a = int(r.integers(2)) if bid else None
            sig = w.sign(x, M(m), bid, a) if bid else None
            count["signatures"] += bool(sig) and (bid, a, m) not in signed  # a repeat gives the old signature again
            sig and signed.add((bid, a, m))
            if w.forged(x, sig, m):
                return "forged"
        elif act == 9 and file:
            order += 1
            good = [o.name for i, o in w.good(src["desc"])][: len(w.few)]
            new = w.name("".join(good) + ALL[len(good):], 3, order, 2)
            w.allow(src, new, file, gives="", takes=2), w.move(src, new, w.S)
        w.move(src, evil(w, order + 1), pick([[1, 4, 5], [1, 2, 5]])) if act == 5 else None
        if w.thin() or late(w) and not any(o.host.crash for o in w.op.values()):
            return "lost or late"
    count["walks"] += any(y for x, y in true[1:])
    return "shown" if w.shows() else ""
