"""Plays on the form with a bound on delay, among seven parties, of which two are corrupt.

The world carries messages, keeps the clock and shows each message to the adversary. LIMITS holds moves that work under all rules, outside the premises of the form.
"""
from _larger_seeds_delay import *

PTS, SALT = tuple(range(1, 8)), bytes(32)


class Clock:
    def __init__(w, n, bad=(0, 1), N=7, epoch=1, lasting=None, other=()):
        f, pts = (N - 1) // 3, tuple(range(1, N + 1)); w.n, w.bad, w.N = n, tuple(bad), N
        w.desc = dict(epoch=epoch, f=f, L=2, pts=pts, fam=family(pts, 2 * f, f, f + 1)); w.lasting = lasting or [n.rng.bytes(32) for _ in range(N)]; n.tell(*(w.lasting[i] for i in bad))
        w.other, w.blocks, w.now, w.q, w.words, w.false, w.lag, w.busy = other, [], 0, [], {}, [], {}, {}
        w.P = [w.new(i) for i in range(N)]; w.keys = (tuple(p.vk for p in w.P), tuple(p.ek for p in w.P)); w.up = all([w.start(i) for i in range(N)])
    def new(w, i): return Timed(w.n, i, w.lasting[i], w.desc | (dict(pts=w.desc["pts"][::-1]) if i in w.other else {}), i in w.bad)
    def start(w, i, lost=False, behind=0):
        """A loss stays known until the windows found are written."""
        found = getattr(w.P[i], "barred", set()); lost = lost or getattr(w.P[i], "lost", False) and not found; p = w.P[i] = w.new(i); p.join(*w.keys); p.lost = lost
        if not lost: p.load(found=found)
        if w.blocks: p.final(blocks=w.blocks[:len(w.blocks) - behind], now=0)
        return True
    honest = property(lambda w: [p for p in w.P if not p.corrupt])
    def span(w, mine, theirs=(), held=lambda x: False):
        """An honest leader comes first, before any item has come. The corrupt parties follow, and leave out complaints. A later honest leader takes all that the network has not held back."""
        mine = [x for x in w.n.show(mine) if not held(x)]; late = [x for x in mine if x["kind"] == "complaint"]
        for k in range(w.honest[0].span):
            w.blocks.append((w.n.show(wire(list(theirs))) + [x for x in mine if x not in late] if k == 1 else []) + (late if k == len(w.bad) + 1 else []))
            w.n.finals.add(H(w.blocks)); [p.final(blocks=w.blocks, now=0) for p in w.P]
    def round(w, posts=None, complaints=lambda w: [], answers=None, held=lambda x: False, mid=lambda w: None):
        every = lambda step, who: [x for p in who for m in [step(p)] for x in (m if isinstance(m, list) else [m]) if x]; evil = [w.P[c] for c in w.bad]
        w.span(every(Timed.post, w.honest), posts(w) if posts else every(Timed.post, evil), held); mid(w)
        w.span(every(Timed.complain, w.honest), complaints(w), held)
        w.span(every(Timed.answer, w.honest), answers(w) if answers else every(Timed.answer, evil), held)
    def setup(w, **a):
        while w.honest[0].state()[1]: w.round(**a)
        w.now = DELAY
        return w.named()
    def named(w):
        for p in w.P:
            try: p.ready()
            except Refused as e: w.n.refused.append((p.i, "ready", e.args[0]))
        return all(p.sub is not None for p in w.honest)
    def now_posts(w): r, deal, _, _ = w.honest[0].state(); return [(P_[0], sets) for d, sets in deal.items() for P_ in [w.honest[0].posts(r, d, sets)] if P_]
    def grieve(w, v, post, by=None): p = w.P[v if by is None else by]; return dict(kind="complaint", d=post["d"], v=v, sig=w.n.sign(p.sk, *p.grief(v, post)))
    def leak(w):
        """A key that an honest party derived for a set with no corrupt holder is known."""
        known = w.n.close(); return any(flow(32, "F", p.own, ("key", p.cid, A)) in known for p in w.honest for A in missing(w.desc["fam"], w.bad) if p.i in A)
    def seed(w, x): return through([(w.desc["pts"][p.i], p.token(x)) for p in w.honest][:2 * w.desc["f"] + 1])
    def early(w, x=0, k=None): return any(w.n.learns(w.seed(x), [p.token(x) for p in S]) for S in itertools.combinations(w.honest, w.desc["f"] if k is None else k))

    def call(w, i, f, after=DELAY):
        """Party i takes a step. A string leaves at once, and a proof or pair once the tests in the queue of the party are made."""
        p = w.P[i]; done = p.done; out = f(p) or []; w.busy[i] = max(w.busy.get(i, 0), w.now) + p.done - done
        for m in out: w.send([m], after if m["kind"] == "string" else w.busy[i] - w.now + DELAY, i)
    def begin(w, win=0, late=()): [w.call(p.i, lambda p: p.begin(w=win)) for p in w.P if p.i not in late]; w.lag.update({i: (w.now + DELAY, win) for i in late})
    def send(w, msgs, after, frm=None):
        for m in msgs: m = dict(w.n.show(m)); to = m.pop("to", None); w.q += [(w.now + after, p.i, w.bad[0] if frm is None else frm, m) for p in w.honest if to in (None, p.i)]
    def give(w, made, to=None, after=DELAY):
        w.n.show(made); [w.call(p.i, lambda p: p.take(rows=made["rows"], m=made["m"], now=w.now), after) for p in w.honest if p.i != made["m"]["i"] and (to is None or p.i in to)]
        w.words.setdefault(H(made["rows"]), (made, {}))[1].update({k["v"]: k for k in [made.get("own")] if k})
    def run(w, ticks=None, drop=lambda t, i, m: False):
        for _ in range(ticks or 5 * w.N + 3 * DELAY):
            w.now += 1; due, w.q = [x for x in w.q if x[0] <= w.now], [x for x in w.q if x[0] > w.now]
            for t, i, frm, m in due:
                if not drop(t, i, m): w.call(i, lambda p: p.string(m=m["m"], frm=frm)) if m["kind"] == "string" else w.P[i].halt(**m)
            for i, (t, win) in list(w.lag.items()):
                if t <= w.now: del w.lag[i]; w.P[i].final(blocks=w.blocks, now=0); w.call(i, lambda p: p.begin(w=win))
            for p in w.honest:
                for R, k in p.tick(now=w.now): w.words[H(R)][1][k["v"]] = w.n.show(k)
    def valid(w, cheat=True):
        """Hands on each row set with its signatures. Gives the makers whose rows an honest party takes."""
        out = set()
        for made, words in w.words.values():
            ks = sorted((words | ({c: w.P[c].endorse(made["rows"]) for c in w.bad} if cheat else {})).values(), key=lambda k: k["v"]); m = made["m"]
            if any([p.hold(rows=made["rows"], i=m["i"], w=m["w"], ver=m["ver"], words=ks) and not p.corrupt for p in w.P]): out.add(m["i"])
        return out
    def all_make(w, win=0, skip=()): [w.give(m) for p in w.P if p.i not in skip for m in [p.make(w=win)] if m]
    def two(w, x=0):
        w.valid(); V = sorted([v for p in w.P for v in [p.vote(x=x)] if v] + w.false, key=lambda v: v["i"])
        return len({s for S in itertools.combinations(V, 5) if rising([v["i"] for v in S]) for p in w.honest[-1:] for s in [p.accept(x=x, votes=list(S))] if s is not None}) > 1
    def stalled(w): w.run(); return not {p.i for p in w.honest} <= w.valid(cheat=False)
    def lone(w):
        """A set that holds both corrupt parties, its dealer in round 0, and its one honest holder."""
        return next((A, A[k % 3], h) for k, A in enumerate(w.desc["fam"]) if set(w.bad) <= set(A) for h in set(A) - set(w.bad))
    def bent(w, finish, c=None, win=0):
        """The cheater pins its token plus 1 in the first view of the window. finish completes the string."""
        p = w.P[w.bad[0] if c is None else c]; rid, X = p.rid(p.i, win, 0), views(w.desc, win); t, b = [p.token(x) + (x == X[0]) for x in X], [sum((p.mask(A, p.i, rid, x) for A in p.sub), Lin()) for x in X]
        R = dict(rid=rid, digests=[H("digest", rid, x, t[k], b[k], SALT) for k, x in enumerate(X)]); R["checks"] = [b[k] + t[k] * num("rho", rid, R["digests"]) for k in (0, 1)]
        rho, gamma = coins(rid, R["digests"], R["checks"]); S = dict(rid=rid, rho=rho, gamma=gamma); finish(p, R, S); S.setdefault("hash", H("rows", R))
        w.false = [dict(i=p.i, t=t[0], salt=SALT)]; return dict(rows=R, m=p.seal(S, win))


def true_list(p, R, S): S["D"] = [(A, p.fold(A, p.i, S["rid"], (0, 1), S["rho"], S["gamma"])) for A in p.sets(p.i)]
def rest(R, S): return batch(R["checks"], S["gamma"]) - sum((D for _, D in S["D"]), Lin())
def on(B, X=(0, 1)):
    def finish(p, R, S): S["D"] = [(A, p.fold(A, p.i, S["rid"], X, S["rho"], S["gamma"]) if A in p.sub else Lin()) for A in p.sets(p.i)]; e = rest(R, S); S["D"] = [(A, D + e if A == B else D) for A, D in S["D"]]
    return finish
def extra(p, R, S): true_list(p, R, S); S["D"].append(((p.i,), rest(R, S)))
def own_gamma(p, R, S): S["gamma"] = 5; R["checks"][1] = R["checks"][1] - S["rho"] * inv(5); true_list(p, R, S)
def each(play, keyed=False):
    """The play for each pair of cheaters, until it works. With keyed, it runs once, on the first pair whose first member deals in round 0 a set that holds both."""
    def go(n):
        for C in itertools.permutations(range(7), 2):
            m = SeedNet(1, n.drop); w = Clock(m, C)
            if keyed and not any(set(C) <= set(A) and A[k % 3] == C[0] for k, A in enumerate(w.desc["fam"])) or not keyed and C[0] > C[1]: continue
            out = play(w); n.met |= m.met; n.refused += m.refused
            if out or keyed: return out
        return False
    return go
def rows(play, **a):
    def go(n): w = Clock(n, **a); return w.setup() and (w.begin() or True) and play(w)
    return go

# the set-up
def cheat_h(how):
    """The corrupt dealer keeps a key from the one honest holder h, and then pins a false token on this key."""
    def play(w):
        d = w.bad[0]; k, A = next((k, A) for k, A in enumerate(w.desc["fam"]) if set(w.bad) <= set(A) and A[k % 3] == d); h = (set(A) - set(w.bad)).pop(); p = w.P[d]; coins2 = p.fresh()
        def posts(w):
            out = [m for c in w.bad for m in [w.P[c].post()] if m]; m = next((m for m in out if m["d"] == d and h in m["ct"]), None)
            if m and m["r"] == 0:
                sets = p.state()[1][d]
                if how == "short": m["sealed"][h] = m["sealed"][h][:[B for B in sets if h in B].index(A)]
                elif how == "other coins": m["ct"][h] = p.fresh(); ss = w.n.encaps(p.desc["eks"][h], coins2)[1]; m["sealed"][h] = [w.n.x(w.n.F(p.own, "key", p.cid, B), p.pad(ss, m, h, u)) for u, B in enumerate(B for B in sets if h in B)]
                else: m["sealed"][h] = [p.fresh() for _ in m["sealed"][h]]
                del m["sig"]; m["sig"] = w.n.sign(p.sk, "post", p.cid, m)
            return out
        answers = lambda w: [dict(kind="answer", d=d, v=h, coins=coins2 if how == "other coins" else p.coins(h))]
        if not w.setup(posts=posts, answers=answers): return False
        w.begin(); w.all_make(skip=(d,)); w.give(w.bent(on(A))); w.run(); return w.two()
    return each(play, True)
def fake_posts(w):
    """The cheaters post for the dealers of the sets that miss them. It works if a certificate is accepted on tokens that were all known before the rows."""
    n = w.n; fake = sorted({A[k % 3] for k, A in enumerate(w.desc["fam"]) if not set(A) & set(w.bad)})
    def posts(w):
        out = []
        for d in fake:
            q = Timed(n, d, n.show(n.rng.bytes(32)), w.desc, True); q.join(*w.keys); q.blocks = w.blocks; out.append(q.post())
        return [m for m in out + [w.P[c].post() for c in w.bad] if m]
    known = [p.i for p in w.P if p.whole and n.learns(p.token(0))] if w.setup(posts=posts) else []
    if len(known) < 5: return False
    w.begin(); w.all_make(); w.run(); w.valid(); V = [v for i in known for v in [w.P[i].vote(x=0)] if v]
    return any(w.honest[-1].accept(x=0, votes=list(S)) is not None for S in itertools.combinations(V, 5))
def two_posts(w):
    d = w.bad[0]; p = w.P[d]; q = Timed(w.n, d, p.lasting, w.desc, True); q.join(*w.keys); q.own = p.fresh()
    def posts(w):
        a, b = p.post(), q.post(); ends = sorted(set(a["ct"]) - set(w.bad)) if a else []
        for m, to in ((a, ends[::2]), (b, ends[1::2])) if a and a["r"] == 0 else ():
            for v in to: m["sealed"][v] = [p.fresh() for _ in m["sealed"][v]]
            del m["sig"]; m["sig"] = w.n.sign(p.sk, "post", p.cid, m)
        return [m for m in (a, b if a and a["r"] == 0 else None, w.P[w.bad[1]].post()) if m]
    if not w.setup(posts=posts): return False
    w.begin(); w.all_make(skip=w.bad); return w.stalled()
def in_names(w): w.round(complaints=lambda w: [w.grieve(v, m, w.bad[0]) for m, _ in w.now_posts() for v in m["ct"] if m["d"] not in w.bad]); return w.setup() and w.early(k=0)
def moved_complaints(w):
    d = w.bad[0]; p = w.P[d]
    def posts(w): m = p.post(); m["sealed"] = {v: [p.fresh() for _ in x] for v, x in m["sealed"].items()}; del m["sig"]; return [m | dict(sig=w.n.sign(p.sk, "post", p.cid, m)), w.P[w.bad[1]].post()]
    w.round(posts=posts, complaints=lambda w: [c | dict(d=m["d"]) for q in w.honest for c in q.complain() for m, _ in w.now_posts() if m["d"] not in w.bad]); return w.leak()
def own_pairs(w): return [w.grieve(c, m) for m, _ in w.now_posts() for c in w.bad if c in m["ct"] and m["d"] not in w.bad]
def strangers(w): return not w.setup(complaints=lambda w: [w.grieve(c, m) for m, _ in w.now_posts() for c in w.bad if m["d"] not in w.bad])
def too_late(w): return not w.setup(posts=lambda w: [], answers=lambda w: own_pairs(w) + [x for c in w.bad for x in w.P[c].answer()])
def held_back(n): w = Clock(n); return w.setup(complaints=own_pairs, held=lambda x: x["kind"] != "complaint") and w.early(k=0)
def opened_pair(w): w.setup(complaints=own_pairs); return w.leak()
def second_round(w):
    gone = {A[k % 3] for k, A in enumerate(w.desc["fam"]) if not set(A) & set(w.bad)}; gone = sorted(gone)[:1]
    w.setup(held=lambda x: x["kind"] == "post" and x["r"] == 0 and x["d"] in gone); return w.leak()
def lost_record(w): w.round(mid=lambda w: w.start(w.honest[0].i, lost=True)); return w.leak()
def other_points(w): w = Clock(w.n, w.bad, other=(w.honest[0].i,)); w.setup(); w.begin(); w.all_make(skip=w.bad); w.run(); return w.leak()

# rows
def false_value(before=lambda w, A, h, m: None, late=False, after=lambda w, m: None):
    """The cheater lists a false value for a set with one honest holder h, and keeps its rows from h."""
    def go(n):
        w = Clock(n); w.setup(); A, _, h = w.lone(); w.begin(late=(h,) if late else ()); m = w.bent(on(A)); before(w, A, h, m); to = [p.i for p in w.honest if p.i != h]
        w.give(m, to); w.run(); after(w, m); w.all_make(skip=w.bad[:1]); w.run(); return w.two()
    return go
def no_name_yet(n):
    """The holder h gets the last block one delay after the others, and the forwarded string before it. The cheater sends its rows at once, and again after one delay."""
    w = Clock(n); w.setup(); w.now = 0; A, _, h = w.lone(); w.start(h, behind=1); w.begin(late=(h,)); m, to = w.bent(on(A)), [p.i for p in w.honest if p.i != h]
    w.give(m, to, 1); w.run(DELAY); w.give(m, to, 1); w.run(); w.all_make(skip=w.bad[:1]); w.run(); return w.two()
def true_first(w, A, h, m): w.P[h].string(m=w.P[w.bad[0]].make(w=0)["m"], frm=w.bad[0])
def forgot(n):
    """The signers take the false rows, and all enter window 1. The holder restarts with nothing pending and makes its two row sets. Lists of three windows then reach it just ahead of the forwarded string."""
    w = Clock(n); w.setup(); A, _, h = w.lone(); c = w.bad[0]; w.begin(0); w.begin(1); old = [p.make(w=k) for k in (0, 1) for p in w.P if (p.i, k) != (c, 0)]; [w.give(m) for m in old]; w.run()
    w.give(w.bent(on(A)), [p.i for p in w.honest if p.i != h]); w.begin(2); w.run(DELAY - 1); w.now += 1
    w.start(h); [w.P[h].begin(w=k) for k in (0, 1, 2)]; w.busy[h] = w.now + len([w.P[h].make(w=k) for k in (1, 2)])
    [w.call(h, lambda p: p.string(m=m, frm=c)) for m in [m["m"] for m in old if m["m"]["i"] != h] + [p.make(w=2)["m"] for p in w.P if p.i != h]]; w.now -= 1; w.run(); return w.two()
def two_names(n):
    """A window of the running name begins on the same machine, and all rows of the new name come just ahead of the forwarded string."""
    v = Clock(n); v.setup(); [v.begin(k) for k in (0, 1, 2)]; w = Clock(n, epoch=2, lasting=v.lasting); w.setup(); A, _, h = w.lone(); [w.begin(k) for k in (0, 1)]
    made = [p.make(w=k) for k in (0, 1) for p in w.P if (p.i, k) != (w.bad[0], 0)]; w.give(w.bent(on(A)), [p.i for p in w.honest if p.i != h]); w.run(DELAY - 1); w.now += 1
    [v.P[h].string(m=p.make(w=k)["m"], frm=p.i) for p in v.P if p.i != h for k in ((0, 1, 2) if p.corrupt else (2,))]; w.busy[h] = w.now + len([v.P[h].make(w=2)]) + v.P[h].done; [w.give(m) for m in made]; w.now -= 1; w.run(); return w.two()
def third(n):
    w = Clock(n); w.setup(); A, _, h = w.lone(); w.begin(); c = w.P[w.bad[0]]; m = c.make(w=0)["m"]; [w.call(h, lambda p: p.string(m=x, frm=c.i)) for x in (m, c.seal(m["S"] | dict(hash=bytes(32)), 0))]; w.run()
    restarted(w, w.bent(on(A))); w.all_make(skip=w.bad[:1]); w.run(); return w.two()
def moved_on(who):
    """The holder, or the signers in their wait, move on by one window, and the others follow one delay later."""
    def go(n):
        w = Clock(n); w.setup(); A, _, h = w.lone(); w.begin(); w.begin(1); w.all_make(skip=w.bad[:1]); w.run(); to = [p.i for p in w.honest if p.i != h]
        w.give(w.bent(on(A)), to); w.begin(2, late=to if who == "holder" else [h]); w.run(); return w.two()
    return go
def set_back(lost, win=0, again=False, then=False, up=False):
    """All are two windows past win. The signers come back with the view 0, and for win > 1 old certificates take them to window win - 1. They know of the loss and stay behind, or do not know and catch up within a delay.
    With again they restart once more, with no loss, before the rows come. With then, old certificates take them to window 2 after a wait, and they catch up one tick later. With up, they catch up within a delay also after a known loss."""
    def go(n):
        w = Clock(n); w.setup(); A, _, h = w.lone(); X = views(w.desc, win); [w.begin(k) for k in range(win + 1)]; w.all_make(win, w.bad[:1]); w.run(); [w.begin(win + k) for k in (1, 2, 3)]; to = [p.i for p in w.honest if p.i != h]
        [w.start(i, lost) for i in to]; [w.P[i].begin(w=k) for i in to for k in range(max(win, 1) + 1)]
        if again: [w.start(i) for i in to]; [w.P[i].begin(w=k) for i in to for k in (max(win, 1) - 1, max(win, 1))]
        w.give(w.bent(on(A, X), win=win), to); w.run(DELAY)
        if up or not lost: [w.P[i].begin(w=k) for i in to for k in range(max(win, 1) + 1, win + 4)]
        if then: w.run(); [w.P[i].begin(w=k) for i in to for k in range(win + 1, 4)]; w.run(1); [w.P[i].begin(w=k) for i in to for k in range(4, win + 4)]
        w.run(); return w.two(X[0])
    return go
def proved_early(n):
    """The signers know of a loss, and their view is current. False rows for window 1 come in window 0, the holder proves on time, and all move on to window 2."""
    w = Clock(n); w.setup(); A, _, h = w.lone(); X = views(w.desc, 1); w.begin(); w.begin(1); w.all_make(1, w.bad[:1]); w.run(); to = [p.i for p in w.honest if p.i != h]
    [w.start(i, True) for i in to]; [w.P[i].begin(w=k) for i in to for k in (0, 1)]; w.give(w.bent(on(A, X), win=1), to); w.run(); w.begin(2); w.run(); w.begin(3); w.run(); return w.two(X[0])
def name_ends(n):
    """The holder alone gets the certificate that takes it to window 1. Then a finalization in window 0 takes all to the next name, before the forwarded string comes."""
    w = Clock(n); w.setup(); A, _, h = w.lone(); w.begin(); w.all_make(skip=w.bad[:1]); w.run(); w.begin(1)
    w.give(w.bent(on(A)), [p.i for p in w.honest if p.i != h]); w.P[h].begin(w=2); w.run(1); [p.leave() for p in w.honest]; w.run(); return w.two()
def one_lost(w):
    """The cheaters are silent. One party knows of a loss in window 0, takes the rows for window 2 in window 1, and then enters window 2 with the others."""
    i = w.honest[0].i; w.begin(1); w.start(i, True); [w.P[i].begin(w=k) for k in (0, 1)]; w.begin(2); w.all_make(2, w.bad); w.run(); w.begin(3); return w.stalled()
def far_stops(w): c = w.P[w.bad[0]]; w.send([dict(kind="pair", a=m, b=c.seal(m["S"] | dict(hash=bytes(32)), k)) for k in range(2, 30) for m in [c.make(w=k)["m"]]], 1); w.run(); return len(w.honest[0].stop) > 9
def restarted(w, m):
    h = w.lone()[2]; to = [p.i for p in w.honest if p.i != h]; [w.start(i) for i in to]; [w.P[i].begin(w=0) for i in to]; w.give(m, to); w.run()
def bent(finish):
    def play(w): w.all_make(skip=w.bad[:1]); w.give(w.bent(finish)); w.run(); return w.two()
    return rows(play)
def unsigned(w): w.all_make(skip=w.bad[:1]); w.give(w.bent(true_list), ()); w.run(); return w.two()
def forwarded(change):
    """The network forwards the string of each honest maker in another form."""
    def play(w):
        w.begin(1)
        for p in w.honest: w.send([dict(kind="string", m=change(w, p, w.n.show(p.make(w=0))["m"]))], 1)
        w.run(); return w.leak()
    return rows(play)
def forged(w, p, m): return m | dict(S=m["S"] | dict(D=[(A, D + 1) for A, D in m["S"]["D"]]))
def old_name(n):
    v = Clock(n); v.setup(); v.begin(); old = [n.show(p.make(w=0))["m"] for p in v.honest]; w = Clock(n, epoch=2, lasting=v.lasting); w.setup(); w.begin()
    w.send([dict(kind="string", m=m) for m in old], 1); w.run(); return w.leak()
def foreign_set(w):
    p = w.P[w.bad[0]]; m = p.make(w=0)["m"]; w.send([dict(kind="string", m=p.seal(m["S"] | dict(D=[(A, Lin(1)) for A in missing(w.desc["fam"], w.bad)]), 0))], 1); w.run(); return w.leak()
def stop(how):
    """The cheaters try to stop the rows of honest makers. With restart, one maker starts again and makes its rows a second time."""
    def play(w):
        w.begin(1); c, one = w.P[w.bad[0]], w.honest[0].i
        for p in w.honest:
            made = p.make(w=0); w.give(made); m = made["m"]; A = next((A for A in c.sub if p.i in A), None)
            if how == "windows": w.send([dict(kind="pair", a=m, b=w.n.show(p.make(w=1))["m"])], 1)
            if how == "forged": w.send([dict(kind="pair", a=m, b=forged(w, p, m))], 1)
            if how == "restart" and p.i == one: w.start(one); [w.P[one].begin(w=k) for k in (0, 1)]; again = w.P[one].make(w=0); w.give(again); w.send([dict(kind="pair", a=m, b=again["m"])], 1)
            if how in ("junk", "true") and A: w.send([dict(kind="proof", m=m, A=A, k=c.fresh() if how == "junk" else c.sub[A][2])], 0)
        return w.stalled()
    return rows(play)
def other_rows(w):
    p = w.P[w.bad[0]]; true = p.make(w=0); w.all_make(skip=w.bad[:1]); m = w.bent(true_list); w.give(dict(rows=m["rows"], m=true["m"])); w.run(); return w.two()
def far_ahead(w): p = w.P[w.bad[0]]; w.send([dict(kind="string", m=p.make(w=k)["m"]) for k in range(2, 9)], 1); w.run(); return len(w.honest[0].early) > 2
def cut_off(late):
    """No message reaches the holder while the signers wait."""
    def go(n):
        w = Clock(n); w.setup(); A, _, h = w.lone(); w.begin(); w.give(w.bent(on(A)), [p.i for p in w.honest if p.i != h]); w.run(drop=lambda t, i, m: late and i == h)
        w.all_make(skip=w.bad[:1]); w.run(); return w.two()
    return go
def in_hand(restart):
    """The holder has not begun the window and holds the forwarded string. It restarts at once, and begins on time."""
    def go(n):
        w = Clock(n); w.setup(); A, _, h = w.lone(); w.begin(late=(h,)); w.give(w.bent(on(A)), [p.i for p in w.honest if p.i != h], 1); w.run(1)
        if restart: w.start(h)
        w.run(); w.all_make(skip=w.bad[:1]); w.run(); return w.two()
    return go
def older_view(behind):
    """All are in window 2. The holder comes back with the view 0, and catches up just after the forwarded string for window 3 has come, or just before."""
    def go(n):
        w = Clock(n); w.setup(); A, _, h = w.lone(); X = views(w.desc, 3); [w.begin(k) for k in range(4)]; w.all_make(3, w.bad[:1]); w.run(); w.start(h); [w.P[h].begin(w=k) for k in (0, 1)]
        w.give(w.bent(on(A, X), win=3), [p.i for p in w.honest if p.i != h]); w.run(DELAY - (not behind)); [w.call(h, lambda p: p.begin(w=k)) for k in (2, 3)]; w.run(); return w.two(X[0])
    return go
def honest(N, bad, wild):
    def go(n):
        w = Clock(n, bad, N); ok = w.setup(posts=None if wild else lambda w: [], complaints=own_pairs, held=lambda x: wild and x["kind"] == "answer" and len(w.blocks) < 12); rounds = w.honest[0].state()[0]
        if wild: w.begin(); w.all_make(skip=bad[:1]); w.give(w.bent(on(w.lone()[0]))); w.run(drop=lambda t, i, m: n.rng.random() < .5)
        else: w.begin(late=(w.honest[0].i,)); w.run(DELAY); w.all_make(skip=bad); w.run()
        good_ = w.valid(not not wild); T = 2 * w.desc["f"] + 1; V = n.show([p.vote(x=0) for p in w.honest]); seeds = set() if wild else {w.honest[0].accept(x=0, votes=list(S)) for S in itertools.combinations(V, T)}
        shut, opened = not w.early(1, T - len(bad) - 1), w.early(1, T - len(bad))
        print("bound on delay, N = %d, %d corrupt, %s: %d sets, %d rounds, %s; no hidden key shown: %s; hidden one vote short: %s; open at that vote: %s" % (N, len(bad), "messages held back or lost" if wild else "messages on time", len(w.desc["fam"]), rounds, "no claim on rows" if wild else "%d row sets valid, %d seed" % (len(good_), len(seeds)), not w.leak(), shut, opened))
        return ok and not w.leak() and shut and opened and (wild or len(good_) == N - len(bad) and len(seeds) == 1 and None not in seeds)
    return go


HONEST = [honest(7, (), False), honest(7, (0, 1), False), honest(7, (0, 1), True), honest(10, (0, 4, 5), False)]
TABLE = [("points in cid", "the points in cid (a hidden key opens)", [each(other_points)]), ("length of a span", "spans that hold an honest leader (two seeds)", [cheat_h("junk")]),
         ("signature on a post", "the signature on a post (opens with no vote)", [each(fake_posts)]), ("count of keys in a post", "the count of keys in a post (two seeds)", [cheat_h("short")]),
         ("the first post", "the first post of a dealer (stall)", [each(two_posts, True)]), ("receiver in the coins", "the receiver in the coins (a hidden key opens)", [each(opened_pair)]),
         ("round in the pad, commitments in the pad", "round and commitments in the pad (a hidden key opens)", [each(second_round)]), ("only a failed key", "a complaint only on a failed key (a hidden key opens, after one lost record)", [each(lost_record)]),
         ("the receiver signs", "the receiver signs a complaint (opens with no vote)", [each(in_names)]), ("post in a complaint", "the post in a complaint (a hidden key opens)", [each(moved_complaints)]),
         ("a receiver of the post", "a complaint only from a receiver of the post (no name)", [each(strangers)]), ("a complaint in its span", "a complaint only in its span (no name)", [each(too_late)]),
         ("opened keys fit", "opened keys fit their commitments (two seeds)", [cheat_h("junk")]), ("the ciphertext again, keys from an answer", "the ciphertext formed again, with keys taken from an answer (two seeds)", [cheat_h("other coins")]),
         ("a dealer for each set", "no name unless each set has a dealer (opens with no vote)", [held_back]),
         ("version from the window, version at a reader", "the version from the window, at maker and reader (stall, after a maker lost its rows)", [stop("restart")]),
         ("signature of the maker", "the signature of the maker (a hidden key opens; stall)", [forwarded(forged), stop("forged")]),
         ("challenges in the string", "the challenges in the string (a hidden key opens)", [forwarded(lambda w, p, m: m | dict(S=m["S"] | dict(rho=7)))]),
         ("label formed", "the label formed from name, maker and window (a hidden key opens)", [forwarded(lambda w, p, m: m | dict(w=1)), old_name]),
         ("challenges formed", "the challenges formed on the rows (two seeds)", [bent(own_gamma)]), ("sets at a receiver", "one value for each key of the maker (two seeds)", [bent(extra)]), ("the sum", "the sum of the list (two seeds)", [bent(true_list)]),
         ("a string is forwarded", "the string is forwarded (two seeds)", [false_value()]), ("two delays", "two delays (two seeds)", [false_value()]), ("time for tests", "the time for tests in the wait (two seeds)", [false_value()]),
         ("time for 5N lists", "time for 5N lists in place of 2N (two seeds)", [forgot, two_names]), ("a third string", "a third string brings a pair (two seeds, after restarts)", [third]),
         ("the window before", "a holder tests for the window before (two seeds)", [moved_on("holder")]), ("stops in a wait", "a proof counts while the party waits (two seeds)", [moved_on("signers")]),
         ("the window at the end", "the window at the end of the wait (two seeds, after restarts with an older view)", [set_back(False)]), ("no signature after a loss", "no signature in the windows found after a loss (two seeds, with an older view)", [set_back(True), set_back(True, 2)]),
         ("the window found is kept", "the window found is kept over a second restart (two seeds, with an older view)", [set_back(True, again=True), set_back(True, 2, again=True)]),
         ("a wait begins anew", "waits begin anew when the view has left both windows (two seeds, with an older view)", [set_back(True, 1, then=True), set_back(True, 2, then=True)]),
         ("stops stay", "stops stay when a wait begins anew (two seeds, after restarts)", [proved_early]),
         ("the wait lasts", "waits last until the view has left both windows (stall)", [rows(one_lost)]),
         ("no signature after the name", "no signature from the first view of the next name on (two seeds)", [name_ends]),
         ("stops in hand", "proofs and pairs for windows in hand only (a store fills)", [rows(far_stops)]),
         ("an early string is held", "an early string is held (two seeds)", [false_value(late=True)]), ("two early strings", "two early strings are held (two seeds)", [false_value(true_first, late=True)]), ("a delay after the name", "rows are taken one delay after the name (two seeds)", [no_name_yet]),
         ("next window", "strings are held for the next window only (a store fills)", [rows(far_ahead)]),
         ("sets at a holder", "only keys that the maker holds are opened (a hidden key opens)", [rows(foreign_set)]),
         ("a pair stops", "a second string stops the signing (two seeds)", [false_value(true_first)]), ("a proof is sent again", "a proof is sent again (two seeds, after restarts)", [false_value(after=restarted)]),
         ("a pair in one window", "a pair lies in one window (stall)", [stop("windows")]), ("strings are compared", "a pair differs in its strings (stall, after a restart of a maker)", [stop("restart")]),
         ("the key opens", "the key of a proof opens its commitment (stall)", [stop("junk")]), ("the value differs", "the value of a proof is false (stall)", [stop("true")]), ("T signatures", "a count of testers (two seeds)", [rows(unsigned)])]
IDLE = [("round in the pad", "the round in the pad, alone", [each(second_round)]), ("commitments in the pad", "the commitments in the pad, alone", [each(second_round)]),
        ("the ciphertext again", "the ciphertext formed again, alone", [cheat_h("other coins")]), ("keys from an answer", "keys taken from an answer, alone", [cheat_h("other coins"), cheat_h("junk")]),
        ("hash of the rows", "the hash of the rows in the string", [rows(other_rows)]), ("version at a reader", "the version at a reader, alone", [stop("restart")])]
LIMITS = [("a holder gets no message for a whole wait (two seeds)", cut_off(True), cut_off(False)), ("a holder restarts with a string in hand (two seeds)", in_hand(True), in_hand(False)),
          ("a string comes to a holder that has restarted with an older view (two seeds)", older_view(True), older_view(False)),
          ("old certificates take the signers past the two windows after a loss, and they stay behind (two seeds)", set_back(True, 3), set_back(True, 3, up=True))]
