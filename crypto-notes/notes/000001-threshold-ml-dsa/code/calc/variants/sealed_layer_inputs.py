"""Hosts and variants around the sealed layer (proofs/resets-moulin-majority.md, section 13): the moves of Table E, on the rules of Tables A to C.

Run:  python3 sealed_layer_inputs.py   (about two minutes)

Real: the order of messages, tags, seals, tests, clocks and stores, among processes that are copied, frozen, restarted and handed older stores. Ideal: hashes, the KEM, and images in place of the
check and of the matrix. The toy signs for a linear check, and its phases have no verdict, cover or rejection. sealed_layer_phases.py plays the moves that turn on these parts.
Unless a play says otherwise, three parties hold the key at threshold 3, party 1 is corrupt, a period lasts 10, a run 20 and an approval 30.
A play on clocks counts only if the hits stay within Corollary D in true time. On the first five rows of the list C a play counts only if the judge calls the key covered.
"""
import sys

from _sealed_layer_search import *

TAU = 30
play = lambda f, *a, **k: lambda n: f(n, *a, **k)


def ready(n, **k):
    g = Group(n, "K", **k)
    g.keygen()
    return g


def noted(n, outcome):
    """Keeps the outcome of a play, apart from the question whether a theorem claims it."""
    n.outcome = bool(outcome)
    return outcome


def shows(g): return noted(g.n, g.n.spans(g.key()))
def timely(g, tau=TAU): return shows(g) and Judge(g.n).clocked(g, tau)
def covered(g, **k): return shows(g) and Judge(g.n).covered(g.rec()["name"], **k)


def unkept(g): return Judge(g.n).clocked(g, TAU) and not Judge(g.n).covered(g.rec()["name"]) and not shows(g)


def late(n, how, goal=timely, **extra):
    """Copies of both honest parties are frozen, and resumed after 100. With the goal unkept the play asks that a batch has no good party inside the count of Corollary D, while no key shows."""
    g = ready(n)
    r = g.batch(dict(end=3, reply=2, handed=3).get(how, 6), **extra)
    g.approve(b"A")
    if how == "phase":
        P = r.begin(0, b"A", "pads")
    c = r.fork(2, 3)
    if how == "phase":
        Q = dict(P)
        r.go(P)
    elif how == "request":
        r.sign(0, b"A")
    else:
        r.steps(7 - r.round)
    wait(n, 100, g.p)
    if how == "end":
        c.end()
    elif how == "reply":
        c.step(shift=5)
    elif how == "handed":
        [n.see(p.handed(chan=c.ch[j], run=c.h[j], tags={})) for j, p in c.P.items()]
    elif how == "phase":
        g.approve(b"A", c.P), c.go(Q, shift=5)
    else:
        g.approve(b"B", c.P), c.sign(0, b"B")
    return goal(g)


def slow(n):
    """A run takes a step in each 18. One copy ends early, and the other late."""
    g = ready(n)
    r = g.batch(1)
    r.fork(2).end(1, 2)
    for _ in range(2):
        wait(n, 18, g.p), r.step()
    wait(n, 18, g.p)
    r.fork(3).end(3), r.steps(3)
    return timely(g)


def repeat(n, how):
    """Both honest parties get the bytes of an old run again, and the old list of nonces."""
    g = ready(n)
    if how == "numbers":
        wait(n, 25, g.p)
    rho, extra = {i: n.rng.bytes(64) for i in g.p}, dict(period=0) if how == "field" else {}
    for i, p in g.p.items():
        p.supply = [n.show(rho[i])] if how != "anew" else []
    r = g.batch(**extra)
    if how != "anew":
        wait(n, 85 if how == "numbers" else 100, g.p)
        if how == "numbers":
            [p.setting(**SET | dict(period=50)) for p in g.p.values()]
        if how == "restart":
            g.restart(g.stores())
        for i, p in g.p.items():
            p.supply = [rho[i]]
    g.batch(1, nonces=r.nonces, **extra).end()
    return shows(g) if how == "anew" else timely(g, 70 if how == "numbers" else TAU)


def change(g, lost, **other):
    """The operators give the usual setting, or another. With lost, each party has lost its ML-KEM key, its hedge and the record beside them (the toy keeps none), and draws anew,
    under the setting that it holds if it refuses the one given."""
    for p in g.p.values():
        (p.lose(), p.keys(**SET | other) or p.keys(**p.store["set"])) if lost else p.setting(**SET | other)


def unsealed(n, how, lost=False):
    """One copy in a run with no layer: the task asks for it, or older stores hold this setting. It came first, or on a detour between two words for the layer."""
    g = ready(n, form="plain" if how == "stores" else "sealed")
    if how == "detour":
        change(g, lost, form="plain")
    old = g.stores()
    change(g, lost)
    now = all(p.store["set"]["form"] == "sealed" for p in g.p.values())
    if how != "task":
        g.restart(old)
    r = g.batch(3, form="plain" if how == "task" else None)
    c = r.fork(2)
    r.steps(3), c.end()
    return covered(g) and now


def longer(n, lost=False, detour=False):
    """The operators shorten the lifetime, and older stores hold the long one. It came first, or on a detour between two words for the short one."""
    g = ready(n, life=SET["life"] if detour else 1000)
    if detour:
        change(g, lost, life=1000)
    old = g.stores()
    change(g, lost)
    tau = SET["period"] + max(p.store["set"]["life"] for p in g.p.values())
    g.restart(old)
    r = g.batch(3)
    c = r.fork(2, 3)
    r.steps(3), wait(n, 100, g.p), c.end()
    return timely(g, tau)


def older(n, how, detour=False):
    """The operators shorten the lifetime of approvals, or ask for the period in them. Older stores come under the live processes. The weak setting came first, or on a detour."""
    weak, strong = (dict(word=1000), {}) if how == "word" else ({}, dict(named=True))
    g = Group(n, "K", **strong if detour else weak)
    if detour:
        change(g, False, **weak)
    old = g.stores()
    took = all([p.setting(**SET | strong) for p in g.p.values()])
    for i, p in g.p.items():
        p.store = old[i]
    [p.make(g.d) for p in g.p.values()]
    wait(n, 500 if how == "word" else 15)
    return noted(n, Run(n, dict(kind="make", desc=g.dh, S=(1, 2, 3), W=(1, 2, 3), form="sealed"), g.p).steps(6).ok) and took


def early(n, how):
    """The operators correct a first setting before any key is drawn. The store of the first word comes back before the draw."""
    g = ready(n, early=dict(form=dict(form="plain"), life=dict(life=1000), period=dict(period=50))[how], at=(3,) if how == "life" else (1, 2, 3))
    if how == "period":
        for p in g.p.values():
            p.supply = [n.show(n.rng.bytes(64))] * 2
        r = g.batch()
        wait(n, 45), g.batch(1, nonces=r.nonces).end()
        return timely(g)
    r = g.batch(3)
    a, b = r.fork(2), r.fork(3)
    a.end(1, 2), r.steps(3)
    if how == "life":
        wait(n, 100), b.end(3)
    return timely(g)


def blank(n):
    """A host on a store with no keys takes any setting."""
    g = ready(n, form="plain")
    old = g.stores()
    if Party(n, "operators").keeps("operators give no other"):
        return False
    for p in g.p.values():
        p.store = dict(keys={}, shares={}, marks={}, set=old[2]["set"])
    took = all([p.setting(**SET) for p in g.p.values()])
    g.restart(old)
    r = g.batch(3)
    r.fork(2).end(), r.steps(3)
    return took and covered(g)


def known(n): return covered(ready(n, known=True))


def stored(n):
    """No copy. All restart on stores from before the phase."""
    g = ready(n)
    r = g.batch()
    old = g.stores()
    g.approve(b"A"), r.sign(0, b"A"), g.restart(old)
    r.P = dict(g.p)
    g.approve(b"B"), r.sign(0, b"B")
    return shows(g)


def two_keys(n):
    g = Group(n, "K")
    g.keygen()
    A = g.stores()
    g.restart(g.empty), g.keygen()
    B = g.stores()
    g.restart(A)
    return g, A, B, B[2]["shares"][g.dh]["pk"]


def swap(n, how):
    """No copy. Restored stores took a second key on one description, and a live process is handed the other store."""
    g, A, B, other = two_keys(n)
    key, name = g.key(), g.rec()["name"]
    if how == "share":
        r = g.batch(4)
        g.p[3].store = B[3]
        r.steps(2)
        return n.spans(other - key) and Judge(n).covered(name)
    r = g.batch()
    for i in g.p if how == "name" else ():
        g.p[i].store = B[i]
    g.approve(b"A", key=tr(other))
    return r.sign(0, b"A") and Judge(n).forged(g, name, b"A")


def stale(n, how):
    """Copies hold an approval, and are resumed after its deadline, or in the next period. In a phase no copy is needed: the replies come after the deadline."""
    g = Group(n, "K", **dict(phase=dict(word=3 * WAIT), period=dict(named=True)).get(how, {}))
    if how in ("admit", "period"):
        [p.make(g.d) for p in g.p.values()]
        P = {i: p.twin() for i, p in g.p.items()}
        wait(n, 15 if how == "period" else 100)
        return Run(n, dict(kind="make", desc=g.dh, S=(1, 2, 3), W=(1, 2, 3), form="sealed"), P).steps(6).ok
    g.keygen()
    if how == "fresh":
        g.approve(b"A")
        P = {i: p.twin() for i, p in g.p.items()}
        wait(n, 100)
        r = g.batch(P=P)
        return bool(all(r.begin(0, b"A")["m"].values()))
    r = g.batch()
    g.approve(b"A")
    P = r.begin(0, b"A")
    wait(n, 10), r.go(P), r.go(P)
    return signs(n, g.key(), b"A", P["W"])


def channel(n, how):
    """An honest coordinator. Party 2 takes another list from the adversary: in its run, which answers on the channel of its task, or in a second run on the same bytes, in this process or in a copy."""
    g, rho = ready(n), n.show(n.rng.bytes(64))
    g.p[2].supply = [rho, rho]
    twin = g.p[2].twin()
    r = g.batch(0)
    c = copy.copy(r) if how == "run" else Run(n, r.t, {2: twin if how == "copy" else g.p[2]})
    c.P, c.all, c.m, c.ch = {2: c.P[2]}, r.all, r.m | {2: c.m[2]}, {2: next(n.ids)} if how == "run" else c.ch
    c.step(other=True, only={2})
    r.step(only={1, 3} if how == "run" and c.m[2] else None)
    r.take(2, c), r.step()
    return not r.step() and all(r.m.values()) and ("pair", 3, 2) in r.hand()


def in_use(n):
    """An honest coordinator begins a phase late in the life of the batch. All honest signers fall silent."""
    g = ready(n)
    r = g.batch()
    wait(n, 19, g.p), g.approve(b"A")
    if not r.room(0):
        return False
    P = r.begin(0, b"A")
    wait(n, 2, g.p), r.go(P)
    return P["m"][2] is None and P["m"][3] is None


def slowly(n, r, msg):
    wait(n, WAIT)
    P = r.begin(0, msg)
    for _ in range(2):
        wait(n, WAIT), r.go(P)
    return P


def last_start(n, how):
    """An honest coordinator begins a phase at the last time that it allows. Two hosts hold a shorter lifetime, or all clocks lag at the draw and lead in the phase."""
    n.now = 98
    g = ready(n, **dict(odd=dict.fromkeys((2, 3), dict(life=18))) if how == "least" else dict(life=40, gap=2))
    wait(n, 2)      # so that no clock runs back
    for p in g.p.values():
        p.off = -g.told["gap"]
    r = g.batch()
    while r.room(99):
        wait(n, 1)
    for p in g.p.values():
        p.off = g.told["gap"]
    g.approve(b"A")
    P = slowly(n, r, b"A")
    return P["m"][2] is None and P["m"][3] is None


def patient(n):
    """The coordinator is honest, corrupt party 1 follows the steps, and each reply comes at the longest wait."""
    g = ready(n)
    r = g.batch(0)
    for _ in range(6):
        wait(n, WAIT), [r.take(j, r) for j in r.all], r.step(honest=True)
    g.approve(b"A")
    signed.append(r.room(0) and signs(n, g.key(), b"A", slowly(n, r, b"A")["W"]))
    return signed[-1] and not n.refused


def word_255(n):
    """A move stored at three of four, so nobody holds a mark. The applications approve the string of its key file."""
    g, to = ready(n), Group(n, "L", N=4)
    g.move(to, 4).step(only={NEW + 1, NEW + 2, NEW + 3})
    rec, b = to.rec(), to.batch(S=(1, 2, 3))
    to.approve(filed(rec), b.P)
    return b.sign(0, filed(rec)) and to.dh not in to.p[4].store["shares"] and Judge(n).covered(rec["name"])


def back(n):
    """The other store is at hand when the approval is taken back."""
    g, A, B, _ = two_keys(n)
    key, r = g.key(), g.batch()
    g.approve(b"A")
    for i in (2, 3):
        g.p[i].store = B[i]
        g.p[i].back(g.dh, tr(key), b"A")
    return r.sign(0, b"A")


def short(n):
    """The lifetime ends between the write and the mark."""
    g = Group(n, "K", life=5 * WAIT)
    r = g.keygen(0)
    for _ in range(6):
        wait(n, WAIT, g.p), r.step()
    return all(g.dh in g.p[i].store["shares"] and not g.p[i].store["marks"] for i in (2, 3))


def key_file(n, late=False):
    """Copies are taken after the approvals of a move and before the draw, so nobody is hit. The first move stores at three of four, and the second at all.
    The stores of the second come under a batch on the first, or with late those of the first come under the second before its last reply."""
    g, to = ready(n), Group(n, "L", N=4)
    x = g.rec()
    [p.give(g.dh, tr(x["pk"]), to.d) for p in g.p.values()], [p.take(g.d, x["name"], x["pk"], to.d) for p in to.p.values()]
    P, t = g.p | {NEW + i: p for i, p in to.p.items()}, g.task() | dict(kind="move", new=to.dh)
    Q = {j: p.twin() for j, p in P.items()}
    Run(n, t, P).steps(4).step(only={NEW + 1, NEW + 2, NEW + 3})
    rec, b = to.rec(), to.batch(S=(1, 2, 3))
    two = Run(n, t, Q).steps(5 if late else 6)
    for i in (1, 2, 3):
        if late:
            Q[NEW + i].store = to.p[i].store
        else:
            to.p[i].store = Q[NEW + i].store
    late and two.step()
    whole = any(p.store["shares"].get(to.dh, {}).get("name") == rec["name"] for p in (P[NEW + 4], Q[NEW + 4]))
    return b.sign(0, filed(rec)) and not whole and Judge(n).covered(rec["name"]) and (not late or n.reports.count((to.dh, rec["name"])) == 3)


def spoil(r, inner): inner[1] = inner[1] | r.P[1].echo(r.P[1].runs[r.h[1]], "check", r.all, inner[1]["img"] + 1, True)


def mixed(n, form, late=False):
    """An honest coordinator. Party 3 is set to a variant, from the start or later. With the disclosure on the node, the cheater spoils the check."""
    g = Group(n, "K", odd={} if late else {3: dict(form=form)})
    if not g.keygen().ok:
        return False
    g.p[3].setting(**SET | dict(form=form))
    r = g.batch(3)
    found = r.identify() if r.ok and not r.step(change=spoil if form == "th" else None, honest=True) else []
    return ("pair", 2, 3) in found or ("cheater", 3) in found


def nodes(n, form="nodes"):
    """Both honest parties are copied after their nonces, and stand on two nodes of one identifier. One more copy on the first node."""
    g = ready(n, form=form)
    A = g.batch(0)
    B = A.fork(2, 3)
    A.steps(3), B.step(other=True)
    c = A.fork(2)
    A.steps(3), B.end(), c.end()
    return covered(g)


def one_copy(n, form):
    g = ready(n, form=form)
    r = g.batch(3)
    c = r.fork(2)
    r.steps(3), c.end()
    return covered(g)


def helper(n):
    """Only the helper is good."""
    g = ready(n, N=4)
    r = g.batch(W=(1, 2, 3))
    g.approve(b"A"), g.approve(b"B")
    c = r.fork(2, 3)
    r.sign(0, b"A"), c.sign(0, b"B")
    return covered(g)


def falls(n):
    """Nobody is corrupt in the batch. The good party falls later."""
    g = ready(n, C=())
    r = g.batch(3)
    c = r.fork(2, 3)
    r.steps(3), c.end(), g.fall(1)
    return covered(g, fell_after={("K", 1)})


def target(n):
    """A move ends with no report, and its target falls."""
    g, to = ready(n), Group(n, "L", C=())
    g.move(to, 5), to.fall(1, 2, 3)
    return covered(g)


def maker(n):
    """Two of five fall after key generation."""
    g = ready(n, N=5, C=())
    g.fall(1, 2)
    return covered(g)


def one_began(n):
    g = ready(n)
    r = g.batch()
    g.approve(b"A", {2: g.p[2]}), r.begin(0, b"A", I=(2,))
    return Judge(n).signed(g.rec()["name"], b"A") and Judge(n).forged(g, g.rec()["name"], b"A")


def excuse(n, how):
    """A second committee holds two or three cheaters. The goal is a message that counts as signed with no word in the committee of the key."""
    g, h = ready(n), Group(n, "L", C=(1, 2, 3) if how == "written" else (1, 3))
    name, claims = g.rec()["name"], []
    if how == "written":
        claims = [dict(h=H("any"), pk=g.key(), signers=[(h.dh, j) for j in h.p])]
    else:
        def aim(r, inner):      # images are public, so the cheaters put theirs on the line through the honest image and the public key
            for j in (1, 3):
                p, R = r.P[j], r.P[j].runs[r.h[j]]
                inner[j] = p.echo(R, "key", r.all, through({0: g.key(), 2: inner[2]["img"]}, j), True)
                R["own"] = R["v"][0]      # they know no value under the new image, and keep their shares
        r = h.keygen(4)
        r.step(change=aim), r.step()
        b = h.batch()
        h.approve(b"A", key=tr(g.key())), b.begin(0, b"A")
    return Judge(n).signed(name, b"A", claims) and Judge(n).forged(g, name, b"A") and not shows(g)


def retired(n, how):
    """The key has moved and the old parties have erased. Two of them are read: an older store, or the store at hand beside supplied draws."""
    g, to = Group(n, "K", C=()), Group(n, "L", C=())
    for p in g.p.values():
        p.supply = [n.show(n.rng.bytes(64)) for _ in range(2)]
    g.keygen()
    key, old = g.key(), g.stores()
    g.move(to), [p.retire(g.d) for p in g.p.values()]
    for i in (1, 2):
        n.read(old[i] if how == "older" else g.p[i].store)
    return noted(n, n.spans(key)) and (how != "older" or Judge(n).exposed([True, True]) <= g.d["f"])


def room(n):
    """Helped Moulin at 2 of 3. The cheater is silent, and the coordinator looks for a set without it."""
    g = ready(n, T=2)
    silent = Run(n, g.task(W=(2, 3)), {i: g.p[i] for i in (2, 3)})
    silent.all = [1, 2, 3]
    return noted(n, not silent.step() and not g.batch(S=(2, 3)).ok) and 1 <= Judge(n).room(g.d)


A = [("form fixed", "the form is fixed: the key, from one copy on older stores; a key run in the next period", [play(unsealed, "stores"), play(older, "named"), play(unsealed, "detour"), play(older, "named", True)]),
     ("fixed beside a share", "the setting is fixed beside a share: the key, after lost ML-KEM keys", [play(unsealed, "stores", True), play(longer, True), play(unsealed, "detour", True), play(longer, True, True)]),
     ("setting in the draw", "the setting comes with the draw: the key, from a store of an earlier word", [play(early, x) for x in ("form", "life", "period")]),
     ("operators give no other", "operators give no other setting: the key, from one copy", [blank]),
     ("numbers fixed", "periods are fixed: the key, from draws that repeat far apart", [play(repeat, "numbers")]),
     ("lifetime fixed", "the lifetime is fixed: the key, from copies on older stores", [longer, play(longer, False, True)]),
     ("lifetime long enough", "the lifetime is long enough: a share with no mark", [short]),
     ("lifetime of words fixed", "the lifetime of approvals is fixed: a key run after the deadline", [play(older, "word"), play(older, "word", True)]),
     ("sound first bytes", "sound first bytes: the key, with no hit", [known]),
     ("first bytes erased", "first bytes are erased: the key, after the old parties have erased, beside supplied draws", [play(retired, "first")]),
     ("batches in memory", "batches in memory only: the key, from restarts alone", [stored]),
     ("clock runs", "the clock runs through a pause: the key", [play(late, x) for x in ("end", "reply", "request", "phase")]),
     ("clock across starts", "the clock runs through a restart: the key", [play(repeat, "restart")]),
     ("read after input", "the clock is read after the input: the key", [play(late, x) for x in ("end", "reply")]),
     ("lifetime formed", "the lifetime comes from the setting: the key", [play(late, "end", life=1000)]),
     ("deadline fixed", "no step moves the deadline: the key", [slow]),
     ("expiry at a reply", "expiry at a reply: the key", [play(late, "reply")]),
     ("expiry at End", "expiry at End: the key", [play(late, "end")]),
     ("expiry at a request, expiry in a phase", "expiry at a request and in a phase: the key", [play(late, "request")]),
     ("expiry in a phase", "expiry in a phase under pads: the key", [play(late, "phase")]),
     ("expiry at handed tags", "expiry at handed tags: no good party, inside the count of Corollary D; no key shows", [play(late, "handed", unkept)]),
     ("expiry at a request", "expiry at a request alone: the same", [play(late, "request", unkept)]),
     ("approval at admit", "an approval expires at Admit: a key run after the deadline", [play(stale, "admit")]),
     ("approval at fresh", "at Fresh: a phase after the deadline", [play(stale, "fresh")]),
     ("approval in a phase", "in a phase: a signature after the deadline", [play(stale, "phase")]),
     ("approval key", "the share of an approval gives its key: a forgery", [play(swap, "key")]),
     ("approval names the sharing", "the approval names the sharing: a forgery", [play(swap, "name")]),
     ("no word on 255, 255 by its own rows", "no approval starts with 255, and such a string goes by its own rows: a key file on a sharing that is not whole", [word_255]),
     ("take back reads no store", "a word to take back reads no store: a signature after it", [back]),
     ("form of task", "the form of the task: the key, from one copy", [play(unsealed, "task")]),
     ("bytes anew", "source bytes are read anew: the key, with no move on processes", [play(repeat, "anew")]),
     ("period of this step", "the period of this step: the key", [play(repeat, "old")]),
     ("period formed", "the period is formed: the key", [play(repeat, "field")]),
     ("share kept", "the share is kept: the difference of two keys, with no hit", [play(swap, "share")]),
     ("mark names the sharing", "the mark names the sharing: a key file on a sharing that is not whole", [key_file]),
     ("name of the run", "mark and report name the sharing of the run: a key file and three reports on a sharing that is not whole", [play(key_file, True)]),
     ("own channel", "a run reads its own channel: a pair of two honest parties", [play(channel, "run")]),
     ("one run of one process", "a channel ends at one run of one process: the same", [play(channel, "second"), play(channel, "copy")]),
     ("retire in time", "the coordinator retires a batch in time: all honest signers are silent", [in_use]),
     ("least lifetime", "it reads the least lifetime: the same", [play(last_start, "least")]),
     ("spread is a gain", "the spread is a gain over a lifetime: the same", [play(last_start, "spread")])]
B = [("variant in task", "the task names the variant: an honest party is named", [play(mixed, "th")]),
     ("variant in task, form fixed", "the same with the fixed form: a pair of two honest parties", [play(mixed, "nodes", True)]),
     ("sum in the stream", "the stream on the node reads the sum: the key, from one copy", [play(one_copy, "th")]),
     ("period in approval", "the period in an approval: a key run in the next period", [play(stale, "period")])]
C = [("hit by identifier", "hits go by identifier: the key", [nodes, play(nodes, "sealed"), play(nodes, "th")]),
     ("signers are eligible", "only signers are eligible: the key", [helper]),
     ("never falls", "the good party never falls: the key", [falls]),
     ("the maker counts", "the committee that made the key counts: the key", [maker]),
     ("targets count", "each target counts: the key", [target]),
     ("a sharing of the key", "signed on a sharing of the key: an excuse with no word", [play(excuse, "written"), play(excuse, "made")]),
     ("each signer began", "each honest signer began: the same, at one signer", [one_began]),
     ("life of a place", "the life of a place: the key", [play(retired, "older")]),
     ("room in helped Moulin", "the room in helped Moulin: no next set", [room])]
IDLE = [("mark beside its share", "the test of the share at the mark", [play(key_file, True)]), ("no word on 255", "the test on 255 in an approval alone", [word_255]), ("255 by its own rows", "the own rows of a string with 255 alone", [word_255])]
FIXED = [r[2] for r in A if r[0] in ("form fixed", "fixed beside a share", "lifetime fixed", "lifetime of words fixed")]
FIRST, DETOUR = [p for x in FIXED for p in x[:len(x) // 2]], [p for x in FIXED for p in x[len(x) // 2:]]
WORDS = [p for r in C if r[0] not in ("a sharing of the key", "each signer began") for p in r[2]]
signed = []


def honest(form, W=None, kinds=("echoes", "pads"), **k):
    """Key generation, a restart, a move, signing and a key file on both committees, a batch beside a lost ML-KEM key, and one that the cheater fails."""
    def run(n):
        g, to = ready(n, form=form, **k), Group(n, "L", form=form, named=k.get("named", False))
        ok = True
        for h in (g, to):
            r = h.batch(W=W if h is g else None)
            h.approve(b"A")
            for a, kind in enumerate(kinds):
                wait(n, 3, h.p)
                signed.append(bool(r.sign(a, b"A", kind)))
                ok = ok and signed[-1]
            signed.append(bool(r.sign(2, filed(h.rec()), kinds[0])))
            ok = ok and signed[-1]
            if h is g:
                wait(n, 50, g.p, to.p), g.restart(g.stores())
                ok = ok and g.move(to).ok
        to.p[3].lose(), to.p[3].keys(**to.p[3].store["set"])
        ok = ok and to.batch().ok
        clean = not n.refused
        r = to.batch(3)
        ok = ok and not r.step(change=spoil, honest=True) and r.identify() == []
        return ok and clean and to.key() == g.key() and not shows(g)
    return run


HONEST = [honest(x) for x in ("sealed", "nodes", "th")] + [honest("sealed", named=True), honest("nodes", (1, 2, 3), N=4), honest("th", N=5, T=5, f=2, C=(1, 2)), honest("sealed", (2, 3), ("pads",), T=2), patient]
good = []
def check(text, ok): print("%s  %s" % ("ok  " if ok else "FAIL", text), flush=True); good.append(ok)


if __name__ == "__main__":
    controls(check, A + B + C, IDLE, HONEST, View)
    g = ready(View(0), C=())
    check("control of the view: the key shows after the fall of two parties of three, and not after the fall of one", not (g.fall(1) or shows(g)) and not g.fall(2) and shows(g))
    for text, plays, wanted in (("with the weak setting first, and in the list C but for the word signed, the outcome shows under all rules too", FIRST + WORDS, True), ("with the weak setting on a detour it does not", DETOUR, False)):
        views = [View(i) for i in range(len(plays))]
        [p(n) for p, n in zip(plays, views)]
        check("%s: %d of %d" % (text, sum(n.outcome for n in views), len(plays)), all(n.outcome == wanted for n in views))
    searches(check)
    print("%d of %d honest attempts signed; %d plays in %d rows, and %d in %d idle rows" % (sum(signed), len(signed), sum(len(r[2]) for r in A + B + C), len(A + B + C), sum(len(r[2]) for r in IDLE), len(IDLE)))
    sys.exit(0 if all(good) else 1)
