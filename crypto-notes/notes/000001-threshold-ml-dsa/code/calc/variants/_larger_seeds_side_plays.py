"""Plays on the side agreement. Party 1 is corrupt and leads turns 1 and 5 among four parties, unless a play says otherwise, and the network is the adversary's.

The adversary signs under corrupt keys only. It reads the turn and the certificates of an honest party, which follow from the messages that it has carried. A play touches a disk only where its row names a fault of the record.
Two bases means that two honest parties decided different values. Stall means that no value is decided by all within the stated rounds, with messages on time, in a state or under a move that repeats.
"""
import collections
import copy
import itertools

from _larger_seeds_side import *
from _larger_seeds_leaks import LIMITS as LEAKS


class Side:
    def __init__(w, n, N=4, bad=(1,), win=1, cid=b"cid", D=None, begin=None, silent=()):
        w.n, w.N, w.bad, w.win, w.cid, w.T = n, N, bad, win, cid, 2 * ((N - 1) // 3) + 1
        w.D = D or [disk(n) for _ in range(N)]; w.keys = tuple(d["vk"] for d in w.D); w.H = [i for i in range(1, N + 1) if i not in bad and i not in silent]
        n.counts = getattr(n, "counts", set()) | {(cid, win, p, H("header", cid, win, p)) for p in range(1, N + 1)}
        w.values = [tuple((p, H("header", cid, win, p)) for p in S) + ((cid, win),) for S in itertools.combinations(range(1, N + 1), w.T)]
        w.P = {}
        for i in w.H:
            w.start(i)
            if begin is None or i in begin: w.P[i].begin()
    def start(w, *I):
        for i in I: w.P[i] = Voter(w.n, i, w.D[i - 1], w.cid, w.keys, w.win); w.P[i].hold([(i + k) % w.N + 1 for k in range(w.N)])
    def other(w, **k): return Side(w.n, w.N, w.bad, D=[d | (dict(begun=0, file={}, side={}) if "cid" in k else {}) for d in w.D], **k)
    fmt = property(lambda w: next(iter(w.P.values())))
    def dg(w, b): return w.fmt.digest(b)
    def own(w, kind, t, dg, j=1): return dict(kind=kind, turn=t, digest=dg, signer=j, sig=w.n.sign(w.D[j - 1]["sk"], *w.fmt.string(kind, t, dg)))
    def cert(w, kind, t, dg, votes): return dict(kind=kind, turn=t, digest=dg, votes=sorted((v["signer"], v["sig"]) for v in [w.own(kind, t, dg, j) for j in w.bad] + [v for v in votes if v]))
    def root(w, t, k): return dict(turn=t, value=w.values[k] if isinstance(k, int) else k, parent=None)
    def child(w, t, b, value=None): return dict(turn=t, value=value, parent=w.dg(b))
    def offer(w, b, to, parent=None, gaps={}, below=()):
        """The corrupt party proposes b to these parties, and forms the notarization from their votes."""
        v = w.own("notarize", b["turn"], w.dg(b))
        return w.cert("notarize", b["turn"], w.dg(b), [w.P[i].proposal(block=b, signer=1, sig=v["sig"], below=list(below), parent=parent, gaps=gaps, evidence=tuple(range(1, w.N + 1))) for i in to])
    def show(w, c, to, blocks=()): return [w.P[i].certificate(**c, blocks=list(blocks)) for i in to]
    def final(w, c, to, blocks): return w.cert("finalize", c["turn"], c["digest"], w.show(c, to, blocks))
    def null(w, t, to, show=True):
        c = w.cert("nullify", t, None, [w.P[i].timeout() for i in to])
        if show: w.show(c, to)
        return c
    def second(w, b, to=(3, 4), parent=None, below=(), gaps={}, start=2):
        """Parties 3 and 4 let the turns before 5 pass. Then the corrupt party proposes b, and shows them its finalization."""
        gaps = dict(gaps) | {t: w.null(t, to) for t in range(start, 5)}
        c = w.offer(b, to, parent, gaps, below); w.show(w.final(c, to, [b, *below]), to, [b, *below]); return w.split()
    def first(w, to=(2, 3)):
        """The value 0 is final in turn 1, and only party 2 sees this."""
        b = w.root(1, 0); c = w.offer(b, to); w.show(w.final(c, to, [b]), (2,), [b]); w.show(c, (4,), [b]); return b, c
    def split(w): return len({p.decided for p in w.P.values()} - {None}) > 1
    def fetch(w, dg):
        out = []
        while dg is not None and (b := next((x for p in w.P.values() if (x := p.serve(digest=dg))), None)): out.append(b); dg = b["parent"]
        return out
    def spread(w, msgs):
        msgs = [m for m in msgs if m]
        while msgs:
            m = msgs.pop(0)
            for p in w.P.values():
                c = m if "votes" in m else p.take_vote(**m)
                if c: msgs += filter(None, [p.certificate(**(dict(blocks=w.fetch(c["digest"])) | c))])
    def shares(w): return sorted(collections.Counter(p.decided for p in w.P.values() if p.decided).values())
    def settle(w, rounds=12, evil=lambda w: None, each=lambda w: None):
        """Messages arrive in time from now on. evil moves once in a round, and each before every proposal. True if all honest parties that run decide."""
        for _ in range(rounds):
            w.spread([m for p in w.P.values() for m in p.repeat() or []]); evil(w); at = {i: p.turn for i, p in w.P.items()}
            for p in list(w.P.values()):
                each(w)
                if m := p.propose(): w.spread([dict(kind="notarize", turn=m["block"]["turn"], digest=w.dg(m["block"]), signer=p.i, sig=m["sig"])] + [q.proposal(**m) for q in w.P.values() if q is not p])
            w.spread([p.timeout() for i, p in w.P.items() if p.turn == at[i]])
        return all(p.decided for p in w.P.values())


def fault(d, kind, old):
    """A fault of the disk d in window 1. old is a copy from the time at which the window was begun."""
    if kind == "changed": e = d["side"][1][-1]; e[1] = (e[1][0], 0) + e[1][2:]
    if kind in ("lost", "unbegun"): d["side"].pop(1, None)
    if kind == "cut": del d["side"][1][1:]
    if kind == "older": d.update(copy.deepcopy(old))
    if kind == "first start": d.update(begun=0, file={}, side={})
def twice(between, judge=Side.split):
    """Party 3 votes for two values in turn 1. The function says what happens to it between the votes."""
    def run(n):
        w = Side(n, begin=(2, 4) if between == "unbegun" else None); a, b = w.root(1, 0), w.root(1, 1); w.P[3].crash = between == "crash"; old = copy.deepcopy(w.D[2])
        ca = w.offer(a, (2, 3)); fault(w.D[2], between, old)
        if between: w.start(3); w.P[3].begin()
        cb = w.offer(b, (3, 4)); w.show(w.final(ca, (2, 3), [a]), (2,), [a]); w.show(cb, (3, 4), [b])
        w.second(w.child(5, b), parent=cb, below=[b]); return judge(w)
    return run
def late_finalize(n): w = Side(n); a = w.root(1, 0); c = w.offer(a, (2, 3)); g = w.null(1, (3, 4), False); w.show(w.final(c, (2, 3), [a]), (2,), [a]); w.show(g, (3, 4)); return w.second(w.root(5, 1), gaps={1: g})
def late_nullify(n):
    w = Side(n); a = w.root(1, 0); c = w.offer(a, (2, 3)); w.show(w.final(c, (2, 3), [a]), (2,), [a]); w.start(3)
    return w.second(w.root(5, 1), start=1)
def bare_finalize(n):
    w = Side(n); a, b = w.root(1, 0), w.root(1, 1); cb = w.offer(b, (3, 4)); w.show(w.final(w.cert("notarize", 1, w.dg(a), []), (2, 3), [a]), (2,), [a]); w.show(cb, (3, 4), [b])
    return w.second(w.child(5, b), parent=cb, below=[b])
def new_root(n): w = Side(n); w.first(); return w.second(w.root(5, 1))
def bare_parent(n): w = Side(n); w.first(); x = w.root(4, 1); return w.second(w.child(5, x), parent=w.cert("notarize", 4, w.dg(x), []), below=[x])
def skipped(n):
    w = Side(n); b = w.root(1, 1); cb = w.offer(b, (3, 4)); w.show(w.null(1, (2, 3, 4), False), (2, 3, 4)); m = w.P[2].propose(); a = m["block"]
    c = w.cert("notarize", 2, w.dg(a), [w.P[i].proposal(**m) for i in (3, 4)]); w.show(w.final(c, (3, 4), [a]), (2,), [a])
    return w.second(w.child(5, b), parent=cb, below=[b], start=3)
def bad_value(kind):
    def run(n):
        w = Side(n); v = w.values[0]
        v = dict(same=(v[0],) * w.T + v[-1:], junk=((1, bytes(32)),) + v[1:], name=v[:-1] + ((w.cid, 0),), short=v[1:])[kind]
        a = w.root(1, v); c = w.offer(a, (2, 3)); w.show(w.final(c, (2, 3), [a]), (2,), [a]); return bool(w.P[2].decided) and not w.fmt.judge(w.P[2].decided, range(1, w.N + 1))
    return run
def child_value(n): w = Side(n); a, c = w.first(); return w.second(w.child(5, a, w.values[1]), parent=c, below=[a])
def few(n):
    w = Side(n)
    for k, i in ((0, 2), (1, 3)): a = w.root(1, k); w.show(w.final(w.offer(a, (i,)), (i,), [a]), (i,), [a])
    return w.split()
def made_up(kind):
    def run(n):
        w = Side(n)
        for k, i in ((0, 2), (1, 3)):
            a = w.root(1, k); v = w.own("finalize", 1, w.dg(a))
            w.show(dict(kind="finalize", turn=1, digest=w.dg(a), votes=[(1, v["sig"])] * 3 if kind == "same" else [(j, v["sig"]) for j in (1, 2, 3)]), (i,), [a])
        return w.split()
    return run
def as_finalize(n): w = Side(n); a = w.root(1, 0); c = w.offer(a, (2, 3)); w.show(c | dict(kind="finalize"), (2,), [a]); return w.second(w.root(5, 1), start=1)
def old_null(**k):
    def run(n):
        v = Side(n, win=0 if "win" in k else 1); g = v.null(1, (2, 3)); w = v.other(**k); w.first(); return w.second(w.root(5, 1), gaps={1: g})
    return run
def moved_null(n):
    w = Side(n); w.first(); g = w.null(2, (3, 4)); return w.second(w.root(5, 1), gaps={1: g, 2: g}, start=3)
def as_chain(n): w = Side(n, bad=()); w.settle(2); c = w.P[1].fin; return client_seed(n, w.cid, w.keys, w.win, c["turn"], c["digest"], c["votes"])
def other_block(n): w = Side(n); a = w.root(1, 0); c = w.final(w.offer(a, (2, 3)), (2, 3), [a]); w.show(c, (2,), [a]); w.show(c, (4,), [w.root(1, 1)]); return w.split()
def after_close(n):
    w = Side(n); a, b = w.root(1, 0), w.root(1, 1); w.show(w.final(w.offer(a, (2, 3)), (2, 3), [a]), (2, 3), [a]); w.P[3].close()
    w.show(w.final(w.offer(b, (3, 4)), (3, 4), [b]), (4,), [b]); return w.split()
def every_turn(n):
    def evil(w):
        for k, (i, p) in enumerate(w.P.items()): w.offer(w.root(p.turn, k), (i,), gaps={t: c for (x, t), c in p.certs.items() if x == "nullify"})
    return not Side(n).settle(evil=evil)
def asked_null(n): return not Side(n).settle(each=lambda w: [p.timeout(turn=p.turn) for p in w.P.values()])
def crash_at_begin(n): w = Side(n, begin=(2, 4)); w.P[3].begin(crash=True); w.start(3); return not w.settle()
def lone_certificate(n): w = Side(n, 7, (1, 2)); a = w.root(1, 0); w.offer(w.root(1, 1), (6, 7)); w.show(w.offer(a, (3, 4, 5)), (3,), [a]); w.start(3); return not w.settle(21)
def lone_finalize(n): w = Side(n); a = w.root(1, 0); w.show(w.offer(a, (2, 3)), (2,), [a]); w.start(2, 3); return not w.settle(40)
def lone_final(restart):
    def run(n):
        w = Side(n); a = w.root(1, 0); w.P[4].timeout(); w.show(w.final(w.offer(a, (2, 3)), (2, 3), [a]), (2,), [a])
        if restart: w.start(2)
        return not w.settle()
    return run
def lost_blocks(n): w = Side(n); a = w.root(1, 0); w.show(w.offer(a, (2, 3)), (2, 3), [a]); w.start(2, 3); return not w.settle()
def before_first(n):
    """Party 4 is corrupt, and the fixed order gives it turn 0. A value is final in turn 1 at party 1, and party 4 proposes another one for turn 0."""
    w = Side(n, bad=(4,)); m = w.P[1].propose(); a, b = m["block"], w.root(0, 0)
    w.show(w.final(w.cert("notarize", 1, w.dg(a), [m, w.P[2].proposal(**m)]), (1, 2), [a]), (1,), [a])
    sig = w.own("notarize", 0, w.dg(b), 4)["sig"]
    c = w.cert("notarize", 0, w.dg(b), [w.P[i].proposal(block=b, signer=4, sig=sig, below=[], parent=None, gaps={}, evidence=(1, 2, 3, 4)) for i in (2, 3)])
    w.show(w.final(c, (2, 3), [b]), (3,), [b]); return w.split()
def ahead(n):
    """Two proposals for a turn before the own one, the last on a parent of a later turn."""
    w = Side(n); b = w.root(1, 1); g = {t: w.null(t, (2, 3, 4)) for t in (1,)}; cb = w.offer(b, (3, 4)); m = w.P[2].propose(); a = m["block"]
    c = w.cert("notarize", 2, w.dg(a), [w.P[i].proposal(**m) for i in (3, 4)]); w.show(w.final(c, (3, 4), [a]), (2,), [a])
    return w.second(w.child(5, b), parent=cb, below=[b], start=3, gaps=g) or w.second(w.child(1, a), parent=c, below=[a], start=5)
def unheld(n):
    w = Side(n); a = w.root(1, 0); c = w.offer(a, (2, 3)); w.show(c, (4,)); w.show(c, (2, 3), [a]); return not w.settle() or w.split()
def no_value(n):
    w = Side(n)
    for p in w.P.values(): p.value, p.kept = None, ()
    w.settle(3); w.start(*w.H); return not w.settle() or w.split()
def goes_on(n): w = Side(n); a, c = w.first(); return w.second(w.root(5, 1), to=(2, 3, 4)) or not w.settle()
def both_fields(n): w = Side(n); a, b = w.root(1, 0), w.root(1, 1); c = w.final(w.offer(a, (2, 3)), (2, 3), [a]); w.show(c, (2,), [a]); w.show(c, (4,), [a | dict(parent=w.dg(b)), b]); return w.split()
def unkept(n):
    """The corrupt leader shows each party another value, with words that only it holds. Then the correct dealers come to count."""
    w = Side(n)
    for k, p in enumerate(w.P.values()): p.value, p.kept = None, (); w.offer(w.root(1, k), (p.i,))
    for p in w.P.values(): p.hold(w.H)
    return not w.settle(40)
def two_proposals(n):
    w = Side(n); w.null(1, (2, 3, 4)); m1 = w.P[2].propose(); w.start(2); w.P[2].hold((1, 2, 3)); m2 = w.P[2].propose()
    if not m2 or m1["block"] == m2["block"]: return False
    a, b = m1["block"], m2["block"]; ca, cb = (w.cert("notarize", 2, w.dg(m["block"]), [m, w.P[i].proposal(**m)]) for m, i in ((m1, 3), (m2, 4)))
    w.show(w.final(ca, (2, 3), [a]), (2,), [a]); w.show(cb, (3, 4), [b]); return w.second(w.child(5, b), parent=cb, below=[b], start=3)
def forged_leader(n):
    def evil(w):
        for k, p in enumerate(w.P.values()): p.proposal(block=w.root(p.turn, k), signer=p.leader(p.turn), sig=bytes(32), below=[], parent=None, gaps={t: c for (x, t), c in p.certs.items() if x == "nullify"}, evidence=(1, 2, 3, 4))
    return not Side(n).settle(evil=evil)
def forged_votes(n):
    junk = lambda w: [p.take_vote(kind=k, turn=p.turn + u, digest=bytes(32), signer=j, sig=bytes(32)) for p in w.P.values() for j in w.H for k in KINDS for u in (0, 1)]
    w = Side(n); junk(w); return not w.settle(evil=junk)
def fills(far):
    def run(n): w = Side(n); [w.P[2].take_vote(**w.own("notarize", t if far else 1, H(t))) for t in range(1, 99)]; return len(w.P[2].pool) > 9
    return run
def calm(N, silent, restarts):
    def run(n):
        w = Side(n, N, bad=(), silent=silent)
        def evil(w): w.start(*[i for i in w.H if n.rng.random() < restarts])
        return w.settle(3 * N, evil) and not w.split() and w.fmt.judge(w.fmt.decided)
    return run
def equivocated(n): w = Side(n); w.offer(w.root(1, 0), (2,)); w.offer(w.root(1, 1), (3, 4)); return w.settle() and not w.split() and w.fmt.judge(w.fmt.decided)
def apart(w): w.settle(); return len(w.shares()) == 2 and w.shares()[0] <= w.T // 2 and w.shares()[1] < w.T
def decided_first(kind, judge):
    """Parties 2 and 3 decide a value. After a fault of its disk, party 3 gets another proposal for turn 1. The judge reads who decided what, before and after."""
    def run(n):
        w = Side(n); a, b = w.root(1, 0), w.root(1, 1); old = copy.deepcopy(w.D[2])
        w.show(w.final(w.offer(a, (2, 3)), (2, 3), [a]), (2, 3), [a]); seen = {(i, p.decided) for i, p in w.P.items()}
        fault(w.D[2], kind, old); w.start(3); w.show(w.final(w.offer(b, (3, 4)), (3, 4), [b]), (3, 4), [b]); w.settle()
        return judge(sorted(collections.Counter(v for i, v in seen | {(i, p.decided) for i, p in w.P.items()} if v).values()))
    return run
def one_loss(kind):
    """Party 1 is silent, and party 3 restarts after a fault. True if nothing is decided until party 1 returns, and then all but party 3 decide."""
    def run(n):
        w = Side(n, bad=(), silent=(1,)); fault(w.D[2], kind, None); w.start(3); w.P[3].begin(); w.settle(24)
        if w.shares(): return False
        w.start(1); w.P[1].begin(); w.settle(24); return w.shares() == [w.T]
    return run
def losses(*who):
    def run(n):
        w = Side(n, bad=())
        for i in who: fault(w.D[i - 1], "lost", None); w.start(i); w.P[i].begin()
        w.settle(40); return not w.shares()
    return run
def silenced(pick):
    """In each round the network cuts off one party. No party is corrupt."""
    def run(n):
        w = Side(n, bad=())
        for _ in range(24):
            p = w.P.pop(pick(w)); w.settle(1); w.P[p.i] = p
        return not w.shares()
    return run


HONEST = [calm(4, (), 0), calm(4, (1,), .3), calm(7, (1, 2), .3), calm(10, (1, 2, 4), .2), equivocated]
TABLE = [
    ("begun", "votes only in a window that is begun (two bases, after a lost record)", [twice("unbegun")]),
    ("not closed", "no vote after the close (two bases)", [after_close]),
    ("leader", "the leader of the turn (stall)", [every_turn]),
    ("own turn", "a notarize vote in the own turn only (two bases, on a block of turn 0)", [before_first]),
    ("one notarize", "one notarize vote for a turn (two bases)", [twice(None)]),
    ("a value is judged", "a value is judged (a base that is not valid)", [bad_value(k) for k in ("same", "junk", "name", "short")]),
    ("no parent needs all turns nullified", "a block with no parent needs all turns before it nullified (two bases)", [new_root]),
    ("parent notarized", "the notarization of the parent (two bases)", [bare_parent]),
    ("turns between nullified", "the turns between nullified (two bases)", [skipped]),
    ("a value or a parent", "a value or a parent, not both (two bases)", [both_fields]),
    ("a value or a parent, the first block decides", "the same, with the first block as the value (two bases)", [child_value]),
    ("the value is formed anew", "a leader forms its value on kept words (stall)", [unkept]), ("one proposal", "one proposal for a turn (two bases)", [two_proposals]),
    ("signature on a proposal", "the signature on a proposal (stall)", [forged_leader]), ("signature on a vote", "the signature on a vote (stall)", [forged_votes]),
    ("votes near the turn", "votes are kept up to the next turn (a store fills)", [fills(True)]), ("one vote of a signer", "one vote of a signer is kept (a store fills)", [fills(False)]),
    ("only the timer", "only the timer brings a nullify vote (stall)", [asked_null]),
    ("no nullify after finalize, the certificate of a turn is written", "no nullify vote after a finalize vote, with the written certificate (two bases)", [late_nullify]),
    ("no finalize after nullify", "no finalize vote after a nullify vote (two bases)", [late_finalize]),
    ("finalize needs a notarization", "a finalize vote needs the notarization (two bases)", [bare_finalize]),
    ("T signers", "T signers (two bases)", [few]),
    ("distinct signers", "distinct signers (two bases)", [made_up("same")]),
    ("signatures in a certificate", "signatures in a certificate (two bases)", [made_up("junk")]),
    ("kind in the string", "the kind of a vote in its string (two bases)", [as_finalize]),
    ("window in the string", "the window in the string (two bases)", [old_null(win=1)]),
    ("cid in the string", "cid in the string (two bases)", [old_null(cid=b"next")]),
    ("turn in the string", "the turn in the string (two bases)", [moved_null]),
    ("own context", "a context of its own (a client reads the turn as a seed)", [as_chain]),
    ("digests of blocks", "blocks under their digests (two bases)", [other_block]),
    ("a vote is written first", "a vote is written before it leaves (two bases)", [twice("crash")]),
    ("the certificate of a turn is written", "the certificate of a turn is written (stall)", [lone_certificate]),
    ("written before the finalize vote", "a notarization is written before the finalize vote on it (stall)", [lone_finalize]),
    ("blocks are written", "blocks are written (stall)", [lost_blocks]),
    ("the finalization is served", "the finalization is served (stall)", [lone_final(False)]),
    ("first entry before the file", "the first entry comes before the file of the window (stall)", [crash_at_begin]),
    ("a lost record loses the window", "a lost record loses the window (two bases)", [twice("lost")]),
    ("tags on the record", "tags on the record (two bases)", [twice("changed")]),
]
IDLE = [
    ("no nullify after finalize", "no nullify vote after a finalize vote, alone", [late_nullify]),
    ("parent below", "the parent in an earlier turn", [ahead]),
    ("the finalization is written", "the written finalization", [lone_final(True)]), ("one finalize", "one finalize vote for a turn", [twice(None), bare_finalize]),
    ("the first block decides", "the first block as the value, alone", [child_value]),
    ("name in the digest", "the name in the digest", [old_null(win=1), old_null(cid=b"next")]), ("turn in the digest", "the turn in the digest", [skipped, ahead]),
    ("blocks before are held", "the blocks before are held at a vote", [unheld]), ("started", "the start at a valid value", [no_value]), ("stops", "the stop at the finalization", [goes_on]),
]
LIMITS = LEAKS + [
    ("a record that is cut at an entry gives two bases (control: a restart on the whole record)", twice("cut"), twice("restart")),
    ("an older copy of records and counter gives two bases (same control)", twice("older"), twice("restart")),
    ("records and counter lost, and taken for a first start, give two bases (same control)", twice("first start"), twice("restart")),
    ("after a cut, one base has f honest parties and neither has T, so no rows are valid without the cheater (same control)", twice("cut", apart), twice("restart", apart)),
    ("the same if the party has decided before the cut, since the file of the window keeps the value (same control)", decided_first("cut", lambda k: k == [1, 2]), decided_first("restart", lambda k: k == [1, 2])),
    ("after an older copy of both records, each of two bases has had f + 1 honest parties (same control)", decided_first("older", lambda k: k == [2, 2]), decided_first("restart", lambda k: k == [2, 2])),
    ("one lost record beside f silent parties stops the agreement until one returns (same control)", one_loss("lost"), one_loss("restart")),
    ("f + 1 lost records stop it for good (control: f lost records)", losses(2, 3), losses(3)),
    ("a network that cuts off the leader of each turn stops it (control: it cuts off one fixed party)", silenced(lambda w: w.fmt.leader(max(p.turn for p in w.P.values()))), silenced(lambda w: 1)),
]
