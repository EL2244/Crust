"""The capped window as messages between parties, with the tests of Table A (proofs/capped-window.md) and of batches and attempts.

Run:  python3 window_inputs_toy.py   (four to seven minutes)

The rounding is ideal. Honest runs, forgeries and false lifts run at full size under a stock verifier. The other plays run on linear forms, where the rank of the view decides what shows.
Each play must fail under all rules and work with the rule of its row dropped. Random walks of a lying coordinator test the ledger after each step and the view at the end, and directed runs test the sum over live attempts.
"""
import sys

from _window_plays import *

bad, FULL = [], ((3, 1, 2, 1, {2}), (5, 2, 3, 2, {1, 4}))
full = lambda f, *a: on(f, *a, sizes=FULL)


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


@play
def reused(net, size, how):
    """One attempt meets a second message: while it is open, after a refusal or after its release. Low and Release carry a true copy of c, so a second request has other bytes and meets no stored reply.
    With skip and released the second message goes from Top to Release. With twice no second message comes, and Low is asked again with another challenge."""
    w = World(net, size, room=5)
    for _ in range(5):
        b = w.deal(w.request(w.few(), 4))
        for k in range(4):
            for last in (False, True):
                msg = w.message()
                c = lambda w, b, k: dict(ct=challenge(represent(w.game.alg.tr(w.rec), form(b"", msg)), w.top1(b, k)))
                if last and how == "twice":
                    w.ask(b, k, "low", ct=H("other", k) + bytes(16)) and w.ask(b, k, "release")
                else:
                    w.attempt(b, k, msg, low=None if last and how in ("skip", "released") else c, release=c, until="release" if last or how in ("refused", "released") else "low")
        w.settle(b, w.close(b))
    return w.game.small() if how == "skip" else w.game.key()


@play
def parted(net, size):
    """All signers pass Top on one message and then on another. One honest signer calls Low after the first, and a second one after the other."""
    w = World(net, size, room=5)
    S = tuple(sorted(w.good[:max(2, w.T - w.f)] + w.C))
    for _ in range(3):
        b = w.deal(w.request(S, 4))
        for k in range(4):
            for i in w.good[:2]:
                w.attempt(b, k, until="hash") and net.show(w.p[i].low(rid=b["rid"], k=k))
        w.settle(b, w.close(b))
    return w.game.key()


@play
def recharged(net, size):
    """Release is asked again at the honest signers with false copies of c, which they drop, until each report wraps, and cheaters report zero. True sums count each attempt once."""
    w, true = World(net, size), np.zeros(4, int)
    while true.max() <= limit(w.rec) and (b := w.deal(w.request(w.few(), 4))):
        for k in range(4):
            n = len(w.game.done)
            w.attempt(b, k)
            if len(w.game.done) > n:
                true += spectrum(w.game.done[n][3], 4)
                all(w.p[i].release(rid=b["rid"], k=k, ct=H("copy", t) + bytes(16)) is not None for i in b["S"] if i not in w.C for t in range(2 ** w.rec["row"]["bits"] - 1))
        w.settle(b, w.close(b, [i for i in b["S"] if i not in w.C]), lambda j, rs: [(c, zeros(w), w.p[c].told(b["rid"], c, j, zeros(w))) for c in w.C] + rs)
    return true.max() > limit(w.rec)


@play
def steered(net, size, how):
    """The coordinator gives the top bits, one value for all or one for each signer, or the challenge for the low part. With a value for each signer the attempts stop after Low."""
    w = World(net, size, room=4)
    S, msg, pick = w.all if how == "each" else w.few(), w.message(), lambda k: np.array([k, 0, 1, 2])
    ct = lambda w1: challenge(represent(w.game.alg.tr(w.rec), form(b"", msg)), w1)
    flat = lambda k, i: next(x for t in range(256) for x in [np.array([k, i, t % 16, t // 16])] if max(spectrum(ct(x), 4)) <= 120)      # its challenge passes the peak test
    chosen = [ct(pick(k)) for k in range(4)]
    for _ in range(4):
        b = w.deal(w.request(S, 4))
        for k in range(4):
            w.attempt(b, k, msg, hash=dict(one=dict(w1=pick(k)), each=dict(w1=lambda i: flat(k, i))).get(how, {}), low=dict(ct=chosen[k]) if how == "low" else {}, until="low" if how == "each" else "release")
        w.settle(b, w.close(b))
    return w.game.answered & set(chosen) if how == "one" else w.game.key() if how == "each" else w.game.thin(True)


@play
def lifted(net, size, how):
    """Gives True at the first release with a false lift."""
    wide = dict(inner=dict(kp=1200), upper=dict(km=1200), under=dict(reach=(1200, 0))).get(how, {})
    w = World(net, size, True, 75 if wide else 0, **wide)
    if not w.stands:
        return False
    w.F.cut = dict(carry=(6000, 0), inner=(1200, 0), under=(1200, 0), upper=(0, 1200)).get(how, (0, 0))
    low = dict(margin=dict(m=0), value=dict(psi=np.full((6, 256), Q // 2)), skip=None).get(how, {})
    for _ in range(16 if wide else 1 if how == "carry" else 4):
        w.batch(w.few(), 40, low=low)
        if w.game.lifts:
            return True


@play
def forged(net, size, how):
    """Gives True if the stock verifier accepts a signature on a context and message that some honest signer did not approve under this key."""
    pair = (min(set(range(1, 6)) - size[4]), max(set(range(1, size[0] + 1)) - size[4]))
    w = World(net, size, True, share={pair[1]: pair[0]} if how == "number" else None)
    ctx, msg, claim, S = b"", b"approved", (b"", b"target"), w.few()
    aim = lambda w, b, k: challenge(represent(w.game.alg.tr(w.rec), form(*claim)), w.top1(b, k))
    if how in ("none", "key", "number"):
        msg = claim[1]
    if how == "step":
        claim = ctx, msg = two(S, 16)
    if how == "key":
        World(net, size, True, beside=w, dealer=b"second").say("top", ctx, msg)
    elif how == "number":
        S = tuple(sorted(pair + w.C[1:]))
        w.say("top", ctx, msg, who=pair[:1])
    elif how == "split":
        w.say("top", b"tar", b"get")
        msg = claim[1]
    elif how == "long":
        ctx, msg = b"c" * 256, b"m"
        claim = (b"", ctx + msg)
    if how in ("long", "string", "mu", "hash", "release"):
        w.say("top", ctx, msg)
    extra = dict(string=dict(top=dict(Mp=form(*claim))), mu=dict(hash=dict(mu=represent(w.game.alg.tr(w.rec), form(*claim)))), hash=dict(hash=lambda w, b, k: dict(ct=aim(w, b, k))),
                 release=dict(release=lambda w, b, k: dict(ct=aim(w, b, k)))).get(how, {})
    b = w.batch(S, 16, msg=msg, ctx=ctx, claim=claim, **extra)
    return any(w.forged(x, *claim) for x in b["sigs"])


@play
def spoiled(net, size):
    """A cheater sends a false response. Gives True if the honest coordinator outputs a triple that fails. Zero bytes stand for one that has no encoding."""
    w = World(net, size, True, honest=True)
    c = w.p[w.C[0]]
    c.share = (c.share + 1) % Real.p
    b = w.batch(w.few(), 16, msg=b"m" if not w.say("top", b"", b"m") else None)
    return any(x is not None and not w.forged(x, b"", b"m") for x in b["sigs"])


def signs(size, tilted, count):
    """Nobody is corrupt. Sets come in turn, and one holder restarts after each batch."""
    def run(net):
        w, done, made = World(net, size[:4] + (set(),), True, tilted, honest=True), 0, 0
        while done < count:
            S = tuple(sorted(w.all[(made + j) % w.N] for j in range(w.T + made % (w.N - w.T + 1))))
            b, ctx, made = w.deal(w.request(S, 8)), b"context %d" % made, made + 1
            for k in range(8):
                w.say("top", ctx, b"message %d" % done)
                sig = w.attempt(b, k, b"message %d" % done, ctx)
                done += w.forged(sig, ctx, b"message %d" % done)
            w.settle(b, w.close(b)), w.start([w.all[made % w.N]])
        return all(list(p.U) == w.game.sums[w.rec["rho"]] and not p.O and p.cnt == 8 * made * bool(tilted) for p in w.p.values() if not p.corrupt) and not w.game.lifts
    return run


def walk(net, size, tilted, steps=150):
    """A lying coordinator takes steps in any order, with fields from this run, from other batches or of its own. Gives the counts of the run and the claims that failed."""
    w, r, bs, said, reqs = World(net, size, tilted=tilted, room=1 + 9 * (not tilted)), net.rng, [], [], []
    pick = lambda xs: xs[int(r.integers(len(xs)))]
    some = lambda xs, least=0: tuple(x for x in xs if r.random() < 0.7) or tuple(xs[:least])
    short = False
    for _ in range(steps):
        move = pick(("deal", "sign", "sign", "sign", "part", "close", "settle") * 4 + ("start", "back", "replay"))
        if move == "deal":
            S, K = pick((w.few(), w.few(1), w.all) * 3 + (some(w.all, 1), w.few() + w.C[:1])), int(pick((1, 2, 3, 4, 4, 4, 0, -2, 9)))
            over = pick(({},) * 6 + (dict(U=zeros(w)), dict(U=()), dict(O=frozenset()), dict(cnt=0), dict(cnt=0, keep=True, U=(1500,) * 4), dict(M=S, n=None), dict(roles=w.C[:1] * (w.f + 1)), dict(rid=pick([b["rid"] for b in bs] or [b""]))))
            req = w.request(S, K, who=S if "M" in over else None, **{x: v for x, v in over.items() if x not in ("M", "n")}) if set(S) - set(w.C) else None
            each = pick(({},) * 9 + ({pick(w.good): pick((dict(U=zeros(w)), dict(cnt=0), dict(S=w.all), dict(K=1)))},))
            [w.say("deal", *two(x.get("S", S), x.get("K", K))) for x in each.values()]
            reqs.append(req) if req else w.start()
            bs += filter(None, [req and w.deal(req, each, skip=pick(((),) * 9 + (w.good[-1:],)))])
        elif move == "replay" and reqs:
            bs += filter(None, [w.deal(pick(reqs))])
        elif move in ("sign", "part") and bs:
            b, ct = pick(bs[-1:] * 3 + bs[-2:]), r.bytes(48)
            lie = lambda **x: pick(({},) * 4 + tuple({y: v} for y, v in x.items()))
            if move == "sign":
                b["at"] = b.get("at", -1) + 1
                w.attempt(b, pick((b["at"],) * 4 + (0,)), top=lie(Mp=b"x"), hash=lie(ct=ct, w1=np.zeros(4, int)), low=lie(ct=ct, m=0, psi=np.full(4, Q // 2)), release=lie(ct=ct, S=w.all, J=(), e=zeros(w)), until=pick(("release",) * 3 + ("top", "hash", "low")))
            else:
                name = pick(("top", "hash", "low", "release"))
                net.show(getattr(w.p[pick(b["S"])], name)(rid=b["rid"], k=int(r.integers(4)), **(dict(ctx=b"", msg=w.message()) if name == "top" else {})))
        elif move == "close" and bs:
            b = pick(bs[-1:] * 3 + bs[-3:])
            said.append((b, w.close(b, pick((None, None, some(w.all))))))
        elif move == "settle" and said:
            (b, reps), zero = pick(said[-1:] * 3 + said[-3:]), lambda j: [(c, zeros(w), w.p[c].told(b["rid"], c, j, zeros(w))) for c in w.C]
            w.settle(b, pick((reps,) * 4 + (pick(said)[1],)), pick((None, None, lambda j, rs: zero(j), lambda j, rs: zero(j)[:1] * 4, lambda j, rs: [(l, zeros(w), t) for l, _, t in rs])), pick((w.good, w.good, some(w.good))))
        elif move == "start":
            w.start(some(w.all))
        elif move == "back":
            w.restore(some(w.good[1:]))
        _, U, O, cnt = w.disk(w.good[0])["state"]      # the disk that only moves forward covers all releases and all settled attempts
        short |= any(x > u + 120 * sum(t[2] for t in O) for x, u in zip_longest(w.game.sums.get(w.rec["rho"], ()), U, fillvalue=0)) or tilted and cnt < w.game.count.get(w.rec["rho"], 0)
    claims = dict(short=short, key=w.game.key(), thin=w.game.thin(True), spent=w.game.spent(w.rec), count=tilted and w.game.overrun(w.rec), undealt=w.game.undealt)
    return len(bs), len(w.game.done), {x for x, v in claims.items() if v}


def live(w):
    """The largest sum over the live attempts."""
    row, out = w.rec["row"], np.zeros(4, int)
    for rid, b in w.F.b.items():
        for k, a in b["att"].items():
            for Mp in a["open"]:
                ct, psi = challenge(represent(w.game.alg.tr(w.rec), Mp), a["w1"]), a["X"] % Q
                passes = max(spectrum(ct, 4)) <= row["P"] and psi.min() >= row["kp"] + 16 * row["m"] and psi.max() < Q - row["km"] - 16 * row["m"]
                if passes and all(i in a["out"].get(ct, ()) or k in w.p[i].b.get(rid, {}).get("att", ()) for i in b["signers"]):
                    out += spectrum(ct, 4)
    return out.max()


def near(net, size):
    """Batches stay open with attempts that wait before Release, and are settled on one true report. Gives the largest live sum over the limit."""
    w, r, top, opened = World(net, size), net.rng, 0, []
    for _ in range(200):
        b = w.deal(w.request(w.few(), int(r.integers(1, 5))))
        for k in range(b["K"] if b else 0):
            w.attempt(b, k, until=("low", "release", "release")[int(r.integers(3))])
            top = max(top, live(w))
        opened += [b] if b else []
        if opened and (not b or r.random() < 0.5):
            c = opened.pop(0)
            w.settle(c, w.close(c, [i for i in c["S"] if i not in w.C][:1]), lambda j, rs: [(x, zeros(w), w.p[x].told(c["rid"], x, j, zeros(w))) for x in w.C] + rs, w.good)
    return top / limit(w.rec)


def walks(count, drop=()): return (walk(Net(seed, drop), SIZES[seed % 4], seed % 3 == 0) for seed in range(count))


TABLE = (("kid formed", "A, the name of a key hashes its dealer: the dealer of another key bars the true deal", on(barred, "dealer")), ("named dealer, kid formed", "A, with no named dealer: a stranger bars it", on(barred, "stranger")),
         ("degree", "A, a degree of f or more: the key", on(degree, 0)), ("degree", "A, a degree under T: releases with no signature", full(degree, 1)), ("row covers cut", "A, the row covers the cut of the engine: a release with a false lift", full(lifted, "under")),
         ("largest batch", "A, the bound on K_max: a report wraps", on(rowed, "batch")), ("limit fits", "A, the limit fits a stored sum: the limit is passed", on(rowed, "limit")),
         ("engine by kid", "A, the engine is found by the name of the key: s2 under the small noise", on(copied)),
         ("count at top", "A, the duty on memory, at Top: the key", on(resumed, "top")), ("count at release", "A, at Release: the limit is passed", on(resumed, "release")), ("count at close", "A, at Close: the same", on(resumed, "close")),
         ("count at deal", "A, at Deal, on a copy taken after the write: the same", on(paused)),
         ("one deal", "A, one deal for a name: a spent key starts again", on(again)), ("compare", "A, a write compares the state: the limit is passed", on(stale)),
         ("write first", "A, nothing leaves before the write: the same", on(unwritten)), ("count on disk", "A, the count lies on disk: the cap on attempts is passed", on(counted, "restart")),
         ("all make", "batch, all N make: a sum on the key under too little noise", on(thinned, "makers")), ("set rises", "batch, S holds each party once: the same", on(thinned, "repeat")), ("set size", "batch, S has T members: the same", on(thinned, "short")),
         ("set size", "batch, the same rule: s2 under the small noise", on(thinned, "short", True)),
         ("rid S", "batch, rid hashes S: the same", on(thinned, "split")), ("rid formed", "batch, rid is formed: the same", on(thinned, "named")),
         ("rid formed, count at deal", "batch, with the refusal of a count that exists, on one name dealt twice: the same", on(twice, "name")), ("own nonce, count at deal", "batch, the own nonce with this refusal: the same", on(twice, "hello")),
         ("nonce spent, count at deal", "batch, Deal spends the nonce, with this refusal: the same", on(twice, "kept")), ("piece place", "batch, a helper's piece names batch and attempt: the same", on(thinned, "few")), ("hand place", "batch, pads name batch and attempt: the same", on(thinned, "few")),
         ("roles", "batch, roles of the engine: the key", on(thinned, "roles")), ("batch size", "batch, K at most K_max: a report wraps", on(wide)), ("batch size", "batch, K at least 1: the cap on attempts is passed", on(counted, "minus")),
         ("ledger form", "batch, a sum for each root: the limit is passed", on(asked, "short")), ("sums", "batch, sums do not fall: the same", on(asked, "low")), ("triples", "batch, open triples stay: the same", on(asked, "open")),
         ("sizes", "batch, sizes in triples: the same", on(asked, "minus")), ("no wrap", "batch, sums do not wrap: the same", on(asked, "wrap")), ("limit", "batch, the limit: the same", on(asked, "none")),
         ("limit less P", "batch, the limit keeps P back: the same", on(asked, "none")), ("rid ledger", "batch, rid hashes the ledger: the same, after restores in turn", on(turns, "U")), ("own nonce", "batch, the own nonce stands: the same", on(delayed)),
         ("no wrap", "batch, the count does not wrap: the cap on attempts is passed", on(counted, "wrap")), ("count up", "batch, the count does not fall: the same", on(counted, "low")), ("count cap", "batch, the cap: the same", on(counted, "none")),
         ("tests before keep", "batch, a refused request is written only after this test: the same", on(kept)), ("keep in the act", "batch, it is written in the act of Deal: the same", on(late, 1)), ("count of the request", "batch, Deal writes the count of the request: the same, after restores in turn", on(merged)),
         ("count stays", "batch, Settle keeps the count: the same", on(counted, "none")), ("rid count", "batch, rid hashes the count: the same, after restores in turn", on(turns, "cnt")),
         ("keep in the act", "batch, a ledger is kept in the act of Deal: the limit is passed", on(late, 0)), ("confirm tags", "batch, the tags of Confirm: the same", on(confirmed, "junk")),
         ("dealt rid", "batch, they name rid: the same", on(confirmed, "old")), ("dealt ends", "batch, they name sender and receiver: the same", on(confirmed, "mirror")),
         ("own memory, count at close", "batch, only the process that dealt reports, with the count at Close: the limit is passed", on(refund, "restart")), ("close first", "batch, Close ends all attempts: the same", on(refund, "before")),
         ("signers report, of this set", "batch, helpers do not report, and reports come from S: the same", on(refund, "helper")), ("enough", "batch, f + 1 reports: the same", on(refund, "few")), ("distinct", "batch, of distinct parties: the same", on(refund, "repeat")),
         ("report tags", "batch, tags on reports: the same", on(refund, "false")), ("own tag", "batch, the tag on the own report: the same", on(refund, "own")), ("tag rid", "batch, a tag names rid: the same", on(refund, "old")),
         ("tag report", "batch, a tag covers the report: the same", on(refund, "body")), ("report form", "batch, a value for each root: the same", on(refund, "short")), ("largest", "batch, the largest report: the same", on(refund, "any")),
         ("reserve charged", "batch, the reserve with no reports: the same", on(refund, "none")), ("this triple only", "batch, Settle drops this triple only: the same", on(planted)),
         ("triple stands", "batch, the triple stands in the ledger: a repeated Settle is charged twice", on(stray, "settle")), ("charge approved", "batch, the word on a charge: a stranger's Settle charges the reserve", on(stray, "charge")), ("nonce spent", "batch, Deal spends the nonce: a repeat opens a settled triple again", on(echoed)),
         ("deal requester", "batch, the requester at Deal: a stranger takes all batches", on(stray, "deal")),
         ("requester", "batch and attempt, the requester: a stranger ends all attempts", on(stray, "close") + on(stray, "release")),
         ("repeat", "attempt, a repeat gets the stored reply: no attempt completes", on(stray, "top") + on(stray, "low")),
         ("at most the reserve", "batch, at most the reserve: one cheater raises the charge", on(ended, "report")), ("hello names", "batch, a reply names key and number: a slip takes the room of a key", on(ended, "hello")),
         ("verdict", "attempt, the verdict: a release with a false lift", full(lifted, "carry")), ("verdict, helper tags", "attempt, verdict and tags: an attempt is settled in a batch that is not dealt", on(early)),
         ("new", "attempt, Top on a new attempt only: s2 under the small noise", on(reused, "skip")), ("new", "attempt, the same rule, with one Low at each of two honest signers: the key", on(parted)),
         ("new, low once", "attempt, with Low that runs once, where all signers call both Lows: the key", on(reused, "open")),
         ("new, low once, refusal closes", "attempt, with these two and a refusal that closes, after a refusal: the key", on(reused, "refused")), ("new, release closes", "attempt, a new attempt with Release that closes: the key", on(reused, "released")),
         ("low once, low challenge", "attempt, Low runs once, with c from memory: the key", on(reused, "twice")), ("release closes", "attempt, Release closes: a report wraps and the limit is passed", on(recharged)),
         ("approved", "attempt, approval: a forgery", full(forged, "none")), ("approval kid", "attempt, it names the key: the same", full(forged, "key")), ("approval number", "attempt, it names the number: the same", full(forged, "number")), ("approval step", "attempt, it names the step: the same", full(forged, "step")),
         ("fields apart", "attempt, context and message apart: the same", full(forged, "split")), ("context length", "attempt, at most 255 bytes: the same", full(forged, "long")), ("message formed", "attempt, M' is formed: the same", full(forged, "string")),
         ("mu formed", "attempt, mu is formed: the same", full(forged, "mu")), ("challenge formed", "attempt, the challenge is formed: the same", full(forged, "hash")), ("release challenge", "attempt, Release takes it from memory: the same", full(forged, "release")),
         ("top from engine", "attempt, w1 from the engine: a chosen challenge is answered", on(steered, "one")), ("top from engine", "attempt, the same rule, with a value for each signer: the key, at Low", on(steered, "each")),
         ("low challenge", "attempt, Low takes c from memory: s2 under the small noise", on(steered, "low")), ("peak", "attempt, the peak test: the limit is passed", on(peaked)),
         ("window", "attempt, the window: a release with a false lift", full(lifted, "none")), ("margin formed", "attempt, its margin is formed: the same", full(lifted, "margin")), ("inner range", "attempt, it reads kappa+: the same", full(lifted, "inner")), ("inner range", "attempt, it reads kappa-: the same", full(lifted, "upper")),
         ("low from engine", "attempt, the last value from the engine: the same", full(lifted, "value")), ("low passed", "attempt, Release follows Low: the same", full(lifted, "skip")),
         ("set from memory", "attempt, S from memory: a sum on the key under too little noise", on(thinned, "set")), ("helpers formed", "attempt, helpers are formed: the same", on(thinned, "helpers")), ("masks", "attempt, masks: the same", on(thinned, "all")),
         ("mask place, mask values", "attempt, masks name the attempt or its values: the same", on(thinned, "all")), ("charge formed", "attempt, the charge is formed: the limit is passed", on(refund, "charge")),
         ("verify", "attempt, Verify before output: a triple that has no encoding leaves", full(spoiled)))
IDLE = (("named dealer", "the named dealer alone", on(barred, "stranger")), ("own kid", "the test of kid in Deal", on(other, "kid")), ("batch approved", "the approval of S and K", on(other, "batch")),
        ("count at deal", "the refusal of a count that exists, alone, on one name dealt twice", on(twice, "name") + on(twice, "hello") + on(twice, "kept")), ("nonce spent", "Deal that spends the nonce, alone, on one name dealt twice", on(twice, "kept")), ("own memory", "the process that dealt, alone", on(refund, "restart")),
        ("low once", "Low that runs once, alone", on(reused, "twice") + on(reused, "open")), ("refusal closes", "a refusal that closes, alone", on(reused, "refused")),
        ("one word", "one verdict for a batch", on(other, "word")), ("abort ends batch", "the end of a batch at an abort", on(other, "abort")), ("helper tags", "the tags of helpers alone", on(early)),
        ("verdict", "the verdict alone, toward a helper that does not deal", on(early)), ("signers report", "the test of the reporter at Close alone", on(refund, "helper")), ("of this set", "the test at Settle alone", on(refund, "helper")),
        ("tag ends", "sender and receiver in the tag of a report", on(refund, "mirror")), ("mask place", "batch and attempt in masks alone", on(thinned, "all")), ("mask values", "M', w1 and psi' in masks alone", on(thinned, "all")))

if __name__ == "__main__":
    print("Runs with nobody corrupt, 20 signatures each, at 2 of 3, 3 of 5 and 4 of 7, in the stock form and at margins 119 and 75. Then plays.")
    controls(check, TABLE, IDLE, [signs(z, m, 20) for z in SIZES[:3] for m in (0, 119, 75)])
    runs = list(walks(300))
    check("300 random walks: %d batches, %d complete attempts, and no claim fails" % (sum(x[0] for x in runs), sum(x[1] for x in runs)), not any(x[2] for x in runs))
    found = {r: next((sorted(x[2]) for x in walks(300, (r,)) if x[2]), []) for r in ("all make", "helpers formed", "low challenge", "count up", "sums", "close first", "enough", "distinct")}
    check("walks find a failure without " + "; ".join("%s (%s)" % (r, ", ".join(v)) for r, v in found.items()), all(found.values()))
    kept, gone = ([near(Net(s, d), SIZES[s % 4]) for s in range(8)] for d in ((), ("limit",)))
    check("8 runs on live attempts reach %d to %d%% of the limit, and %d to %d%% with no limit" % tuple(100 * f(x) for x in (kept, gone) for f in (min, max)), max(kept) <= 1 < min(gone))
    print("%d rows of plays, %d drops with no play found" % (len(TABLE), len(IDLE)))
    sys.exit(1 if bad else 0)
