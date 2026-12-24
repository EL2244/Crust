"""Glaze on committees as messages between parties, with the tests of Tables A to C in proofs/glaze-committees.md, at ML-DSA-65's parameters.

Run: python3 committees_inputs.py   (about three minutes)
Real: the circuit of a pool, Nunatak's check with coins by Fiat-Shamir, pads, MACs, tosses, cells, Steer, gates, tags, seals and masks. The cryptography package verifies.
Idealized: a dealer makes the key and the boxes, the check runs in GF(2^16), digests have 32 bytes, nonces are rounded normal draws, and scores use floating point.
Each play is run under all rules, where it must fail, and with the rule of its row dropped. It runs with the cheater at each place of the signer set unless it says otherwise.
"""
from collections import Counter
from functools import partial

import cryptography  # noqa: F401

from _committees_plays import *
from _inputs_kit import Net, controls, plain
from committees_toy import solve3


def session(net, C, K=16, J=16, msg=b"m", **k):
    P = ready(net, C, J)
    P.w.allow(P.S, msg)
    return P, Session(P, 0, K, msg, **k)


def index_twice(net, C): return (lambda P: again(Session(P, 0, 16), lambda: other(P)))(ready(net, C))
def keep_twice(net, C): return (lambda P: again(Session(P, 0, 16), lambda: P.keep() and other(P)))(ready(net, C))
def backwards(net, C): return (lambda P: again(Session(P, 0, 16), lambda: Session(P, 16, -16).commit() and other(P)))(ready(net, C))


def reveal_twice(net, C):
    P, s = session(net, C)

    def second():
        s.msg = b"other"
        return s if s.reveal() and s.score() else None
    return again(s, second)


def past_end(net, C):
    """Attempts after the end of the pool. Their masks are read on from the streams, and they have no number e."""
    P, _ = session(net, C)
    s = Session(P, 16, 8)
    calls = [(j, *s.listed(j)) for j in s.good(defaultdict(int))[:1]] if s.scored() else []
    return bool(calls) and (s.respond(calls), P.w.rejected())[1]


def large(net, C):
    P, s = session(net, C, 80, 80)
    return bool(s.sign()) and (P.w.rejected() or P.w.twice())


def unapproved(net, C, how):
    P = ready(net, C)
    ctx, msg = (bytes(256), b"m") if how == "ctx" else (b"", b"forged")
    s = Session(P, 0, 16, b"m" if how != "none" else msg, ctx, dict(reveal=lambda p, m: m | dict(mu=P.w.pub.mu(ctx, msg))) if how == "mu" else {})
    P.w.allow(P.S, b"m", ctx)
    return P.w.forged(s.sign(), ctx + msg)


def split(net, C, how):
    """The two honest signers are led to two challenges on one nonce of their group."""
    P, s = session(net, C, 4)
    P.w.allow(P.S, b"other")
    fake = lambda l, n=0: (flow(48, l, n), opening(P.gid, P.pid, 0, 4, P.S[l], flow(48, l, n))[:32])
    far = lambda p: P.a + P.b - p
    at = dict(mu=("reveal", lambda p, m: m | dict(msg=b"other") if p == P.a else m), sum=("reveal", lambda p, m: m | dict(total=(m["total"] + 512) % 1024) if p == P.a else m),
              range=("reveal", lambda p, m: m | dict(total=m["total"] + 1024)), one=("reveal", lambda p, m: m | dict(total=m["total"] + 1024) if p == P.a else m), short=("reveal", lambda p, m: m | dict(cm=m["cm"][:2])),
              cm=("reveal", lambda p, m: m | dict(cm=swap_in(m["cm"], P.c, fake(P.c, p)[1]))), foreign=("reveal", lambda p, m: m if p == P.c else m | dict(cm=swap_in(m["cm"], far(p), fake(far(p))[1]))))
    s.hooks = dict([at[how]]) if how in at else {}
    if how in ("cm", "short", "late"):
        s.hooks["score"] = lambda p, m: m | dict(sd=swap_in(seeds, P.c, fake(P.c, p)[0]), tags=m["tags"] | cheat(p))
    if how in ("mu", "sum", "one"):
        s.hooks["score"] = lambda p, m: m | dict(sd=seeds, tags=m["tags"] | cheat(p))
    if how == "own":
        s.hooks["score"] = lambda p, m: m | dict(sd=swap_in(m["sd"], p, fake(p)[0])) if p == P.a else m
    if how == "foreign":
        s.hooks["score"] = lambda p, m: None if p == P.c else m | dict(sd=swap_in(seeds, far(p), fake(far(p))[0]), tags=cheat(p))
    held = lambda p: P.who[p].states[tuple(s.name.values())]
    mine = lambda p: P.who[P.c].tag_gate(P.who[P.c].pools[P.pid], held(p)["ssid"], P.c, p)      # a hash of public values under a key of the cheater
    cheat = lambda p: {} if p == P.c else {P.c: mine(p)[0]}
    if s.commit() and s.reveal():
        seeds = [held(l)["sd"] if l == P.c else reduce(xor, [s.out["reveal"][l]["sd"], s.out["reveal"][far(l)]["gates"][l], mine(l)[1]]) for l in range(3)]
        s.score()
    return P.w.twice()


def foreseen(net, C):
    """All three cm are the coordinator's own, so it knows each challenge before Reveal."""
    P, s = session(net, C, 4)
    sd = [flow(48, l) for l in range(3)]
    x = [opening(P.gid, P.pid, 0, 4, l, y) for l, y in zip(P.S, sd)]
    s.hooks = dict(reveal=lambda p, m: m | dict(cm=[y[:32] for y in x]), score=lambda p, m: m | dict(sd=sd))
    s.commit()
    ahead = [P.w.pub.pick(P.w.pub.mu(b"", b"m"), (s.total[n] - decode([pads(y, 4)[n] for y in x])) % 1024)[2] for n in range(4)]
    return s.reveal() and s.score() and [y[2] for y in s.picks().values()] == ahead


def alone(net, C):
    P, s = session(net, C, 4, hooks=dict(reveal=lambda p, m: None if p == (C + 1) % 3 else m))
    s.commit(), s.reveal()
    return P.w.early()


def restored(net, C):
    """Place a is a copy from the start of its pool. It binds a second session, and its reply shows the gate of b."""
    P, s = session(net, C, 4)
    x, store = P.who[P.a], P.who[P.a].save()
    s.scored()
    sd, x.pools = [s.sd(l) for l in range(3)], store
    x.commit(**s.name)
    reply = x.reveal(**s.name, cm=[s.out["commit"][l]["cm"] for l in range(3)], total=(s.total + 512) % 1024, ctx=b"", msg=b"m")
    tag, gate = P.who[P.c].tag_gate(P.who[P.c].pools[P.pid], x.states[tuple(s.name.values())]["ssid"], P.c, P.a)
    x.score(**s.name, sd=sd, tags={P.c: tag, P.b: reduce(xor, [reply["sd"], sd[P.a], gate])})
    return P.w.twice()


def called(net, C, how):
    """A rejected attempt is called. A letter pair names the honest place and the group whose value is false in its request."""
    P, s = session(net, C)
    if not s.scored():
        return False
    j = next(j for j in s.picks() if j not in s.good())
    o, place = s.listed(j), dict(a=P.a, b=P.b, c=P.c)
    false = {place[p]: swap_in(o, place[g], (o[place[g]] - P.e()[j] - sum(o)) % 512) for p, g in how}
    s.hooks["respond"] = lambda p, m: dict(m, calls=[(j, *false.get(p, o))])
    s.respond([(j, *o)])
    return P.w.rejected()


def no_pick(net, C):
    """An attempt that one session released is called again in the next, where it has no pick."""
    P, s = session(net, C, 24, 32)
    calls = [(j, *s.listed(j)) for j in s.good() if P.e()[j] < 240][:1] if s.scored() else []
    r = Session(P, 24, 1)
    return bool(calls) and s.respond(calls) and r.scored() and r.respond([(calls[0][0], 0, 0, 0)]) and P.w.solved([s.rest(0), r.rest(0)], P.S)


def calls(net, C, how):
    """Each request also names a rejected attempt, with a false value for the group that the place lacks. A second Score comes with other sd, other tags or the same bytes."""
    P, s = session(net, C, 32, 32)
    s.scored()
    true, bad = [(j, *s.listed(j)) for j in s.good()], next(j for j in s.picks() if j not in s.good())
    o = s.listed(bad)
    false = lambda p, d=0: (bad, *swap_in(o, (p + 1) % 3, (o[(p + 1) % 3] - P.e()[bad] - sum(o) + d % 512) % 512 + d // 512 * 512))
    if how in ("again", "sd", "tags", "same"):
        s.respond(true[:1])
        s.picks = lambda: s.kept
    if how in ("sd", "tags", "same"):
        s.hooks["score"] = dict(sd=lambda p, m: m | dict(sd=swap_in(m["sd"], P.c, flow(48, p))), tags=lambda p, m: m | dict(tags=m["tags"] | {P.c: flow(32, p)})).get(how, lambda p, m: m)
        if not s.score():
            return P.w.twice()
    s.hooks["respond"] = lambda p, m: m | dict(calls=dict(all=sorted(true + [false(p)]), rise=[false(p), false(p, 1)], wide=[false(p, 512)]).get(how, sorted(true[:3] + [false(p)])))
    s.respond(true)
    return P.w.rejected() or P.w.twice()


def outside(net, C):
    """The cheater does not sign. Do the halves show its missing piece modulo 3?"""
    P, rows = ready(net, C, 64), []
    P.w.allow(P.S, b"m")
    for s in (Session(P, 4 * n, 4) for n in range(16) if len(rows) < 3):
        if s.sign() or "respond" in s.out:
            c = s.lb[2, s.calls[0][0]][1]
            full, known = np.kron(np.eye(5, dtype=np.int8), matrix(c).astype(np.int8)), ml.times(c, P.w.p[C].keys[P.gid]["piece"][9 - C,][:1280])
            rows.append(np.c_[full[:640] + full[640:], (ml.centred(3 * s.halves(0)[2]) - known[:640] - known[640:]) % 3].astype(np.int8))
    return bool((solve3(np.vstack(rows)) == draw_piece(P.w.seeds[C,])[:1280] % 3).all())


def signs(net, N, S, C):
    w = World(net, C, N)
    P = Pool(w, S, 32)
    ok = w.loaded and P.make() and not w.unsound(P.pid)
    for n in range(8):
        w.allow(S, b"m%d" % n, b"ctx")
        s = Session(P, 4 * n, 4, b"m%d" % n, b"ctx")
        sig = s.sign()
        SEEN["attempts"] += 4
        SEEN["signed"] += bool(sig)
        SEEN["valid"] += bool(sig) and ml.stock_verify(PS, w.pub.pk, b"ctx", s.msg, sig)
        SEEN["other"] += bool(sig) and ml.stock_verify(PS, w.pub.pk, b"ctx", b"other", sig)
    return ok and not (net.refused or w.rejected() or w.twice() or w.naked() or w.early())


def change(rng, x, y):
    """One small change of x, in a value, a count or a length, or the value y from the same place in another run."""
    if isinstance(x, (dict, list, tuple)) and len(x) and rng.random() < 0.8:
        keys = list(x if isinstance(x, dict) else range(len(x)))
        k, l = (keys[n] for n in rng.integers(len(keys), size=2))
        z = x[l] if rng.random() < 0.2 and not isinstance(x, dict) and type(x[l]) is type(x[k]) else change(rng, x[k], y[k] if k in y or not isinstance(y, dict) and k < len(y) else x[k])
        return x | {k: z} if isinstance(x, dict) else type(x)(swap_in(x, k, z))
    how = rng.integers(4)
    if how == 0 or isinstance(x, dict):
        return y
    if isinstance(x, int):
        return x ^ 1 << int(rng.integers(5))
    if isinstance(x, np.ndarray):
        return (x[:-1], np.r_[x, x[:1]], (x + 1) % 1024)[how - 1]
    return flip(x, int(rng.integers(len(x))), 1) if how == 3 and isinstance(x, bytes) and x else x[:-1] if how == 1 else x + x[-1:]


def walk(net, C):
    """Two pools with a session each. One request of the second run to an honest place is changed, and the run goes on as far as it can."""
    w, rng = World(net, C), net.rng
    name, at, heard = ("toss open derive layer swap show keep commit reveal score respond".split()[rng.integers(11)], int(rng.integers(1, LAST + 1)), {})
    who = int(rng.choice([p for p in range(3) if p + 1 != C]))

    def hooks(first):
        def hook(p, m):
            if p != who or m.get("m", at) != at:
                return m
            return heard.setdefault(name, m) if first else next(x for x in (change(rng, m, heard[name]) for _ in range(99)) if repr(plain(x)) != repr(plain(m)))
        return {name: hook}
    for first in (True, False):
        P = Pool(w, hooks=hooks(first))
        w.allow(P.S, b"m%d" % first)
        if P.make():
            s = Session(P, 0, 8, b"m%d" % first, hooks=P.hooks)
            if s.scored() and "picks" in P.who[P.a].states.get(tuple(s.name.values()), {}):
                s.respond([(j, *s.listed(j)) for j in (s.good() + list(s.picks()))[:1]])
    return any(w.unsound(x) for p in w.p.values() for x in p.pools) or w.rejected() or w.twice() or w.naked() or w.early()


def tuples(net, C, size):
    """A fourth value in a tuple, or a missing third one, would bring a rejected attempt into the window."""
    P, s = session(net, C, 32, 32)
    s.scored()
    j = next(j for j in s.picks() if j not in s.good() and (size == 4 or (P.e()[j] + sum(s.listed(j)[:2])) % 512 < 240))
    s.respond([(j, *s.listed(j), (-P.e()[j] - sum(s.listed(j))) % 512)[:size + 1]])
    return P.w.rejected()


def empty(net, C):
    """A pool with J = 0. Does it answer a Commit?"""
    P = Pool(World(net, C), J=0)
    return P.make() and any([Session(P, a, K).commit() for a, K in ((0, 1), (0, 0), (-1, 1))])


def rewind(net, C, at):
    """A step of a kept pool is asked again, and the steps after it lead to a new Keep."""
    P = ready(net, C)
    go = dict(derive=lambda: P.derive() and rest(P, 1), swap=lambda: P.swap() and P.show() and P.keep(), show=lambda: P.show() and P.keep())[at]
    return again(Session(P, 0, 16), lambda: go() and other(P))


def cross(net, C):
    """Place b of an old pool gives the key for the half of place a in a new one, once the value of the hidden group agrees at one index."""
    w, old = World(net, C), []
    w.allow((1, 2, 3), b"m")
    for _ in range(60):
        P = Pool(w)
        P.make()
        s = Session(P, 0, 16)
        s.scored()
        for R, r in old:
            for j in sorted(set(s.picks()) & set(r.picks()) - set(s.good())):
                o, x = s.listed(j), r.listed(j)
                mix = swap_in(o, P.b, x[P.b])
                if o[P.a] == x[P.a] and all((Z.e()[j] + sum(mix)) % 512 < 240 for Z in (P, R)):
                    net.show(P.who[P.a].respond(**s.name, calls=[(j, *mix)])), net.show(R.who[P.b].respond(**r.name, calls=[(j, *mix)]))
                    return w.rejected()
        old.append((P, s))


def each(play, *a, at=(1, 2, 3), **k): return [partial(lambda net, C: play(net, C, *a, **k), C=C) for C in at]


CHAIN, COIN = base(CIRCUIT.chain[2]), base(CIRCUIT.coin)
absent = [each(one_piece), [partial(odd_set, last=6)], each(past_end), each(no_pick)]
TABLE = [
    ("T, held", "T = 1, absent values read as zero: forgery", absent[0]),
    ("restart", "pools return after a restart: forgery", each(restarted)),
    ("gid", "Toss on the name of another key: forgery", each(foreign_gid, "toss")),
    ("inside, held", "a signer outside 1 to N, absent values read as zero: a count on the hidden piece shows", absent[1]),
    ("three", "the cheater stands twice in S: a count on the hidden piece shows", [partial(odd_set, last=1)]),
    ("sixteen", "J = 24: a false bit passes", each(false_bit, CHAIN, 24, 0xff0000)),
    ("own ct", "no own ct: pid is known before Open", each(lists, 1, 0)),
    ("own ct2", "no own ct': toss is known at Derive", each(lists, 0, 1)),
    ("own ct, own ct2", "neither: a pool comes twice, forgery", each(lists, 1, 1, True)),
    ("once open", "a second Open: the cheater picks pid", each(late, 0, "again")),
    ("three r", "a fourth r: the cheater picks pid", each(late, 0, "long")),
    ("r opens", "r is not tested: the cheater picks pid", each(late, 0, "swap")),
    ("pads", "no pads: a gate of the chain shows", each(bare)),
    ("round", "the round from the request: a sum of two gates shows", each(one_round)),
    ("once layer", "a layer is answered twice: a bit of the chain shows", each(layer_twice)),
    ("sender in pads", "pads with no sender: the levels of an honest proof show", each(one_pad)),
    ("mac on levels", "no MAC on the levels: a pair rules out values of the hidden bits, and the pool ends", each(false_level)),
    ("mac on digests", "no MAC on the digests: a sum on hidden bits shows, and the pool ends", each(false_coin)),
    ("mac on digests, earlier rounds", "the same, and no MAC on earlier rounds: the pool is kept", each(false_coin, True)),
    ("draws apart", "one stream for the draws of two proofs: a sum on hidden bits shows, and the pool is kept", each(one_stream)),
    ("final test", "no final test: a false bit passes", [p for g in CIRCUIT.gates[::13] for p in each(false_bit, g[0])]),
    ("mac on pairs, earlier rounds", "no MAC on the pairs, and none on earlier rounds: a false bit passes", each(false_bit, CHAIN, then=mended)),
    ("six digests, last points", "no digests in the MAC, and no test of last points: a false bit passes on two chains", each(false_bit, CHAIN, then=two_chains)),
    ("six digests, earlier rounds", "no digests and no earlier rounds in the MAC: a changed layer passes", each(changed)),
    ("mac on bits", "no MAC on the clear bits: one signer keeps a false e", each(shifted, "a")),
    ("mac on digest", "no MAC on their digest: one signer keeps a false e", each(shifted, "bd")),
    ("bits meet", "bits are not tested on the digest: one signer keeps a false e", each(shifted, "b")),
    ("mac on bits, mac on digest", "neither MAC: a rejected response opens", each(shifted, "abd")),
    ("three r2", "a fourth r': the cheater picks toss", each(late, 1, "long")),
    ("r2 opens", "r' is not tested: the cheater picks toss", each(late, 1, "swap")),
    ("second toss", "no second toss: the coins are fixed at Derive", each(one_toss)),
    ("once derive", "a second Derive: forgery", each(rewind, "derive")),
    ("once swap", "a second Swap: forgery", each(rewind, "swap")),
    ("once show", "a second Show: forgery", each(rewind, "show")),
    ("once keep", "a second Keep: forgery", each(keep_twice)),
    ("next", "an index serves twice: forgery", each(index_twice)),
    ("end, held", "attempts past J, masks read on from the streams, an absent e read as zero: a response opens with no test", absent[2]),
    ("least K", "K = -16 moves next back: forgery", each(backwards)),
    ("once reveal", "a second Reveal: forgery", each(reveal_twice)),
    ("own cm", "no own cm: each challenge is known before Reveal", each(foreseen)),
    ("ctx", "a context of 256 bytes: forgery", each(unapproved, "ctx")),
    ("approval", "no approval: forgery", each(unapproved, "none")),
    ("gid of the pool", "approval on a gid from the request: forgery", each(foreign_gid, "reveal")),
    ("mu", "mu from the request: forgery", each(unapproved, "mu")),
    ("ssid mu", "ssid with no mu: two challenges", each(split, "mu")),
    ("ssid cm", "ssid with no cm: two challenges", each(split, "cm")),
    ("ssid sum", "ssid with no sum: two challenges", each(split, "sum")),
    ("gates", "no gates: an sd shows before the session is complete", each(alone)),
    ("giver", "gates with no giver: an sd shows before the session is complete", each(alone)),
    ("tags apart", "gates in place of tags: one copy meets two challenges", each(restored)),
    ("sd opens", "sd of others is not tested: two challenges", each(split, "late")),
    ("own sd", "the own sd is not tested: two challenges", each(split, "own")),
    ("tags", "tags are not tested: one copy meets two challenges", each(restored)),
    ("tags, gates", "no tags and no gates, with no copy: two challenges", each(split, "foreign")),
    ("tags, own sd", "no test of tags or of the own sd, with no copy: two challenges", each(split, "foreign")),
    ("pick, held", "an attempt with no pick, absent values read as zero: forgery", absent[3]),
    ("led value", "the leader does not test its value: a rejected response opens", each(called, ["ab", "bb", "cb"])),
    ("held value", "the other holder does not test it: a rejected response opens", each(called, ["ac", "bc", "cc"])),
    ("window", "no test of the window: a rejected response opens", each(called, [])),
    ("lb values", "lb with no values o: a rejected response opens", each(called, ["ab", "bc"])),
    ("lb ssid, lb challenge", "lb with no ssid and no challenge: half of a rejected response opens across pools", each(cross)),
    ("seals", "no seals: half of a rejected response opens", each(called, ["bc"])),
    ("owner", "seals with no owner: half of a rejected response opens", each(called, ["bc"])),
    ("common mask", "no common mask: a piece shows modulo 3", each(outside, at=(4,))),
]
IDLE = [
    ("held", "the refusal of absent values alone", sum(absent, [])),
    ("T", "T = 2 alone", absent[0]), ("inside", "S inside 1 to N alone", absent[1]), ("end", "a + K <= J alone", absent[2]), ("pick", "the test on picks alone", absent[3]),
    ("suite", "the test of the suite", each(lambda net, C: World(net, C, suite=11).loaded, at=(0,))),
    ("row, held", "the test for a row", each(lambda net, C: World(net, C, 4).loaded, at=(0,))),
    ("key check", "the key check", each(long_share, at=(0,))),
    ("member, held", "i in S", each(stranger, at=(1, 2))),
    ("least J", "J >= 16", each(empty)),
    ("three ct, held", "three ct and three ct', absent values read as zero", each(late, 0, "short", at=(3,)) + each(late, 1, "short", at=(3,))),
    ("layer length", "the length of a layer", each(false_bit, CHAIN, then=lambda P: dict(layer=lambda p, m: m | dict(bits=b"") if p == P.a else m))),
    ("sender in macs", "the sender in a MAC", each(mirror)),
    ("mac on pairs", "the MAC on the pairs alone", each(false_bit, CHAIN, then=mended)),
    ("earlier rounds", "earlier rounds in a MAC alone", each(false_bit, CHAIN, then=mended) + each(changed) + each(false_coin, True)),
    ("six digests", "the six digests alone", each(false_bit, CHAIN, then=two_chains) + each(changed)),
    ("last points", "the last points alone", each(false_bit, CHAIN, then=two_chains)),
    ("bits length", "the length of the clear bits", each(shifted, "b", 16)),
    ("most K", "K <= 64", each(large, at=(1,))),
    ("three cm, held", "three cm, absent values read as zero", each(split, "short", at=(3,))),
    ("sum form", "the range of sum", each(split, "range") + each(split, "one")),
    ("tags", "the test of tags, with no copy", each(split, "foreign")),
    ("once score", "one Score", each(calls, "sd") + each(calls, "tags") + each(calls, "same")), ("once respond", "one Respond", each(calls, "again")),
    ("three o, held", "three values in a tuple, absent values read as zero", each(tuples, 4) + each(tuples, 2)),
    ("four", "at most four tuples", each(calls, "all")), ("rise", "rising j", each(calls, "rise")), ("nine bits", "nine bits", each(calls, "wide")),
    ("lb ssid", "ssid in lb alone", each(cross, at=(2,))), ("lb challenge", "the challenge in lb alone", each(cross, at=(2,))),
]

if __name__ == "__main__":
    check = lambda text, ok: print("ok  " if ok else "FAIL", text)
    check("the circuit has 155 gates in 25 layers, with 466 products", (len(CIRCUIT.gates), LAST, len(CIRCUIT.rel)) == (155, 25, 466))
    nets = []

    def make(seed, drop):
        net = Net(seed, drop)
        nets.append(net.refused)
        return net
    controls(check, TABLE, IDLE, [partial(signs, N=5, S=S, C=n % 6) for n, S in enumerate(combinations(range(1, 6), 3))] + [partial(signs, N=3, S=(1, 2, 3), C=C) for C in range(4)], make)
    check("no MAC on the levels: %(moved)d of %(others)d other values of the hidden bits are ruled out, and %(unmoved)d with no change" % SEEN, SEEN["moved"] > 0 == SEEN["unmoved"])
    bare = [calls(Net(C, (rule, "seals")), C, how) for rule, how in (("once score", "same"), ("once respond", "again"), ("four", "all"), ("rise", "rise"), ("nine bits", "wide")) for C in (1, 2, 3)]
    check("the requests that name a rejected attempt open half of it once seals are dropped too: %d of %d" % (sum(bare), len(bare)), all(bare))
    runs = iter(nets[-2 * sum(len(x[2]) for x in IDLE):])
    for _, text, plays in IDLE:
        by = [", ".join("%s %d" % x for x in sorted(Counter(r for _ in plays for r in {y[2] for y in next(runs)}).items())) or "none" for _ in range(2)]
        print("refusals in plays on %s: %s; with it dropped: %s" % (text, *by))
    check("honest runs: %(attempts)d attempts, %(signed)d signatures, %(valid)d verify, %(other)d verify on another message" % SEEN, SEEN["signed"] == SEEN["valid"] > 0 == SEEN["other"])
    walks = lambda size, *drop: sum(bool(walk(Net(n, drop), n % 5)) for n in range(size))
    kept, gone = walks(200), walks(100, "mac on bits", "bits meet", "sd opens", "own sd", "tags")
    check("walks with one changed request: %d of 200 break a claim, and %d of 100 with five rules dropped" % (kept, gone), kept == 0 < gone)
    print("rows: %d, with %d plays; idle rows: %d, with %d plays" % (len(TABLE), sum(len(x[2]) for x in TABLE), len(IDLE), sum(len(x[2]) for x in IDLE)))
