"""Yedoma on seeds with a round of approval and with erased keys of pads (proofs/seed-engine-adaptive.md, Tables A and B), at full size for OpenSSL's ML-DSA-65 verifier.

Run: python3 engine_falls_inputs.py        (about a minute)
Three to five holders. Party 1 is corrupt beside the coordinator, or a party falls in the run. Each play of TABLE (Table 2 there) fails under all rules and works with the rule of its row dropped.
Approvals, fresh runs, chains of keys and pads run on real hashes. The engine, the KEM, the circuits of key generation, Join and the tests of Verdict are ideal.
What the adversary knows is a set of keys, closed under derivation. Plays read true values to pick attempts and messages that the standard signs, and judges read them too.
A play that replaces a step of an honest party only withholds or rewrites the message to this step.
The other tests of the base run too, and have their rows in exact_seeds_inputs.py.
"""
import sys
from collections import Counter

from _engine_falls_parties import *

done, tally, ERASED, FREE = [], Counter(), dict(form="4"), dict(N=4, T=3)
def say(text, good): done.append(bool(good)); print("ok  " if good else "FAIL", text, flush=True)
def pool(w, n=2, **more):
    e = w.kid and w.batch(n, **more)
    if not e: raise Refused("no batch")
    return (*e.attempts, *e.gates)


def honest(batches=3, k=1, fall=None, restart=False, few=False, **more):
    """Runs on new nonces, k attempts at once. Later runs on a message name the first approval. With few, batches go among changing sets of M on one fresh run of all N."""
    def play(n):
        w = Group(n, **{"bad": (), **more}); P, good, free, sigs = w.P, True, [], 0
        for b in range(batches):
            prep = tuple(sorted(w.all[(b + i) % w.N] for i in range(P["M"]))) if few else w.all[:P["M"]]; e = w.batch(8, K=free[:8], prep=prep); free, kept = [], {}
            for i in range(0, 8, k):
                O = prep[:P["T"]] if P["flag"] else tuple(sorted(prep[(i // 4 + d) % P["M"]] for d in range(P["T"]))); m, atts = b"message %d" % b, e.attempts[i:i + k]
                r = Talk(w, atts, e.gates[i:i + min(k, 2, len(atts))], m, b"ctx", O=O, kept=kept.get(O)).go(1 + (P["approval"] and O not in kept))
                if fall in w.h and fall in O: w.fall(fall, r)
                r.all(); refs = [w.stock(a, r.mu, omega=P["omega"]) for a in atts]; first = next((x for x in [x for x in refs if x.why in ("sign", "hints")][:2] if x.sig), None); sig = r.signature()
                good &= sig == (first and first.sig) and (sig is None or w.verify(sig, m, b"ctx")) and not any(a in w.h[j].akeys for a in atts for j in O if j in w.h)
                tally.update(runs=1, attempts=len(atts), signed=sig is not None, kept=O in kept, chains=P["form"] == "4", free=len(O) < len(prep) and not P["flag"], beside=bool(w.bad), band=any(x[0] == "band" for x in r.log), low=P["omega"] < 55, few=P["omega"] < 55 and sig is not None); sigs += sig is not None
                if P["approval"]: kept[O] = kept.get(O) or r.g0
                if r.out: kept.pop(O, None)
                free += [w.true[a].K for a in atts if len(O) == w.N and w.state(w.true[a].K) == {"free"}]
            if restart and b == 0:
                [h.restart() for h in w.h.values()]; free = []; good &= w.batch(1) is None and bool(w.fresh())      # the old run is gone
            if restart and b == 1: old = w.run; good &= bool(w.fresh()) and all([h.drop_run(run=old) for h in w.h.values()])
        return good and sigs > 0
    return play
HONEST = (honest(), honest(**FREE), honest(top="S", rest="panels", keys="panels"), honest(N=5, f=2, top="panels", rest="turns", keys="turns"), honest(N=5, T=4, flag=True, top="S", bad=(1,)), honest(k=3, fall=2, **FREE), honest(form="2", approval=False),
          honest(**ERASED), honest(**ERASED, **FREE, rest="turns"), honest(**ERASED, k=3, bad=(1,)), honest(**ERASED, N=5, f=2, bad=(1,), fall=3, rest="panels", keys="panels"), honest(**ERASED, N=4, flat=True, k=3, fall=2),
          honest(**ERASED, restart=True, rest="turns", keys="turns"), honest(5, **ERASED, N=5, M=3, few=True), honest(**ERASED, N=5, T=4, flat=True, flag=True, k=2),
          honest(8, omega=38), honest(8, **ERASED, omega=38, rest="panels"),      # a lower cap on hints calls Band
          honest(top="turns"))


# ---- Table A
def refused(why, **more): return lambda n: not Group(n, bad=(), **more).taken and {r for *_, r in n.refused} == {why}
def unasked(rounds, kind="top", kept=False, **more):
    """Party 2 of S does not approve. Party 3 helps, on the MAC of the cheater and on made-up sums and replies."""
    def play(n):
        w = Group(n, **more); a, b, g, g2 = pool(w); g0 = Talk(w, [b], [g2], approve=(), to=(3,)).go(1).end().g0 if kept else None
        return Talk(w, [a], [g], approve=(), kept=g0).go(rounds).asked(kind)
    return play
def opens(top, places, *asks):
    """No honest party approves. Each request names S and goes to an honest party outside it."""
    def play(n):
        w = Group(n, top=top); a, _, g, _ = pool(w); runs = [Talk(w, [a], [g], S=S, approve=(), to=(j,)).go(1) for S, j in asks]
        return all(top_shows(r) and not w.signed(*r.ask) for r in runs) and (np.max([r.log["top", a, "w"] for r in runs], 0) >= 0).sum() == places
    return play
def two_sets(T):
    def play(n): w = Group(n, N=5, T=T); a, g, m, m2 = take(w, "sign", "sign"); return whole_key(Talk(w, [a], [g], m).all(), Talk(w, [a], [g], m2, O=(1, *w.all[1 - T:])).all())
    return play
def early(panel=None, **more):
    """Party 2 alone takes a first request. A second online set leaves it out."""
    def play(n):
        w = Group(n, **FREE, **more); a, g, m = take(w, "sign"); one = Talk(w, [a], [g], b"first", to=(2,), **(dict(panel=panel) if panel else {})).go(1)
        return top_shows(one) and signed(Talk(w, [a], [g], m, O=(1, 3, 4)).all())
    return play
def twice(top):
    def play(n):
        w = Group(n, **ERASED, top=top); a, _, g, _ = pool(w)
        return top_shows(Talk(w, [a], [g], b"one", S=(1, 2), to=(2,)).go(1)) and top_shows(Talk(w, [a], [g], b"two", S=(1, 3), to=(3,)).go(1))
    return play
def many_asks(n):
    """Each honest party takes a request of its own for one attempt, beside the approvals of the cheaters."""
    w = Group(n, **FIVE, **ERASED); a, _, g, _ = pool(w); runs = {j: Talk(w, [a], [g], b"ask %d" % j, S=(1, 2, j), to=(j,)).go(1).peek() for j in w.h}
    return len(runs) == 3 and all(r.sent_by(j, "top") and w.signed(*r.ask) and not r.log for j, r in runs.items())
def kept_asks(n):
    """No cheater. A first run passes approval and closes. Then each party takes a request of its own for one attempt, on this approval and another gate."""
    w = Group(n, **FIVE, **ERASED, bad=()); e = w.batch(6); g0 = Talk(w, e.attempts[:1], e.gates[:1]).go(1).end().g0
    runs = {j: Talk(w, e.attempts[1:2], [e.gates[j]], kept=g0, to=(j,)).peek() for j in w.h}
    return len({r.g0 for r in runs.values()}) == 5 and all(r.sent_by(j, "top") and w.signed(*r.ask) and not r.log for j, r in runs.items())


# ---- Table B
def topped(w, rounds=1, **more): a, b, g, _ = pool(w, **more); return Talk(w, [a], [g]).go(rounds)
def falls(how=None, kind="top", bare=False, **more):
    """Party 2 falls after it has sent a place, or after a later step. The move works if the view then gives the pads of this message, and did not before."""
    def play(n):
        w = Group(n, **{"bad": (), **ERASED, **more})
        if kind == "check": a, g, m = take(w, "sign"); r = Talk(w, [a], [g], m).go(8)
        else: r = topped(w, bare=bare)
        if how == "later": r.go(1)
        if how == "closed": r.end()
        if how == "again": w.batch(1, index=w.index[w.run])
        if how == "salts": w.fresh(salts=w.salts); r = topped(w)
        if how == "restart": r.end(); w.h[2].restart()
        before = r.shows(2, kind); w.fall(2, r)
        return not before and r.shows(2, kind)
    return play
def at_rho(end=False, kind="rho"):
    def play(n):
        w = Group(n, bad=(), **ERASED); r = w.keygen(stop=("rho", "t", "check").index(kind) + 1)
        if end: r.end()
        before = r.shows(2, kind); w.fall(2, r)
        return not before and r.shows(2, kind)
    return play
def between(fall=True, macs="old", on="main", bad=()):
    """The coordinator hands out a key of its own in a fresh run, and encapsulates in place of each honest peer. macs: old keeps the MACs that were sent, guess tries all values, forged takes known pair keys, sent also keeps the ciphertexts."""
    def play(n):
        w = Group(n, bad=bad, **ERASED); dk, ek = n.pair("kem"); n.tell(dk); made = {}; n.mac = 4 if macs == "guess" else 256
        if on != "main": w.setup(on, w.all, origin="dealt")
        hit = lambda l, j: not {l, j} & w.bad and (macs != "guess" or 2 in (l, j))
        def sealed(l, j, pair, i):
            if macs == "sent" or not hit(l, j): return pair
            if (l, j) not in made: coins = n.rng.bytes(32); made[l, j] = n.encaps(w.eks[j], coins)[0]; n.tell(coins, made[l, j])
            if macs == "forged": key = w.setups[on].pair(l, j); assert key in n.known; return made[l, j], seal(key, n.mac, w.named, (l, j), (ek, w.eks[j]), made[l, j])
            return made[l, j], pair[1] if macs == "old" else (i >> 4 * (l == 3) & 15).to_bytes(32, "little")
        if not w.fresh(setup=on, keys=lambda l, j, x: ek if hit(l, j) else x, sealed=sealed, tries=256 if macs == "guess" else 1): return False
        r = topped(w); before = r.shows(2)
        if not fall: return before
        w.fall(2, r); return not before and r.shows(2)
    return play
def mirrored(n):
    """Each party gets its own key for each peer, and its own ciphertexts back."""
    w = Group(n, bad=(), **ERASED)
    if not w.fresh(keys=lambda l, j, x: w.eks[j], sealed=lambda l, j, pair, i: w.sealed[j][l]): return False
    r = topped(w); w.fall(2, r); return r.shows(2)
def replayed(n):
    w = Group(n, bad=(), **ERASED); old = w.sealed
    if not w.fresh(sealed=lambda l, j, pair, i: old[l][j]): return False
    r = topped(w); w.fall(2, r); return r.shows(2)
def listed(parties):
    """A fresh run on this list of parties serves a batch. Party 2 falls after Top."""
    def play(n):
        w = Group(n, bad=(), **ERASED)
        if not w.fresh(parties=parties): return False
        r = topped(w); before = r.shows(2); w.fall(2, r); return not before and r.shows(2)
    return play
def named_twice(n):
    """One salt serves two names. Party 2 falls with the first run still in work."""
    w = Group(n, bad=(), N=4, **ERASED); salts = [w.h[j].fresh1(setup="main") for j in w.all]; [w.h[j].fresh2(parties=(2, 3, 4), salts=salts[1:]) for j in (2, 3, 4)]
    for j, x in zip(w.all, salts): w.h[j].fresh1 = lambda setup, x=x: x
    if not w.fresh(): return False
    r = topped(w); w.fall(2, r); return r.shows(2)
def far(n): w = Group(n, **ERASED); before = n.steps; w.batch(1, index=2000); return n.steps - before == 1998 * len(w.h)
def false_ends(n):
    """One false key or ciphertext between two honest parties. Gives True if one of them at least holds no chain after each such run."""
    w, ek, good = Group(n, bad=(), **ERASED), n.pair("kem")[1], True
    for ends in itertools.permutations(w.all, 2):
        for move in (dict(keys=lambda l, j, x: ek if (l, j) == ends else x), dict(sealed=lambda l, j, pair, i: (n.encaps(w.eks[j], n.rng.bytes(32))[0], pair[1]) if (l, j) == ends else pair)):
            w.fresh(**move); good &= not all(w.named in w.h[j].chains for j in ends)
    return good
def copied(*drop):
    """The cheater hands party 2 the key and then the ciphertext of party 3 as its own. Gives whether the run passes with equal hidden keys on honest pairs, whether party 2 sent one ciphertext twice, and whether one pad shows at its fall after Top."""
    n = View(0, drop); w = Group(n, **FIVE, bad=(1,), **ERASED)
    mine = lambda ct: (ct, seal(w.setups["main"].pair(1, 2), n.mac, w.named, (1, 2), (w.eks[3], w.eks[2]), ct))
    run = w.fresh(keys=lambda l, j, x: w.eks[3] if (l, j) == (1, 2) else x, sealed=lambda l, j, pair, i: mine(w.sealed[3][2][0]) if (l, j) == (1, 2) else pair)
    key = lambda j, l: w.h[j].chains[run].keys[l]; safe_ = bool(run) and all(key(j, l) == key(l, j) and key(j, l) not in n.known for j, l in itertools.combinations(w.h, 2))
    r = topped(w); w.fall(2, r); return safe_, w.sealed[2][1][0] == w.sealed[2][3][0], leak(n)
def apart(w, j, step, what, parties=None):
    """Each request to party j names the next index, or an older fresh run at the index of the others."""
    old, ask = w.run, getattr(w.h[j], step)
    if what == "run":
        if not w.fresh(parties=parties): raise Refused("no fresh run")
        w.index[w.run] = w.index[old]
    setattr(w.h[j], step, lambda **x: ask(**dict(x, **dict(index=dict(index=x["index"] + 1), run=dict(run=old)).get(what, {}))))
def split(what, parties=None, **more):
    """The move works if honest parties pass a batch on unlike keys, and an attempt that the standard signs then gives no signature."""
    def play(n):
        w = Group(n, bad=(), **ERASED, **more); j = w.N; apart(w, j, "request", what, parties); a, g, m = take(w, "sign")
        return all(w.h[l].akeys[a].keys.get(j) != w.h[j].akeys[a].keys[l] for l in w.all[:-1]) and not signed(Talk(w, [a], [g], m).all())
    return play
def split_rho(what):
    """Parties 1 and 2 send rho. Party 2 falls after its send, and the view then gives the pad of party 1."""
    def play(n):
        w = Group(n, bad=(), **ERASED, keys="turns"); apart(w, 1, "keygen", what); r = w.keygen(stop=1)
        if not r or not r.sent_by(2, "rho"): return False
        before = r.shows(1, "rho"); w.fall(2, r); return not before and r.shows(1, "rho")
    return play
def unlike(how, rho=False):
    """No cheater. The move works if parties 2 and 3 pass a batch on unlike keys toward each other, and an attempt that the standard signs then gives no signature. With rho, parties 1 and 2 send rho, party 2 falls after its send, and the view then gives the pad of party 1."""
    def play(n):
        w = Group(n, bad=(), **ERASED, **(dict(keys="turns") if rho else {})); ek, h, P, odd = n.pair("kem")[1], w.h, w.all, 1 if rho else 3
        if how == "keys" and not w.fresh(keys=lambda l, j, x: ek if (l, j) == (2, 3) else x): return False      # party 3 gets a false key for party 2
        if how == "ends" and not w.fresh(keys=lambda l, j, x: w.eks[j], sealed=lambda l, j, pair, i: w.sealed[j][l]): return False      # each party gets its own key and ciphertexts back
        if how == "kept": [setattr(h[j], "fresh1", lambda setup, x=x: x) for j, x in zip(P, w.salts)]      # no new ask in B1
        if how in ("salt", "kept"):      # a second run under the first name, which party 3 refuses, or which party 2 holds in work
            if rho: h[2].fresh4 = lambda **x: None
            w.fresh(salts=w.salts, sealed=lambda l, j, pair, i: (pair[0], bytes(32)) if j == 3 and not rho else pair)
        if how == "crossed":      # two names in work; between party 2 and one peer, the keys and ciphertexts of the two runs are crossed
            got = [{j: h[j].fresh2(parties=P, salts=x) for j in P} for x in ([h[j].fresh1(setup="main") for j in P] for _ in range(2))]; other = lambda i, l, j: i ^ ({l, j} == {2, odd})
            out = [{j: h[j].fresh3(name=got[i][j][0], eks={l: got[other(i, l, j)][l][1] for l in P if l != j}) for j in P} for i in (0, 1)]; n.tell(*[ct for x in out for y in x.values() for ct, _ in y.values()])
            w.run = got[0][1][0]; w.index[w.run] = 0
            if not all([h[j].fresh4(name=w.run, got={l: out[other(0, l, j)][l][j] for l in P if l != j}) for j in P]): return False
        if how == "again":      # one party alone has taken this index, in a batch that failed; with the test dropped it reads its newest key of the chain
            req = w.order(1); got = h[odd].request(salts=[x.new_salt(key=w.kid, setup="main") for x in h.values()], **req); h[odd].close(name=got["rid"]); w.index[w.run] -= 1
        if rho:
            r = w.keygen(stop=1)
            if not r or not r.sent_by(2, "rho"): return False
            before = r.shows(1, "rho"); w.fall(2, r); return not before and r.shows(1, "rho")
        a, g, m = take(w, "sign")
        return h[2].akeys[a].keys[3] != h[3].akeys[a].keys[2] and not signed(Talk(w, [a], [g], m).all())
    return play
def in_doubt(w):
    """An attempt, a gate and a message that sign after Band."""
    while True:
        e = w.batch(6)
        for a, g, m in itertools.product(e.attempts, e.gates, [b"m%d" % i for i in range(20)]):
            x = w.stock(a, w.mu(m), omega=w.P["omega"]); V = x.u + w.true[g].m
            if x.sig and (hints(np.maximum(V - 1023 * (w.f + 1), 197), x.e0, x.w1) | hints(np.minimum(V, G - 197), x.e0, x.w1)).sum() > w.P["omega"]: return a, g, m
reached = set()
def after(rounds, j, band=False, **more):
    """Party j falls after this many rounds of a run that would sign."""
    def play(n):
        w = Group(n, bad=(), **ERASED, **more); a, g, m = in_doubt(w) if band else take(w, "sign"); r = Talk(w, [a], [g], m).go(rounds)
        n.last = r.sent[j]["view"]; reached.update(t[::2][:2] for t in r.sent[j]["places"]); w.fall(j, r)
    return play
def leak(n, view=None):
    """The view holds one pad at least of a message that an honest party has sent, toward a party that never falls or that has sent under this label too."""
    w = n.group; return any((l in w.h or (tag, l) in w.raw) and n.pad.get((tag, j, l)) in n.known for (tag, j), m in w.raw.items() if view in (None, tag[0]) for l in set(m.who) - {j})
def one_pad(play, *drop, last=False): n = View(0, drop); safe(play)(n); return leak(n, n.last if last else None)
both = lambda how: [unlike(how), unlike(how, True)]
outside = split("run", (1, 2, 3), N=4)      # party 4 stands outside the run of the others
def stalls(n): w = Group(n, bad=(), **ERASED, rest="turns"); a, g, m = take(w, "sign"); return not signed(Talk(w, [a], [g], m).all())
def no_key(n): w = Group(n, bad=(), **ERASED, keys="turns"); return w.taken and w.run and not w.kid

PADS = "a fall shows the pads of a sent message"
UNLIKE = "honest parties pass a batch on unlike keys, and an attempt of it does not sign; of two senders of rho one falls after its send, and shows the pad of the other"
TABLE = [
    ("takes Y1", "A3, a round of approval: a helper sends Top on a message that is not signed", [unasked(0, approval=False, **FREE), unasked(0, approval=False, **ERASED)]),
    ("approval for a free O", "A3, the round also for a free O: honest profiles are refused", [refused("approval on a fixed O", **FREE), refused("approval on a fixed O", **FREE, **ERASED)]),
    ("two sets meet", "A3, 2T - M > f stays: one nonce signs twice and gives s1", [two_sets(3)]),
    ("all send Top if O is free", "A4, all of O send Top if O is free: w1 opens on one message, and the attempt signs another", [early(top="S"), early(top="panels"), early(top="turns")]),
    ("all send Top under Y3", "A4, all of O send Top under (Y3): Top opens on two requests", [twice("S")]),
    ("all may send", "A5, all may send in place of panels: honest profiles are refused", [refused("panels of the base", keys="panels"), refused("panels of the base", rest="panels")]),
    ("senders formed", "A8, no senders from the request: w1 opens on one message, and the attempt signs another", [early((1, 2))]),
    ("test of the sum", "A9, the sum of MACs: a helper sends Top on a message that is not signed", [unasked(1, **FREE), unasked(1, **ERASED)]),
    ("test of the sum", "A9, the sum of MACs, with panels: w1 opens on a message that is not signed, at 512 of 1,536 places on one request and 1,024 on two if panels go round among three, and at all under one panel",
     [opens("panels", 512, ((1, 2), 3)), opens("panels", 1024, ((1, 2), 3), ((1, 3), 2)), opens("turns", 1536, ((1, 3), 2))]),
    ("pass before the reply", "A9 and A10, the pass at a party with no place at Top: it sends Mark on a message that is not signed", [unasked(4, "mark", top="S")]),
    ("own test", "A10, the own pass behind a kept name: a helper sends Top on a message that is not signed", [unasked(0, kept=True, **FREE)]),
    ("fresh bytes", "B2, bytes that nothing kept fixes: " + PADS, [falls()]),
    ("receiver in the coins, key in the coins", "B3, receiver and key in the coins, among five with one cheater: " + PADS, [falls(**FIVE, bad=(1,))]),
    ("MACs of a fresh run", "B4, the MACs: " + PADS, [between()]),
    ("MACs of a fresh run, pair key in the first key", "B4, the MACs, with the pair key in the first key: the term of an honest party shows with no fall", [between(False, bad=(1,))]),
    ("a refusal ends the run", "B4, one test, on MACs cut to four bits: " + PADS, [between(macs="guess")]),
    ("fresh bytes go", "B4, the bytes go: " + PADS, [falls()]),
    ("a request names a run", "B5, each request names a run, at a holder that then takes pads from pair keys: " + PADS, [falls(bare=True)]),
    ("set up of the run", "B5, the set-up of the run, beside a stored set-up of a hostile dealer: the term of an honest party shows with no fall", [between(False, "forged", "other", (1,))]),
    ("step of the index", "B5, the step: a request for index 2,000 costs each holder 1,998 steps, where the profile admits eight", [far]),
    ("keys in a fresh MAC", "B3, both keys in the MAC: two honest parties pass a batch on unlike keys, and an attempt of it does not sign", [unlike("keys")]),
    ("ends in a fresh MAC", "B3, the ends in the MAC: the same", [unlike("ends")]),
    ("own salt", "B2, the own salt: " + UNLIKE, both("salt")),
    ("the salt is forgotten", "B2, the salt is forgotten: the same", both("kept")),
    ("name in a fresh MAC", "B3, the name in the MAC: the same", both("crossed")),
    ("index above", "B5, an index above all taken, at a holder that then reads its newest key: the same", both("again")),
    ("rid reads the run", "B5, the run in rid: " + UNLIKE, [split("run"), split_rho("run")]),
    ("rid reads the index", "B5, the index in rid: the same", [split("index"), split_rho("index")]),
    ("all preparers in the run, rid reads the run", "B5, all preparers in the run, with the run in rid: a batch passes with an honest preparer outside the run, and an attempt of it does not sign", [outside]),
    ("old chain keys go", "B6, old keys of a chain go: " + PADS, [falls(), at_rho()]),
    ("attempt in the label", "B6, the attempt in the call for a first key: the same, from the key of a ready attempt", [falls("closed")]),
    ("own use for first keys", "B6, a use of its own for first keys: the same at rho, from the key of the chain", [at_rho()]),
    ("pads from the chain", "B9, pads of a run from the chain: " + PADS, [falls()]),
    ("pads of Verdict from the chain", "B9, pads of Verdict from the chain: the same", [falls(kind="check")]),
    ("pads of key generation from the chain", "B9, pads of key generation from the chain: the same", [at_rho(), at_rho(kind="t"), at_rho(kind="check")]),
    ("key generation steps its key", "B9, the next key in key generation: the same", [at_rho(), at_rho(kind="t"), at_rho(kind="check")]),
    ("next key with no place", "B9, a next key also with no place: honest runs fail", [stalls, no_key]),
    ("keys of a round go", "B9, the keys of a round go: " + PADS, [falls("later"), at_rho()]),
    ("pads go", "B9, the pads go: the same", [falls("later"), falls(kind="check")]),
    ("erase before the send", "B9, the erasure comes before the send, for a fall between the two: the same", [falls(), at_rho()]),
    ("memory only", "B11, nothing is written to the store, at a holder whose store keeps the first keys of a run: the same", [falls(), falls("restart")]),
]
IDLE = [
    ("parties once", "B2, each party once and in order", [listed((3, 2, 1)), listed((1, 2, 3, 3))]),
    ("own salt", "B2, the own salt, on pads", [falls("salts")]),
    ("the salt is forgotten", "B2, the salt is forgotten, on pads", [named_twice]),
    ("receiver in the coins", "B3, the receiver in the coins alone", [falls(**FIVE, bad=(1,))]),
    ("key in the coins", "B3, the key in the coins alone", [falls(**FIVE, bad=(1,))]),
    ("name in a fresh MAC", "B3, the name in the MAC, on pads", [replayed]),
    ("name in a fresh MAC, keys in a fresh MAC", "B3, name and keys in the MAC, on pads", [replayed]),
    ("ends in a fresh MAC", "B3, the ends in the MAC, on pads", [mirrored]),
    ("keys in a fresh MAC", "B3, both keys in the MAC, on pads", [between(macs="sent")]),
    ("pair key in the first key", "B4, the pair key alone", [between(False, bad=(1,)), falls()]),
    ("all preparers in the run", "B5, all preparers in the run alone", [outside]),
    ("index above", "B5, an index above all taken, on pads", [falls("again")]),
    ("keys go at a close", "B7, the drop at a close", [falls("closed")]),
    ("the key of key generation goes", "B7, the drop at the end of key generation", [at_rho(True)]),
]
guard = lambda rows: [(r, t, [safe(x) for x in plays]) for r, t, plays in rows]
kit.controls(say, guard(TABLE), guard(IDLE), HONEST, View)
works = lambda play, *drop: bool(safe(play)(View(0, drop)))
say("control: the moves on profiles fail on the nearest profile that the rules admit", not any(works(x) for x in (unasked(1, **FREE), unasked(1, **ERASED), two_sets(4), early(), twice("all"))))
say("control: with the MACs of B4 alone dropped, no term of an honest party shows with no fall", not works(between(False, bad=(1,)), "MACs of a fresh run"))
say("control: the plays on lists of parties work once the erasure of the bytes is dropped too, and fail if only that erasure is dropped", all(works(x, "parties once", "fresh bytes go") and not works(x, "fresh bytes go") for x in IDLE[0][2]))
say("control: the play on a preparer outside the run fails if only the run in rid is dropped", not works(outside, "rid reads the run"))
say("control: with run and index out of rid, like requests give a signature, and the fall of one sender of rho shows no pad of the other", not any(works(x, "rid reads the run", "rid reads the index") for x in (stalls, split_rho(None))))
say("control: like requests give a signature with one of the six rules on unlike keys dropped", not any(works(stalls, x) for x in ("keys in a fresh MAC", "ends in a fresh MAC", "own salt", "the salt is forgotten", "name in a fresh MAC", "index above")))
join = Signer.join; Signer.join = lambda s, pick, *a: (must(not pick or pick[1] >= s.chains[pick[0]].at, "a key that it holds"), join(s, pick, *a))[1]
say("control: the plays on an index taken before fail at a holder that refuses a key which it no longer holds", not any(works(x, "index above") for x in both("again"))); Signer.join = join
dress = Signer.dress; Signer.dress = lambda s, R, out: (must(all(t[1] in s.akeys for t in out["places"]), "a key that it holds"), dress(s, R, out))[1]
say("control: the play on a request with no run fails at a holder that refuses a place for which it holds no key, and does not take the pair key", not works(falls(bare=True), "a request names a run") and works(falls(), "pads go")); Signer.dress = dress
def rewrite(s, pick, *a): out = join(s, pick, *a); s.disk.update({k: copy(vars(s.chains[k])) for k in s.disk}); return out
Signer.join = rewrite; say("control: the plays on the store fail if each Join writes over the keys that it erases", not any(one_pad(x, "memory only") for x in (falls(), falls("restart")))); Signer.join = join
each = [after(r, j, rest=x) for r in range(1, 12) for j in (1, 2, 3) for x in ("all", "panels")] + [after(r, j, True, omega=38, rest=x) for r in (11, 12, 13) for j in (1, 2, 3) for x in ("all", "panels")]
say("control: under all rules no play, and no fall after any round of a run from Top to Release, with Band and check 3, shows one pad of a sent message toward a party that never falls or has sent under its label",
    not any(one_pad(x) for x in each + [x for _, _, plays in TABLE + IDLE for x in plays]) and len(reached) == 16)
say("control: with the keys of rounds kept, each such fall shows a pad of the round before it, and so does each play on rho with its rule dropped",
    all(one_pad(x, "keys of a round go", last=True) for x in each) and all(one_pad(plays[1], rule) for rule, text, plays in TABLE if rule in ("own salt", "the salt is forgotten", "name in a fresh MAC", "index above", "rid reads the run", "rid reads the index")))
say("under all rules, a false key or ciphertext between two honest parties ends the fresh run at one end at least", works(false_ends))
say("under all rules, a key and a ciphertext that a cheater copies leave the keys of honest pairs equal and hidden, and a fall shows no pad", copied() == (True, False, False))
say("with the receiver out of the coins of B3, the copied key makes an honest party send one ciphertext to two peers, and still no pad shows", copied("receiver in the coins") == (True, True, False))
say("under all rules, among five with two cheaters, each of the three honest parties sends Top for one attempt on a signed request of its own, and Top opens on none", works(many_asks))
say("under all rules, among five with no cheater, all five do the same on one kept approval", works(kept_asks))
say("under all rules of Theorem 3, where pads come from pair keys, a fall shows the pads of a sent message, also after a restart", works(falls(form="3")) and works(falls("restart", form="3")))
print("honest: %(runs)d runs on %(attempts)d attempts, %(free)d with a free O, %(kept)d on a kept approval, %(chains)d on chains, %(beside)d beside cheaters or falls and %(band)d with Band; %(signed)d signed, each as the standard does; %(low)d runs with %(few)d signatures took 38 for the bound on hints" % tally)
print("%d rows with %d plays, %d idle rows; %d of %d checks hold" % (len(TABLE), sum(len(x[2]) for x in TABLE), len(IDLE), sum(done), len(done)))
sys.exit(0 if all(done) else 1)
