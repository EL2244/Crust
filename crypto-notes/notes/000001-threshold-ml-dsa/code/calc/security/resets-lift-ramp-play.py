"""Rime on a ramp with bound sessions: what a later fall of the good party gives.

Run: python3 resets-lift-ramp-play.py   (about a minute)
The model is that of _ramp_copies.py, whose head says what is real and what is ideal: the steps of specs/rime-wider.md at 7 of 10, on the ring of ML-DSA-65.
Play 1 is on signing, and play 2 on key generation with the padded opening and the key check. They play the two parts of Proposition 4 of proofs/resets-lift-ramp.md.
The adversary holds the coordinator, the states of corrupt parties, what a fall gives and the copies, which it can only run, and only on the one approved message.
The judges compare with the true key, test all ten signatures of the certificate, and run a stock verifier on a message that nobody approved.
resets-lift-ramp-verdicts.py plays copies from before round 3.
"""
import copy
from itertools import combinations

import numpy as np

from _mldsa65 import Q, Key, apply, centre, divide, expand_a, forges, message_hash, power2round, report, stock_attempt, verify
from _ramp_copies import *

S, CORRUPT, HIT, GOOD, MSG = tuple(range(7)), (0, 1), (2, 3, 4, 5), 6, b"approved once"
refusals = set()  # the tests at which honest processes have refused, for the printed lines


def run(grp, procs, cms, total, hds, made, shown=None):
    """The coordinator runs Reveal and Flag on procs. made gives the replies to Reveal that it makes up for the other places, and shown the seeds that it has seen."""
    mu = message_hash(grp.pk, MSG)
    ssid = session(grp, mu, S, cms, total, hds)
    out = {j: p.reveal(cms, total, MSG) for j, p in procs.items()}
    out.update(made(ssid))
    sds = {}
    for j in S:
        sds[j] = out[j][0]
        for l in S:
            sds[j] = xor(sds[j], cover(ssid, l, j, out[l][1][j])) if l != j and j in procs else sds[j]
    bits, sds = {}, shown or sds
    for j in set(procs) - set(CORRUPT):
        total_gate = bytes(32)
        for l in S:
            total_gate = xor(total_gate, out[l][1][j]) if l != j else total_gate
        try:
            bits[j] = procs[j].flag(sds, total_gate, {l: out[l][2] for l in S})
        except Refused as e:
            refusals.add(e.args[0])
    return sds, bits, out, picks(grp, S, mu, ssid, sds, total)


def play1(seed, fall=True, keys=True, kept=True, once=False, known=False, cap=40, test=True, early=None):
    rng = np.random.default_rng(seed)
    grp = Group(rng)
    live, fresh = {j: Signer(grp, j, once, test) for j in S}, {j: rng.bytes(48) for j in S}
    hds = {j: p.offer(b"name", fresh[j]) for j, p in live.items()}
    offered = {j: copy.copy(live[j]) for j in HIT}  # copies from between Offer and Commit
    second = lambda j, r: H("bytes of Commit", [seed, j, r], 48)
    com = {j: p.commit(S, hds, second(j, 0)) for j, p in live.items()}
    cms, total = {j: com[j][0] for j in S}, sum(com[j][1] for j in S) % (1 << BITS)
    stored = {j: copy.copy(p) for j, p in live.items() if j != GOOD}  # the copies, and the corrupt signers' own states
    other = lambda: (total + rng.integers(0, 1 << BITS, total.shape)) % (1 << BITS)
    side = []
    if not kept:  # the copies bind three other sessions while the good signer stands, and are then destroyed
        for _ in range(3):
            t2 = other()
            side.append((session(grp, message_hash(grp.pk, MSG), S, cms, t2, hds), {j: copy.copy(stored[j]).reveal(cms, t2, MSG) for j in stored}))
    sds, bits, first, picked = run(grp, live, cms, total, hds, lambda _: {})
    record = []

    def answer(procs, bits, want, picked):
        ks = [k for k in range(K) if all(bits[j][k] for j in HIT) and (not want or k in want)][:2]
        if ks:
            z = {j: procs[j].respond(ks) for j in HIT}
            record.extend((k, picked[1][k], picked[0], sum(z[j][k] for j in HIT) % Q) for k in ks)

    answer(live, bits, (), picked)
    # The fall. The adversary holds the stores of the corrupt signers, and that of the good one, or only its share.
    mine = {m: s for j in CORRUPT + ((GOOD,) if fall and keys else ()) for m, s in grp.store(j).items()}
    kp = lambda l, j: pair(mine, l, j) if all(m in mine for m, U in enumerate(HOLD) if l in U and j in U) else rng.bytes(32)
    x_good = share(grp, grp.store(GOOD), GOOD, S) if fall else 0
    opened = 0
    for sid, out in side:
        for j in HIT:
            sd = out[j][0]
            for l in S:
                sd = xor(sd, cover(sid, l, j, gate(kp(l, j), sid, l, j) if l == GOOD else out[l][1][j])) if l != j else sd
            opened += H("commit", [grp.gid, j, sd]) == cms[j]
    v = H("offer", [grp.gid, GOOD, H("own-key", [GOOD, list(grp.store(GOOD).values())], 32), b"name", fresh[GOOD]], 112)[:64] if fall and known else None
    made = lambda sid: {GOOD: (sds[GOOD], {j: gate(kp(GOOD, j), sid, GOOD, j) for j in S if j != GOOD}, once_sign(v, sid) if v else first[GOOD][2])}
    twice = lambda: [(a, b) for a, b in combinations(record, 2) if a[0] == b[0]]
    resumed = passed = 0
    if early == "again":  # the copies commit once on new bytes, and the new states are copied
        stored.update({j: copy.copy(offered[j]) for j in HIT})
        cms = {**cms, **{j: stored[j].commit(S, hds, second(j, 1))[0] for j in HIT}}
        record.clear()
    while kept and not twice() and resumed < cap:
        resumed += 1
        procs = {j: copy.copy(p) for j, p in stored.items()}
        listed, shown = cms, None if early else sds
        if early in ("old", "new"):  # the copies commit again, on the old bytes or on new ones
            procs.update({j: copy.copy(offered[j]) for j in HIT})
            listed = {**cms, **{j: procs[j].commit(S, hds, second(j, resumed * (early == "new")))[0] for j in HIT}}
        _, bits, _, picked = run(grp, procs, listed, other(), hds, made, shown)
        passed += len(bits)
        if len(bits) == len(HIT):
            answer(procs, bits, {r[0] for r in record}, picked)
    bare = lambda r: (r[3] - sum((1 if l > j else -1) * mask(kp(l, j), r[2], r[0]) for j in HIT for l in S if l not in HIT and (l != GOOD or fall and keys))) % Q  # it takes off the masks whose keys it holds
    pairs = twice()
    if not record:
        return 0, resumed, passed, opened, False
    guess = sum(normal(H("nonce", [sds[j], record[0][0]], 32), (32 * V, V))[:5] for j in HIT)  # with one response, it tries the seeds that have shown for the nonces
    xs = divide(bare(pairs[0][0]) - bare(pairs[0][1]), pairs[0][0][1] - pairs[0][1][1]) if pairs else divide((bare(record[0]) - guess) % Q, record[0][1])
    s1 = centre(xs + x_good + sum(share(grp, mine, j, S) for j in CORRUPT) - grp.phi[:5] * GRID)
    return int((s1 == grp.s[:5]).sum()), resumed, passed, opened, forges(grp.pk, s1, rng)


stops = lambda: "".join(f"; refused at {x}" for x in sorted(refusals))
print("1. signing at 7 of 10: two signers corrupt, four copied after Commit, one good signer that binds one session")
print("   (coefficients of s1 found, of 1280; sessions tried on the copies; copies that pass Flag there; seeds opened on side sessions, of 12; a forgery verifies)")
for kind, text, kw in (("event", "the good signer falls later, copies kept", {}),
                       ("event", "the same, with copies from before Commit that get the old bytes", {"early": "old"}),
                       ("control", "the same, with copies from before Commit that draw new bytes at each Commit", {"early": "new"}),
                       ("event", "the same, on new bytes, with the new states copied again after Commit", {"early": "again"}),
                       ("control", "the same, with no fall", {"early": "again", "fall": False}),
                       ("control", "no fall, copies from after Commit", dict(fall=False)),
                       ("control", "the fall gives the share and no seed", dict(keys=False)),
                       ("control", "copies bind other sessions and are destroyed before the fall", dict(kept=False)),
                       ("mend", "one-time signatures on ssid, bytes and key erased before the fall", dict(once=True, cap=10)),
                       ("event", "the same, with the 48 bytes known", dict(once=True, known=True))):
    refusals.clear()
    got = [play1(s, **kw) for s in (1, 2, 3)]
    report(kind, f"{text}: {got}{stops()}", all(g[0] == 1280 and g[4] for g in got) if kind == "event" else any(g[0] > 5 or g[4] for g in got), ("key found", "key not found"))
    assert kind == "event" or all((g[2] > 0) == (kw.get("early") == "new") for g in got)
    assert kw.get("kept", True) or all(g[3] == 12 for g in got)
got = [play1(s, fall=False, test=False) for s in (1, 2, 3)]
report("event", f"no fall, with the test of rule 3 left out: {got}", all(g[2] > 0 for g in got), ("copies pass Flag", "no copy passes"))
got = [play1(s, keys=False, test=False) for s in (1, 2, 3)]
report("control", f"the same, with the share of the good signer and no seed, so that masks alone hide the key: {got}", any(g[0] > 5 or g[4] for g in got), ("key found", "key not found"))
assert all(0 < g[1] < 40 for g in got)  # an attempt was answered twice
p4 = PASS**4
print(f"   chance that four bits pass {p4:.3f}; that one of two answered attempts passes again {1 - (1 - p4)**2:.3f}")
print("   one-time signature, bytes sent per session for a digest of 32, 48, 64 bytes:", [32 * (2 * n + 3) for n in (32, 48, 64)],
      "; received at 7 and 17 signers, 48 bytes:", [32 * 99 * (t - 1) for t in (7, 17)])


def play2(seed, fall=True, kept=True, at=5, corrupt=(0, 1), repeat=False):
    rng = np.random.default_rng(seed)
    w, good = World(rng), 9
    fresh = [rng.bytes(32) for _ in range(N)]
    runs, log, entries = [Run(w, i, fresh[i]) for i in range(N)], {}, None
    for r in range(1, 9):
        if r == at:
            stored = [copy.copy(x) for x in runs if kept and x.i != good and x.i not in corrupt]
        log[r] = entries = [x.take(entries) for x in runs]
    if repeat:  # no copy: new runs on the same bytes, which get the entries of the first run
        stored = [Run(w, x.i, fresh[x.i]) for x in stored]
        for x in stored:
            assert all(x.take(log.get(r - 1)) == log[r][x.i] for r in range(1, at))
    views, rho, salt, shown = public(w, log)
    honest = w.good(record(w, views, rho, salt, shown)[1], 8, log[8])
    # The adversary picks a key on this matrix, and one party whose identity key it holds commits to what cancels the openings that have shown.
    held = {**{j: w.identity[j] for j in corrupt}, good: w.identity[good] if fall else rng.bytes(32)}
    author, own = min(held), Key(rng)
    own.rho, own.A = rho, expand_a(rho)
    own.t = (apply(own.A, own.s1) + own.s2) % Q
    own.t1 = power2round(own.t)[0]
    rest = [values(o) for j, o in enumerate(shown) if j != author]
    ops = list(shown)
    ops[author] = flat([-sum(x[0] for x in rest) % 1024, (own.t - sum(x[1] for x in rest)) % Q, rng.bytes(32)])
    start = 5 if at <= 6 else 7  # copies that have echoed take no other entry of round 5, so they are offered another opening
    views, entries, last = views[:start], log[start - 1], at - 1
    for r in range(start, 9):
        view = record(w, views, rho, salt, ops)[1] if r == 8 else views[-1]
        body = lambda j: {5: padded(w, views[4], j, ops[j]), 7: ops[j][-32:]}.get(r, b"")
        new = {j: log[5][j] if r == 5 and j != author else w.sign(k, view, r, j, body(j)) for j, k in held.items()}
        try:
            new.update({x.i: x.take(entries) for x in stored if r >= at})
            last = r if stored and r >= at else last
        except Refused as e:
            stored = []
            refusals.add(e.args[0])
        entries = [new.get(j, log[r][j]) for j in range(N)]  # an old entry where nothing better is at hand
        views = views + [H("view", [views[-1], r, entries])]
    pk, kid = record(w, views, rho, salt, ops)
    mu, sig = message_hash(pk, b"never approved"), None
    while not sig:
        sig = stock_attempt(own, mu, rng.integers(-(1 << 19) + 1, (1 << 19) + 1, (5, 256)))
    return honest, last, w.good(kid, 8, entries), verify(pk, b"never approved", sig)


print("2. key generation among 10: two parties corrupt, seven copied, one good party")
print("   (the first key is certified; last round that the copies send; the planted key is certified above the same view of round 1; the adversary signs under it)")
for kind, text, kw in (("event", "the good party falls after the first key stands, copies from before round 5 kept", {}),
                       ("event", "the same, with copies from before round 6", dict(at=6)),
                       ("control", "the same, with copies from before round 7", dict(at=7)),
                       ("event", "nobody corrupt at the start, nine copies from before round 6, and only the identity key of the good party read", dict(at=6, corrupt=())),
                       ("event", "the same with no copy, when the nine run again on the same bytes", dict(at=6, corrupt=(), repeat=True)),
                       ("control", "no fall, copies from before round 5", dict(fall=False)),
                       ("control", "no fall, copies from before round 6", dict(fall=False, at=6)),
                       ("control", "copies destroyed before the fall", dict(kept=False))):
    refusals.clear()
    got = [play2(s, **kw) for s in (1, 2, 3)]
    report(kind, f"{text}: {got}{stops()}", all(g[2] for g in got) if kind == "event" else any(g[2] for g in got), ("key planted", "no certificate"))
    assert all(g[0] and g[3] for g in got)
