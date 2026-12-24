"""Tracked Moulin with the changes H1 to H3 (proofs/adaptive-gyre.md, section 6): parties that take messages and fall, and attacks on the rules of Table F.

Run:  python3 adaptive_tracked_inputs.py   (about three minutes)

The parties are those of moulin_tracked_inputs_toy.py with the changes in _adaptive_tracked.py. The signing layer, the shares, MACs, labels and rows are computed, on a stock key with the real moduli.
Identity signatures, one-time signatures (with no hash chains), K-PKE, links, commitments, proofs and the engine are ideal, and the coins of a proof open its witness.
A fall shows the memory and the stored seed of a process, and each key that follows from them. A play uses a secret of an honest party only if it follows from what has shown.
The two honest runs at full size sign ML-DSA-65, and OpenSSL verifies the signatures. All plays run in a ring of degree 8 with 12 cells, six attempts, two audited pieces, and three rows where the text has five.
There a one-time key signs a hash of 24 bits, and a signature passes if z and the gap to w1 are short. The sizes are 2 of 3, 3 of 4 (twice) and 3 of 5, the last with four signers, or three in blame.
"""
import copy
import sys

from _adaptive_tracked import *
from _inputs_kit import controls

OTHER = b"another message"
ENDS = []      # for each split: the rules that were dropped, and how its sessions ended


def signers(K, size): return tuple(sorted((K.good[:2] + sorted(K.C) + K.good[2:])[:size]))


def colliding(net, l, salt, a, tries=2 ** 13):
    """Two messages with one short hash under this salt."""
    pk = net.L.public(l.group["rho"], l.group["t"])
    short = lambda m: net.short(salt, H("sid", l.group["name"], l.run, a, net.L.mu(pk, b"", m)))
    left = {short(b"left %d" % e): b"left %d" % e for e in range(tries)}
    return next(((m, left[short(m)]) for m in (b"right %d" % e for e in range(tries)) if short(m) in left), None)


def split(net, N, T, C, size, late, form, how):
    """Party k opens nonces on one message and all others on another. Then k falls. True if a session of the others ends in a signature."""
    net.as_base, out = how == "base", []
    ENDS.append((net.drop, out))
    K = Team(net, N, T, C, form).born()
    if not K or net.as_base and not Taker(net, dict(K.desc, form=form)).take(data=K.data, acks=K.acks):
        return False
    i, k = K.good[:2][::-1 if late else 1]
    fake = {a: net.rng.bytes(48) for a in range(net.L.attempts)}
    def swap(r, j):      # toward the others, the digests of k are those of keys that the coordinator holds
        e = r["entries"][k]
        return dict(r, entries=r["entries"] | {k: dict(e, once={a: H(net.chain(fake[a], l.steps(k, a))) for a in e["once"]})}) if j != k and "once" in e else r
    l = K.lead(**(dict(e5=swap, e12=swap) if how == "swap" else {}))
    if not K.batch(l, signers(K, size), **(dict(form="none") if how == "form" else {})):
        return False
    assert len(l.live()) >= 3
    first, spare, pairs, name = l.live()[0], l.live()[-1], {}, l.group["name"]
    use = l.live()[1:-1] if how == "salt" else l.live()[:-1]
    if how == "salt":      # a first session shows a salt of k
        l.session(first, MSG)
        use = use[:2]
    K.hosts[k].approved.clear()
    for a in use:
        A, B = how == "salt" and colliding(net, l, l.one[k]["salt"], a) or (MSG, OTHER)
        [h.approved.add((name, b"", B if j == k else A)) for j, h in K.hosts.items()]
        l.ahead[a], pairs[a] = l.each(a, 1, lambda j: dict(ctx=b"", msg=B if j == k else A, group=name)), A
    fall(l, k)
    p = l.who[k]
    for a in use:
        t, m = p.att[a], l.ahead[a][k]
        t["mu"] = net.L.mu(net.L.public(l.group["rho"], l.group["t"]), b"", pairs[a])
        t["sid"] = H("sid", name, l.run, a, t["mu"])
        sid = l.content(a, t["sid"])
        signed = lambda key, by, at, salt=None: dict(net.once(key, l.steps(by, at), salt or net.rng.bytes(64), sid), by=by, at=at, sid=sid, sd=m["sd"])
        if l.form == "sign":
            key = lambda j, x: net.truth[l.run, j, x][0] if net.truth[l.run, j, x][0] in net.known else None
            if how == "memory" and key(k, a):
                m = signed(key(k, a), k, a)
            if how in ("own", "swap"):
                m = signed(fake[a], k, a)
            if how == "junk":
                m = dict(m, sig=net.rng.bytes(32), sid=sid)
            if how == "omit":
                m = dict(sd=m["sd"])
            if how == "party" and C:
                m = signed(key(min(C), a), min(C), a)
            if how == "attempt":
                m = signed(key(k, spare), k, spare)
        if l.form == "tags":
            tag = lambda j: l.ahead[a][j]["tags"][k] if how == "reflect" else tag_on(net.truth[l.run, k, j, a], sid) if net.truth[l.run, k, j, a] in net.known else m["tags"][j]
            m = dict(m, tags={j: tag(j) for j in m["tags"]})
        l.ahead[a][k] = m
        out.append(l.session(a, pairs[a]))
    return any(isinstance(x, bytes) for x in out)


def later(net, N, T, C, size, late, how, name=None):
    """A step shows a commitment of party k, and then k falls. True if the commitment of this name opens. With no name it gives the list of opened()."""
    K = Team(net, N, T, C).born()
    k = K.good[late]
    def judge(got):
        assert not name or any(a == name for a, _ in got)      # a proof has shown this commitment
        return (name, True) in got if name else got
    if how == "key":
        return judge(opened(K.last, k))
    l = K.batch(K.lead(), signers(K, size))
    if how == "zero":      # the share that the upload of the engine fixes comes back
        held = fall(l, k)
        return any(same((l.who[k].b["masks"]["r"] - z) % P, net.truth[l.run, k] % P) for z in [0] + [x["zero"] for x in held if "zero" in x])
    for a in l.live() if how != "step" else ():
        out = l.session(a, MSG)
        if 3 in l.last and (how != "response" or isinstance(out, bytes)):
            got = l.each(a, 4, lambda j: dict(kind=how, label=l.last["l"][j]) if how == "response" else dict(kind=how, index=K.good[1 - late]))
            assert got[k]
            break
    return judge(opened(l, k))


def blame(net, N, T, C, size, late, how):
    """One cheater beside an honest coordinator."""
    K = Team(net, N, T, C or {N}).born()
    L, c, l = net.L, min(K.C), K.lead(False)
    false_v = lambda x, s: ((x[0] + 1) % P, x[1])
    def other(s, n):
        """Other masks. They meet the rows that the cheater knows in message n: those of step 3 from 6 on, and those of step 6 for the first attempt from 7 on."""
        rows = np.r_[s.rows(), np.c_[np.zeros((3, L.ns), np.int64), s.rows6(s.live()[0])[1][:, 1 + L.n:]]] if n > 6 else s.rows() if n == 6 else None
        e = bump(np.zeros(L.ns + L.ng), L.ns) if rows is None else next(v for v in solve(rows, [0] * len(rows), P)[1] if v[L.ns:].any())
        s.false = dict(s.b["masks"], r=(s.b["masks"]["r"] + e) % P)
        return com(s.false, s.ops["masks"])
    def copy(x, s): return other(s, s.n + 1) if how == "other" or s.n > 3 else x
    def ready(x, s):      # from here on it computes on the other masks
        s.coms["masks"] = s.coms["masks"] if hasattr(s, "false") else other(s, 13)
        s.b = dict(s.b, masks=s.false)
        [t["coms"].update(masks=s.coms["masks"]) for t in s.att.values()]
        return x
    K.lie(**dict(replay=dict(five=lambda x, s: bump(x)), sig=dict(round_1=lambda m, s: dict(m, sig=net.rng.bytes(32))), v=dict(v=false_v), quiet=dict(v=false_v, round_4=lambda m, s: None),
                 fit=dict(second_copy=copy, ready=ready), other=dict(second_copy=copy, ready=ready))[how])
    done = K.batch(l, tuple(sorted(K.good[:T - 1] + [c])))
    out = [l.session(a, MSG) for a in l.live()[:2] if not l.named] if done else []
    if how in ("replay", "v"):
        return K.framed(l)
    if how == "quiet":
        return bool(l.silent - K.C)
    return K.escaped(l) and out[0] == ("silent" if how == "sig" else "spoiled")


SIZES = ((3, 2, (), 2, 0), (4, 3, (2,), 3, 1), (4, 3, (4,), 3, 0), (5, 3, (1,), 4, 1))
def on(f, *how): return [lambda n, a=a: f(n, *a, *how) for a in SIZES]


SPLIT, OPENS, FRAMED, FREE = "a split nonce signs", "a shown commitment opens at a fall", "an honest party is identified", "a session fails and the cheater is not named"
TABLE = [("H1 form", "the form comes from the description", SPLIT, on(split, "sign", "form") + on(split, "tags", "form")),
         ("H1 one of two forms", "the field holds one of two forms", SPLIT, on(split, "none", "relay")), ("H1 form at a verifier", "a verifier compares the field", "it takes a key of the base, where " + SPLIT, on(split, "sign", "base")),
         ("H0 last hash goes", "the last hash of the start goes", SPLIT + ", and " + OPENS, on(split, "sign", "memory") + on(later, "step", "masks")),
         ("H0 fresh bytes go", "the fresh bytes go at the start", SPLIT + ", and " + OPENS, on(split, "sign", "memory") + on(later, "step", "masks")),
         ("H1 from the open seed", "one-time keys come from the open seed", FRAMED, on(blame, "replay")),
         ("H1 key of the attempt", "a key for each attempt", SPLIT, on(split, "sign", "memory")), ("H1 salt of the attempt", "a salt for each attempt", SPLIT, on(split, "sign", "salt")),
         ("H1 committed digests", "digests of one-time keys lie in the committed view", SPLIT, on(split, "sign", "swap")),
         ("H2 copy in the use", "an opening for each copy", OPENS, on(later, "step", "masks")), ("H2 second digest before the coin, H2 second digest before step 6", "the second digest comes before the coin and the rows of step 6", FREE, on(blame, "fit")),
         ("H2 one attempt in a part", "one attempt in a part", OPENS, on(later, "label", "tags")), ("H2 no value of the batch in a part", "no value of the batch beside it", OPENS, on(later, "label", "tags")),
         ("H3 from the closed seed", "coin keys come from the closed seed", OPENS, on(later, "step", "masks") + on(later, "response", "piece")),
         ("H3 use in a coin key", "a coin key for each use", OPENS, on(later, "step", "masks") + on(later, "response", "piece")),
         ("H1 attempt in a tag key", "a tag key names its attempt", SPLIT, on(split, "tags", "memory")), ("H1 ends in a tag key", "a tag key names its ends", SPLIT, on(split, "tags", "reflect")),
         ("H0 open seed goes", "the open seed goes", SPLIT + ", and " + OPENS, on(split, "sign", "memory") + on(later, "step", "masks")), ("H0 closed seed goes", "the closed seed goes", OPENS, on(later, "step", "masks")),
         ("H1 seed goes", "the seed of the one-time keys goes", SPLIT, on(split, "sign", "memory")), ("H0 pair seeds go", "pair seeds go", SPLIT, on(split, "tags", "memory")),
         ("H0 K-PKE keys go", "keys of K-PKE go", SPLIT, on(split, "tags", "memory")), ("H0 plaintexts go", "plaintexts of K-PKE go", SPLIT, on(split, "tags", "memory")),
         ("H1 seeds of tag keys go", "seeds of tag keys go", SPLIT, on(split, "tags", "memory")), ("H2 seed of openings goes", "a seed of openings goes", OPENS, on(later, "step", "masks") + on(later, "label", "tags")),
         ("H0 shares of zero go", "shares of zero go", "the share that an upload fixes comes back", on(later, "zero")), ("H0 opening of the point goes", "the opening of the point goes", OPENS, on(later, "key", "point")),
         ("H3 seeds of pieces go", "seeds of pieces go", OPENS, on(later, "response", "piece")),
         ("H2 second copy stays shut", "the key step shows one copy", OPENS, on(later, "step", "masks")), ("H2 first opening goes", "the first opening goes", OPENS, on(later, "step", "masks")),
         ("H3 key of the step goes", "the coin key of the key step goes", OPENS, on(later, "step", "masks")),
         ("H1 key goes", "the one-time key goes", SPLIT, on(split, "sign", "memory")), ("H1 keys of own tags go", "the keys of the own tags go", SPLIT, on(split, "tags", "memory")),
         ("H1 content", "the content holds the message", SPLIT, on(split, "sign", "relay") + on(split, "tags", "relay")),
         ("H1 all signers", "signatures of all signers", SPLIT, on(split, "sign", "omit")), ("H1 digest", "the digest of the key", SPLIT, on(split, "sign", "own")),
         ("H1 party of a digest, H1 names in a chain", "the digest of this party, with the names in a chain", SPLIT, on(split, "sign", "party")[1:]),
         ("H1 attempt of a digest, H1 names in a chain", "the digest of this attempt, with the names in a chain", SPLIT, on(split, "sign", "attempt")),
         ("H1 signature", "the signature", SPLIT, on(split, "sign", "junk")), ("H1 own content", "the own content", SPLIT, on(split, "sign", "relay")), ("H1 sum of tags", "the sum of tags", SPLIT, on(split, "tags", "relay")),
         ("H0 attempt goes", "the attempt goes with its proof", OPENS, on(later, "response", "piece") + on(later, "label", "tags")),
         ("H3 key of the attempt goes", "its coin key goes", OPENS, on(later, "response", "piece") + on(later, "label", "tags") + on(later, "both", "D")),
         ("H2 pool goes", "the pool goes", OPENS, on(later, "both", "masks") + on(later, "both", "D")), ("H3 opening of the dealing goes", "the opening of the dealing goes", OPENS, on(later, "key", "deal")),
         ("H3 kept key goes", "the kept key of key generation goes", OPENS, on(later, "key", "deal")), ("H2 forms on the second copy, six rows", "the five forms with the six rows", FREE, on(blame, "other")),
         ("H1 signature at the coordinator", "the coordinator tests a signature", FREE, on(blame, "sig")), ("H2 batch given up", "it gives the batch up", "an honest party is silent with no frame dropped", on(blame, "quiet")),
         ("H2 digest at the judge", "the judge tests the copy on a digest", FREE, on(blame, "fit")), ("H2 copy at the judge", "on the second digest", FRAMED, on(blame, "v"))]
IDLE = [(r, on(split, "sign", "party")[1:] + on(split, "sign", "attempt")) for r in ("H1 names in a chain", "H1 party of a digest", "H1 attempt of a digest")] + [
    ("H1 keys of expected tags go", on(split, "tags", "memory") + on(split, "tags", "reflect")), ("H2 second digest before the coin", on(blame, "fit") + on(blame, "other")), ("H2 forms on the second copy", on(blame, "other"))]


def whole(net, N, T, S, form):
    """Key generation, load, a batch and all its sessions. Gives a truth value, the signatures and the attempts."""
    K = Team(net, N, T, (), form)
    K.born(lambda: K.lead(False))
    took, l = Taker(net, dict(K.desc)).take(data=K.data, acks=K.acks), K.batch(K.lead(False), S)
    out = [l.session(a, MSG) for a in l.live()]
    true = all(isinstance(x, bytes) or x in ("rejected", "no pick", "spoiled") for x in out) and not l.named | l.silent      # too many hints end in response proofs that pass
    return bool(took) and true, sum(isinstance(x, bytes) for x in out), len(out)


def lie(net, form, kind, n, field=None):
    """One value in the first message n of a cheater is changed, in this field if one is named. For round 4 no signature is assembled, as with too many hints, so response proofs run on true witnesses.
    Gives True if no honest party is identified and a failure identifies the cheater or finds it silent, then True if nothing failed, and the number of answers with a change (with the field "none", with no change)."""
    K, g, count = Team(net, 4, 3, {2}, form).born(), net.rng, []
    def change(m, s):
        if count or field == "none":
            count.extend([0] * (field == "none"))
            return m
        count.append(1)
        m, spots = wire(m), []
        def walk(x):
            for k, v in (x.items() if isinstance(x, dict) else enumerate(x)):
                walk(v) if isinstance(v, (dict, list)) else spots.append((x, k)) if isinstance(v, (bytes, np.ndarray)) and len(v) and k not in ("sid", "tags") else None
        walk({k: v for k, v in m.items() if k != "tags"} if kind == "round" else m)
        spots = [(x, k) for x, k in spots if field in (None, k) or x is m.get("entry", {}).get(field)]
        x, k = spots[g.integers(len(spots))]
        x = m if kind == "round" and k in m else x
        x[k] = g.bytes(len(x[k])) if isinstance(x[k], bytes) else bump(x[k], int(g.integers(x[k].size)), 1, Q if x[k].max() < Q else P)
        return m
    l, proofs = K.lie(**{"%s_%d" % (kind, n): change}).lead(False), (kind, n) == ("round", 4)
    if proofs:
        l.L = copy.copy(l.L)
        l.L.assemble = lambda *a: None
    done = K.batch(l, (1, 2, 3))
    out = [l.session(a, MSG) for a in l.live() if not l.named | l.silent] if done else []
    fine = bool(done) and all(isinstance(x, bytes) or x in ("rejected", "no pick") or proofs and x == "spoiled" for x in out)
    return not K.framed(l) and (fine or not K.escaped(l)), fine, len(count)


def false_tag(net):
    K = Team(net, 4, 3, {2}, "tags").born()
    l = K.lie(round_1=lambda m, s: dict(m, tags=m["tags"] | {1: net.rng.bytes(32)})).lead(False)
    K.batch(l, (1, 2, 3)).session(l.live()[0], MSG)
    return l.silent == {1} and not l.named


good = []
def check(text, ok): print("%s  %s" % ("ok  " if ok else "FAIL", text), flush=True); good.append(ok)
if __name__ == "__main__":
    for seed, a in enumerate(((3, 2, (1, 3), "sign"), (4, 3, (1, 2, 4), "tags"))):
        ok, sigs, n = whole(Falls(seed, (), FULL), *a)
        check("full size, %d of %d, form %s: %d attempts gave %d signatures that OpenSSL accepts" % (a[1], a[0], a[3], n, sigs), ok and sigs > 0)
    for form in ("sign", "tags"):
        got = [lie(Falls(100 * n + i), form, kind, n) for kind, rounds in (("message", (4, 5, 6, 11, 12)), ("round", (1, 2, 3))) for n in rounds for i in range(8)]
        check("form %s: %d single lies, none of them on a tag, named no honest party, %d left no failure, and each other one named the cheater or found it silent" % (form, len(got), sum(f for _, f, _ in got)), all(o and k == 1 for o, _, k in got))
    got = [lie(Falls(i), "sign", *a) for a in (("message", 5, "once"), ("round", 1, "pk"), ("round", 1, "salt"), ("round", 1, "sig")) for i in range(8)]
    got += [lie(Falls(i), "sign", "round", 4, ("proof", "piece")[i % 2]) for i in range(8)]
    check("%d single lies on digests of keys, signatures and response proofs named no honest party, and each named the cheater or found it silent" % len(got), all(o and not f and k == 1 for o, f, k in got))
    got = [lie(Falls(i), "sign", "round", 4, "none") for i in range(8)]
    check("with no lie, the %d response proofs of the cheater in these %d runs passed" % (sum(k for _, _, k in got), len(got)), all(o and f and k for o, f, k in got))
    got = [lie(Falls(i), "sign", "round", 3, "z") for i in range(8)]
    check("%d more lies, on a response, named no honest party, %d left no failure, and each other one named the cheater" % (len(got), sum(f for _, f, _ in got)), all(o and k == 1 for o, _, k in got) and not all(f for _, f, _ in got))
    got = [later(Falls(e), *a, how) for how in ("key", "step", "label", "both", "response") for e, a in enumerate(SIZES)]
    check("%d falls after five kinds of step opened none of %d shown commitments" % (len(got), sum(map(len, got))), not any(o for x in got for _, o in x))
    check("in the cheaper form a false tag silences an honest party and names nobody, by design", false_tag(Falls(0)))
    controls(check, [(r, a + ": " + b, p) for r, a, b, p in TABLE], [(r, r, p) for r, p in IDLE], [lambda n, f=f, a=a: whole(n, *a, f)[0] for f in ("sign", "tags") for a in ((3, 2, (1, 3)), (4, 3, (1, 2, 4)), (5, 3, (1, 2, 3, 4)))], Falls)
    kept = [out for drop, out in ENDS if not drop]
    check("under all rules %d splits stopped before their sessions, and in the other %d no session passed round 2" % (sum(not x for x in kept), sum(bool(x) for x in kept)), all(x == "silent" for out in kept for x in out))
    print("%d plays in %d rows that work, and %d plays in %d idle rows" % (sum(len(r[3]) for r in TABLE), len(TABLE), sum(len(r[1]) for r in IDLE), len(IDLE)))
    sys.exit(0 if all(good) else 1)
