"""The dealt wrap on its tables of inputs (proofs/dealt-wrap.md): honest runs, and plays for the rules of Table 1 in section 8.

A lying coordinator holds the seeds and points of the cheaters, reads the store and sends messages. Each play must fail under all rules and work with the rule of its row dropped.
Most plays work if they give the key or a polynomial of it, a signature that OpenSSL accepts on a message which an honest signer did not approve, the mask of an attempt whose true values fail,
or a sum of entries of the filter at false shifts. Some rows name another outcome. A judge reads the secrets, and the moves of these rows read none of an honest party or of the dealer.
They take as given: restarts and lost values, a mark of the dealer near 2^64, two messages with one mu, and, in the rows on another key, a dealer, a member or a sharing of that key in the hands of the adversary.
Keys, responses, tests, the MAC fields and the verifier have their true sizes. Channel, signatures on it and streams are ideal. Plays on the filter take 8 slots, but for the one on many attempts.
The dealer writes the corrections of a set when they are first read.
Run: python3 dealt_wrap_inputs.py     (about four minutes)
"""
import sys
from _dealt_wrap_parties import *

bad = []


def check(text, ok):
    print(("ok    " if ok else "FAIL  ") + text, flush=True)
    bad.extend([text] * (not ok))


def made(net, size, form=4, holds=False, load=True, **more):
    """A loaded set and two approved messages."""
    w = World(net, *size, holds)
    w.approve(b"one"), w.approve(b"two")
    while True:
        r = Run(w, form, **more)
        D = r.opened() if r.ok and not r.bit else None
        if D is None or min(D.min(), second(r.pk, r.t, D).min()) >= 8:
            r.true = D
            return r if r.ok and (not load or r.load(D)) else None


def solved(r, d, c):
    """d is c times the key, modulo M."""
    inv = np.array([pow(int(x), -1, Q) for x in by(c, FWD)])
    return bool((centre(by(by(centre(d, M), FWD) * inv, BACK)) == r.w.key.s1).all())


def from_point(w, j, point):
    """One more point beside those of T - 1 cheaters."""
    S = sorted(w.bad | {j})
    return bool((centre(sum(weight(i, S) * (point if i == j else w.key.point[i]) % Q for i in S)) == w.key.s1).all())


def until(r, want, n=400, msg=b"one"):
    """Opens attempts and yields those whose response fits want, read on public values."""
    for _ in range(n):
        v = r.open(msg)
        psi = v and r.resp(v)
        if psi is None:
            return
        if want(v, psi):
            yield v, psi
        r.ask("close", at=v["at"])


def forged(r, v, psi, Vh=None, line=False):
    """A false response that passes, off by one constant."""
    while True:
        x = psi // 2 + 1000 + r.net.rng.integers(M // 3) if line else (psi + r.net.rng.integers(1, M)) % M
        if all(r.tests(v, x, Vh)):
            return x


def leaks(r, n=60):
    """On a false key or a false t, honest steps release attempts that fail."""
    return bool(r) and any(r.broke(v, r.release(v, psi)) for v, psi in until(r, lambda v, psi: all(r.tests(v, psi)), n))


# Table A


def false_record(w): return dict(pk=w.key.pk, T=w.key.T, group=w.key.group, point=np.zeros((5, 256), np.int64), sig=b"")


def planted(net, size):
    """A false record of the key after the first message of loading, which is then asked again."""
    r = made(net, size, load=False)
    j, p = 1, r.w.p[1]
    first = p.load1(set=r.nid)
    for x in (false_record(r.w), r.w.key.record(max(r.w.bad))):      # a forged record, and that of a cheater
        p.key(box=net.seal(p.link, x))
        lam = weight(j, r.S)
        if from_point(r.w, j, (first - p.load1(set=r.nid) + lam * x["point"]) % Q * pow(lam, -1, Q) % Q):
            return True


def planted_first(net, size):
    """A false record comes before the true one."""
    w = World(net, *size, early=lambda w: w.p[1].key(box=net.seal(w.p[1].link, false_record(w))))
    return not any(Run(w, 4).load() for _ in range(3))


def numbered(net, size):
    """A cheater looks at its own point."""
    w = World(net, *size)
    return any(bool((centre(w.key.point[j]) == w.key.s1).all()) for j in w.bad)


def same_draws(net, size):
    """The release key of an attempt that passed, tried on one that fails."""
    r, kap = made(net, size), None
    for v, psi in until(r, lambda v, psi: True):
        if kap is None and all(r.tests(v, psi)):
            kap = r.lock(v, psi)
        elif kap is not None and not all(r.tests(v, psi)):
            return r.broke(v, r.mask(v, kap))


def signed(r, msg, ctx=b"", as_=None, Mp=None, **copies):
    """Runs requests on (ctx, msg) and tests the signature on as_."""
    for _ in range(60):
        v = r.view(r.write(), msg, ctx, Mp=Mp)
        v["mu"] = copies.get("mu", v["mu"])
        if not r.ask("request", set=r.nid, ctx=ctx, msg=msg, pairs=[(v["a"], v["dg"])], **copies) or not r.start(v):
            return False
        sig = r.attempt(v)
        if sig:
            return verifies(r.pk, sig, *(as_ or (ctx, msg)))


def words(net, size, how):
    r = made(net, size)
    if how == "context":
        r.w.approve(b"one", b"c" * 256)
        return signed(r, b"one", b"c" * 256, (b"", b"c" * 256 + b"one"))
    if how == "bytes":
        r.w.approve(b"\0\0three")
        return signed(r, b"\0\0three", b"", (b"", b"three"), b"\0\0three")
    if how == "mu":
        return signed(r, b"one", b"", (b"", b"three"), mu=mu_of(net, r.pk, form_m(b"", b"three")))
    if how == "key":
        World(net, *size, parties=r.w.p).approve(b"three")
    return signed(r, b"three")


def listed(net, size, how):
    """A dealer with the key serves a list of the coordinator's choice."""
    w = World(net, *size, True)
    c = sorted(w.bad)
    if how == "few":
        w.p[1].approve(pk=w.key.pk, ctx=b"", msg=b"one")
        r = Run(w, 4, [1] + c)
        return r.ok and 1 + len(c) < w.key.T and signed(r, b"one")
    w.dealer.beside = {size[1] + 1: b"theirs"} if how == "beside" else {}      # a member of a group for another key
    r = Run(w, 4, dict(short=c, again=c + c[:1]).get(how, c + [size[1] + 1]), **(dict(links={size[1] + 1: b"theirs"}) if how == "outside" else {}))
    return r.ok and bool((centre(sum(g("s") for g in r.bad + [r.corr]), M) == w.key.s1).all())


def known_seed(net, size, how):
    """An honest party takes a seed that the cheaters know, and sends the first message of loading."""
    w = World(net, *size)
    p, (sk, vk) = w.p[1], net.pair("sig")
    if how == "links":
        out = w.dealer.serve(S=w.S, form=4, links={1: b"theirs"})
        x = net.boxes[out["boxes"][0]][1] if net.boxes[out["boxes"][0]][0] == b"theirs" else None
    elif how == "receiver":
        x = net.boxes[w.dealer.serve(S=w.S, form=4)["boxes"][-1]][1]
    else:
        if how == "other key":
            p.expect(b"another key", vk, vk)
        nm = dict(w.dealer.serve(S=w.S, form=4)["name"], salt=b"s", dealer=w.dealer.vk if how == "sender" else vk)
        x = dict(name=nm, to=1, seed=b"seed", dgS=b"", sig=net.sign(sk, "seed", H("name", nm), 1, b"seed", b""))
    if x and p.take(box=net.seal(p.link, x), t=w.key.t):
        nid = H("name", x["name"])
        return from_point(w, 1, (p.load1(set=nid) - Shares(net, x["seed"], nid, 0)("r")) * pow(weight(1, w.S), -1, Q) % Q)


def twice(net, size, how):
    """One nonce under two messages."""
    r = made(net, size)
    e = [r.write() for _ in range(3)]
    pairs = [(x["alpha"], x["dg"]) for x in (e[2], e[0])] if how == "falling" else [(e[2]["alpha"], e[2]["dg"])]
    v = r.view(e[2], b"one")
    if not r.ask("request", set=r.nid, ctx=b"", msg=b"one", pairs=pairs):
        return False
    psi = r.resp(r.start(v))
    r.ask("close", at=v["at"])
    for p in r.good:
        dict(restart=p.restart, lose=p.lose, relink=p.lose, drop=lambda: p.drop(set=r.nid)).get(how, lambda: 0)()
        r.w.links[p.name] = p.link      # the operator gives the dealer the new link
    if how == "relink":
        r.boxes = r.w.dealer.resend(set=r.nid) or r.boxes
    if how in ("replay", "lose", "relink", "drop") and not (r.deliver() and r.load()):
        return False
    if how == "other":
        Run(r.w, 4)
    if how == "empty":
        r.ask("request", set=r.nid, ctx=b"", msg=b"one", pairs=[])
    u = r.open(b"two", e=e[2], alpha=v["a"] + TOP * (how == "long"))
    return bool(u) and solved(r, psi - r.resp(u), v["c"] - u["c"])


def false_t(net, size):
    w = World(net, *size)
    w.approve(b"one")
    t1, t0 = power2round(w.key.t)
    t0[2:] = net.rng.integers(-4095, 4097, (4, 256))
    r = Run(w, 4, t=((t1 << 13) + t0) % Q)
    return r.ok and r.load() and leaks(r, 150)


def dealt_twice(net, size, how, holds):
    """Two entries for one attempt of the filter. A reader of the store finds a polynomial of the key, up to a rotation and a sign if the dealer holds the key. Otherwise it also reads the vector of loading."""
    r = made(net, size, 7, holds)
    s = np.concatenate([r.w.key.s1, r.w.key.s2])
    for _ in range(4):
        r.w.dealer.restart()
        a = r.write()
        r.w.dealer.restart()
        if how == "wrap":      # the play sets the mark as after 2^64 - 1 more orders
            r.w.dealer.sets[r.nid]["mark"] += TOP - 1
        b = r.w.dealer.write(set=r.nid, **(dict(alpha=a["alpha"]) if how == "order" else {}))
        if b is None:
            return False
        for j in range(r.J):      # a slot that is real in one entry and a dummy in the other
            d = (a["a"][j] - b["a"][j]) % P
            if holds and d.any() and abs(centre(d, P)).max() <= 4:
                return any((neg(x).T % P == y).all(1).any() for x in s for y in (d, -d % P))
            if not holds and len(n := np.nonzero(e := centre(a["e"][j] - b["e"][j], P))[0]) == 1:
                k, F = int(n[0]), np.concatenate([r.D - 4, second(r.pk, r.t, r.D) - 4])
                return bool(((e[k] * d + neg(F[k // 256])[:, k % 256]) % P == neg(s[k // 256])[:, k % 256] % P).all())


def no_slots(net, size):
    """The order asks for a filter with no slot. Then no value is near, and a response near an edge gives the sign of its shift."""
    r, right = made(net, size, 7, True, J=0), 0
    for v, psi in until(r, lambda v, psi: True, 4000) if r else ():
        e = cm(v["c"], r.w.key.s1)
        for hit, sign in ((psi < 2 * BETA, -1), (psi >= M - 2 * BETA, 1)):
            if (sign * e[hit] <= 0).any():
                return False
            right += hit.sum()
        if right >= 8:
            return True


# Table B


def asked_again(net, size, how):
    """The first message of loading, under other weights or on the point of another key."""
    r = made(net, size, load=False)
    p, lam = r.w.p[1], weight(1, r.S)
    first = p.load1(set=r.nid)
    if how == "weights":
        S = r.S[:-1] + (size[1],)      # T members, with another last one
        return weight(1, S) != lam and (d := (first - p.load1(set=r.nid, S=S)) % Q).any() and from_point(r.w, 1, d * pow(lam - weight(1, S), -1, Q) % Q)
    z = World(net, *size, parties=r.w.p)      # a key of a group in which the cheaters know all points
    return from_point(r.w, 1, (first - p.load1(set=r.nid, pk=z.key.pk) + lam * z.key.point[1]) % Q * pow(lam, -1, Q) % Q)


def false_load(net, size, how):
    zero = np.zeros(9, np.int64)
    r = made(net, size, load=False, **(dict(kap=zero) if how == "beside" else {}))
    D = r.true
    far = np.where(D + 1000 < Q, D + 1000, D)
    if how == "range":
        while D.min() >= 2 ** 23 - Q:
            r = made(net, size, load=False)
            D = r.true
        far = D + Q * (D == D.min())      # still 23 bits
    elif how == "short":      # a vector that two rows of A send to zero
        A, x = matrix(r.pk[:32]), net.rng.integers(1, Q, 256)
        cross = lambda a, b: (A[0, a] * A[1, b] - A[0, b] * A[1, a]) % Q * x % Q
        far = (D + by(np.stack([cross(1, 2), cross(2, 0), cross(0, 1), 0 * x, 0 * x]), BACK)) % Q
    elif how == "rows":      # the key stays short at eight places of nine, and the test shows which
        far = D + (np.arange(1280).reshape(5, 256) == 0)
    if how in ("again", "restart", "damage", "drop"):
        r.load(D)
        kap = r.kap
        [dict(restart=p.restart, damage=lambda: p.damage(r.nid), drop=lambda: p.drop(set=r.nid)).get(how, lambda: 0)() for p in r.good]
        ok = r.check(far) is not None and r.ask("load3", set=r.nid, kap=kap)
    elif how == "beside":
        ok = r.check(far) is not None and r.ask("load3", set=r.nid, kap=zero)
    elif how == "digest":
        ok = (kap := r.check(far)) is not None and r.ask("load3", set=r.nid, kap=kap, dgS=H("dgS", r.nid, kap))
    else:
        ok = r.load(far) or how == "skip"
    return ok and leaks(r)


def wrapped(net, size, form):
    """The coordinator orders sets until an opened value is under 8. About half of such values have wrapped, so it tries up to eight such sets."""
    w, tries = World(net, *size), 0
    w.approve(b"one")
    while tries < 8:
        r = Run(w, form)
        D = r.opened()
        if D.min() < 8 if form == 4 else D.min() >= 8 and second(r.pk, r.t, D).min() < 8:
            tries += 1
            if not r.load(D):
                return False
            if leaks(r, 100) if form == 4 else any(r.attempt(v) is None and not v["zero"] and r.passes(v, 2) for v, _ in until(r, lambda v, psi: all(r.tests(v, psi)[:2]), 1500)):
                return True
        del w.dealer.sets[r.nid]
        [p.drop(set=r.nid) for p in r.good]


def loads_held(net, size):
    r = made(net, size, holds=True)
    D = r.opened()
    return D is not None and bool((centre(D - 4 - sum(g("r") for g in r.bad)) == r.w.key.s1).all())


# Table C


def own_view(net, size, how, form=4):
    """High bits and a stored value of the coordinator's own, under a digest of its own or under the true one."""
    r = made(net, size, form)
    for _ in range(60):
        e, k = r.write(), net.rng.bytes(32)
        lab, ctV, kap = label(r.nid, e["alpha"]), net.rng.integers(0, 2 ** 19, (6, 256)), net.rng.integers(0, M, 11)
        x = dict(e, ctw=e["ctw"] ^ 1, ctV=ctV, dgV=G64("dgV", lab, ctV) if form == 4 else G64("dgV low", lab, kap, ctV))
        x["dg"] = e["dg"] + b"\0" * (how == "long") if how in ("true", "long", "twice") else G64("dg", lab, k, x["ctw"], x["dgV"])
        v = r.view(x, b"one")
        if not r.ask("request", set=r.nid, ctx=b"", msg=b"one", pairs=[(v["a"], v["dg"])]) or how != "early" and not (true := r.first(v)):
            return False
        if how == "twice":
            u = r.shown(dict(v, e=e), true, e["ctw"], e["dgV"])
            psi = r.resp(u)
            return bool(r.shown(v, k, x["ctw"], x["dgV"])) and solved(r, psi - r.resp(v), u["c"] - v["c"])
        if not r.shown(v, k, x["ctw"], x["dgV"]):
            return False
        psi = r.resp(v)
        if form == 6 and all(r.tests(v, psi, ctV ^ pad("V", lab, kap))):
            got = r.lock(v, psi)
            k2 = r.last(v, kap, ctV)
            return any(r.broke(v, r.mask(v, g, k2)) for g in (got, kap))
        if form == 4 and all(r.tests(v, psi)):      # a copy brings the true digest to the lock
            return r.broke(v, r.mask(v, r.lock(dict(v, dg=e["dg"]), psi, dg=e["dg"]) if how == "copy" else r.lock(v, psi)))


def one_field(net, size, how):
    """One false value under the true digest of step 1."""
    r = made(net, size)
    for _ in range(200):
        e = r.write()
        ctV = net.rng.integers(0, 2 ** 19, (6, 256)) if how == "dgV" else e["ctV"]
        v = r.view(dict(e, ctV=ctV), b"one")
        r.ask("request", set=r.nid, ctx=b"", msg=b"one", pairs=[(v["a"], v["dg"])])
        k = r.first(v)
        if not r.shown(v, net.rng.bytes(32) if how == "k" else k, e["ctw"] ^ (how == "ctw"), G64("dgV", v["lab"], ctV)):
            return False
        psi = r.resp(v)
        if all(r.tests(v, psi)) and not (how == "dgV" and all(r.tests(v, psi, e["ctV"] ^ pad("V", v["lab"], k)))):
            return r.broke(v, r.mask(v, r.lock(v, psi)))


def unwritten(net, size, form):
    """Steps run on a number that the dealer has not written, under a digest of the coordinator's own. The entry comes last, but in form 7 right after step 1."""
    r = made(net, size, form)
    for a in range(1, 100):
        k, lab, ctw = net.rng.bytes(32), label(r.nid, a), net.rng.integers(0, 16, (6, 256))
        ctV, kap = net.rng.integers(0, 2 ** 19, (6, 256)), net.rng.integers(0, M, 11)
        x = dict(alpha=a, ctV=ctV, dgV=G64("dgV low", lab, kap, ctV) if form == 6 else G64("dgV", lab, ctV))
        v = r.view(dict(x, dg=G64("dg", lab, k, ctw, x["dgV"])), b"one")
        r.ask("request", set=r.nid, ctx=b"", msg=b"one", pairs=[(a, v["dg"])]), r.first(v), r.shown(v, k, ctw, x["dgV"])
        r.write() if form == 7 else 0      # here the response needs the correction of the nonce
        psi = r.resp(v)
        good = all(r.tests(v, psi, ctV ^ pad("V", lab, kap) if form == 6 else None))
        locks = good and (r.ask("three_low", at=v["at"], psi=psi) if form == 6 else r.ask("three", at=v["at"], psi=psi, ctV=ctV))
        k2 = r.last(v, kap, ctV) if good and form == 6 else None
        r.write() if form != 7 else 0
        if good:
            return r.broke(v, r.mask(v, (sum(locks) + sum(e_lock(g, a, v["c"], r.bit, r.D, psi, v["dg"], v["rq"]) for g in r.bad + [r.corr])) % M, k2))


def copied(net, size, how):
    """A later step brings its own challenge, number or set."""
    r = made(net, size)
    v, u = r.open(b"one"), r.open(b"two")
    if how == "c":
        return solved(r, r.resp(v) - r.resp(dict(v, c=u["c"]), c=u["c"]), v["c"] - u["c"])
    if how == "number":
        return solved(r, r.resp(v) - r.resp(dict(u, a=v["a"]), alpha=v["a"]), v["c"] - u["c"])
    while not (z := Run(r.w, 4)).load():
        pass
    x = z.open(b"two")
    return solved(r, z.resp(x) - z.resp(dict(v, e=x["e"]), set=z.nid), x["c"] - v["c"])


def split(net, size, how, form=4):
    """Two honest parties approve different messages with one mu."""
    w = World(net, *size)
    net.alias[form_m(b"", b"two")] = form_m(b"", b"one")
    msg = {j: b"one" if j == 1 else b"two" for j in w.p}
    [p.approve(pk=w.key.pk, ctx=b"", msg=msg[j]) for j, p in w.p.items()]
    while not (r := Run(w, form)).load():
        pass
    lock = r.lock
    r.lock = lambda v, psi: lock(v, psi, **(dict(rq=v["rq"]) if how == "copy" else {}))
    for _ in range(60):
        v = r.view(r.write(), b"one")
        [p.request(set=r.nid, ctx=b"", msg=msg[j], pairs=[(v["a"], v["dg"])]) for j, p in w.p.items()]
        if (sig := r.attempt(r.start(v))) and verifies(r.pk, sig, b"", b"one"):
            return True


def third(net, size, how, form=4):
    """Step 3, or steps 3 and 4, on an attempt that fails."""
    r = made(net, size, form)
    true = lambda v, psi: r.tests(v, psi, (r.low(v) - 16 * (Av(r.pk, psi - Y0) - cm(v["c"], r.t) + V0)) % Q >> 4 if form == 6 else None)      # in the form of section 6 the low part stands for the stored value
    want = dict(a=lambda t: t[1] and t[2], c=lambda t: t[1] and not t[2]).get(how, lambda t: not t[1] and t[2])
    for v, psi in until(r, lambda v, psi: test_a(psi) == (how != "a") and want(true(v, psi)), 15000):
        x, kap = psi, None
        if how in ("false", "retry"):
            r.lock(v, psi) if how == "retry" else 0
            x = forged(r, v, psi)
        elif how == "range":      # one value plus M, still 20 bits, so that (b) and (c) pass
            x = next((y for n in np.nonzero(psi.ravel() < 2 ** 20 - M)[0] for y in [psi + M * (np.arange(1280).reshape(5, 256) == n)] if form == 6 or all(true(v, y)[1:])), None)
            if x is None:
                continue
        if form == 4:
            msg = dict(ctV=r.fitted(v, psi) ^ pad("V", v["lab"], v["k"])) if how == "fit" else {}
            return r.broke(v, r.mask(v, r.lock(v, x, how == "form", **msg)))
        kap = r.lock(v, x)
        if kap is None or how == "a":
            return kap is not None and bool((kap == r.truth(v)["kap"]).all())
        ctV, more = v["ctV"], {}
        if how == "range" and not all(r.tests(v, x, ctV ^ pad("V", v["lab"], kap))[1:]):
            continue
        if how in ("fit", "digest"):
            ctV = r.fitted(v, psi) ^ pad("V", v["lab"], kap)
            more = dict(dgV=G64("dgV low", v["lab"], kap, ctV)) if how == "digest" else {}
        elif how in ("psi", "rewrite"):
            y = forged(r, v, psi, ctV ^ pad("V", v["lab"], kap))
            more = dict(psi=y) if how == "psi" else r.lock(v, y) or {}
        key = kap
        while how == "key" and not all(r.tests(v, psi, ctV ^ pad("V", v["lab"], key))):      # another key, under which the stored value passes
            key = net.rng.integers(0, M, 11)
        k2 = r.last(v, key, ctV, **more)
        return k2 is not None and r.broke(v, r.mask(v, kap, k2))


def locks_on_a_line(net, size, how):
    """Two locks on responses that differ by a constant give the MAC key along this line."""
    r = made(net, size)
    v = r.open(b"one")
    psi = r.resp(v)
    x, y = forged(r, v, psi, line=True), forged(r, v, psi, line=True)
    a = r.lock(v, x)
    [p.restart() for p in r.good if how == "restart"]
    b = r.lock(v, y)
    if b is None or x[0, 0] == y[0, 0]:
        return False
    line = (a - b) * pow(int(y[0, 0] - x[0, 0]), -1, M) % M
    for v, psi in until(r, lambda v, psi: not all(r.tests(v, psi))):
        x = forged(r, v, psi)
        return r.broke(v, r.mask(v, (r.lock(v, x) + line * int(x[0, 0] - psi[0, 0])) % M))


def mixed(net, size, form):
    """The low part beside the stored value tells whether a refused value wrapped. Few do, so the play goes on until it has told two that did."""
    r, told = made(net, size, form), []
    edge = lambda psi: (psi < BETA) | (psi >= M - BETA)
    for v, psi in until(r, lambda v, psi: edge(psi).sum() == 1, 3000):
        low = r.total("two", lambda g: e_low(g, v["a"], v["c"], r.pk, r.t, r.D) if np.ndim(g("r2")) else 0, Q, at=v["at"], part="low", cut=0)
        if low is None:
            return False
        lifts, Vh = [psi, psi + edge(psi) * np.where(psi < BETA, M, -M)], v["e"].get("ctV4", v["ctV"]) ^ pad("V", v["lab"], v["k"])
        fit = [bool(((16 * (Av(r.pk, z - Y0) - cm(v["c"], r.t) + V0 + Vh) % Q >> 15) == low >> 15).mean() > 0.9) for z in lifts]
        if sum(fit) != 1 or (lifts[fit.index(True)] != r.truth(v)["xi"] + cm(v["c"], r.w.key.s1)).any():
            return False
        told.append(fit[1])
        if sum(told) >= 2 and len(told) - sum(told) >= 5:
            return True


def unverified(net, size):
    r = made(net, size)
    r.bad[0].memo["O", None] = r.bad[0]("O") + 1      # a cheater sends false locks
    co = Coordinator(net, "coordinator")
    sig = co.sign(r, b"one", tries=30)
    return sig is not None and co.last["hints"] > OMEGA and not verifies(r.pk, sig, b"", b"one")


# Plays on the filter


def bare(r, v, pairs, got, short):
    """The judge: the sum is that of the entries which were asked, with no mask, and a real slot was read at a false place or, in the play on short lists, a failing one was left out."""
    x, e = r.truth(v), cm(v["c"], np.concatenate([r.w.key.s1, r.w.key.s2])).ravel()
    read = [divmod((j * P + y) % (r.J * P), P) for j, y in pairs]
    real = {j: int(x["rr"][j] + e[n]) % P for j, n in enumerate(x["place"]) if n >= 0}
    off = any(x["Tab"][j, y] and j not in dict(read) for j, y in real.items()) if short else any(j in real and y != real[j] for j, y in read)
    return None if not off else bool(got == sum(x["Tab"][j, y] for j, y in read) % P)


def false_shifts(net, size, how, holds=False):
    r, won = made(net, size, 7, holds), 0
    for _ in range(3000):
        v = r.open(b"one")
        c, more = v["c"], {}
        cF = r.cF(c)
        if how == "c":
            c = -c
            cF, more = r.cF(c), dict(c=c)
        elif how == "bit":
            cF, more = None, dict(bit=True)
        elif how == "F":
            cF = (cF - BETA) % P
            more = dict(cF=cF)
        x = [0] * r.J if how == "early" else r.slots(v, c, cF, **more).tolist()
        pairs = list(enumerate(x))
        if how == "lower":
            pairs = [(j, (y - BETA) % P) for j, y in pairs]
        elif how == "range":      # slot j reads the table of slot j + 1, where its value still fits 9 bits
            pairs = [(j, y + P * (y + P < 512)) for j, y in pairs]
        elif how == "split":      # each slot twice, at two places that add up to the true one
            pairs = [(j, z) for j, y in pairs for z in ((y - BETA) % P, BETA)]
        elif how == "short":      # a slot whose sum is zero is left out
            pairs = [(j, y) for j, y in pairs if y]
        got = r.verdict(v, c, cF, pairs, **more) if how != "short" or len(pairs) < r.J else -1
        r.ask("close", at=v["at"])
        out = False if got is None else None if got == -1 else bare(r, v, pairs, got, how == "short")
        if out is False or (won := won + bool(out)) == (2 if how == "short" else 4):
            return out


def scanned(net, size):
    """Answers on all values of one slot show the zeros of its table. One end of them gives the shift."""
    r, won = made(net, size, 7, True), 0
    while won < 3:
        v = r.open(b"one")
        x, e = r.slots(v, v["c"], None).tolist(), cm(v["c"], np.concatenate([r.w.key.s1, r.w.key.s2])).ravel()
        for j in range(r.J):
            got = [r.verdict(v, v["c"], None, [(i, (y + d * (i == j)) % P) for i, y in enumerate(x)]) for d in range(P)]
            if None in got:
                return False
            slope = np.bincount(np.diff(got) % P).argmax()
            flat = (np.array(got) - slope * np.arange(P)) % P
            zero = flat == np.bincount(flat).argmax()
            runs = [d for d in range(P) if zero[d] != zero[d - 1] and zero[(d + np.arange(3)) % P].sum() % 3 == 0 and zero[(d - 1 - np.arange(3)) % P].sum() % 3 == 0]
            if len(runs) == 2:
                names = {centre(-BETA - d if zero[d] else BETA + 1 - d, P).item() for d in runs}
                if e[r.truth(v)["place"][j]] not in names:
                    return False
                won += 1
    return True


def fitted_key(rows):
    """A polynomial with values in [-4, 4] from readings of c times it. Least squares, and the reading that fits worst goes out until the rounded answer fits all that are left but four."""
    A, b = np.array([x for x, _ in rows], float), np.array([y for _, y in rows], float)
    while len(b) > 264:
        basis, upper = np.linalg.qr(A)
        x = np.linalg.solve(upper, basis.T @ b)
        s = np.rint(x)
        if abs(s).max() <= 4 and (A @ s != b).sum() <= 4:
            return s.astype(np.int64)
        keep = np.arange(len(b)) != np.argmax(abs(b - A @ x) / np.sqrt(np.maximum(1 - (basis ** 2).sum(1), 1e-9)))
        A, b = A[keep], b[keep]


READ = []


def scanned_key(net, size):
    """F2 is asked again on many attempts, at 28 slots and with the key at the dealer. A value of the response near an edge names one end of the zeros of its table, and so finds its slot.
    The other end gives a value of c times the key. The move reads no secret: it tests its answer on t."""
    w, rows, goal = World(net, *size, True, 28), [[] for _ in range(5)], 280
    w.approve(b"one")
    r = Run(w, 7)
    for n in range(1, 4001):
        v = r.open(b"one")
        x, psi, a = r.slots(v, v["c"], None), r.resp(v).ravel(), v["a"]
        Tab, d = (sum(g(use, a) for g in r.bad + [r.corr]) for use in "Td")      # the parts of the cheaters and of the store

        @functools.cache
        def f(j, e):      # the sum with slot j moved by e, up to a constant
            y = x.copy()
            y[j] = (y[j] + e) % P
            out = r.ask("f2", at=v["at"], v=list(enumerate(y.tolist())))
            return out and int(sum(out) + Tab[j, y[j]] - d[j] * y[j]) % P

        if f(0, 0) is None or f(0, 1) is None:
            return False
        for k in np.nonzero((psi < 2 * BETA + 40) | (psi >= M - 2 * BETA - 40))[0]:
            end, way = (BETA - int(psi[k]), 1) if psi[k] < M // 2 else (M - BETA - 1 - int(psi[k]), -1)
            for j in range(r.J):
                zero = lambda i: (f(j, (end + way * i) % P) - f(j, end % P) - i * (f(j, (end + way) % P) - f(j, end % P))) % P == 0
                if not zero(-1) and zero(2) and zero(3):
                    low, high = 3, P - 1
                    while high - low > 1:
                        low, high = (mid, high) if zero(mid := (low + high) // 2) else (low, mid)
                    if zero(low - 1) and zero(low - 2) and abs(shift := way * BETA - end - way * low) < BETA // 2:
                        rows[k // 256].append((neg(v["c"])[:, k % 256], shift))
        r.ask("close", at=v["at"])
        if min(map(len, rows)) >= goal:
            goal += 10
            s = [fitted_key(x) for x in rows]
            if not any(p is None for p in s) and abs(centre(r.t - Av(r.pk, np.stack(s)))).max() <= 4:
                READ.append((n, sum(map(len, rows)), sum(int(x @ p != y) for p, xs in zip(s, rows) for x, y in xs)))
                return bool((np.stack(s) == w.key.s1).all())


def again_f1(net, size):
    r = made(net, size, 7, True)
    v = r.open(b"one")
    a, b = r.ask("f1", at=v["at"]), r.ask("f1", at=v["at"])
    return b is not None and any((x != y).any() for x, y in zip(a, b))


def no_filter(net, size):
    r, zero = made(net, size), 0
    for v, _ in until(r, lambda v, psi: True, 20):
        out = r.ask("f1", at=v["at"]) and r.ask("f2", at=v["at"], v=[])
        zero += out is not None and (sum(out) + sum(e_f2(g, v["a"], v["c"], r.cF(v["c"]), []) for g in r.bad)) % P == 0
    return zero >= 3


def apart(net, size, how, same):
    """Two honest parties are shown different values, or as a control one true value. No rule is dropped here. Gives True if the sum is the one on true values."""
    r = made(net, size, 7 if how == "v" else 4, load=how != "D")
    rest = lambda f, m, out: (sum(out) + sum(f(g) for g in r.bad + [r.corr])) % m
    if how == "D":
        Ds = [r.true, r.true if same else np.where(r.true + 1 < Q, r.true + 1, r.true)]
        out = [p.load2(set=r.nid, D=D) for p, D in zip(r.good, Ds)]
        return any(p.load3(set=r.nid, kap=rest(lambda g: e_check(g, taylor(net, r.pk, r.t, D)), Q, out)) for D in Ds for p in r.good)
    while how == "dg":      # the play reads the key and the dealer's nonce to find the response at each challenge
        e, k = r.write(), net.rng.bytes(32)
        vs = [r.view(e, b"one"), r.view(e if same else dict(e, dg=dg_of(net, label(r.nid, e["alpha"]), k, e["ctw"], e["dgV"])), b"one")]
        v = vs[0]
        [p.request(set=r.nid, ctx=b"", msg=b"one", pairs=[(x["a"], x["dg"])]) for p, x in zip(r.good, vs)]
        ks = [r.first(v)] * 2 if same else [r.first(v), k]
        [p.fix(at=v["at"], k=x, ctw=e["ctw"], dgV=e["dgV"]) for p, x in zip(r.good, ks)]
        cs = [sample_in_ball(challenge(v["mu"], (e["ctw"] ^ pad("w", v["lab"], x)) & 15)) for x in ks]
        xs = [(r.truth(v)["xi"] + cm(c, r.w.key.s1)) % M for c in cs]
        out = [p.three(at=v["at"], psi=x, ctV=e["ctV"]) for p, x in zip(r.good, xs)]
        if not any(x is None for x in out):
            return any((rest(lambda g: e_lock(g, v["a"], c, r.bit, r.D, x, y["dg"], z["rq"]), M, out) == r.truth(v)["kap"]).all() for c in cs for x in xs for y in vs for z in vs)
    got = []
    for v, psi in until(r, lambda v, psi: all(r.tests(v, psi))):
        if how == "psi":
            xs = [psi, psi if same else forged(r, v, psi)]
            out = [p.three(at=v["at"], psi=x, ctV=v["ctV"]) for p, x in zip(r.good, xs)]
            return any((rest(lambda g: e_lock(g, v["a"], v["c"], r.bit, r.D, x, v["dg"], v["rq"]), M, out) == r.truth(v)["kap"]).all() for x in xs)
        cF = r.cF(v["c"])
        x = list(enumerate(r.slots(v, v["c"], cF).tolist()))
        vs = [x, x if same else [(j, (y - BETA) % P) for j, y in x]]
        out = [p.f2(at=v["at"], v=y) for p, y in zip(r.good, vs)]
        got.append(any(rest(lambda g: e_f2(g, v["a"], v["c"], cF, y), P, out) == 0 for y in vs))
        if len(got) == 2:
            return all(got)


def dealer_sees(net, size, how, same):
    """Outside the model: the dealer sees the vector of loading or one signature. As a control it holds the mask of another set or the nonce of another attempt beside it."""
    r, co = made(net, size), Coordinator(net, "coordinator")
    if how == "D":
        st = r.w.dealer.sets[r.nid if same else Run(r.w, 4).nid]
        return bool((centre(r.D - 4 - r.w.dealer.sums(st)("r")) == r.w.key.s1).all())
    co.sign(r, b"one")
    x = r.truth(co.last if same else r.view(r.write(), b"one"))
    return solved(r, co.last["z"] - (x["xi"] - Y0 - x["m"]), co.last["c"])


SIGNED = []


def honest(form, holds, N, lists, n, J=28):
    def run(net):
        w, rs = World(net, len(lists[0]), N, 0, holds, J, {j: Signer(net, j) for j in range(1, N + 1)}), []
        for S in lists:
            while not (r := Run(w, form, S)).load():
                pass
            rs.append(r)
        co, ok = Coordinator(net, "coordinator"), True
        for i in range(n):
            r, ctx, msg = rs[i % len(rs)], b"c" * (i % 2 * 255), b"message %d" % i
            sig = w.approve(msg, ctx) and co.sign(r, msg, ctx, batch=1 + i % 3)
            y = co.last["z"] - cm(co.last["c"], w.key.s1)
            low = centre(Av(r.pk, y) - cm(co.last["c"], w.key.s2) - 2 * G2 * co.last["w1"])
            ok &= bool(sig) and verifies(r.pk, sig, ctx, msg) and (high_bits(Av(r.pk, y)) == co.last["w1"]).all() and abs(low).max() < G2 - BETA and -G1 < y.min() and y.max() <= G1
            SIGNED.append(ok)
            [x.restart() for x in [w.dealer, *w.p.values()]]
        return ok and not net.refused and not co.back
    return run


def zeros(net):
    """On true shifts the filter gives zero on each attempt that passes (a) and (b)."""
    return all(r.attempt(v) or v["zero"] for holds in (False, True) for r in [made(net, (3, 5, 1), 7, holds)] for v, _ in until(r, lambda v, psi: all(r.tests(v, psi)[:2]), 150))


ONE, TWO = ((3, 5, 2), (4, 7, 3)), ((3, 5, 1), (4, 7, 2))      # T, N and the number of cheaters
def plays(f, *a, sizes=(ONE[0], TWO[0])): return [lambda net, s=s: f(net, s, *a) for s in sizes]
def one(f, *a): return plays(f, *a, sizes=ONE)
def two(f, *a): return plays(f, *a, sizes=TWO)


KEY, SIG, MASK, TAB, POLY = "the key shows", "a signature that was not approved", "the mask of a failing attempt opens", "tables answer at false shifts", "a polynomial of the key shows"
TABLE = [
    ("key source, one record", "A: a record comes from the key's source, once", KEY, one(planted)), ("key source", "A: the source alone", "a false record that comes first shuts the party out", one(planted_first)),
    ("numbers from 1", "A: no member has the number 0", KEY, one(numbered)), ("own start", "A: an order reads the start of one key", KEY, one(listed, "beside")),
    ("context length", "A: a context of at most 255 bytes", SIG, plays(words, "context")),
    ("list size", "A: the dealer serves T parties", KEY, one(listed, "short")), ("list distinct", "A: distinct ones", KEY, one(listed, "again")), ("list members, links", "A: of the group, on links from its record", KEY, one(listed, "outside")),
    ("list size, own list", "A: both tests of the size", "fewer than T sign", two(listed, "few")),
    ("links", "A: links from the dealer's record", KEY, one(known_seed, "links")),
    ("dealer number", "A: the dealer forms the number", POLY, plays(dealt_twice, "order", True) + plays(dealt_twice, "order", False)),
    ("dealer mark lasts", "A: its mark lasts", POLY, plays(dealt_twice, "restart", True) + plays(dealt_twice, "restart", False)),
    ("number fits", "A: it fits 8 bytes", POLY, plays(dealt_twice, "wrap", True)),
    ("fresh draws", "A: fresh draws", MASK, plays(same_draws)), ("no old seed", "A: no old seed to a new link", KEY, plays(twice, "relink")),
    ("digest with the seed", "A: the digest of the check comes with the seed", MASK, plays(false_load, "beside")),
    ("lost vector", "A: a lost vector ends the set and does not read as the word", MASK, plays(false_load, "damage")),
    ("drop erases what was taken, lost vector", "A: the same, and a drop erases seed, digest and t", MASK, plays(false_load, "drop")),
    ("one form", "A: an entry of section 6 holds no part of section 4", "wraps show", plays(mixed, 6)),
    ("dealer", "A: the approved dealer", KEY, one(known_seed, "dealer")), ("dealer of this key", "A: approved for this key", KEY, one(known_seed, "other key")),
    ("sender", "A: the sender is the dealer in the name", KEY, one(known_seed, "sender")), ("receiver", "A: the seed names its receiver", KEY, one(known_seed, "receiver")),
    ("new name", "A: a name is taken once", KEY, plays(twice, "replay")), ("hash of t", "A: t fits its hash in the name", MASK, plays(false_t)),
    ("names last", "A: name and mark outlive the seed", KEY, plays(twice, "drop")), ("mark lasts", "A: the mark lasts", KEY, plays(twice, "restart")),
    ("D lasts", "A: the loaded vector lasts", MASK, plays(false_load, "restart")), ("records end, no older copy", "A: records end at a restart, and no older copy returns", MASK, plays(locks_on_a_line, "restart")),
    ("new link", "A: a lost store ends the link", KEY, plays(twice, "lose")),
    ("weights", "B: weights from the name", KEY, one(asked_again, "weights")), ("point", "B: the point of the key in the name", KEY, one(asked_again, "point")),
    ("D range", "B: values under q", MASK, plays(false_load, "range")), ("D from 8", "B: values from 8 on", MASK, plays(wrapped, 4)), ("D once", "B: one vector", MASK, plays(false_load, "again")),
    ("short part", "B: the check on the loaded key", MASK, plays(false_load, "short")), ("rows part", "B: the check on two rows", MASK, plays(false_load, "rows")),
    ("check digest", "B: the digest of the check", MASK, plays(false_load, "plain")), ("stored digest", "B: this digest from the dealer", MASK, plays(false_load, "digest")),
    ("ready", "C: the set is ready", MASK, plays(false_load, "skip")),
    ("approved", "C: an approval", SIG, plays(words, "none")), ("key in the approval", "C: for this key", SIG, plays(words, "key")),
    ("signed string", "C: the party forms M'", SIG, plays(words, "bytes")), ("own mu", "C: and mu", SIG, plays(words, "mu")),
    ("not empty", "C: a pair or more", KEY, plays(twice, "empty")), ("eight bytes", "C: numbers of 8 bytes", KEY, plays(twice, "long")), ("rising", "C: that rise", KEY, plays(twice, "falling")),
    ("above the mark", "C: from the mark", KEY, plays(twice, "again")), ("mark for each name", "C: a mark for each name", KEY, plays(twice, "other")),
    ("digest", "C: the digest in step 1", MASK, plays(own_view, "true")), ("digest, c once", "C: the digest and one challenge", KEY, plays(own_view, "twice")),
    ("k in dg", "C: the key under this digest", MASK, plays(one_field, "k")), ("ctw in dg", "C: the high bits under it", MASK, plays(one_field, "ctw")),
    ("dgV in dg", "C: the second digest under it", MASK, plays(one_field, "dgV")),
    ("c of the record", "C: step 2 reads c from the record", KEY, plays(copied, "c")), ("number of the record", "C: and the number", KEY, plays(copied, "number")),
    ("set of the record", "C: and the set", KEY, plays(copied, "set")), ("one form, low form", "C: no low part beside the stored value", "wraps show", plays(mixed, 4)),
    ("form", "C: the form from the name", MASK, plays(third, "form")), ("lock once", "C: one lock", MASK, plays(locks_on_a_line, "")), ("dg of the record", "C: the lock reads the digest from the record", MASK, plays(own_view, "copy")),
    ("psi range, a on integers", "C: values under M, and test (a) on the integers shown", MASK, plays(third, "range") + plays(third, "range", 6)),
    ("V digest", "C: the digest of the stored value", MASK, plays(third, "fit")), ("test a", "C: test (a)", MASK, plays(third, "a")), ("test b", "C: test (b)", MASK, plays(third, "b") + plays(third, "b", 6)),
    ("test c", "C: test (c)", MASK, plays(third, "c") + plays(third, "c", 6)), ("response term", "C: the term on the response", MASK, plays(third, "false")), 
    ("digest term", "C: the term on the digest", MASK, plays(own_view, "own") + plays(unwritten, 4) + plays(unwritten, 6) + plays(unwritten, 7)),
    ("request term", "C: the term on the request", SIG, two(split, "") + two(split, "", 6) + two(split, "", 7)), ("rq of the record", "C: rq from the record", SIG, two(split, "copy")),
    ("message in rq", "C: rq reads M' and not mu", SIG, two(split, "")),
    ("verify, hint bound", "C: the coordinator verifies, and packs no list of more than 55 hints", "a false signature with a cut list leaves", plays(unverified)),
    ("test a", "D: test (a) before the first lock", "the stored value opens beside a refused response", plays(third, "a", 6)),
    ("psi written once", "D: the response is written once", MASK, plays(third, "rewrite", 6)), ("psi of the record", "D: step 4 reads it from the record", MASK, plays(third, "psi", 6)),
    ("key digest", "D: the digest in step 4", MASK, plays(third, "fit", 6)), ("dgV of the record", "D: this digest from the record", MASK, plays(third, "digest", 6)),
    ("key in dgV", "D: the key under the digest in step 4", MASK, plays(third, "key", 6)), ("ctV in dgV", "D: the stored value under it", MASK, plays(third, "fit", 6)),
    ("both keys", "D: both keys in the stream of the mask", MASK, plays(own_view, "own", 6)),
    ("dealer slots, name form", "filter: both tests of the number of slots", "responses show signs of shifts", plays(no_slots)),
    ("D2 from 8", "filter: second values from 8 on", "the filter refuses an attempt that passes", plays(wrapped, 7)),
    ("c in the filter", "filter: c from the record", TAB, plays(false_shifts, "c", True) + plays(false_shifts, "c")), ("bit of the name", "filter: the bit from the name", TAB, plays(false_shifts, "bit")),
    ("own F", "filter: F from the stored vector", TAB, plays(false_shifts, "F")), ("slots", "filter: each slot once", TAB, plays(false_shifts, "split", True)),
    ("slots", "filter: no slot left out", "a failing slot is left out of the sum", plays(false_shifts, "short", True)),
    ("v range", "filter: values under 397", TAB, plays(false_shifts, "range", True)), ("filter term", "filter: the term of the filter", TAB, plays(false_shifts, "lower", True) + plays(false_shifts, "lower")),
    ("F2 once", "filter: one answer in F2", "a shift shows up to two values", plays(scanned)), ("F2 once", "filter: the same on many attempts", KEY, plays(scanned_key))]
IDLE = [("one record", "one record alone", one(planted)), ("own list", "the party's test of the list alone", two(listed, "few")),
        ("dealer slots", "the dealer's number of slots alone", plays(no_slots)), ("name form", "the party's test of the form alone", plays(no_slots)),
        ("bit unset", "the refusal to load where the dealer holds the key", one(loads_held)), ("digest length", "the length of a digest", plays(own_view, "long")),
        ("share first", "the share of step 1 before c", plays(own_view, "early")), ("c once", "one challenge alone", plays(own_view, "twice")), ("close", "a failed test closes the attempt", plays(third, "retry")),
        ("list members", "the dealer's test of members alone", one(listed, "outside")), ("drop erases what was taken", "the erasure of seed, digest and t at a drop alone", plays(false_load, "drop")),
        ("records end", "the end of records alone", plays(locks_on_a_line, "restart")), ("psi range", "values under M alone", plays(third, "range") + plays(third, "range", 6)),
        ("a on integers", "test (a) on the integers alone", plays(third, "range") + plays(third, "range", 6)),
        ("low form", "the refusal of the low part alone", plays(mixed, 4) + plays(mixed, 7)), ("filter form", "the refusal of F1 and F2 with no filter", plays(no_filter)),
        ("F1 once", "one answer in F1", plays(again_f1)), ("F1 first", "F1 before F2", plays(false_shifts, "early", True)),
        ("verify", "the coordinator's verification alone", plays(unverified)), ("hint bound", "its bound on hints alone", plays(unverified))]
THREE, MANY = [(1, 2, 3), (5, 2, 4), (4, 5, 1)], [tuple(range(25, 8, -1))]
HONEST = [honest(form, holds, 5, THREE, 6) for form in (4, 6, 7) for holds in (False, True)] + [honest(7, J == 24, 3, [(3, 1)], 3, J) for J in (21, 24, 32)]
HONEST += [honest(4, False, 25, MANY, 3), honest(6, False, 25, MANY, 3), honest(7, True, 25, MANY, 3), zeros]

if __name__ == "__main__":
    pick = lambda rows: [x for x in rows if len(sys.argv) < 2 or sys.argv[1] in x[0]]
    controls(check, [(r, text + "; without it " + what, p) for r, text, what, p in pick(TABLE)], pick(IDLE), HONEST, Wire)
    check("signatures in honest runs that OpenSSL accepts and that are passes of the stock loop: %d of %d" % (sum(SIGNED), len(SIGNED)), all(SIGNED))
    won, same = ([bool(p(Wire(i))) for how in ("D", "dg", "psi", "v") for i in range(5) for p in two(apart, how, x)] for x in (False, True))
    check("two honest parties on different vectors, digests, responses or shifts: %d of %d gave the true sum (control, one true value: %d)" % (sum(won), len(won), sum(same)), not any(won) and all(same))
    for how, text in (("D", "the vector of loading"), ("z", "one signature")):
        won, other = ([bool(p(Wire(i))) for i, p in enumerate(plays(dealer_sees, how, x))] for x in (True, False))
        check("outside the model, the dealer sees %s: the key shows in %d of %d (control, beside the values of another set or attempt: %d)" % (text, sum(won), len(won), sum(other)), all(won) and not any(other))
    for n, read, off in READ:
        print("F2 answered again: the key after %d attempts, from %d readings, of which %d do not fit it" % (n, read, off))
    print("rows with plays: %d, with %d plays on %d rules or pairs of rules; rows with no play found: %d" % (len(TABLE), sum(len(x[3]) for x in TABLE), len({x[0] for x in TABLE}), len(IDLE)))
    sys.exit(1 if bad else 0)
