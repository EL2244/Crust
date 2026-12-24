"""Plays on Table B for gyre_options_inputs.py: the import of a stock key. Plays use linear algebra only, since a search over keys would win from t alone at this size."""
from _gyre_options_plays import *

def setup(n, bad=(4,), beside=None, corrupt=False, size=(4, 3, 1), **more):
    g = Game(n, (), size, bad)
    h = Holder(n, "holder", corrupt, beside and g.H[beside])
    g.s = h.disk["stock"]["s"].copy()
    return g, h, g.importing(h, **more)


def unmasked(d, r): return None if r is None else (small((d + r - 2 * d * r) % p) - 4) % p
def certs(b): return [(j, x[1], x[3]) for j, x in b.certs.items()]


def group_signs(g, h, t, M=None):
    """The group signs the holder's message. The stand-in for the stock verifier accepts if a mask opened and the shared key fits t."""
    fresh = h.challenge(label=t["rec"]["label"])
    [x.approve_test(r=t["rec"], name=g.k["name"], fresh=fresh, frm=h.name) for x in g.hosts(t["rec"]).values()]
    msg = g.n.trial(fresh)
    out = g.signing(M=M, B=12).sign(msg, allow=False)
    rest = (np.array(g.k["key"][1]) - mul(matrix(g.k["key"][0]), g.truth()) + 4) % p
    return dict(msg=msg, signed=H("stock", public(*g.k["key"]), msg) if any(x[0] == "mask" for x in out.values()) and (rest <= 8).all() else None)


def whole(g, h, t):
    b = g.given(t)
    return b if b.finish(h) and h.finish(t=t, certs=certs(b), **group_signs(g, h, t)) else None


def gifts_under(g, b, link):
    """The random bits, from recorded gifts and a seed."""
    n = g.n
    vec = {i: (enc - n.stream(n.decaps(H("kem", link), ct), ct, b.sid, b.V_gift, i, 0, None, BITS)) % p for i, (_, _, (ct, enc)) in b.gifts.items()}
    return at0(dict(list(vec.items())[:b.f + 1]))


def given(g, t, M=None): b = g.given(t, M); b.V_gift = b.V; return b


def flipped(n, beside=None):
    """All bits of s2 are flipped, so A s1 - s2 opens."""
    g, h, t = setup(n, beside=beside)
    if not t: return False
    b = given(g, t)
    d = h.mask(t=t, sid=b.sid, V=b.V, gifts=b.gifts)[0]
    d[4 * n1:] = 1 - d[4 * n1:]
    b.take(d, n.sign(g.H[4].disk["at"][1]["master"][:32], *n.masked(d, b.sid, b.V, t["key"])))
    return bool(seconds(b)) and same(solve(matrix(t["key"][0]), (b.value() + t["key"][1]) * pow(2, -1, p) % p), g.s[:n1])


def early(n):
    """The coordinator asks for the gifts before the check, or else after the lock, takes d from the holder and asks for a disclosure. The shown seeds give the random bits."""
    g, h, t = setup(n)
    b = Run(g, t).start()
    squares, b.last = b.sum(b.last), b.step(b.last)
    gifts = lambda got: {j: (x[1], x[2], x[3][0]) for j, x in got.items() if x[0] == "gift"}
    d = h.mask(t=t, sid=b.sid, V=b.V, gifts=gifts(b.each("early")))
    d = d or h.mask(t=t, sid=b.sid, gifts=gifts(b.drive()), V=b.V)
    shown, x = {j: y[1] for j, y in b.spoil().items()}, b.x[4]
    if shown.keys() != set(b.P): return False
    rows = {i: at0({l: x.flows(H("dealt-key", shown[i], b.sid, i, l), i, l)[0] for l in x.shape(i)[1]}) for i in b.P}
    a = extract(b.P, rows, b.f)[2 * claims(t) + 2:need(t)]
    r = np.array([(1 + int(y) * pow(root(z), -1, p)) * ((p + 1) // 2) % p for y, z in zip(a, squares) if z][:BITS])
    return bool(d) and same(unmasked(d[0], r), g.s)


def replayed(n):
    g, h, t = setup(n)
    A = np.c_[matrix(t["key"][0]), np.eye(n2, dtype=np.int64)]
    M, off = np.kron(A, WEIGHTS) % p, 4 * A.sum(1)
    rows, rhs, first = list(M), list((np.array(t["key"][1]) + off) % p), None
    for _ in range(13):
        b = given(g, t)
        d = h.mask(t=t, sid=b.sid, V=b.V, gifts=b.gifts)
        if first and (b.take(*first), seconds(b))[1]:
            delta = d[0] ^ first[0]
            rows, rhs = rows + list(M * (1 - 2 * delta) % p), rhs + list((b.value() + off - mul(M, delta)) % p)
        first = first or d
    bits = solve(rows, rhs) if len(rows) >= BITS else None
    return bits is not None and same(small(bits) - 4, g.s)


def strangers(n):
    """A record of the coordinator's keys, whose gifts give the bits 0."""
    g, h, t = setup(n, bad=())
    keys, ek = [n.pair("sig") for _ in range(4)], t["holder"][1]
    t = dict(t, rec=dict(t["rec"], vk=[v for _, v in keys]))
    gifts = {}
    for i, (sk, _) in enumerate(keys, 1):
        ct, K = n.encaps(ek, n.rng.bytes(32))
        enc = n.stream(K, ct, b"sid", b"V", i, 0, None, BITS)
        gifts[i] = {0: H(ct, enc)}, n.sign(sk, "given", n.task(t), b"sid", b"V", {0: H(ct, enc)}), (ct, enc)
    d = h.mask(t=t, sid=b"sid", V=b"V", gifts=gifts)
    return bool(d) and same(unmasked(d[0], np.zeros(BITS, np.int64)), g.s)


def used_up(n): g, h, t = setup(n, bad=(), first=n.pair("sig")[1]); return not whole(g, h, t)


def other_kem(n):
    """The members' task holds a KEM key of the coordinator, which so learns the bits and hands the gifts on."""
    g, h, t = setup(n)
    seed = n.rng.bytes(64)
    u = g.task("import", t["rec"], key=t["key"], holder=(t["holder"][0], n.keys("kem", H("kem", seed)), b"none"))
    h.word(kind="hold", t=u)
    b = given(g, u) if Run(g, u).x.keys() > {4} else None
    d = b and h.mask(t=u, sid=b.sid, V=b.V, gifts=b.gifts)
    return bool(d) and same(unmasked(d[0], gifts_under(g, b, seed)), g.s)


def planted(n, how):
    """A false holder, which lacks the key of the noted public key. The play wins if honest members store another key and sign."""
    g, true, h = Game(n), Holder(n, "owner"), Holder(n, "holder", True)
    x, y = true.disk["stock"], h.disk["stock"]
    if how == "t": y.update(rho=x["rho"], t=tuple(map(int, (mul(matrix(x["rho"]), y["s"][:n1] % p) + y["s"][n1:]) % p)))
    if how in ("wide", "small"): y.update(rho=x["rho"], t=x["t"])
    t = g.importing(h, pk=public(*true.key()))
    if not t: return False
    b = given(g, t)
    if len(b.gifts) < 3: return False
    d, sig = h.mask(t=t, sid=b.sid, V=b.V, gifts=b.gifts)
    if how == "wide":
        bits, r = np.zeros((WIDE, 4), np.int64), gifts_under(g, b, h.disk["at"][1]["link"])
        bits[:n1, 2], bits[n1:, 0] = 1, (np.array(x["t"]) + 4) % p
        d = np.where(r == 0, bits.reshape(-1), 1 - bits.reshape(-1)) % p
        sig = h.sign(h.disk["at"][1], *n.masked(d, b.sid, b.V, t["key"]))
    return bool(b.take(d, sig)) and len(b.certs) == 4 and not same(g.truth(), x["s"][:n1])


def late(n, how):
    """Reads the holder's disk after it has erased, after its stop ("stop"), or after a second import with the first stopped ("stopped") or not ("left open"). "member" reads a member's disk, and "points" the points that two members keep after a move."""
    g, h, t = setup(n, bad=(), beside=1 if how == "member" else None)
    if not t: return False
    if how in ("stop", "stopped", "left open"):
        b = given(g, t)
        b.d = h.mask(t=t, sid=b.sid, V=b.V, gifts=b.gifts)
        how != "left open" and h.stop(label=1)
        done = how == "stop" or whole(g, h, g.importing(h, on=(8, 9, 10, 11)))
    else:
        b = given(g, t)
        done = b.finish(h) and h.finish(t=t, certs=certs(b), **group_signs(g, h, t))
    if how == "points":
        g.move(g.k, (8, 9, 10, 11))
        pts = dict(x for j in (1, 2) for x in g.H[j].read()["left"])
        return len(pts) == 2 and same(unmasked(b.d[0], at0(pts)), g.s)
    disk = (g.H[1] if how == "member" else h).read()
    found = disk["left"] + [e["link"] for e in disk["at"].values() if e["link"]]
    return bool(done) and any(same(unmasked(b.d[0], x if isinstance(x, np.ndarray) else gifts_under(g, b, x)), g.s) for x in found)


def faulty(n):
    g, h, t = setup(n)
    g.H[1].fault = "A"
    b = given(g, t)
    return len(b.gifts) > 2 and bool(b.finish(h)) and same(joined({1: nonzero(b.off(1)), 4: b.x[4].key[:n1]}), g.s[:n1])


def verdicts(n):
    """One honest gift and one moved gift. The holder's verdict shows a random bit."""
    g, h, t = setup(n)
    b = given(g, t)
    r, (_, _, (ct, enc)), step_ = [], b.gifts[4], pow(int(lag((1, 4), (0,))[0][1]), -1, p)
    for k in range(BITS):
        moved = enc.copy()
        moved[k] = (moved[k] + step_) % p
        sums = {0: H(ct, moved)}
        r.append(not h.mask(t=t, sid=b.sid, V=b.V, gifts={1: b.gifts[1], 4: (sums, g.H[4].sign(g.H[4].disk["at"][1], "given", n.task(t), b.sid, b.V, sums), (ct, moved))}))
    return same(unmasked(h.mask(t=t, sid=b.sid, V=b.V, gifts=b.gifts)[0], np.array(r, np.int64)), g.s)


def writings(n):
    """The holder is asked again after each start. Two writings of a coefficient show its parity."""
    g, h, t = setup(n)
    b, ds = given(g, t), []
    for _ in range(6):
        ds.append(h.mask(t=t, sid=b.sid, V=b.V, gifts=b.gifts)[0].reshape(-1, 4))
        h.start()
    odd = {k: int(x[k][1] == ds[0][k][1]) for x in ds for k in range(WIDE) if x[k][3] != ds[0][k][3]}
    return len(odd) > 2 and all(g.s[k] % 2 == v for k, v in odd.items())


def other_matrix(n):
    g, h, t = setup(n)
    b = given(g, t)
    b.finish(h, rho=b"other")
    return bool(seconds(b)) and not same(b.value(), t["key"][1]) and same(solve((matrix(b"other") - matrix(t["key"][0])) % p, (b.value() - t["key"][1]) % p), g.s[:n1])


def two_writings(n):
    """At 4 of 5, a corrupt holder signs two writings of its key, and corrupt member 5 runs on both sides. The play wins if the four honest members store one name and no three of their points lie on one line."""
    g, h, t = setup(n, bad=(5,), corrupt=True, size=(5, 4, 1))
    b = given(g, t)
    r, v = gifts_under(g, b, h.disk["at"][1]["link"]), g.s + 4

    def write(top):
        bits = np.stack([(v - top) & 1, (v - top) >> 1 & 1, (v - top) >> 2, top], 1).reshape(-1)
        d = (bits + r - 2 * bits * r) % p
        return dict(d=d, sig=h.sign(h.disk["at"][1], *n.masked(d, b.sid, b.V, t["key"])))
    top = (v == 8).astype(int)
    other = top.copy()
    other[[k for k in range(n1) if 1 <= v[k] <= 7][0]] = 1
    sides = [(write(top), {1: b.x[1], 2: b.x[2], 5: b.x[5]}), (write(other), {3: b.x[3], 4: b.x[4], 5: b.x[5].twin()})]
    got = [{j: x.masked(**m) for j, x in on.items()} for m, on in sides]
    if got[0][1][0] == "tags":
        got = [{j: x.echoed(tags={i: y[1][j] for i, y in {**got[1 - k], **got[k]}.items() if i != j}) for j, x in on.items()} for k, (_, on) in enumerate(sides)]
    names = set()
    for (_, on), y in zip(sides, got):
        if not all(y.values()): return False
        for j in set(on) - {5}:
            i = (set(on) - {5, j}).pop()
            c = on[j].opened(vectors={i: y[i][1]}, tags={l: z[2][j] for l, z in y.items() if l != j})
            names.add(c and c[1])
    return len(names) == 1 and None not in names and decode({j: g.H[j].disk["at"][1]["share"]["s"] for j in (1, 2, 3, 4)}, 1) is None


def lost(n, how):
    """The holder erases, the corrupt member falls silent, and no name has T honest holders."""
    g, h, t = setup(n, size=(5, 5, 2) if how == "all" else (4, 3, 1))
    more = {}
    if how == "names":
        a, b = given(g, t), given(g, t)
        last = [x.drive(x.each("masked", **dict(zip(("d", "sig"), h.mask(t=t, sid=x.sid, V=x.V, gifts=x.gifts)))), "second") for x in (a, b)]
        g.held(b, b.step(last[1], (3,)))
        g.held(a, a.step(last[0], (1, 2, 4)))
        got, M = certs(a) + certs(b), (1, 2, 4)
    else:
        M = (1, 2, 3, 4, 5) if how == "all" else (1, 2, 4)
        a = given(g, t, M)
        a.finish(h)
        got = certs(a) + certs(a)[-1:] * (how == "again")
        if how == "keys":
            sk, vk = n.pair("sig")
            got, more = got + [(3, g.k["name"], n.sign(sk, "certificate", n.task(t), public(*t["key"]), g.k["name"]))], dict(keys=[vk if j == 2 else v for j, v in enumerate(t["rec"]["vk"])])
    signed = group_signs(g, h, t, M)
    h.finish(t=t, certs=got, **signed, **more)
    names = [x.disk["at"][1]["share"]["name"] for x in g.hosts(t["rec"]).values() if x.disk["at"][1]["share"] and not x.corrupt]
    return not h.disk["stock"] and max(map(names.count, names)) < t["rec"]["T"]


def unsigned(n, old=False):
    """Two of four members lose their stores once they have signed for the name. If old, a committee of an earlier import signed the holder's message and then lost its stores. The play wins if the holder erases and no name has T holders."""
    g, h, t = setup(n, bad=())
    b = given(g, t)
    b.finish(h)
    if old:
        signed = group_signs(g, h, t)
        for x in g.hosts(t["rec"]).values(): x.disk["at"][1]["share"] = None
        t = g.importing(h, on=(8, 9, 10, 11))
        b = given(g, t)
        b.finish(h)
    for j in (1, 2): g.hosts(t["rec"])[j].disk["at"][t["rec"]["label"]]["share"] = None
    now = group_signs(g, h, t)
    h.finish(t=t, certs=certs(b), **(signed if old else now))
    return not h.disk["stock"] and len(g.shares(g.k)) < t["rec"]["T"]


def believed(n):
    g, h, t = setup(n, corrupt=True)
    b = given(g, t)
    b.finish(h)
    return Verifier(n, t["rec"]).trust(t=t, pk=public(*t["key"]), name=g.k["name"], certs={j: x for j, _, x in certs(b)})


def late_identity(n, how):
    """d is held back. After the holder's stop or erasure its disk is read, and an identity key there signs flipped bits for members that still wait."""
    g, h, t = setup(n, bad=())
    b = given(g, t)
    d = h.mask(t=t, sid=b.sid, V=b.V, gifts=b.gifts)[0]
    if how == "stop": h.stop(label=1)
    elif not whole(g, h, g.importing(h, on=(8, 9, 10, 11))): return False
    d[4 * n1:] = 1 - d[4 * n1:]
    disk = h.read()
    for x in disk["left"] + [e["master"] for e in disk["at"].values() if e["master"]]:
        if flow(32, "sig", x[:32]) == t["holder"][0]:
            b.take(d, n.sign(x[:32], *n.masked(d, b.sid, b.V, t["key"])))
            return bool(seconds(b)) and same(solve(matrix(t["key"][0]), (b.value() + t["key"][1]) * pow(2, -1, p) % p), g.s[:n1])
    return False


def chosen(n):
    """The coordinator names the 32 bytes. The play wins if a mask opens on a message of the application that no caller approved."""
    g, h, t = setup(n)
    given(g, t).finish(h)
    text = b"pay the coordinator".ljust(32)
    [x.approve_test(r=t["rec"], name=g.k["name"], fresh=text, frm="coordinator") for x in g.hosts(t["rec"]).values()]
    return any(x[0] == "mask" for j, x in g.signing(B=12).sign(b"application " + text, allow=False).items() if j != 4)


def hole(n):
    """A fault of the holder's store sets s1 to zero."""
    g, h, t = setup(n)
    h.disk["stock"]["s"][:n1] = 0
    b = given(g, t)
    b.finish(h)
    return bool(seconds(b)) and g.s[:n1].any() and same(solve(matrix(t["key"][0]), (np.array(t["key"][1]) - b.value()) % p), g.s[:n1])


def settings(n, how):
    """Two imports of one key. The play wins if honest members store it under two settings."""
    g, h, t = setup(n, bad=())
    given(g, t).finish(h)
    u = g.importing(h, on=(8, 9, 10, 11), **{how: "wide"})
    return bool(u) and bool(given(g, u).finish(h)) and {g.H[j].disk["at"][x]["share"]["setting"] for j, x in ((1, 1), (8, 2))} == {"short", "wide"}
