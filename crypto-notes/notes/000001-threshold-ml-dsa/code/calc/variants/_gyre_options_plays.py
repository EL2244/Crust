"""Plays on Table A for gyre_options_inputs.py: faults, zeros, hedges, counters and the two variants."""
from _gyre_options_run import *

WIDE = n1 + n2
def seconds(b): return [k for k, x in enumerate(b.opens) if x[0] == "second" and len(x[1]) > b.f]
def nonzero(x): return x if x is not None and x.any() else None
def joined(pts): return None if any(x is None for x in pts.values()) else at0(pts)


def leak(b, l, at=0, part="psi"):
    """The share that member l used, from a vector under a challenge that is 1 too large."""
    x = b.off(l, seconds(b)[0]) if seconds(b) else None
    if x is None: return None
    x = x[at * WIDE:at * WIDE + WIDE]
    return nonzero(x[:n1]) if part == "psi" else solve(matrix(b.t["key"][0]), (x[n1:] + b.t["key"][1]) % p)


def wrong_c(n, fault="c", W=1, told=None):
    g = Game(n, ("c",))
    k = g.make()
    g.H[1].fault, t = fault, g.task("sign", B=2, W=W, **k)
    b = Run(g, t if told is None else dict(t, rec=dict(t["rec"], form=told))).start()
    b.drive(), g.allow(k, b"m"), b.sign(b"m", allow=False)
    return same(joined({1: leak(b, 1, W - 1), **g.stolen()}), g.truth())


def wrong_matrix(n, fault="A"):
    g = Game(n, ("matrix",))
    c = g.keys()
    g.H[1].fault = fault
    g.make(c)
    b = g.runs[-1]
    g.H[1].disk["at"][1]["share"] = None
    return same(joined({1: nonzero(b.off(1)) if seconds(b) else None, **g.stolen()}), g.truth())


def adding(n, how="psi"):
    """One corrupt party of seven at f = 2, and one fault in each of two batches."""
    g = Game(n, ("zero",), (7, 5, 2), (7,))
    pts = dict(g.stolen(g.make()))
    for l in (1, 2):
        g.H[l].fault = "c"
        b = g.signing()
        b.sign(b"m%d" % l)
        g.H[l].fault, pts[l] = None, leak(b, l, part=how)
        if how == "sums" and pts[l] is not None:
            pts[l] = leak(b, l)
            at = {i: {0: 0, **h[0][2]} for i, h in b.dealt.items()}
            zero = {i: np.array([int(mul(lag(tuple(x), (l,)), np.array(list(x.values())))[0]) * pow(gamma(b.sid, i, b.dealt[i][0][0]), -1, p) % p, 0]) for i, x in at.items()}
            pts[l] = (pts[l] - extract(b.P, zero, 2)[:n1]) % p
        if how == "steps": pts[l] = leak(b, l)
    x, s = joined(pts), g.truth()
    return x is not None and (same(x[1:] - x[0], s[1:] - s[0]) if how == "steps" else same(x, s))


def zero_streams(n):
    """The points for zeros at the corrupt member fix the stream of an honest one."""
    g = Game(n, ("zero",))
    b = Run(g, g.task("sign", B=2, W=1, **g.make())).start((1, 2, 4))
    x, rows = b.x[4], {}
    for i, l in ((1, 2), (2, 3)):
        a, z = x.flows(x.got[i], i, 4)
        parcel = b.dealt[i][2][4]
        rows[i] = at0({4: ((a + parcel[3]) % p)[:len(z)], l: (z + parcel[4]) % p * l % p * pow(4, -1, p) % p})
    rows[4] = at0({l: x.flows(x.k[l], 4, l)[0][:len(z)] for l in x.shape(4)[1]})
    got = extract(b.P, {i: np.r_[y, 0] for i, y in rows.items()}, 1)
    return same(got, at0({j: b.x[j].tape[:len(got)] for j in (1, 2)}))


def zero_items(n):
    """The points for zeros at the corrupt member fix them all, and an item then shows the stream under it."""
    g = Game(n, ("zero",))
    b = Run(g, g.task("sign", B=2, W=1, **g.make())).start()
    x, rows = b.x[4], {}
    for i, l in ((1, 3), (2, 1), (3, 2)):
        a, z = x.flows(x.got[i], i, 4)
        mine, other = b.dealt[i][2][4], b.dealt[i][2][l]
        rows[i] = at0({4: ((a + mine[3]) % p)[:len(z)], l: ((z + mine[4]) % p * l % p * pow(4, -1, p) - other[4] + other[3][:len(z)]) % p})
    rows[4] = at0({l: x.flows(x.k[l], 4, l)[0][:len(z)] for l in x.shape(4)[1]})
    got = extract(b.P, {i: np.r_[y, 0] for i, y in rows.items()}, 1)
    return same(got, at0({j: b.x[j].tape[:len(got)] for j in (1, 2)}))


def shifted(n):
    """A corrupt dealer moves the sum at 0. The play wins if a mask opens where the true response fails the test."""
    g = Game(n, ("zero",))
    k = g.make()
    for i in range(8):
        b = Run(g, g.task("sign", B=3, W=1, **k))
        b.x[4].shift = 12345
        b.start().drive()
        out = b.sign(b"m%d" % i)
        if any(x[0] == "mask" for j, x in out.items() if j != 4):
            c, moved = expand(k["key"], b"m%d" % i, b.value(-2)[0]), at0({j: b.x[j].zeta for j in (1, 2)})
            if not passes((b.value()[:n1] - c * moved) % p): return True
    return False


def stored_sum(n):
    g = Game(n, ("zero",), bad=())
    g.make(), g.signing(M=(1, 2, 3))
    b = g.signing(M=(1, 2, 4))
    b.sign(b"m")
    return b.opens[-1][2] is None


def fewer_dealers(n): g = Game(n, ("zero",), bad=()); g.make(); return not g.signing(P=(1, 2, 3)).locked
def plain_zero(n): g = Game(n, ("zero",), bad=()); g.make(); return any(x[0] == "complaint" for x in g.signing().locked.values())


def rebuilt(g, h, r, secret, draws):
    """The master seed and link seed of host h under record r, from a secret and the draws that were seen."""
    n, j = g.n, g.on[r["label"]].index(h) + 1
    for x in draws:
        master = flow(64, "master", n.part("secret in master", secret), n.part("label in master", r["label"]), x)
        if flow(32, "sig", master[:32]) == r["vk"][j - 1]:
            links = [flow(64, "link-seed", master[32:], r["vk"][j - 1], n.purpose(r), y) for who, use, y in n.seen if (who, use) == (h, "link")]
            return master, links[0] if links else None
    return None, None


def seen(g, h): return [x for who, use, x in g.n.seen if (who, use) == (h, "master")]


def open_source(n, torn=False):
    g = Game(n, ("hedge",), source="open")
    g.H[1].disk["whole"] = not torn
    c = g.keys()
    if not c: return False
    g.make(c)
    link = rebuilt(g, 1, c, ZERO, seen(g, 1))[1]
    return bool(link) and same(at0({1: g.runs[-1].shadow(1, link).key[:n1], **g.stolen()}), g.truth())


def hedge_left(n):
    """A host that took the hedge names a second label, whose form lists no option."""
    g = Game(n, ("hedge",), source="open")
    g.make()
    c = g.keys(form=())
    k, x = g.make(c), seen(g, 1)[-1]
    y = [y for who, use, y in n.seen if (who, use) == (1, "link")][-1]
    link = flow(64, "link-seed", x[32:], c["vk"][0], n.purpose(c), y)
    return flow(32, "sig", x[:32]) == c["vk"][0] and same(at0({1: g.runs[-1].shadow(1, link).key[:n1], **g.stolen(k)}), g.truth(k))


def late_secret(n):
    g = Game(n, ("hedge",), bad=(), source="open")
    k = g.make()
    b, new = g.runs[-1], g.move(k, (8, 9, 10, 11)).k
    links = {h: rebuilt(g, h, k["rec"], g.H[h].read()["secret"], seen(g, h))[1] for h in (1, 2)}
    return all(links.values()) and same(at0({h: b.shadow(h, x).key[:n1] for h, x in links.items()}), g.truth(new))


def late_bytes(n):
    g = Game(n, ("hedge",), bad=())
    k = g.make()
    g.move(k, (8, 9, 10, 11))
    disk = g.H[1].read()
    master = rebuilt(g, 1, k["rec"], disk["secret"], disk["left"])[0]
    return not disk["at"][1]["master"] and bool(master) and n.valid(k["rec"]["vk"][0], n.sign(master[:32], "hello"), "hello")


def two_reads(n):
    """Host 1 is read before it draws a master seed, when it holds none, and again after this seed is erased."""
    g = Game(n, ("hedge",), bad=())
    k = g.move(g.make(), (8, 9, 10, 11)).k
    first = g.H[1].read()
    if any(e["master"] for e in first["at"].values()): return False
    k = g.move(k, (1, 2, 3, 4)).k
    g.move(k, (12, 13, 14, 15))
    disk = g.H[1].read()
    master = rebuilt(g, 1, k["rec"], first["secret"], disk["left"])[0]
    return not any(e["master"] for e in disk["at"].values()) and bool(master) and n.valid(k["rec"]["vk"][0], n.sign(master[:32], "hello"), "hello")


def stuck(n): g = Game(n, ("hedge",), bad=(), source="stuck"); return g.keys()["vk"][0] == g.keys()["vk"][0]


def twice(n, torn=False, moved=False):
    """Host 1 starts again between two messages, and its draws repeat. If moved, the key has moved on the same hosts to a record with no option."""
    g = Game(n, ("counter",))
    g.H[1].source = "again"
    k = g.make()
    if moved: k = g.k = g.move(k, (1, 2, 3, 4), form=()).k
    b = g.signing(B=1)
    past, kept = list(b.log[1]), b.x[4].twin()
    b.sign(b"one", (1, 2, 4))
    g.H[1].start()
    g.H[1].disk["counted"] = not torn
    for _ in range(12):
        x = g.H[1].join(t=b.t)
        if x and x[0] == b.hellos[1][0]:
            b.x[1], b.x[4] = g.H[1].mem[x[0][0]], kept
            [b.call(1, name, **m) for name, m in past]
            b.sign(b"two", (1, 3, 4))
    return same(two(b, b, b"one", b"two"), g.truth())


def two(a, b, one, other):
    """The key from two responses on one nonce: the first of batch a and the last of batch b."""
    if not (seconds(a) and seconds(b)) or a is b and len(seconds(a)) < 2: return None
    i, j = seconds(a)[0], seconds(b)[-1 if a is b else 0]
    c, d = expand(a.t["key"], one, a.value(i - 1)[0]), expand(b.t["key"], other, b.value(j - 1)[0])
    return (a.value(i)[:n1] - b.value(j)[:n1]) * pow(c - d, -1, p) % p if c != d else None


def signed_again(n, form, how):
    """Three identity keys of the old committee are read, and no other secret. They sign recorded gifts on another task for a late newcomer."""
    g = Game(n, (form,), bad=())
    k = g.make()
    b = g.move(k, (8, 9, 10, 11), skip=(4,), erase=False, **(dict(form=()) if how == "old" else {}))
    t = dict(b.t, setting="wide") if form == "setting" else dict(b.t, key=(k["key"][0], (1,) * n2))
    if how in ("records", "old"): t.update({x: dict(t[x], setting="wide") for x in (("rec", "new") if how == "records" else ("rec",))})      # old: the next record has no option
    gifts = {i: (x[0], n.sign(g.H[i].disk["at"][1]["master"][:32], "given", n.task(t), b.sid, b.V, x[0]), x[2]) for i, x in b.to(4).items() if i < 4}
    g.H[11].word(kind="take", t=t)
    g.H[11].take(t=t, sid=b.sid, V=b.V, gifts=gifts, **(dict(tid=n.task(b.t)) if how == "told" else {}))
    held = g.H[11].disk["at"][2]["share"]
    return bool(held) and (held["setting"], held["key"]) != (b.t["setting"], k["key"]) and same(at0({4: held["s"], 1: g.shares(b.k)[1]}), g.truth(k))
