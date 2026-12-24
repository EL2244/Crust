"""Small models for adaptive_graupel_inputs.py: places and reads of hosts (A9, A10), searches (A6, A14), samples on shares (A16), other parameters (B6), pads on the uploads (B7, B8) and the hiding commitment (B9)."""
from math import comb, sqrt

from _adaptive_graupel_gate import *


# ---- A9, A10: one dealt key moves through committees of three at T = 2, on three hosts ----
class Host(Party):
    """It draws the key of each place, deals and stores. Old shares stay while no key file has come.
    Without A9 a host that is set to do so takes the key of its place two committees back, and keeps this key through the erasure between."""

    def __init__(s, w, i, again=False): super().__init__(w, i); s.i, s.again, s.places = i, again, {}
    def reuses(s): return not s.keeps("a key for each place") and s.again

    @step("order")
    def place(s, order):
        old = s.places.get(order - 2)
        drew = not (s.reuses() and old)
        dk, ek = s.net.pair("kem") if drew else (old["dk"], old["ek"])
        s.places[order] = dict(dk=dk, ek=ek, seen=[dk], share=None, drew=drew)
        return ek

    @step("order", "old", "new", "peers")
    def join(s, order, old, new, peers):
        """Step 1 of a resharing, as an old place if order is that of the list old."""
        p, mine = s.places[order], old if order == old[0] else new
        if mine[1][s.i] != p["ek"] or len(set(old[1].values()) | set(new[1].values())) < 6:
            raise Refused("admission")
        coins = {j: s.fresh() for j in peers}
        p["seen"] += list(coins.values())
        p.get("fell") and s.net.tell(*coins.values())
        p["out"] = {j: s.net.encaps(ek, coins[j]) for j, ek in peers.items()}
        return {j: ct for j, (ct, _) in p["out"].items()}

    def pair(s, order, j, ct, rid):
        p, w = s.places[order], s.net
        a, b = w.F(p["out"][j][1], "pair", rid), w.F(w.decaps(p["dk"], ct), "pair", rid)
        w.rule((a, b), xor(a, b))
        return xor(a, b)

    @step("order", "cts", "S", "rid")
    def deal(s, order, cts, S, rid):
        k, at0 = {j: s.pair(order, j, ct, rid) for j, ct in cts.items()}, s.places[order]["share"] * weight(s.i, S)
        slope = s.net.stream(k[1], 1, "point", rid, s.i)[0] - at0
        return {j: at0 + slope * j + s.net.stream(k[j], 1, "pad", rid, s.i)[0] for j in (2, 3)}

    @step("order", "cts", "points", "rid")
    def store(s, order, cts, points, rid):
        k = {j: s.pair(order, j, ct, rid) for j, ct in cts.items()}
        s.places[order]["share"] = sum((s.net.stream(k[j], 1, "point", rid, j)[0] if s.i == 1 else points[j] - s.net.stream(k[j], 1, "pad", rid, j)[0] for j in k), Lin())
        return True

    def erase(s, below): [s.places[o].update(gone=True, kept=o == below - 1 and s.reuses()) for o in s.places if o < below]


class Count(Party):
    """The count of lost keys. It admits a list or a read only while each list that was told holds fewer than two.
    As printed, a key that two places share counts for the place whose copy is read, and is lost if this place drew it. In the strict reading it counts for each place that held it. The two differ only without A9."""

    def __init__(s, w, strict=False): super().__init__(w, "count"); s.strict, s.lists, s.lost = strict, {}, set()

    def over(s, lists, lost, rule):
        wide = s.keeps("a lost key counts in each list")
        bad = any(sum(any(e == ek and (wide or o == at) for at, e in lost) for ek in keys.values()) >= 2 for o, keys in lists.items())
        bad and s.net.refused.append(("count", "over", rule))
        return bad

    def tell(s, order, keys):
        if not s.over(s.lists | {order: keys}, s.lost, "a lost key counts in each list"):
            s.lists[order] = keys
            return True

    def read(s, host):
        shown = [o for o, p in host.places.items() if not p.get("gone")]
        held = shown + [o for o, p in host.places.items() if p.get("kept")]      # an erased place falls too if its kept key shows
        keys = {host.places[o]["dk"] for o in held}
        falls = lambda o, p: (p["dk"] in keys if s.strict else o in held) if s.keeps("a read counts for each place") else o == shown[-1]
        new = {(o, p["ek"]) for o, p in host.places.items() if falls(o, p) and (s.strict or p["drew"])}
        if not s.over(s.lists, s.lost | new, "a read counts for each place" if len(new) > 1 else "a lost key counts in each list"):
            s.lost |= new
            s.net.show(keys)
            for p in (host.places[o] for o in shown):      # the past of the place shows now, and its later coins as they are drawn
                p["fell"] = True
                s.net.show([p["seen"], p["share"]])


def dealt(w, again=(), strict=False):
    hosts, count, ok, r = {i: Host(w, i, i in again) for i in (1, 2, 3)}, Count(w, strict), w.secret(1)[0], w.hidden(1, "slope")
    old = (0, {i: h.place(order=0) for i, h in hosts.items()})
    for i, h in hosts.items():
        h.places[0]["share"] = ok + r * i
    count.tell(*old)
    return hosts, count, ok, old


def reshare(w, olds, news, old, new):
    S, rid = [1, 2], H("rid", new[0], w.rng.bytes(64))
    down = {j: w.show(olds[j].join(order=old[0], old=old, new=new, peers=new[1])) for j in S}
    up = {i: w.show(h.join(order=new[0], old=old, new=new, peers={j: old[1][j] for j in S})) for i, h in news.items()}
    sent = {j: w.show(olds[j].deal(order=old[0], cts={i: up[i][j] for i in news}, S=S, rid=rid)) for j in S}
    [h.store(order=new[0], cts={j: down[j][i] for j in S}, points={j: sent[j].get(i) for j in S}, rid=rid) for i, h in news.items()]


def moves(reads, erase, size, w, again=(1, 2, 3), strict=False):
    """The key moves through size committees. reads maps the number of a committee to a host and to whether it is read before the erasure of older places, and again names the hosts that take keys again without A9.
    Gives True if the key shows, and None if a move fails."""
    hosts, count, ok, old = dealt(w, again, strict)
    for n in range(size):
        if n:
            new = (n, {i: h.place(order=n) for i, h in hosts.items()})
            if not count.tell(*new):
                return None
            reshare(w, hosts, hosts, old, new)
            if sum((hosts[i].places[n]["share"] * weight(i, [1, 3]) for i in (1, 3)), Lin()) != ok:
                return None
            old = new
        who, early = reads.get(n, (None, False))
        early and count.read(hosts[who])
        erase and [h.erase(n) for h in hosts.values()]
        who and not early and count.read(hosts[who])
    return w.fixes() > 0


def schedules(drop, again, strict, reads={}, size=1):
    """Whether the key shows, for each schedule on up to five committees with old places erased: one read or none for each committee, of any host, before or after the erasure.
    A schedule of which the count refuses a read or a list shows no more than one with fewer reads or committees, and is left out."""
    for read in [None] + [(i, early) for i in (1, 2, 3) for early in ((False, True) if size > 1 else (False,))]:
        more, w = reads | ({size - 1: read} if read else {}), Falls(size, drop)
        out = moves(more, True, size, w, again, strict)
        if not w.refused:
            yield out
            yield from schedules(drop, again, strict, more, size + 1) if size < 5 else ()


def copied(w):
    """The target lists the keys of two places of other committees, each of which has fallen there."""
    hosts, count, ok, old = dealt(w)
    news = {3: hosts[3]}
    for i in (1, 2):
        other, news[i] = Host(w, i), Host(w, i)
        count.tell(70 + i, {i: other.place(order=70 + i)}), count.read(other)
        news[i].corrupt, news[i].places[1] = True, dict(other.places[70 + i], seen=[])
    new = (1, {1: news[1].places[1]["ek"], 2: news[2].places[1]["ek"], 3: hosts[3].place(order=1)})
    count.tell(*new) and reshare(w, hosts, news, old, new)
    return w.fixes() > 0


def handed(w):
    """The dealt committee lists at number 3 a copy of the key of an honest place elsewhere, and record 3 goes to a cheater. Then host 1 is read."""
    hosts, count, ok, r = {i: Host(w, i) for i in (1, 2)}, Count(w), w.secret(1)[0], w.hidden(1, "slope")
    keys = {i: h.place(order=0) for i, h in hosts.items()} | {3: Host(w, 3).place(order=70)}
    for i, h in hosts.items():
        h.places[0]["share"] = ok + r * i
    count.tell(0, keys), w.show(ok + r * 3)
    count.lost |= {(0, keys[3])} if count.keeps("a number counts from its handing") else set()
    count.read(hosts[1])
    return w.fixes() > 0


# ---- A6, A14: secrets of 12 bits ----
def search(what, w):
    """A model with no parties. The values toward signer 1 among 17 test pair keys, and the hashes of 16 open sessions, or of 16 partners in one, test values. A search over a sixteenth of all strings, 40 times. It works if it finds one 14 times."""
    hits, named = 0, w.named("input names the pair") if what == "keys" else None
    for _ in range(40):
        secret, views = {j: int(w.rng.integers(4096)) for j in range(2, 18)}, {j: w.rng.bytes(64) for j in range(2, 18)}
        e = (lambda k, j: H("view key", k, (1, j) if named else None, views[2], 1)) if what == "keys" else (lambda k, j: hashed(w, views[j], 1, 2, k) if what == "sessions" else hashed(w, views[2], 1, j, k))
        seen = {e(k, j) for j, k in secret.items()}
        hits += any(e(k, 2) in seen for k in range(256))
    return hits >= 14


# ---- A16: samples on two honest shares at 17 of 25, in a ring of degree 16 modulo a prime of 61 bits ----
QH, DEG = 2**61 - 1, 16
def ring(a, b): return [sum((a[i] * b[(k - i) % DEG] * (1 if i <= k else -1)) for i in range(DEG)) % QH for k in range(DEG)]


def dot(a, b): return sum(x * y for x, y in zip(a, b)) % QH
def turned(a): return [[a[(k - i) % DEG] * (1 if i <= k else -1) % QH for i in range(DEG)] for k in range(DEG)]      # the matrix of the product by a


class Registrar(Party):
    """It shows a half with its whole sample, one vector with its value for each blind, and the list. The map of the list on a share is public.
    In the full design a flagged dispute shows all values on the blinds, and each dispute opens 40 columns of a sample, whose rows have 704 cells."""

    def __init__(s, w, i, share, blinds): super().__init__(w, i); s.i, s.share, s.blinds = i, share, blinds

    def vector(s, kind, dg, sb, n):
        name = (dg, s.i if s.keeps(kind + " names the party") else 0, sb if s.keeps(kind + " reads the own seed") else 0, n)
        return [int.from_bytes(flow(16, kind, name, k), "little") % QH for k in range(DEG)]

    @step("dg", "maps")
    def commit(s, dg, maps):
        sb, err = s.fresh(48), lambda: int(round(s.net.rng.normal(0, 13.2)))
        a, c = s.vector("half", dg, sb, 0), [s.vector("vector", dg, sb, n) for n in range(len(maps))]
        return dict(a=a, sa=[(x + err()) % QH for x in ring(a, s.share)], c=c, g=[(dot(v, s.share) + b + err()) % QH for v, b in zip(c, s.blinds)], ls=[(dot(m, s.share) + b) % QH for m, b in zip(maps, s.blinds)])


def two_samples(kind, w):
    """Parties 1 to 16 are corrupt, and honest 17 and 25 show their values. One rounding for each value gives the errors of 17.
    A half gives DEG equations on the opening key. A vector gives one, and a registration has four, so this move takes four registrations."""
    draw = lambda: [int(w.rng.integers(QH)) for _ in range(DEG)]
    f = [[int(w.rng.integers(-1, 2)) % QH for _ in range(DEG)]] + [draw() for _ in range(16)]
    at = lambda f, x: [sum(c[k] * pow(x, d, QH) for d, c in enumerate(f)) % QH for k in range(DEG)]
    lag = lambda j, x: functools.reduce(lambda u, m: u * (x - m) * pow(j - m, -1, QH) % QH, [m for m in range(17) if m != j], 1)
    rest = lambda x: [sum(lag(j, x) * y[k] for j, y in held.items()) % QH for k in range(DEG)]
    held, rows = {j: at(f, j) for j in range(1, 17)}, []
    ratio = comb(24, 16)      # the weight of the point 0 is 1 at party 17 and this number at party 25
    cut = lambda x: x - QH if x > QH // 2 else x
    while len(rows) < DEG:
        bl, maps, dg = [draw() for _ in range(17)], [draw() for _ in range(4)], w.rng.bytes(64)
        got = {i: Registrar(w, i, at(f, i), at(bl, i)[:4]).commit(dg=dg, maps=maps) for i in (17, 25)}
        on = {i: turned(m["a"]) if kind == "half" else [[(x - y) % QH for x, y in zip(v, u)] for v, u in zip(m["c"], maps)] for i, m in got.items()}
        seen = {i: m["sa"] if kind == "half" else [x - y for x, y in zip(m["g"], m["ls"])] for i, m in got.items()}
        u = {i: [(p - dot(r, rest(i))) % QH for p, r in zip(seen[i], on[i])] for i in got}
        rows += [r + [(q + round(cut((p - ratio * q) % QH) / ratio)) % QH] for r, p, q in zip(on[17], u[25], u[17])]
    for c in range(DEG):
        inv = pow(rows[c][c], -1, QH)
        rows[c] = [x * inv % QH for x in rows[c]]
        rows = [r if n == c else [(x - r[c] * y) % QH for x, y in zip(r, rows[c])] for n, r in enumerate(rows)]
    return [r[-1] for r in rows] == f[0]


# ---- B6: the test in the clear ----
W0, V0 = [36, 28, 26, 27, 38, 17, 35, 26, 26, 21, 19, 17, 19, 17, 16], [14, 7, 4, 7, 10, 16, 22, 24, 26, 31, 27, 32, 32, 40, 137]
W1, V1 = [40, 36, 32, 32, 28, 28, 24, 24, 20, 20, 20, 16, 16, 16, 16], [27, 21, 25, 41, 49, 68, 77, 63, 75, 99, 112, 134, 137, 202, 140]
TUNED, FLAT = dict(v0=V0, v1=V1), dict(v0=[55] * 15, v1=[74] * 15)
def steps(widths, values): h = np.repeat(values, widths); return np.r_[np.zeros(33, np.int64), h, -h]
def variance(row): return steps(W0, row["v0"]).var() + steps(W1, row["v1"]).var()
def remark(row): return all(y * y > variance(row) / variance(TUNED) * x * x / 120 + 9 for x, y in ((86354.6, 7887.62), (14392.4, 1315.04)))


def law(row, k, n):
    p = lambda t: np.fft.rfft(np.bincount(t % n, minlength=n) / 769)
    a = np.fft.irfft((p(steps(W0, row["v0"])) * p(steps(W1, row["v1"])))**k, n)
    x = np.arange(n)
    x = abs(np.where(x > n // 2, x - n, x))
    keep = (x < 11 * sqrt(k * variance(row))) & (a > 1e-30)
    out = np.bincount(x[keep], weights=a[keep])
    return np.nonzero(out > 0)[0].astype(float), out[out > 0]


def slope(row):
    """The slope of the log of the accept rate in theta at the constants of the specification, on average over a normal theta of deviation 0.05. An exact test has slope 1."""
    P4, V = 769**4, variance(row)
    (x1, p1), (x2, p2), cell = law(row, 223, 1 << 18), law(row, 123, 1 << 18), 769**4 / 32
    e2, a, b = 31483 * x2**2, 17365 * 223 * variance(TUNED), 31483 * 123 * variance(TUNED)
    L = 4 * a * b / (a + b)
    c0, c1, s3 = np.r_[0, np.cumsum(p2)], np.r_[0, np.cumsum(p2 * e2)], sqrt(V * (40 + 40 * 300**2 + 40 * 90000**2 + 99 * 385727**2) + (L * 0.05)**2)
    def mass(lo, hi): i, j = np.searchsorted(e2, lo), np.searchsorted(e2, hi); return c0[j] - c0[i], c1[j] - c1[i]
    nodes = np.linspace(-7, 7, 701)
    A = dA = 0.0
    for z, wt in zip(nodes, np.exp(-nodes**2 / 2)):
        for per in range(4):
            o = per * P4 - (17365 * x1**2 + 7661000000 + z * s3 - L * 0.05**2 / 2)
            (a0, a1), (b0, _), (d0, d1) = mass(o + 4 * cell, o + 5 * cell), mass(o + 5 * cell, o + 25 * cell), mass(o + 25 * cell, o + 26 * cell)
            A += wt * p1 @ ((a1 - (o + 4 * cell) * a0) / cell + b0 + ((o + 26 * cell) * d0 - d1) / cell)
            dA += wt * p1 @ (a0 - d0) / cell
    return L * dA / A * V / variance(TUNED)


class Small(Party):
    """A key of 8 values in -1..1, normal nonces of deviation 16, challenges +-X^k, and two squares of eight look-ups each, four in each map. The group is one ideal party."""

    @step("row")
    def load(s, row):
        s.need(a_printed_row=row == TUNED)
        if not remark(row):
            raise Refused("the remark")
        s.row, s.s = row, s.net.rng.permutation([1, -1, 1, -1, 1, 1, 0, 0])
        return True

    @step("count")
    def sign(s, count):
        g, m0, m1 = s.net.rng, steps(W0, s.row["v0"]), steps(W1, s.row["v1"])
        U = lambda: sum(m0[g.integers(769, size=count)] + m1[g.integers(769, size=count)] for _ in range(4))
        c, x = g.integers(16, size=count), g.normal(0, 16, (count, 8))
        v = np.array([np.r_[-s.s[8 - k % 8:], s.s[:8 - k % 8]] * (1 if k < 8 else -1) for k in range(16)])[c]
        e = (U()**2 + U()**2) / (8 * variance(s.row)) - (2 * (x * v).sum(1) + (v * v).sum(1)) / 512 + g.uniform(-0.0865, 0.0865, count)
        ok = (0.66 < e) & (e < 4.29)
        return dict(c=c[ok], z=(x + v)[ok])


def averaged(w):
    """The operator's row has flat maps of the same variance. If it is refused, the printed row serves. The mean of z times the inverse of c, over three million attempts."""
    p = Small(w, "group")
    p.load(row=FLAT) or p.load(row=TUNED)
    total, n = np.zeros(8), 0
    for _ in range(6):
        out = p.sign(count=500000)
        for k in range(16):
            z = out["z"][out["c"] == k].sum(0) * (1 if k < 8 else -1)
            total += np.r_[z[k % 8:], -z[:k % 8]]
        n += len(out["c"])
    mean = total / n
    top = np.sort(abs(mean))[2:].mean()
    return (np.rint(mean / top) == p.s).all()


# ---- B7, B8: three uploaders among four, with 3 and 4 honest or not. Sums over the uploaders are public, so the parts of two honest uploaders are d and -d. ----
class Uploader(Party):
    def __init__(s, w, i, keys, own, T=3, N=4): super().__init__(w, i, i in w.C); s.i, s.keys, s.own, s.T, s.N, s.dg = i, keys, own, T, N, b"sid"

    def zero(s, S, label, round_, count):
        out = [Lin()] * count
        for j in set(S) - {s.i}:
            out = [a + x * (1 if s.i < j else -1) for a, x in zip(out, s.net.stream(s.keys[j], count, label, round_ if s.net.named("pad reads the round") else 0, s.dg if s.net.named("pad reads the digest") else 0))]
        return out

    def padded(s, values, round_, form, S):
        if not (s.keeps("uploads: form from the operator") or s.corrupt) and form == "bare":
            return values
        S = S if S and not s.keeps("uploaders from the committee") else range(1, 1 + (s.T if s.net.named("pad among uploaders") else s.N))
        label = "upload" if s.net.named("label of uploads") else "late"
        pad = s.zero(S, label, round_, len(values)) if s.net.named("one stream") else [s.zero(S, label, round_, 1)[0]] * len(values)
        return [a + b for a, b in zip(values, pad)]

    @step("coin", "form?", "S?")
    def upload(s, coin, form=None, S=None):
        s.dg = H("view", s.dg, coin)
        return s.padded([s.own["a"] * number("half", coin, r) + e for r, e in enumerate(s.own["e"])], 24, form, S)

    @step("coin")
    def project(s, coin):
        s.dg = H("view", s.dg, coin)
        pr = [sum((e * (number("projection", coin, r, n) % 3 - 1) for n, e in enumerate(s.own["e"])), m) for r, m in enumerate(s.own["m"])]
        return s.padded(pr, 26, None, None), [a + b for a, b in zip(s.own["share"], s.zero(range(1, s.N + 1), "late", 26, 2))]


def uploads(how, C, w):
    w.C, keys = set(C), {(i, j): w.rng.bytes(32) for i in range(1, 5) for j in range(i + 1, 5)}
    w.tell(*(k for (i, j), k in keys.items() if i in w.C or j in w.C))
    d, h = dict(a=w.secret(1)[0], e=list(w.secret(3)), m=list(w.secret(2))), [w.hidden(1, "share", n) for n in range(2)]
    own = {1: d | dict(share=h), 2: dict(a=-d["a"], e=[-x for x in d["e"]], m=[-x for x in d["m"]], share=[-x for x in h]), 3: dict(a=Lin(5), e=[Lin(1)] * 3, m=[Lin(2)] * 2, share=[Lin(7)] * 2)}
    p = {i: Uploader(w, i, {j: keys[min(i, j), max(i, j)] for j in range(1, 5) if j != i}, own[i]) for i in own}
    more, coin = {"form": dict(form="bare"), "set": dict(S=[1, 3])}.get(how, {}), lambda i: b"false" if how == "views" and i == 1 else b"true"
    rows = w.show({i: p[i].upload(coin=coin(i), **(more if i == 1 else {})) for i in p})
    pr = w.show({i: p[i].project(coin=b"second") for i in p})
    if how == "honest":      # the sums hold no pad
        return any(len(sum(col, Lin()).c.keys() - {0}) for col in list(zip(*rows.values())) + list(zip(*(x[0] for x in pr.values()))))
    return w.fixes() > 0


def wrapped(w):
    """128 honest uploaders at the true widths of a long group: 512 values of 16 bits each. The claim reads the sum as an integer."""
    bits, up, g = 16 + (7 if w.named("seven more bits") else 0), 0 if w.named("no raise") else 1 << 15, w.rng
    pr = np.rint(g.normal(0, sqrt(61440 * 25.92 / 2 + 965.86**2), (128, 512))).astype(np.int64)
    pad = g.integers(1 << bits, size=(128, 512))
    got = ((pr + up + pad - np.roll(pad, 1, 0)) % (1 << bits)).sum(0) % (1 << bits)
    return abs(pr).max() < 2**15 and ((got + (1 << bits - 1)) % (1 << bits) - (1 << bits - 1) - 128 * up != pr.sum(0)).any()


# ---- B9: beside T - 1 corrupt parties the share of the honest one is the key plus known values ----
class Committer(Party):
    def __init__(s, w): super().__init__(w, 1); s.share, s.ck, s.runs = list(w.secret(4)), s.fresh(), set()

    @step("run", "matrices?")
    def register(s, run, matrices=None):
        """The list of K3 on new blinds, and the commitment, which a dispute shows."""
        if run in s.runs:
            raise Refused("base")
        s.runs.add(run)
        w, cmk = s.net, s.net.F(s.ck, "commitment key", s.name, run, s.fresh(48))
        key, name = cmk if s.keeps("randomness for each registration") else s.ck, (s.name, run) if s.keeps("opening names number and registration") else None
        blinds, r = list(w.stream(cmk, 2, "blinds", s.name, run)), w.stream(key, 3 if s.keeps("randomness for all rows") else 2, "opening", name)
        M = matrices if matrices and not s.keeps("matrices from the build") else [[number("matrix", k, n) for n in range(9)] for k in range(3)]
        form = lambda row, xs: sum((x * t for x, t in zip(xs, row)), Lin())
        return [form([number("weight", run, k, n) for n in range(4)], s.share) + b for k, b in enumerate(blinds)], [form(row, s.share + blinds + list(r)) for row in M]


def committed(how, w):
    p = Committer(w)
    for run in (b"one", b"two"):
        w.show(p.register(run=run, **(dict(matrices=[[number("mine", k, n) for n in range(6)] + [0] * 3 for k in range(3)]) if how == "matrices" else {})))
    return w.fixes() > 0
