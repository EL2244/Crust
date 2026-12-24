"""The session of proofs/glaze-lasting-pool.md, sections 2 and 3, at the constants of its Table 3, on parties that take messages.

The store is dealt. Digits have 3 bits in place of 11, so a column has 8 leaves. To save memory the disk forms tags and keys of lasting rows again at each read.
Values that are functions of public data are formed once and shared by the parties whose inputs agree. K2 reads eigenvalues in double precision.
"""
import functools
from collections import Counter

from _inputs_kit import H, Party, flow, step
from _lasting_arith import *
from _lasting_late import residue
from _lasting_pool import ROWS, bt, columns, pack, wide

DIGIT = 3


def lag(pts, x):
    out = []
    for a in pts:
        num = den = 1
        for b in pts:
            num, den = (num * (x - b), den * (a - b)) if b != a else (num, den)
        out.append((num, den))
    return out


class Form:
    """Constants, the code of rows, and the shared memory of public values."""

    def __init__(f, name):
        f.name, f.r = name, ROWS[name]
        f.__dict__.update({k: f.r[k] for k in ("Q", "w", "deg", "rank", "t", "k", "d", "m")})
        f.main, f.nc, f.size, f.ring = name == "final", columns(f.r), -(-f.w // 16), Ring(f.deg, 12 if name == "final" else 10)
        f.pairs, pts, col = [(a, b) for a in range(f.rank) for b in range(a, f.rank)], range(1, f.k + 1), range(f.k + 1, f.k + 1 + f.nc)
        mod = lambda x: obj(a * pow(b, -1, f.Q) % f.Q for a, b in x)
        f.enc = np.array([[a // b for a, b in lag(pts, c)] for c in col], object).T
        f.ext, f.sum = np.array([mod(lag(col[:2 * f.k - 1], c)) for c in col], object), sum(mod(lag(col[:2 * f.k - 1], a)) for a in pts) % f.Q
        f.weight, f.memo = lambda S, i: mod(lag([j + 1 for j in S], 0))[S.index(i)], {}
        f.nx = f.rank * f.deg
        f.split = -(-f.nx // f.k)

    def once(f, fun, *key):
        key = H(*key)
        if key not in f.memo:
            f.memo[key] = fun()
        return f.memo[key]

    def rows(f, x): return np.append(x, obj([0] * (-len(x) % f.k))).reshape(-1, f.k).dot(f.enc) % f.Q
    def weights(f, lists): return np.stack([np.transpose(limbs(f.rows(x % f.Q), f.size), (1, 2, 0)) for x in lists], 1)
    def res(f, count, *label): return join(stream(f.w, count, *label)) % f.Q
    def full(f, first, total): return f.ext.dot(np.append(first, (total - f.sum[:-1].dot(first)) * pow(int(f.sum[-1]), -1, f.Q) % f.Q)) % f.Q
    def cut(f, x): return x.reshape(-1, f.deg)
    def vectors(f, store, sid, n): return f.once(lambda: f.ring.to(f.res(n * f.rank, "vec", store, sid).reshape(-1, f.rank, f.deg)), "a", store, sid, n)

    def squares(f, store, sid, n):
        def make():
            a, (u, v) = f.vectors(store, sid, n), map(list, zip(*f.pairs))
            return f.ring.to(np.array([f.ring.back(f.ring.mul(a[:, j, u], a[:, j, v]), f.Q) for j in range(n // f.deg)]) * obj(1 + (x != y) for x, y in f.pairs)[:, None] % f.Q)
        return f.once(make, "aa", store, sid, n)

    def adjoint(f, u, a):
        """The weights on x of const(sum_j u_j <a_j, x>)."""
        return flip(f.ring.back(f.ring.add(f.ring.mul(f.ring.to(f.cut(u))[:, :, None], a), 1), f.Q)).reshape(-1)

    def leaves(f, seeds, count, label):
        raw = b"".join(hashlib.shake_128(s + label).digest(2 * f.size * count) if s else bytes(2 * f.size * count) for col in seeds for s in col)
        x = np.frombuffer(raw, np.uint16).reshape(f.nc, 1 << DIGIT, count, f.size).astype(np.int64)
        x[..., -1] &= (1 << f.w - 16 * (f.size - 1)) - 1
        return join(x.sum(1)).T, join((x * np.arange(1 << DIGIT)[:, None, None]).sum(1)).T


class Disk:
    """The dealt stores. A party reads its own parts only."""

    def __init__(k, form, net, T, N):
        k.f, k.T, k.N, g, ring = form, T, N, net.rng, form.ring
        k.sk = obj(g.integers(0, 2, form.nx) - g.integers(0, 2, form.nx))
        s, (u, v) = ring.to(form.cut(k.sk)), map(list, zip(*form.pairs))
        v = np.concatenate([k.sk, ring.exact(ring.mul(s[:, u], s[:, v])).reshape(-1)])
        k.co, k.name, k.root = [v] + [form.res(len(v), g.bytes(16)) for _ in range(T - 1)], g.bytes(16), g.bytes(32)
        k.share, k.seeds = functools.cache(k.share), functools.cache(k.seeds)

    def share(k, i):
        f = functools.reduce(lambda y, c: y * (i + 1) + c, k.co[::-1]) % k.f.Q
        val = np.transpose(limbs(k.f.rows(f if k.f.main else f[:k.f.nx]), k.f.size), (1, 0, 2))
        return k.f.ring.to(k.f.cut(f)), np.ascontiguousarray(val[:, :k.f.split]), np.ascontiguousarray(val[:, k.f.split:])

    def pair(k, i, j): return H(k.root, "pair", min(i, j), max(i, j))
    def seeds(k, j, h): return [[flow(16, k.root, j, h, c, x) for x in range(1 << DIGIT)] for c in range(k.f.nc)]
    def digits(k, j, h): return np.frombuffer(flow(k.f.nc, k.root, "digits", j, h), np.uint8).astype(np.int64) % (1 << DIGIT)
    def punctured(k, j, h): return [[None if x == e else s for x, s in enumerate(col)] for col, e in zip(k.seeds(j, h), k.digits(j, h))]
    def tags(k, j, h, part): return fast(k.f.w, k.share(j)[1 + part].shape[:2], H(k.root, "tags", j, h, part))
    def keys(k, j, h, part): return k.digits(j, h)[:, None, None] * k.share(j)[1 + part] - k.tags(j, h, part)


class Engine(Party):
    def __init__(s, net, i, disk):
        super().__init__(net, i)
        s.i, s.disk, s.f, s.marks, s.at, s.sent, s.only = i, disk, disk.f, set(), None, Counter(), None

    def count(s, field, *parts):
        """parts: values with their bits, or a number of bytes. Each value must fit."""
        assert all(0 <= min(x.flat) and max(x.flat) >> b == 0 for x, b in (p for p in parts if isinstance(p, tuple)))
        s.sent[field] += pack(sum(p[0].size * p[1] for p in parts if isinstance(p, tuple)), 1) + sum(p for p in parts if isinstance(p, int))

    def within(s, name, value, bound):
        """A test on a size. The net keeps the largest share of the bound that a party met."""
        s.net.room[name] = max(s.net.room.get(name, 0), value / bound)
        return value <= bound

    def tag(s, frm, to, *m): return H("tag", s.disk.pair(frm, to), s.disk.name, frm, to, m)
    def sign(s, j): return 1 if j > s.i else -1
    def zs(s, n, *label): return join(sum(s.sign(j) * stream(s.f.w, n, s.disk.pair(s.i, j), label) for j in s.o)) % s.f.Q
    def zp(s, n, *label): return obj(sum(s.sign(j) * small(n, s.disk.pair(s.i, j), label).astype(np.int64) for j in s.o)) % P
    def toward(s, h, n, use): return s.zs(n, s.sid, h, use)
    def label(s, j, h, use): return H(s.disk.name, s.sid, j, h, use)
    def view(s, *x): s.dg = flow(64, "view", s.dg, x)
    def to(s): return [h for h in s.o if s.only is None or h in s.only]

    def turn(s, *at):
        ok, s.at = s.at in at, None
        s.need(order=ok, unmarked=not s.marks & set(s.S))

    @step("S", "task")
    def start(s, S, task):
        s.need(size=s.disk.T <= len(S) <= 32 and len(set(S)) == len(S) and s.i in S, unmarked=not s.marks & set(S), task=task == s.task)
        s.S, s.o, s.nonce, s.at, s.sent = list(S), [j for j in S if j != s.i], s.fresh(64), 0, Counter(nonces=64)
        return s.nonce

    def commit(s, h, rows, covers, use):
        """rows: values at the columns. covers: their sums."""
        f, (u, tag) = s.f, s.f.leaves(s.disk.seeds(s.i, h), len(rows) + len(covers), s.label(s.i, h, use))
        cov = [f.full(u[len(rows) + e][:2 * f.k - 2] % f.Q, c) for e, c in enumerate(covers)]
        return (rows - u[:len(rows)]) % f.Q, np.array([(c - u[len(rows) + e])[2 * f.k - 2:] % f.Q for e, c in enumerate(cov)]), tag, cov

    def keyed(s, j, rows, covers, use):
        f, dig = s.f, s.disk.digits(j, s.i).astype(object)
        u, t = f.leaves(s.disk.punctured(j, s.i), len(rows) + len(covers), s.label(j, s.i, use))
        return dig * (u + np.concatenate([rows, np.concatenate([np.zeros((len(covers), 2 * f.k - 2), object), covers], 1)])) - t

    @step("nonces")
    def upload(s, nonces):
        s.turn(0)
        s.need(own_nonce=nonces.get(s.i) == s.nonce)
        f, r, g, n = s.f, s.f.r, s.net.rng, s.n
        s.sid = s.dg = flow(64, "sid", s.S, s.task, nonces)
        s.a, s.lam, s.own = f.vectors(s.disk.name, s.sid, n), f.weight(s.S, s.i), s.disk.share(s.i)
        s.ax = s.lam * f.ring.back(f.ring.add(f.ring.mul(s.a, s.own[0][:, None, :f.rank]), 2), f.Q).reshape(-1) % f.Q
        nz, s.pad = chain(g, r["nz"], n), s.zs(n, "upload", s.sid)
        sa = (s.ax + nz + s.pad) % f.Q
        s.ct = (sa >> f.t << f.t) + (1 << f.t - 1)
        s.ph, s.y = nz - (sa - s.ct), chain(g, r["y"], f.m)
        s.sh = f.ring.slots(s.ph)
        if f.main:
            s.need(K1=s.within("K1", 96 * sum((sa - s.ct) ** 2), 9 * n * 4**f.t))
            s.iv = join(stream(176, 12, s.fresh())) % (2 * r["hL"]) - r["hL"]
            s.lm = (s.iv + chain(g, r["lg"], 12)).reshape(3, 4)
            s.lm[:, 0] = near(s.lm[:, 0], -s.lm[:, 1:].dot(obj(r["radix"] ** e for e in (1, 2, 3))))
        else:
            s.Y, s.groups = near(chain(g, r["Y"], 5 * s.G), 0), set(range(s.G))
        s.rnd, s.fresh_rows, hand = [s.fresh(64) for _ in range(4 if f.main else 2)], {}, {}
        for h in s.o:
            s.vals = np.concatenate([s.y, s.lm.reshape(-1)] if f.main else [s.y, s.Y + s.toward(h, 5 * s.G, "zeta"), s.toward(h, 5 * s.G, "zeta'")]) % f.Q
            rows = f.rows(s.vals)
            diff, more, tag, cov = s.commit(h, rows, [s.toward(h, 1, ("cover", e))[0] for e in range(1 + f.main)], "rows")
            s.fresh_rows[h], hand[h] = (s.vals, rows, tag, cov), (diff, more, s.tag(s.i, h, 1, s.sid, diff, more))
            s.count("corrections", (diff, f.w), (more, f.w), 32)
        s.count("samples", (sa >> f.t, f.w - f.t))
        s.cms, s.at = [flow(128, "cm", s.sid, s.i, e, x) for e, x in enumerate(s.rnd)], 1
        return dict(ct=sa >> f.t, cm=s.cms, hand=hand, more=s.listed())

    def listed(s): return None
    def carried(s, e): return None

    def opening(s, e, at):
        s.at, more = at, s.carried(e)
        s.count("tosses", 128 + 64 + 32 * len(s.o))
        return s.rnd[e], more, {h: s.tag(s.i, h, "toss", e, s.dg, s.rnd[e], more) for h in s.o}

    def total(s, e, got):
        s.need(echo=lambda: set(got) == set(s.S) and all(got[j][2] == s.tag(j, s.i, "toss", e, s.dg, *got[j][:2]) for j in s.o),
               commitments=lambda: all(s.cm[j][e] == flow(128, "cm", s.sid, j, e, got[j][0]) for j in s.S))
        s.view({j: x[:2] for j, x in got.items()})
        return H("toss", s.sid, e, sum(int.from_bytes(H("piece", x[0]), "little") for x in got.values()) % 2**256)

    @step("ct", "cm", "hand", "more")
    def toss1(s, ct, cm, hand, more):
        s.turn(1)
        f = s.f
        s.need(form=len(ct) == s.n and 0 <= min(ct) and max(ct) < len(s.S) << f.w - f.t, own_commitment=cm.get(s.i) == s.cms, differences_first=set(hand) == set(s.o),
               tag_on_differences=lambda: all(x[2] == s.tag(j, s.i, 1, s.sid, *x[:2]) for j, x in hand.items()))
        s.sum, s.cm, s.more = ((ct << f.t) + (len(s.S) << f.t - 1)) % f.Q, cm, more
        s.key = {j: s.keyed(j, *x[:2], "rows") for j, x in hand.items()}
        s.view(ct, cm, more)
        return s.opening(0, 2)

    @step("got")
    def project(s, got):
        s.turn(2)
        f, seed = s.f, s.total(0, got)
        s.tossed(got)
        s.gm, top = f.once(lambda: matrix(seed, f.m, s.n), "G", seed, s.n)
        s.need(K2=s.within("K2", top, 1.2 * f.r["slots"] * 128**2))
        s.z = s.y + small_dot(s.gm, s.ph)
        s.need(bits=s.within("bits of z", max(abs(s.z)), (1 << f.r["zbits"] - 1) - 1))
        s.count("projections", (s.z + (1 << f.r["zbits"] - 1), f.r["zbits"]))
        s.at = 3
        return s.z

    def tossed(s, got): pass

    @step("z")
    def toss2(s, z):
        s.turn(3)
        s.need(K3=s.within("K3", sum((z - s.z) ** 2), len(s.o) * s.f.r["b1"]))
        s.zsum = z
        s.view(z)
        return s.opening(1, 4)

    def lasting(s, W, read): return sum(columns_dot(w, read(part)) for part, w in enumerate(W))
    def fresh_weights(s, wf): return (lambda W: (W, [r for r in range(len(W)) if any(W[r])]))(s.f.rows(wf % s.f.Q))

    def open(s, h, values, tags, wf, cover, tag):
        (W, used), (_, rows, t, _) = wf, s.fresh_rows[h]
        return (values + (W[used] * rows[used]).sum(0) + cover) % s.f.Q, (tags + (W[used] * t[used]).sum(0) + tag) % s.f.Q

    def fits(s, j, R, keys, wf, key): return (s.disk.digits(j, s.i).astype(object) * R - keys - (wf[0][wf[1]] * s.key[j][wf[1]]).sum(0) - key) % s.f.Q

    def test(s, e, W, wf, field):
        f, out = s.f, {}
        s.w, values = (W, wf), s.lam * s.lasting(W, lambda p: s.own[1 + p])[0]
        for h in s.to():
            _, rows, tag, cov = s.fresh_rows[h]
            R, t = s.open(h, values, s.lam * s.lasting(W, lambda p: s.disk.tags(s.i, h, p))[0], wf, cov[e], tag[len(rows) + e])
            x = R[:2 * f.k - 1], flow(64, "tags", s.dg, t)
            out[h] = *x, s.tag(s.i, h, field, s.dg, *x)
            s.count(field, (x[0], f.w), 96)
        return out

    def marked(s, verdicts):
        s.marks |= {j for j, ok in verdicts.items() if not ok}
        s.need(column_test=all(verdicts.values()))

    def verify(s, e, hand, target, field):
        f, (W, wf) = s.f, s.w
        s.need(tag_on_opening=lambda: set(hand) == set(s.o) and all(len(x[0]) == 2 * f.k - 1 and x[2] == s.tag(j, s.i, field, s.dg, *x[:2]) for j, x in hand.items()))
        s.marked({j: x[1] == flow(64, "tags", s.dg, s.fits(j, f.ext.dot(x[0]), f.weight(s.S, j) * s.lasting(W, lambda p: s.disk.keys(j, s.i, p))[0], wf, s.key[j][e - 1 - f.main]))
                  for j, x in hand.items()})
        return (sum(f.sum.dot(x[0]) for x in hand.values()) + s.toward(s.i, 1, ("cover", e))[0] - target) % f.Q == 0

    @step("got")
    def early(s, got):
        s.turn(4)
        f, seed = s.f, s.total(1, got)
        s.chi = f.res(f.m, seed)

        def make():
            g = join(s.gm.T.astype(float) @ limbs(s.chi, f.size)) % f.Q
            return g, [f.weights([-f.adjoint(flip(f.cut(g)).reshape(-1), s.a)])], s.fresh_weights(np.append(s.chi, obj([0] * (len(s.vals) - f.m))))
        s.g, W, wf = f.once(make, "early", s.dg)
        s.at = 5
        return s.test(0, W, wf, "early test")

    @step("hand")
    def multiply(s, hand):
        s.turn(5)
        f, ring, n = s.f, s.f.ring, s.n
        s.need(K4=s.verify(0, hand, s.chi.dot(s.zsum - s.z) - s.g.dot(s.sum - s.ct + s.pad), "early test"))
        ct = f.once(lambda: ring.to(f.cut(s.sum)), "ct", s.dg)
        s.ct2 = f.once(lambda: ring.back(ring.mul(ct, ct), f.Q).reshape(-1), "ct2", s.dg)
        quad = ring.back(ring.add(ring.mul(f.squares(s.disk.name, s.sid, n), s.own[0][:, None, f.rank:]), 2), f.Q).reshape(-1)
        s.ds = (s.lam * quad - 2 * ring.back(ring.mul(ct, ring.to(f.cut(s.ax))), f.Q).reshape(-1)) % f.Q
        ph = ring.to(f.cut(s.ph), 80)
        s.ow, hw = ring.exact(ring.mul(ph, ph)).reshape(-1), obj(small(n, s.fresh()))
        hw[s.opened] = 0
        pf = s.ds - s.ow + near(chain(s.net.rng, f.r["pm"], n), s.ow + ring.unslot(hw)) + s.ct2 * (s.i == s.S[0]) + s.zs(n, "product", s.dg)
        b = bt(len(s.S))
        out = ((pf * pow(P, -1, f.Q) % f.Q << b + 1) + f.Q) // (2 * f.Q) % (1 << b)
        s.sq, s.at = -f.deg * hw % P, 6
        s.count("products", (out, b))
        return out

    def squared(s, squares, hidden):
        s.turn(6)
        rank = s.S.index(s.i)
        mine = [x for x in s.hidden if x % len(s.S) == rank]
        s.need(form=len(squares) == len(s.opened) and len(hidden) == len(mine), C7=lambda: s.f.once(lambda: all(x and residue(x) for x in squares), "C7", squares))
        s.sq[mine] = (s.sq[mine] + hidden) % P
        s.view(squares)

    def shares(s, forms, *label):
        own = lambda x: (s.i == s.S[0]) if x is None else s.sq[s.place[x[1]]] if x[0] == "sq" else s.sh[s.place[x]]
        out = (obj(sum(c * own(x) for x, c in f.items()) for f in forms) + s.zp(len(forms), *label)) % P
        s.count("openings", (out, 44))
        return out

    def weigh(s, forms, values, chi):
        """For each lane the weights on slots and on squares, and the weighted value less the constants."""
        wa, ws, t = np.zeros((len(chi), s.n), object), np.zeros((len(chi), s.n), object), chi.dot(obj(v - f.get(None, 0) for f, v in zip(forms, values))) % P
        for c, f in zip(chi.T, forms):
            for x, w in f.items():
                if x is not None:
                    (ws if x[0] == "sq" else wa)[:, s.place[x[1] if x[0] == "sq" else x]] += w * c
        return [np.array([s.f.ring.unslot(x) for x in y]) for y in (wa, ws)], t

    @step("got")
    def lanes(s, got):
        s.turn(9)
        f, r, seed = s.f, s.f.r, s.total(2, got)

        def make():
            (lnw, q), tot = s.weigh(*s.all_opened(), obj(small(3 * len(s.all_opened()[0]), seed)).reshape(3, -1))
            di = []
            for e in range(4):
                di.append(cen(q, r["radix"]) if e < 3 else q)
                q = (q - di[-1]) // r["radix"]
            di = np.stack(di, 1).reshape(12, -1, f.deg)
            spread = max(abs(f.ring.exact(f.ring.mul(f.ring.to(di, 16), f.ring.to(flip(di), 16)))).sum(-1).flat)
            return di, flip(di).reshape(12, -1).astype(np.int64), lnw, flip(lnw.reshape(3, -1, f.deg)).reshape(3, -1), tot, spread
        s.di, s.fd, s.lnw, s.fl, s.tot, s.spread = f.once(make, "lanes", s.dg)
        inner = r["hL"] - r["mu"] * (s.n // f.deg + 1)
        s.od = small_dot(s.fd, s.ow, 10)
        s.need(K5=abs(s.fd).max() <= 1007 and s.within("K5", s.spread, r["bdi"] ** 2), K6=all(-inner <= v < inner for v in s.iv + s.od))
        s.within("own square in a lane, over its margin", max(abs(s.od)), r["hL"] - inner)
        s.c = small_dot(s.fd, s.ds, 11).reshape(3, 4) + s.lm
        s.c[:, 0] -= s.fl.dot(s.ax)
        s.c, s.at = s.c.reshape(-1) % f.Q, 10
        out = (s.c + s.zs(12, "lanes", s.dg)) % f.Q
        s.count("lanes", (out, f.w))
        return out

    @step("cl")
    def toss4(s, cl):
        s.turn(10)
        f, r = s.f, s.f.r
        pub = f.once(lambda: (small_dot(s.fd, s.ct2, 11).reshape(3, 4), s.fl.dot(s.sum)), "pub", s.dg)
        ls = cl.reshape(3, 4) + pub[0]
        ls[:, 0] += pub[1]
        s.ls = ls = cen(ls, f.Q)
        s.need(K7_bound=s.within("K7", max(abs(ls).flat), wide(len(s.S)) * r["hL"]), K7_class=not any((ls.dot(obj(r["radix"] ** e for e in range(4))) - s.tot) % P))
        s.cl = cl
        s.view(cl)
        return s.opening(3, 11)

    @step("got")
    def final(s, got):
        s.turn(11)
        f, ring = s.f, s.f.ring
        s.chi = f.res(12, s.total(3, got))

        def make():
            d = s.chi.dot(s.di.reshape(12, -1)) % f.Q
            u = -2 * ring.back(ring.mul(ring.to(f.cut(d)), ring.to(f.cut(s.sum))), f.Q).reshape(-1) - s.chi[::4].dot(s.lnw)
            W = f.weights([np.concatenate([f.adjoint(u % f.Q, s.a), f.adjoint(d, f.squares(s.disk.name, s.sid, s.n))])])
            return [np.ascontiguousarray(W[..., :f.split]), np.ascontiguousarray(W[..., f.split:])], s.fresh_weights(np.append(obj([0] * f.m), s.chi))
        s.at = 12
        return s.test(1, *f.once(make, "final", s.dg), "final test")

    @step("hand")
    def done(s, hand):
        s.turn(12)
        s.need(K8=s.verify(1, hand, s.chi.dot(s.cl - s.c), "final test"))
        s.at = "ready"
        return True

    def check(s, group, forms, values, vw):
        f = s.f
        s.groups.remove(group)
        s.ck = ctx = flow(64, "check", vw, group, values)

        def make():
            (u, _), t = s.weigh(forms, values, obj(small(5 * len(forms), ctx)).reshape(5, -1))
            b, x, beta = f.res(5, "beta", ctx), np.eye(5, k=-1, dtype=int).astype(object), np.zeros((5, 5), object)
            x[:, -1] = [-c for c in f.r["field"][5]]
            for c in b[::-1]:
                beta = (beta.dot(x) + c * np.eye(5, dtype=int).astype(object)) % f.Q
            wl, wf, at = [-f.adjoint(y % f.Q, s.a) for y in u], np.zeros((5, len(s.vals)), object), f.m + 5 * group
            wf[:, at:at + 5], wf[:, at + 5 * s.G:at + 5 * s.G + 5] = np.eye(5, dtype=int).astype(object), beta
            return flip(u.reshape(5, -1, f.deg)).reshape(5, -1), t, [f.weights(wl)], wf
        s.phi, s.tt, s.W, s.wf = f.once(make, "check", ctx)
        values, lin, out = s.lam * s.lasting(s.W, lambda p: s.own[1 + p]) % f.Q, s.phi.dot(s.ax), {}
        for h in s.to():
            om = (s.wf.dot(s.fresh_rows[h][0]) - lin) % f.Q
            _, more, tag, cov = s.commit(h, np.zeros((0, f.nc), object), [0, 0], ("check", group))
            xi, tags = f.res(10, "xi", ctx, s.i, h, om, more).reshape(2, 5), s.lam * s.lasting(s.W, lambda p: s.disk.tags(s.i, h, p)) % f.Q
            both = [s.open(h, x.dot(values), x.dot(tags), s.fresh_weights(x.dot(s.wf)), cov[e], tag[e]) for e, x in enumerate(xi)]
            m = om, more, np.array([R[:2 * f.k - 2] for R, _ in both]), flow(64, "tags", ctx, [t for _, t in both])
            out[h] = *m, s.tag(s.i, h, "check", ctx, *m)
            s.count("check", *[(x, f.w) for x in m[:3]], 96)
        s.group = group
        return out

    def accept(s, hand):
        f, ctx, verdicts = s.f, s.ck, {}
        s.need(tag_on_opening=lambda: set(hand) == set(s.o) and all(x[4] == s.tag(j, s.i, "check", ctx, *x[:4]) for j, x in hand.items()))
        for j, (om, more, R, digest, _) in hand.items():
            xi, key = f.res(10, "xi", ctx, j, s.i, om, more).reshape(2, 5), s.keyed(j, np.zeros((0, f.nc), object), more, ("check", s.group))
            keys = f.weight(s.S, j) * s.lasting(s.W, lambda p: s.disk.keys(j, s.i, p)) % f.Q
            verdicts[j] = digest == flow(64, "tags", ctx, [s.fits(j, f.full(R[e], x.dot(om)), x.dot(keys), s.fresh_weights(x.dot(s.wf)), key[e]) for e, x in enumerate(xi)])
        s.marked(verdicts)
        own = s.wf[:, f.m:].dot(np.concatenate([s.toward(s.i, 5 * s.G, "zeta"), s.toward(s.i, 5 * s.G, "zeta'")]))
        s.Wsum = W = cen(sum(x[0] for x in hand.values()) + own + s.phi.dot(s.sum - s.ct + s.pad), f.Q)
        s.need(K9_bound=s.within("K9", max(abs(W)), len(s.o) * f.r["bW"]), K9_class=not any((W + s.phi.dot(s.ph) - s.tt) % P))


def matrix(seed, m, n):
    k = np.arange(-800, 801)
    mass = np.cumsum(np.exp(-k * k / (2 * 128.0**2)))
    g = k[np.searchsorted(mass, np.random.default_rng(list(seed)).random((m, n)) * mass[-1])]
    return g, np.linalg.eigvalsh(g.astype(float) @ g.T)[-1]


def decode(f, parts):
    """The slots, and the deviation and the largest size of what the rounding drops, which must stay under a half."""
    b = bt(len(parts))
    v = P * (sum(parts) % (1 << b))
    rest = cen(v, 1 << b).astype(float) / 2.0**b
    return f.ring.slots(-f.Q * ((2 * v + (1 << b)) >> b + 1)), rest.std(), abs(rest).max()
