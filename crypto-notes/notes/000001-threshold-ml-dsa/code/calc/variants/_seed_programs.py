"""Programs for the engine on seeds: the secret rounding, cores in ring form, leaders' nonces, parts of the exact form, key generation, small ones, and steps after the message."""
from _fips204 import G1, G2, expand_a, mat
from _ntt_layers import intt, ntt
from _seed_engine import *

G = 2 * G2
cols = lambda box: list(box.v.reshape(len(box.w), -1))
low = lambda x: ((x & 1) << np.arange(5, dtype=np.uint8)).sum(1, dtype=np.uint8)  # points modulo 2
lift = lambda x: x[:, None] >> np.arange(5, dtype=np.uint8) & 1
word = lambda rows: sum(x.astype(np.int64) << i for i, x in enumerate(rows))
fill = lambda x, k: np.concatenate([x, np.zeros((-len(x) % k,) + x.shape[1:], x.dtype)])
pack = lambda x: kpack(fill(x, 320).reshape(-1, 320))
powq = lambda x, e: P.power(x, e)


def pack16(x):
    """Points of up to 260 values modulo 16 as the point of one element, on the basis x^a y^b."""
    x = fill(x, 260).reshape(5, 52, 5)
    return sum(zmul(x[a], Z.at(1 << a)).T for a in range(5))[None] & 15


def slots(x):
    """Six residues, of one slot of the transform at full size, as one element of F."""
    six = ntt(x.reshape(6, 256)).T if len(x) == 1536 else fill(x, 6).reshape(-1, 6)
    return np.concatenate([six, np.zeros((len(six), 5), np.int64)], 1)


def adder(s, name, ops, places, extra=None):
    """Sums words of bits modulo 2^places, one column a round. The carry into the top place is one place for its column."""
    out, carry = [], []
    for i in range(places):
        column, forms = [o[i] for o in ops] + (extra[i] if extra else []) + carry, []
        u = column.pop(0)
        while column:
            x, y = column.pop(0), column.pop(0) if column else 0 * u
            forms.append(([(u ^ y, x ^ y)], y))
            u = u ^ x ^ y
        out.append(u)
        if i == places - 2:
            forms = [([p[0] for p, _ in forms], np.bitwise_xor.reduce([y for _, y in forms]))]
        if i < places - 1:
            boxes = [s.gate("kept", B, (name, i, t), *x) for t, x in enumerate(forms)]
            yield
            carry = [b.v for b in boxes]
    return out


def rounding(n, K_, S, b=16, r=10, late=False, tags=None):
    """Section 2 of the secret rounding, plain case: f dealers and the summand of their set, for K_ attempts of n places."""
    def prog(s):
        m, V = n * K_, s.prep[-s.f:]
        s.start_link(V)
        res, enc, arc, minus = {}, {}, {}, {}
        for J in V:
            own, al = s.know(P, "src", ("R", J), m, J), s.know(B, "src", ("a", J), 4 * m, J)
            res[J], arc[J] = s.draw(P, "src", ("R", J), m, J), list(s.draw(B, "src", ("a", J), 4 * m, J).reshape(4, m))
            enc[J] = s.number(("F", J), J, m, lambda own=own: s.do("F", larger(own), own, s))
            minus[J] = None if own is None else (Q * word(al.reshape(4, m)) + own) // 16
            s.ties.append((("tie", J), res[J], [(enc[J], lambda lam: lam)]))
        X0 = lambda: Q * s.piece(V, Z, "src", "X0", m).astype(np.int64) + s.piece(V, P, "src", "R0", m)
        first = min(set(s.prep) - set(V))
        D = s.sum("D", m, s.prep, lambda j: s.entry[j] - (minus[j] if j in V else X0() // 16 if j == first else 0), None, Q,
                  lambda d: d >> 23 - r, Q, lambda msgs: sum((x << 23 - r) + (1 << 22 - r) for x in msgs) % Q)
        yield
        X = None if s.j in V else (X0() + 16 * D.e + 8 * G) % (16 * Q)
        last = s.of_set(B, V, lambda: bits((X // Q << b) + (larger(X % Q) >> 23 - b), b + 4).ravel(), (b + 4) * m).reshape(b + 4, m)
        x = (sum(res.values()) + s.of_set(P, V, lambda: X % Q, m)) % Q
        add = adder(s, "add", [cols(enc[J])[23 - b:] + arc[J] for J in V] + [list(last)], b + 4)
        if late:
            w = yield from add
            yield from s.link()
        else:
            w = (yield from par(add, s.link()))[0]
        out = dict(x=x.reshape(K_, n), w=np.array(w[b:]).reshape(4, K_, n), top={}, low={}, own={})

        def ride():
            for v in S:
                e, name = -(-4 * n // 320), ("kappa", v)
                kap = tags["kappa"][s.j][v] if "kappa" in tags else s.draw(K, "src", name, e * K_, v).reshape(K_, e, 5)
                out["own"][v] = tags["kappa"]["own"][v] if "kappa" in tags else s.know(K, "src", name, e * K_, v)
                form = lambda kap=kap: np.concatenate([K.dot(kap[k % len(kap)], pack(out["w"][:, k].ravel())) for k in range(K_)])
                mask = np.repeat(s.draw(K, "mask", name, 1), K_, 0) if "a mask for each tag" in s.drop else K.up(s.draw(B, "mask", name, K_)) if "whole masks" in s.drop else None
                out["top"][v] = s.show("loose", K, ("top", v), K_, form, 2 * s.f + 1, mask=mask, to=v)
                if "K" in tags:
                    form = lambda v=v: np.concatenate([F.dot(tags["K"][s.j][v], slots(out["x"][k])) for k in range(K_)])
                    out["low"][v] = s.show("loose", F, ("low", v), K_, form, 2 * s.f + 1, to=v)
        if tags is not None:
            s.riders[s.r + 1] = ride
        return out
    return prog


def coarse(n, b=7):
    """The coarse form: entries are indices modulo 2^(b + 4), with no input and no tie."""
    def prog(s):
        V, k = s.prep[-s.f:], b + 4
        own = {J: s.know(B, "src", ("F", J), k * n, J) for J in V}
        F0, first = lambda: word(s.piece(V, B, "src", "F0", k * n).reshape(k, n)), min(set(s.prep) - set(V))
        D = s.sum("D", n, s.prep, lambda j: s.entry[j] - (word(own[j].reshape(k, n)) if j in V else F0() if j == first else 0), None, 2**k, lambda d: d, 2**k, lambda msgs: sum(msgs) % 2**k)
        yield
        last = s.of_set(B, V, lambda: bits((F0() + D.e + 2**(b - 1)) % 2**k, k).ravel(), k * n).reshape(k, n)
        w = yield from adder(s, "add", [list(s.draw(B, "src", ("F", J), k * n, J).reshape(k, n)) for J in V] + [list(last)], k)
        return dict(w=np.array(w[b:]))
    return prog


def dealt(s, name, dealers, n, k):
    """Dealers' residues, their 23 bits with the tie, and k bits of minus the residue, with own claims of degree two."""
    words, total, then = [], P.zero(n), []
    for i, p in enumerate(dealers):
        own = s.know(P, "src", (name, i), n, p)
        point = s.draw(P, "src", (name, i), n, p)
        enc = s.number((name, i, "B"), p, n, lambda own=own: s.do("F", larger(own), own, s))
        a = s.input(B, (name, i, "a"), p, (k - 1) * n, lambda mask, enc=enc: s.do("a", bits(-gamma(word(enc.x.reshape(23, n))) % 2**k, k)[1:].ravel()))
        s.ties.append((("tie", name, i), point, [(enc, lambda lam: lam)]))
        total = (total + point) % Q
        then.append((enc, a))
        s.log[name, i] = own
    yield
    for i, (enc, a) in enumerate(then):
        e = cols(enc)
        arc, borrow = [e[0] ^ e[10]] + list(a.v.reshape(k - 1, n)), 0 * e[0]
        for t in range(1, k):
            s.row("own", B, (name, i, t), [(1 ^ e[9 + t] ^ borrow, e[t - 1] ^ borrow)], borrow ^ arc[t] ^ e[10 + t] ^ e[t])
            borrow = arc[t] ^ e[10 + t] ^ e[t]
        words.append((e, arc))
    return total, words


def lifted(s, name, n, mod):
    rho = s.draw(Z, "src", name, n, mod=mod) & (mod - 1 if "points modulo 16" in s.drop else 15)
    e = s.gate("open", Z, name, [(rho, rho)], rho, mod=mod)
    yield
    if (e.e & 1).any():
        raise Stop("odd square")
    root = np.array([next((t for t in range(0, mod, 2) if (t * t + t) % mod == v), 0) for v in range(mod)])[e.e]
    unit = np.array([pow(-1 - 2 * t, -1, 16) for t in range(16)], np.uint8)[root]
    return Box(bit=low(rho), ring=Z.sub(rho, Z.const(root)) * unit[:, None] & 15)


def cores(n, S, dealers, nonce=True, b=18, bn=20, r=11, r2=9):
    """Section 3 on cores in the ring form: a new or carried block, a new nonce and one attempt. The matrix A is left out."""
    cell = (Q - 1) >> r

    def block(s):
        (xi, words), *lb = yield from par(dealt(s, "block", dealers, n, 4), *[lifted(s, ("lift", i), n, 16 >> i) for i in range(3)])
        line = yield from adder(s, "block", [e[23 - b:] + a for e, a in words], b + 4)
        m = line[b - 5:b]
        two = {x: s.gate("kept", B, ("mid", x), [(m[x[0]], m[x[1]])], 0 * m[0]) for x in ((0, 1), (0, 2), (1, 2), (3, 4))}
        top = [s.gate("kept", B, ("ring", i), [], line[b + i], mask=lb[i].bit) for i in range(3)]
        yield
        three = s.gate("kept", B, ("mid", 3), [(two[0, 1].v, m[2])], 0 * m[0])
        yield
        T = 8 * lift(line[b + 3]) & 15
        for i in range(3):
            T = Z.add(T, (Z.add(Z.const(top[i].e), (1 - 2 * top[i].e)[:, None] * lb[i].ring) << i) & 15)
        return dict(xi=xi, T=T, mono={(i,): m[i] for i in range(5)} | {x: y.v for x, y in two.items()} | {(0, 1, 2): three.v})

    def fresh(s):
        xi, words = yield from dealt(s, "nonce", dealers, n, 3)
        u = [s.draw(B, "src", ("u", j), 3 * n, j).reshape(3, n) for j in S]
        line = yield from adder(s, "nonce", [e[23 - bn:] + a for e, a in words], bn + 3, [[]] * bn + [[x[i] for x in u] for i in range(3)])
        g = [s.gate("open", B, ("g", i), [], line[bn + i]) for i in range(3)]
        yield
        return xi, word([x.e for x in g]), u

    def prog(s):
        new = not s.req["carried"]
        if len(set(dealers)) < len(dealers) and "distinct dealers" not in s.drop:
            raise Stop("roles")
        parts = [lifted(s, "carry", n, 16)] + [block(s)] * new + [fresh(s)] * nonce
        if new or nonce:
            s.start_link(sorted(set(dealers)))

            def later():
                yield
                yield from s.link()
            parts.append(later())
        done = yield from par(*parts)
        c, rho = done[1] if new else s.mem[s.req["carried"][0]], done[0]
        xi, g, u = done[1 + new] if nonce else (P.zero(n), None, None)
        Uq, Ur = s.draw(Z, "src", "U", n, into=P), s.draw(Z, "src", "U", n)
        wire = (xi * pow(8, -1, Q) + (Uq - c["xi"]) * pow(16, -1, Q)) % Q
        empty = lambda d: s.j > 0 and (s.j == s.req["fix"].get("void") or bool((d == Q - 1).any()))  # a void attempt sends zeros for its cells
        J = s.sum("J", n, S, lambda j: s.entry[j], wire, Q, lambda d: d // cell * (not empty(d)), 2**r2, lambda msgs: (sum(msgs) + len(S) // 2 + 2**(r - r2 - 1) >> r - r2) % 2**r2)
        void = [s.note(B, ("void", j), j, 1, lambda j=j: np.array([empty(J.d) if s.j else j == s.req["fix"].get("void")], np.uint8)) for j in S]
        yield

        def linear(ids, table):
            t = [x.astype(np.uint8) for x in table]
            for i in range(len(ids)):
                t = [x ^ t[k ^ 1 << i] if k >> i & 1 else x for k, x in enumerate(t)]
            return np.bitwise_xor.reduce([t[0]] + [t[k] * c["mono"][tuple(x for i, x in enumerate(ids) if k >> i & 1)] for k in range(1, len(t))])
        lo, hi = J.e & 7, J.e >> 3 & 3
        g1, g2, p2 = linear((0, 1, 2), [lo + k >= 8 for k in range(8)]), linear((3, 4), [hi + k >= 4 for k in range(4)]), linear((3, 4), [hi + k == 3 for k in range(4)])
        e = s.gate("kept", B, "carry in", [(p2, g1)], g2, mask=rho.bit)
        yield
        W = Z.add(Z.add(c["T"], Ur), Z.add(Z.const(e.e), (1 - 2 * e.e)[:, None] * rho.ring))
        key, tag = {v: s.draw(R, "src", ("key", v), 1, v) for v in S}, {}
        s.riders[s.r + 1] = lambda: tag.update({v: s.show("loose", R, ("tag", v), 1, lambda v=v: R.mul(key[v], pack16(W)), 2 * s.f + 1, to=v) for v in S})
        return dict(key=key, tag=tag, W=W, J=J.e, g=g, u=u, xi=xi, core=c["xi"], U=Uq, carry=[c] * new, void=[int(x.e[0]) for x in void], kappa=e.v)
    return prog


def leaders(n, b=19):
    """The nonce of Nunatak with leaders: each leader enters its group's sum and the upper bits of its dither less this sum."""
    def prog(s):
        V, ops = s.prep[-s.f:], []
        s.start_link(V)
        for i, p in enumerate(V):
            own, mine = s.know(P, "src", "xi", n, p, has=V[:i]), s.know(B, "src", ("u", p), 3 * n, p)
            enc = s.number(("F", p), p, n, lambda own=own: larger(own))
            a = [s.input(B, ("alpha", p, k), p, n, lambda mask, k=k, own=own, mine=mine: bits((word(mine.reshape(3, n)) - own) % 8, 3)[k]) for k in (1, 2)]
            s.ties.append((("tie", p), s.draw(P, "src", "xi", n, p, has=V[:i]), [(enc, lambda lam: lam)]))
            ops.append((enc, a, s.draw(B, "src", ("u", p), 3 * n, p).reshape(3, n)))
        zero = lambda: bits((s.piece(V, Z, "src", "arc", n, 8).astype(np.int64) << b) + (larger(s.piece(V, P, "src", "xi", n)) >> 23 - b), b + 3).ravel()
        last = list(s.of_set(B, V, zero, (b + 3) * n).reshape(b + 3, n))
        yield
        words = [cols(enc)[23 - b:] + [u[0] ^ cols(enc)[0] ^ cols(enc)[10], a[0].v, a[1].v] for enc, a, u in ops]
        line = (yield from par(adder(s, "add", words + [last], b + 3), s.link()))[0]
        g = [s.gate("open", B, ("g", i), [], line[b + i]) for i in range(3)]
        yield
        return dict(g=word([x.e for x in g]))
    return prog


MASK = [1, 2, 4, 1, 9, 18]  # a mask in [0, 36): four entered bits and two known bits
times = lambda M, x: (M * (x % Q) % Q).sum(-1) % Q
num_of = lambda x, w: sum(a * r.astype(np.int64) for a, r in zip(w, x.reshape(len(w), -1)))


def known(s, name, p, w, n=6):
    return Box(w=w, n=n, p=p, x=s.know(B, "src", name, len(w) * n, p), v=s.draw(B, "src", name, len(w) * n, p))


def whole_leaders(S, last, b=19, bp=15):
    """The whole batch of leaders on six places: a new or reused nonce, one attempt, own claims, three kinds of tie and loose tags. 'last' holds the points of a key."""
    n, WM, y0 = 6, MASK, 2 * G + 1 - G1
    A = values(P, n * n, None, "matrix").reshape(n, n)
    back = lambda k: lambda lam: np.array([k * times(A.T, x) % Q for x in lam])

    def prog(s):
        V, new = s.prep[-s.f:], not s.req["carried"]
        old = None if new else s.mem[s.req["carried"][0]]
        if old and "rules of use" not in s.drop and s.j and (old["S"] != S or old["V"] != V or (old["g"] != s.req["fix"]["g"]).any()):
            raise Stop("rules of use")
        s.start_link(V)
        xi, own, u, F_, al, xp, Fp, ap, up, m, mp, cy = ({} for _ in range(12))
        for i, p in enumerate(V):
            if new:
                own[p], xi[p], u[p] = s.know(P, "src", "xi", n, p, has=V[:i]), s.draw(P, "src", "xi", n, p, has=V[:i]), known(s, ("u", p), p, [1, 2, 4])
                F_[p] = s.number(("F", p), p, n, lambda p=p: larger(own[p]))
                al[p] = [s.input(B, ("alpha", p, k), p, n, lambda mask, k=k, p=p: bits((num_of(u[p].x, [1, 2, 4]) - own[p]) % 8, 3)[k]) for k in (1, 2)]
                s.ties.append((("tie", p), xi[p], [(F_[p], lambda lam: lam)]))
            else:
                own[p], xi[p], u[p] = old["own"][p], old["xi"][p], old["u"][p]
            up[p] = known(s, ("u'", p), p, [1, 2, 4, 8])
            hi, hp = known(s, ("mk", p), p, WM[4:]), known(s, ("mk'", p), p, WM[4:])
            enter = lambda x: np.minimum(x, 7) + 8 * (x == 8)
            lo = s.number(("m", p), p, n, lambda p=p: enter(s.entry[p][0]), WM[:4])
            lp = s.number(("m'", p), p, n, lambda p=p: enter(s.entry[p][1]), WM[:4])
            m[p], mp[p] = (lo, hi), (lp, hp)
            val = lambda p=p, hi=hi, hp=hp: (2 * times(A, own[p] - num_of(u[p].x, [1, 2, 4])) - 16 * times(A, s.entry[p][0] + num_of(hi.x, WM[4:])) + 16 * (s.entry[p][1] + num_of(hp.x, WM[4:])) + num_of(up[p].x, [1, 2, 4, 8])) % Q
            xp[p] = s.input(P, ("xi'", p), p, n, lambda mask, val=val: s.do("xi'", val()))
            Fp[p] = s.number(("F'", p), p, n, lambda val=val: larger(s.do("xi'", val())))

            def arcs(p=p, val=val):
                v, uu = s.do("xi'", val()), num_of(up[p].x, [1, 2, 4, 8])
                a, f = (uu - v) % 16, larger(v)
                L, Rr = [((a & (2**k - 1)) + (f & (2**k - 1))) >> k for k in (1, 2)], [((uu & (2**k - 1)) + (f >> 10 & (2**k - 1))) >> k for k in (1, 2)]
                return np.concatenate([bits(a, 4)[1:].ravel()] + [x.astype(np.uint8) for x in L + Rr])
            ap[p] = s.input(B, ("alpha'", p), p, 7 * n, lambda mask, arcs=arcs: arcs())
        mine = s.j not in V
        if new:
            x0 = s.piece(V, P, "src", "xi", n) if mine else None
            u0 = word(s.piece(V, B, "src", "u0", 3 * n).reshape(3, n)) if mine else None
            zero = list(s.of_set(B, V, lambda: bits((((u0 - x0) % 8) << b) + (larger(x0) >> 23 - b), b + 3).ravel(), (b + 3) * n).reshape(b + 3, n))
        else:
            x0, u0 = old["zero"]  # a value of a set reads carried values of the same set
        yield
        maj = lambda x, y, z: ([(x ^ z, y ^ z)], z)
        words, wordsp = [], []
        for p in V:
            if new:
                e, (u_0, u_1, u_2), a1, a2 = cols(F_[p]), u[p].v.reshape(3, n), al[p][0].v, al[p][1].v
                a0 = u_0 ^ e[0] ^ e[10]
                d = a1 ^ e[1] ^ u_1 ^ e[11]
                s.row("own", B, ("a1", p), [(a0, e[0]), (u_0, e[10])], d)
                # carry terms: d (x + 1) + cL + u0 F10 F0, with u0 F10 F0 = d F0 + u0 F0 + F10 F0 + F0
                s.row("own", B, ("a2", p), [(a1, e[1]), (u_1, e[11]), (d, a1 ^ e[1] ^ 1), (a0, e[0]), (d ^ u_0 ^ e[10] ^ 1, e[0])], a2 ^ e[2] ^ u_2 ^ e[12])
                words.append(e[23 - b:] + [a0, a1, a2])
            e, w, (a1, a2, a3, L1, L2, R1, R2) = cols(Fp[p]), up[p].v.reshape(4, n), ap[p].v.reshape(7, n)
            a0 = w[0] ^ e[0] ^ e[10]
            s.row("own", B, ("L1", p), [(a0, e[0])], L1)
            s.row("own", B, ("R1", p), [(w[0], e[10])], R1)
            s.row("own", B, ("c1", p), [], a1 ^ e[1] ^ L1 ^ w[1] ^ e[11] ^ R1)
            s.row("own", B, ("L2", p), maj(a1, e[1], L1)[0], L1 ^ L2)
            s.row("own", B, ("R2", p), maj(w[1], e[11], R1)[0], R1 ^ R2)
            s.row("own", B, ("c2", p), [], a2 ^ e[2] ^ L2 ^ w[2] ^ e[12] ^ R2)
            s.row("own", B, ("c3", p), maj(a2, e[2], L2)[0] + maj(w[2], e[12], R2)[0], L2 ^ R2 ^ a3 ^ e[3] ^ w[3] ^ e[13])
            wordsp.append(e[23 - bp:] + [a0, a1, a2, a3])
            s.ties.append((("tie'", p), xp[p].v, [(Fp[p], lambda lam: lam)]))
            s.ties.append((("form", p), (xp[p].v - 2 * times(A, xi[p])) % Q, [(u[p], back(-2)), (m[p][0], back(-16)), (m[p][1], back(-16)), (mp[p][0], lambda l: 16 * l), (mp[p][1], lambda l: 16 * l), (up[p], lambda l: l)]))

        def main():
            if new:
                line = yield from adder(s, "add", words + [zero], b + 3)
                dig = []
                for i in range(3):
                    dig.append(s.gate("open", B, ("g", i), [], line[b + i]))
                yield
                g = word([x.e for x in dig])
            else:
                g = s.req["fix"]["g"]
            if mine:
                m0, m0p, u0p = (num_of(s.piece(V, B, "src", t, 6 * n), [1, 2, 4, 1, 9, 18]) for t in ("m0", "m0'")), None, word(s.piece(V, B, "src", "u0'", 4 * n).reshape(4, n))
                m0, m0p = m0
                z = (2 * times(A, x0 - u0) - 16 * times(A, 2 * G * g + y0 + m0) + 16 * (m0p + G2) + u0p) % Q
            zp = list(s.of_set(B, V, lambda: bits((((u0p - z) % 16) << bp) + (larger(z) >> 23 - bp), bp + 4).ravel(), (bp + 4) * n).reshape(bp + 4, n))
            w = yield from adder(s, "add'", wordsp + [zp], bp + 4)
            x = (sum(xp[p].v for p in V) + s.of_set(P, V, lambda: z, n)) % Q
            U1 = (s.of_set(P, V, lambda: u0p, n), s.of_set(P, V, lambda: m0, n), s.of_set(P, V, lambda: m0p, n), s.of_set(P, V, lambda: u0, n))
            return g, np.array(w[bp:]), x, U1
        (g, w, x, U1), _ = yield from par(main(), s.link())
        tot = (sum(xi.values()) + s.of_set(P, V, lambda: x0, n)) % Q
        tag = {}

        def ride():
            for v in S:
                kap, key = s.draw(K, "src", ("kappa", v), 1, v), s.draw(F, "src", ("K", v), 1, v)
                tag[v] = (s.show("loose", K, ("top", v), 1, lambda kap=kap: K.dot(kap, pack(w.ravel())), 2 * s.f + 1, to=v),
                          s.show("loose", F, ("sigma", v), 1, lambda key=key: F.mul(key, slots(last[s.j])), 2 * s.f + 1, to=v),
                          s.show("loose", F, ("nonce", v), 1, lambda key=key: F.mul(key, slots(tot)), 2 * s.f + 1, to=v))
        s.riders[s.r + 1] = ride
        keep = dict(S=S, V=V, g=g, own=own, xi=xi, u=u, zero=(x0, u0))
        return dict(g=g, w=w, x=x, xi=tot, u=u, up=up, m=m, mp=mp, zero=U1, A=A, carry=[keep] * new)
    return prog


def roots(s, name, n):
    """A bit from an opened square."""
    a = s.draw(P, "src", name, n)
    e = s.gate("open", P, name, [(a, a)], 0 * a)
    yield
    if (powq(e.e, (Q - 1) // 2) != 1).any():
        raise Stop("no root")
    odd, z = 1023, powq(np.array([5]), 1023)
    x, t = powq(e.e, (odd + 1) // 2), powq(e.e, odd)
    for i in range(12, 0, -1):  # Tonelli and Shanks
        flip = powq(t, 2**(i - 1)) != 1
        x, t, z = np.where(flip, x * z % Q, x), np.where(flip, t * z % Q * z % Q, t), z * z % Q
    return (a * powq(np.minimum(x, Q - x), Q - 2) + 1) % Q * ((Q + 1) // 2) % Q


def trits(s, name, n):
    """Keep a square, open a cube."""
    a = s.draw(P, "src", name, n)
    two = s.gate("kept", P, (name, 2), [(a, a)], 0 * a)
    yield
    three = s.gate("open", P, (name, 3), [(two.v, a)], 0 * a)
    yield
    if (powq(three.e, (Q - 1) // 3) != 1).any():
        raise Stop("no cube")
    inv = powq(powq(three.e, 1862315), Q - 2)
    return (a * inv - two.v * inv % Q * inv) % Q * pow(1898495, -1, Q) % Q


def exact(n, S):
    """Joint masks from a square and a cube, masks of signers in range by their weights, and a sum that a tie tests."""
    A = values(P, n * n, None, "matrix").reshape(n, n)
    times = lambda M, x: (M * (x % Q) % Q).sum(-1) % Q

    def prog(s):
        s.start_link(S)
        m = {j: s.number(("m", j), j, n, lambda j=j: np.minimum(s.entry[j], 7) + 8 * (s.entry[j] == 8), [1, 2, 4, 1]) for j in S}
        bit, trit = yield from par(roots(s, "bit", n), trits(s, "trit", n))
        core = s.draw(P, "src", "core", n)
        wire = (-times(A, 9 * (3 * bit + trit + 1)) - core) % Q
        read = lambda j: sum(w * x.astype(np.int64) for w, x in zip(m[j].w, m[j].x.reshape(4, n)))
        D = s.sum("D", n, S, lambda j: -times(A, read(j)), wire, Q, lambda d: d, Q, lambda msgs: sum(msgs) % Q)
        yield
        s.ties.append((("tie", "D"), (D.e - wire) % Q, [(m[j], lambda lam: np.array([-times(A.T, x) for x in lam])) for j in S]))
        yield from s.link()
        return dict(D=D.e, wire=wire, bit=bit, trit=trit, A=A)
    return prog


def keygen(S, n=256, loose=False):
    """One batch: s1 from entered pieces, s2 from trits, then rho, then t. Sigma is kept, or loose on the last round."""
    def prog(s):
        piece = [s.input(P, ("s1", j), j, 5 * n, lambda mask, j=j: s.entry[j] % Q) for j in s.prep]
        t = yield from trits(s, "s2", 12 * n)
        rho = s.gate("open", B, "rho", [], s.draw(B, "src", "rho", 256))
        yield
        s1, s2, A = sum(p.v for p in piece) % Q, (3 * t[:6 * n] + t[6 * n:]) % Q, expand_a(np.packbits(rho.e).tobytes())
        image = intt(mat(A, ntt(s1.reshape(5, n)))).ravel() if n == 256 else np.resize(s1, 6 * n)
        tt, e = s.gate("open", P, "t", [], (image + s2) % Q), len(slots(s2))
        key, sigma = {v: s.draw(F, "src", ("K", v), e, v) for v in S}, {}
        if loose:
            s.riders["last"] = lambda: sigma.update({v: s.show("loose", F, ("sigma", v), e, lambda v=v: F.mul(key[v], slots(s2)), 2 * s.f + 1) for v in S})
        else:
            sigma = {v: s.gate("kept", F, ("sigma", v), [(key[v], slots(s2))], F.zero(e)) for v in S}
        yield
        return dict(rho=np.packbits(rho.e).tobytes(), t=tt.e, s1=s1, s2=s2, sigma=sigma, K=key, own=s.know(F, "src", ("K", s.j), e, s.j) if s.j else None)
    return prog


def small(n, hidden):
    """n products of drawn bits, whose right factors are a few hidden bits."""
    def prog(s):
        x, y = s.draw(B, "src", "x", n), s.draw(B, "src", "y", hidden)
        z = s.gate("kept", B, "z", [(x, np.resize(y, n))], 0 * x)
        yield
        return dict(x=x, y=y, z=z.v)
    return prog


def opening(n, places=4):
    """Covered places: the bits of E + rho open in turn, and each is a public factor of the next, as in the engine for coins."""
    def prog(s):
        E, own = s.draw(B, "src", "E", places * n).reshape(places, n), [s.draw(B, "src", ("rho", j), places * n, j).reshape(places, n) for j in s.prep[:s.f + 1]]
        w = yield from adder(s, "sum", [list(x) for x in own], places)
        d = []
        for l in range(places):
            d.append(s.gate("open", B, ("d", l), [(w[l - 1], E[l - 1])] * (l > 0), w[l] ^ E[l] ^ ((1 ^ d[-1].e) * (w[l - 1] ^ E[l - 1]) if l else 0 * E[0])))
            yield
        return dict(d=word([x.e for x in d]), E=E)
    return prog


def top(party, out, S, k, view, lie=None, drop=()):
    """Top after the message: sums under pads that read the message, and a tag for each signer. Gives the reply and the verdicts."""
    L = lambda j: weight(0, 0, j, S)
    label = lambda j, *x: ("top", out[j].digest, k, 0 if "message in pads" in drop else view[j]) + x
    n = out[S[0]].w.shape[2]
    w = np.bitwise_xor.reduce([B.pr(B.mul(L(j), out[j].w[:, k].ravel())) ^ party[j].pads(B, 4 * n, None, S, *label(j)) for j in S])
    share = lambda j, v: K.sc(L(j), out[j].top[v].mu[k:k + 1]) ^ party[j].pads(K, 1, None, S, *label(j, v))
    tags = {v: np.bitwise_xor.reduce([share(j, v) for j in S if j != v]) for v in S}
    if lie:
        w, tags = lie(w, tags)
    form = lambda v: "form" in drop or (fits(w, B, 4 * n) and fits(tags[v], K, 1))
    key = lambda v: out[v].own[v].reshape(-1, len(pack(w)), 5)
    ok = {v: bool(form(v) and (out[v].top[v].e[k] ^ tags[v] ^ share(v, v) == K.dot(key(v)[k % len(key(v))], pack(w))).all()) for v in S}
    return w, ok


def low_part(party, out, key, S, k, view, c, lie=None, drop=()):
    """Low: the sum of x - 16 c s2 under pads that read the message and w1, and a tag for each signer. 'view' gives each signer's message and w1."""
    L, ch = lambda j: weight(2, 0, j, S), ntt(c)
    label = lambda j, *x: ("low", out[j].digest, k, view[j][0], 0 if "w1 in pads" in drop else view[j][1]) + x
    point = lambda j: (out[j].x[k] - 16 * intt(ch * ntt(key[j].s2.reshape(6, 256)) % Q).ravel()) % Q
    sent = {j: (L(j) * point(j) + party[j].pads(P, 1536, Q, S, *label(j))) % Q for j in S}
    psi = sum(sent.values()) % Q
    share = lambda j, v: (F.sc(L(j), (out[j].low[v].mu[k:k + 1] - 16 * F.total(F.sc(ch, key[j].sigma[v].v))) % Q) + party[j].pads(F, 1, None, S, *label(j, v))) % Q
    told = lie(psi) if lie else psi
    form = "form" in drop or fits(told, P, 1536)
    ok = {v: bool(form and ((out[v].low[v].e[k] + sum(share(j, v) for j in S)) % Q == F.dot(key[v].own, slots(told))).all()) for v in S}
    return told, ok, sent


def by_blinds(party, out, S, told, move=None, drop=()):
    """Step 8 of cores by blinds, on the top: each signer is the target of a zero test on W less the value that it was told."""
    if "form" not in drop and not all(fits(told[j], Z, len(out[j].W)) for j in S):
        return []
    digest = {j: H("last", out[j].digest, told[j]) for j in S}
    chi = lambda j: values(R, len(told[j]), None, "chi", digest[j])
    wire = {j: R.total(R.sc(Z.sub(out[j].W, Z.const(told[j])), chi(j))) for j in S}
    m = {j: {v: R.add(R.sc(weight(1, 0, j, S), R.mul(party[j].draw(R, "step 8", 0 if "target in blinds" in drop else v, 1), wire[j])), party[j].pads(R, 1, None, S, "check", digest[j], v)) for v in S} for j in S}
    reply = {v: R.total(np.concatenate([m[j][v] for j in S if j != v])) for v in S}
    if move:
        move(reply, m)
    return [v for v in S if ("form" in drop or fits(reply[v], R, 1)) and not R.add(reply[v], m[v][v]).any()]
