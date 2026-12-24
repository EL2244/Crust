"""Small programs and the ring form on cores for seed_engine_inputs.py (rows B7 to B14 of proofs/seed-engine.md). The matrix A is left out, and a line of ones serves all places."""
from _seed_inputs_engine import *

CELL = (Q - 1) >> 11


def inputs(n):
    """Inputs only: no row and no tie."""
    def prog(s):
        x = [s.input(B, ("x", p), p, n, lambda mask, p=p: s.know(B, "src", ("own", p), n, p)) for p in s.prep]
        yield
        return dict(x=np.bitwise_xor.reduce([v.v for v in x]))
    return prog


def lift_bit(s, name, n, mod):
    rho = s.draw(Z, "src", name, n, mod=mod)
    sent = mod if s.on("B8 terms modulo 2^n") else 16
    box = s.show("open", Z, name, n, lambda: Z.add(Z.mul(rho, rho), rho), 2 * s.f + 1, mod=sent)
    yield
    e = box.e & mod - 1
    s.test("B9 even", not (e & 1).any())
    s.row("open", Z, name, [(rho, rho)], Z.sub(rho, Z.const(e)), mod)
    root = np.array([next((t for t in range(0, mod, 2) if (t * t + t) % mod == v), 0) for v in range(mod)])[e]
    unit = np.array([pow(-1 - 2 * t, -1, 16) for t in range(16)], np.uint8)[root]
    return Box(bit=low(rho), ring=Z.sub(rho, Z.const(root)) * unit[:, None] & 15)


def squares(n):
    def prog(s):
        yield from lift_bit(s, "r", n, 16)
        return {}
    return prog


def lifted_wire(e, rho): return Z.add(Z.const(e), (1 - 2 * e)[:, None] * rho.ring)


def ring(n, S, dealers, groups, b=18, r=11):
    """One new or carried block for each attempt, on n places in all. groups lists the middle digits, lowest first."""
    mid = sum(map(len, groups))
    r2 = mid + 4

    def block(s):
        mods = [16 >> i if s.on("B7 moduli") else 4 for i in range(3)]
        (xi, words), *lb = yield from par(dealt(s, "block", dealers, n, 4), *[lift_bit(s, ("lift", i), n, m) for i, m in enumerate(mods)])
        line = yield from adder(s, "block", [e[23 - b:] + a for e, a in words], b + 4)
        m, mono = line[b - mid:b], {}
        two = {x: s.gate("kept", B, ("mid", x), [(m[x[0]], m[x[1]])], 0 * m[0]) for g in groups for x in combinations(g, 2)}
        top_ = [s.gate("kept", B, ("ring", i), [], line[b + i], mask=lb[i].bit) for i in range(3)]
        yield
        three = {g: s.gate("kept", B, ("mid", g), [(two[g[:2]].v, m[g[2]])], 0 * m[0]) for g in groups if len(g) == 3}
        yield
        T = 8 * lift(line[b + 3]) & 15
        for i in range(3):
            T = Z.add(T, (lifted_wire(top_[i].e, lb[i]) << i) & 15)
        s.log["bits"] = line[b:]
        return dict(xi=xi, T=T, mono={(i,): m[i] for i in range(mid)} | {x: y.v for x, y in (two | three).items()}), lb[0]

    def prog(s):
        new = not s.req["carried"]
        parts = [lift_bit(s, "carry", n, 16)]
        if new:
            s.start_link(sorted(dealers))

            def later():
                yield
                yield from s.link()
            parts += [block(s), later()]
        done = yield from par(*parts)
        c, first = done[1] if new else (s.mem[s.req["carried"][0]], None)
        rho = done[0] if s.on("B7 a lifted bit for each place") or not new else first
        owner = None if s.on("B12 the dither over all sets") else S[-1]
        U_ = s.draw(Z, "src", "U", n, owner, into=P), s.draw(Z, "src", "U" if s.on("B12 the same pieces in both rings") else "U'", n, owner)
        Uq, Ur = c.setdefault("U", U_) if not s.on("B12 a new dither") else U_
        wire = (Uq - c["xi"]) * pow(16, -1, Q) % Q
        J = s.sum("J", n, S, lambda j: s.entry[j], wire, Q, lambda d: d // CELL % 2**r, 2**r2, lambda msgs: (sum(msgs) + len(S) // 2 + 2**(r - r2) // 2 >> r - r2) % 2**r2)
        yield

        def linear(ids, table):
            t = [x.astype(np.uint8) for x in table]
            for i in range(len(ids)):
                t = [x ^ t[k ^ 1 << i] if k >> i & 1 else x for k, x in enumerate(t)]
            return np.bitwise_xor.reduce([t[0]] + [t[k] * c["mono"][tuple(x for i, x in enumerate(ids) if k >> i & 1)] for k in range(1, len(t))])
        part = [(g, J.e >> g[0] & 2**len(g) - 1, 2**len(g)) for g in groups]
        gen = [linear(g, [x + k >= top_ for k in range(top_)]) for g, x, top_ in part]
        if len(groups) == 1 and not s.on("B11 a kept place for one group"):
            W, bit = Z.add(Z.add(c["T"], Ur), lift(gen[0])), gen[0]
        else:
            g, x, top_ = part[-1]
            e = s.gate("kept", B, "carry in", [(linear(g, [x + k == top_ - 1 for k in range(top_)]), gen[0])] * (len(groups) - 1), gen[-1], mask=rho.bit)
            yield
            W, bit = Z.add(Z.add(c["T"], Ur), lifted_wire(e.e, rho)), e.v
        return dict(W=W, J=J.e, xi=c["xi"], U=Uq, T=c["T"], bit=bit, carry=[c], grid=r - r2, mid=mid)
    return prog


class Ties(list):
    """The ties of the secret rounding."""

    def __init__(t, s): t.s = s

    def append(t, x):
        if t.s.on("B2 a tie for each value"):
            super().append(x)
