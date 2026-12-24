"""One batch of the packed adder on transfers, with signers that take messages (proofs/nunatak-ot-engine.md).

Fields, codes, hash trees, commitments, coins, digests, matrices modulo q, parities and tags are real. Transfers, tags on trees and channels are ideal objects.
A weight in an extension field acts on rows over the small field coordinate by coordinate, so each test runs as that many tests with weights of their own.
Use: Layout (sizes), Program (wires, relation, tags; adders() builds trees of adders), Session (ideal parts), Signer (Tables A and B), Batch (an honest coordinator with hooks).
"""
import functools
import hashlib
import itertools

import numpy as np
from numba import njit

from _inputs_kit import Party, Refused

Q = 8380417


def hsh(n, names, *data):
    x = hashlib.shake_256(repr(names).encode())
    for d in data:
        d = d if isinstance(d, bytes) else np.ascontiguousarray(d, np.int64).tobytes()
        x.update(len(d).to_bytes(8, "little") + d)
    return x.digest(n)


def rng_of(names, seed): return np.random.default_rng(int.from_bytes(hsh(16, names, seed), "little"))


@njit(cache=True)
def _matmul(a, lb, log, exp):
    out = np.zeros((a.shape[0], lb.shape[1]), np.int32)
    for r in range(a.shape[0]):
        for i in range(a.shape[1]):
            if a[r, i]:
                la = log[a[r, i]]
                for j in range(lb.shape[1]):
                    out[r, j] ^= exp[la + lb[i, j]]
    return out


class Field:
    """GF(2^n) with an embedding of kappa bits: psi(phi(a) phi(b)) = a AND b."""

    def __init__(f, n):
        f.n, f.poly, size = n, {17: (1 << 17) | 9, 4: 19}[n], 1 << n
        f.size, exp, x = size, np.zeros(4 * size, np.int32), 1
        f.log = np.zeros(size, np.int32)
        for i in range(size - 1):
            exp[i] = exp[i + size - 1] = x
            f.log[x] = i
            x = (x << 1) ^ (f.poly if x >> (n - 1) else 0)
        f.exp, f.log[0] = exp, 2 * size  # A zero factor reads the zero part of the table.
        a = np.arange(size)
        if n == 4:
            f.kappa, f.phi, f.psi = 1, np.array([0, 1], np.int32), (a & 1).astype(np.int32)
            return
        par = lambda v: functools.reduce(lambda s, i: s ^ (v >> i & 1), range(17), 0 * v)
        def red(v, m):
            for i in range(16, 2, -1):
                v = v ^ (v >> i & 1) * (m << (i - 3))
            return v
        r1, r2 = red(a, 11), red(a, 13)
        read = lambda top: (a & 1) | par(a) << 1 | (a >> top & 1) << 2 | (r1 & 1) << 3 | par(r1) << 4 | (r2 & 1) << 5 | par(r2) << 6
        f.kappa, f.psi, f.phi = 7, read(16).astype(np.int32), np.zeros(128, np.int32)
        short = np.flatnonzero((a < 512) & (r1 < 4) & (r2 < 4))
        f.phi[read(8)[short]] = short

    def mul(f, a, b):
        la, lb = f.log[a], f.log[b]
        return f.exp[np.minimum(la + lb, 2 * f.size)]
    def inv(f, a): return f.exp[f.size - 1 - f.log[a]]
    def dot(f, a, b): return _matmul(np.ascontiguousarray(a, np.int32), np.ascontiguousarray(f.log[b]), f.log, f.exp)
    def prod(f, a): return np.where((a == 0).any(-1), 0, f.exp[f.log[a].astype(np.int64).sum(-1) % (f.size - 1)])
    def fold(f, parts):
        """The sum of x^b times part b, along the last axis."""
        acc = np.zeros(parts.shape[:-1], np.int32)
        for b in range(f.n - 1, -1, -1):
            acc = (acc << 1) ^ (acc >> (f.n - 1)) * f.poly ^ parts[..., b]
        return acc
    def lagrange(f, src, dst):
        """The matrix that takes values at src to values at dst."""
        d = src[:, None] ^ src[None, :]
        np.fill_diagonal(d, 1)
        w, e = f.inv(f.prod(d)), src[:, None] ^ dst[None, :]
        out = f.mul(f.mul(f.prod(e.T)[None, :], w[:, None]), f.inv(np.maximum(e, 1)))
        return np.where(e == 0, 1, out).astype(np.int32)
    def pack(f, bits): return f.phi[(bits.reshape(*bits.shape[:-1], -1, f.kappa) << np.arange(f.kappa)).sum(-1)]
    def unpack(f, s): return (f.psi[s][..., None] >> np.arange(f.kappa) & 1).reshape(*s.shape[:-1], -1)


field = functools.cache(Field)


@njit(cache=True)
def _ntt(a, root):
    n = a.shape[1]
    pw = np.ones(n, np.int64)
    for i in range(1, n):
        pw[i] = pw[i - 1] * root % Q
    for r in range(a.shape[0]):
        x, j = a[r], 0
        for i in range(1, n):
            bit = n >> 1
            while j & bit:
                j ^= bit
                bit >>= 1
            j |= bit
            if i < j:
                x[i], x[j] = x[j], x[i]
        h = 1
        while h < n:
            st = n // (2 * h)
            for s in range(0, n, 2 * h):
                for k in range(h):
                    u, v = x[s + k], x[s + k + h] * pw[k * st] % Q
                    x[s + k], x[s + k + h] = (u + v) % Q, (u - v) % Q
            h *= 2
    return a


@njit(cache=True)
def mmq(a, b):
    out = np.zeros((a.shape[0], b.shape[1]), np.int64)
    for r in range(a.shape[0]):
        for i in range(a.shape[1]):
            x = a[r, i]
            if x:
                for j in range(b.shape[1]):
                    out[r, j] += x * b[i, j]
            if i & 65535 == 65535 or i == a.shape[1] - 1:
                for j in range(b.shape[1]):
                    out[r, j] %= Q
    return out


def ntt(a, inverse=False):
    n = a.shape[1]
    out = _ntt(np.array(a, np.int64) % Q, pow(10, (Q - 1) // n * (n - 1 if inverse else 1), Q))
    return out * pow(n, -1, Q) % Q if inverse else out


class Layout:
    """K secrets, open + slack random values, M columns. e tests over the binary field, r modulo q. miss is the most that a coin may miss."""

    def __init__(y, n=17, K=20, open=16, slack=4, M=200, e=2, parities=16, k0=64, cols=24, r=2, miss=2.0 ** -11, rand=None):
        f = y.f = field(n)
        y.K, y.open, y.P, y.M, y.e, y.par, y.k0, y.cols, y.r, y.miss = K, open, open + slack, M, e, parities, k0, cols, r, miss
        y.args = (n, K, open, slack, M, e, parities, k0, cols, r, rand)
        y.rand = cols if rand is None else rand
        y.n1, y.n2, y.slots, y.msg, y.n0 = K + y.P, 2 * (K + y.P) - 1, f.kappa * K, k0 - y.rand, 8 * k0
        y.sec, y.col = np.arange(K, dtype=np.int32), np.arange(K, K + M, dtype=np.int32)
        y.enc = f.lagrange(np.arange(y.n1, dtype=np.int32), y.col)  # The random values of a row are its first P symbols.
        y.ext = {d: f.lagrange(y.col[:d], y.col) for d in (y.n1, y.n2)}
        y.dec = {d: f.lagrange(y.col[:d], y.sec) for d in (y.n1, y.n2)}
        y.z = f.prod(y.col[:, None] ^ y.sec[None, :])
        y.zx = f.mul(y.z, f.exp[f.log[y.col].astype(np.int64) * (y.P - 1) % (f.size - 1)])
        y.shift = np.array([pow(10, i, Q) for i in range(y.n0)], np.int64)
        y.unshift = np.array([pow(10, -i, Q) for i in range(y.n0)], np.int64)

    def sound(y, miss=None):
        """miss is the bound of the signer that tests, for a layout that came in a message."""
        D, miss = min(y.M - y.n2 + 1, (y.M - y.n1) // 2), miss or y.miss
        return y.K >= y.P - 1 and y.P >= y.open and D > 0 and (1 - D / y.M) ** y.open <= miss and y.rand >= y.cols and (5 / 8) ** y.cols <= miss and y.M / y.f.size ** y.e <= miss

    def rows(y, secrets, rng): return y.f.dot(np.hstack([secrets, rng.integers(0, y.f.size, (len(secrets), y.P))]), y.enc)
    def public(y, bits):
        s = y.f.pack(bits.reshape(-1, y.slots))
        return y.f.dot(s, y.enc[:y.K])
    def word(y, poly): return y.f.dot(poly, y.ext[poly.shape[1]])
    def secrets(y, poly): return y.f.dot(poly, y.dec[poly.shape[1]])
    def told(y, x, d):
        """The secrets of a row as it came. A polynomial of degree below M + K comes as its values on all columns and then at the secret points."""
        return x[:, y.M:] if x.shape[1] == y.M + y.K else y.secrets(x[:, :d])
    def inside(y, w, d): return bool((y.word(w[:, :d]) == w).all())
    def free(y, r1, r2): return y.f.mul(y.z, r1) ^ y.f.mul(y.zx, r2)
    def values(y, coef):
        """Values on the columns modulo q, a coset of the subgroup of order 8 k0."""
        c = np.zeros((len(coef), y.n0), np.int64)
        c[:, :coef.shape[1]] = coef
        return ntt(c * y.shift % Q)
    def coefs(y, vals, d): return (ntt(vals, True) * y.unshift % Q)[:, :d]
    def grid(y, entries):
        out = np.zeros(-(-len(entries) // y.msg) * y.msg, np.int64)
        out[:len(entries)] = entries
        return out.reshape(-1, y.msg)
    def matrix(y, entries, rng):
        g = y.grid(entries)
        return y.values(ntt(np.hstack([g, rng.integers(0, Q, (len(g), y.rand))]), True))
    def spread(y, coef, at=None):
        """Values of the polynomials with these values at the message places and zero at the random ones."""
        g = y.grid(coef)
        c = ntt(np.hstack([g, np.zeros((len(g), y.rand), np.int64)]), True)
        return y.values(c) if at is None else y.at(c, at)
    def at(y, coef, cols):
        x = 10 * np.array([pow(10, (Q - 1) // y.n0 * int(c), Q) for c in cols], np.int64) % Q
        pw = np.ones((coef.shape[1], len(cols)), np.int64)
        for i in range(1, len(pw)):
            pw[i] = pw[i - 1] * x % Q
        return mmq(np.ascontiguousarray(coef), pw)


class Tree:
    """A hash tree over salted columns. Each hash reads the names, the level and the place."""

    def __init__(t, names, rows, rng):
        t.names, t.rows, t.salts = names, rows, [rng.bytes(32) for _ in range(rows.shape[1])]
        cols = np.ascontiguousarray(rows.T)
        level = [hsh(48, (names, 0, p), t.salts[p], cols[p]) for p in range(len(cols))]
        level += [level[-1]] * ((1 << (len(level) - 1).bit_length()) - len(level))
        t.levels = [level]
        while len(level) > 1:
            level = [hsh(48, (names, len(t.levels), i), level[2 * i], level[2 * i + 1]) for i in range(len(level) // 2)]
            t.levels.append(level)
        t.root = level[0]

    def open(t, cols): return dict(sym=t.rows[:, cols], salt=[t.salts[p] for p in cols], path=[[lv[(p >> i) ^ 1] for i, lv in enumerate(t.levels[:-1])] for p in cols])

    @staticmethod
    def fits(names, root, cols, o):
        for k, p in enumerate(cols):
            x = hsh(48, (names, 0, int(p)), o["salt"][k], o["sym"][:, k])
            for i, sib in enumerate(o["path"][k]):
                x = hsh(48, (names, i + 1, int(p) >> (i + 1)), *((sib, x) if p >> i & 1 else (x, sib)))
            if x != root:
                return False
        return True


class Session:
    """The ideal parts of one session: transfers and tags. shapes lists the matrices of forms e_t (trees by block size); digits lists the size of each set."""

    def __init__(s, net, T, shapes=(), digits=()):
        s.net, s.T, s.name, s.shapes, s.calls, s.tags, s.used = net, T, net.rng.bytes(16), [np.array(e, np.int64) for e in shapes], {}, {}, set()
        s.digits = {h: [np.array([net.rng.integers(0, d) for d in ds], np.int64) for ds in digits] for h in range(T)}

    def bid(s, *request): return hsh(64, ("bid", *request), s.name)

    def link(s, who, label, role, count, n):
        """A call of the link. The label holds sender and receiver. An end takes a label once."""
        if (who, label, role) in s.used:
            raise Refused("fields")
        s.used.add((who, label, role))
        key = (label, count)
        if key not in s.calls:
            g = rng_of("link", s.net.rng.bytes(16))
            s.calls[key] = g.integers(0, 1 << n, (2, count), dtype=np.int32), g.integers(0, 2, count, dtype=np.int8)
        m, r = s.calls[key]
        return m if role == "send" else (r, np.where(r, m[1], m[0]))

    def tag(s, j, h, label, shape, x):
        """The prover enters one vector for each tree and gets its tags."""
        if (j, h, label, shape) in s.tags:
            raise Refused("fields")
        m = s.net.rng.integers(0, Q, x.shape)
        s.tags[j, h, label, shape] = (m - s.digits[h][shape][:, None] * x) % Q
        return m

    def keys(s, j, h, label, shape): return s.tags.get((j, h, label, shape))


class Wire:
    """A sum of inputs, gates and public vectors. A public vector is a pair (names of outputs, function of the outputs)."""

    def __init__(w, n, atoms=(), pub=()): w.n, w.atoms, w.pub = n, frozenset(atoms), tuple(pub)
    def __xor__(w, v): return Wire(w.n, w.atoms ^ v.atoms, w.pub + v.pub)


class Program:
    """draw(j, rng) gives values. extra[j] lists (name, length, is bit, function of values and outputs). A form is a list of (entry, coefficient), where an entry is an input
    or the name of an extra entry, and a coefficient is a number, a vector, or the adjoint of a linear map. rel[j] lists (form or a function of the outputs that gives it, length, right side as a function of the outputs).
    tags[j][shape] lists blocks (forms, length, values as a function of the values, constants as a function of the outputs), with one form for each place of a block.
    entered names a value that the caller enters. old maps the number of a block of shape 0 to the value that it holds, with tags from the batch that call names by its number and program.
    wired names the values under old blocks that meet a wire."""

    def __init__(p, name, T, draw, shapes=1):
        p.name, p.T, p.draw, p.inputs, p.gates, p.outs, p.depth, p.stop = name, T, draw, [], [], {}, {}, None
        p.entered, p.old, p.call, p.wired = None, {}, (), set()
        p.extra, p.rel, p.tags = [[] for _ in range(T)], [[] for _ in range(T)], [[[] for _ in range(shapes)] for _ in range(T)]

    def _after(p, *wires, reads=()): return 1 + max([p.depth[a] for w in wires for a in w.atoms] + [p.depth["out", o] for w in wires for r, _ in w.pub for o in r] + [p.depth["out", o] for o in reads] + [-1])
    def input(p, j, n, fn, late=None):
        a = "in", len(p.inputs)
        p.inputs.append((j, n, fn, late is not None))
        p.depth[a] = -1 if late is None else p._after(reads=late)
        return Wire(n, [a])
    def const(p, n, fn, reads=()): return Wire(n, (), [(tuple(reads), fn)])
    def owners(p, w): return sorted({j for k, i in w.atoms for j in ([p.inputs[i][0]] if k == "in" else p.gates[i][2])})
    def gate(p, x, y, group=None):
        a = "g", len(p.gates)
        p.gates.append((x, y, tuple(group or sorted({*p.owners(x), *p.owners(y)}))))
        p.depth[a] = p._after(x, y)
        return Wire(x.n, [a])
    def out(p, name, w): p.outs[name], p.depth["out", name] = w, p._after(w)
    def layers(p): return [[a for a, d in p.depth.items() if d == i] for i in range(max(p.depth.values()) + 1)]
    def edges(p, i, j): return [l for l, (x, y, _) in enumerate(p.gates) if i in p.owners(x) and j in p.owners(y)]
    def groups(p, j=None): return sorted({g for _, _, g in p.gates if j is None or j in g})

    @functools.cache
    def reads(p, l): return {l}.union(*(p.reads(i) for w in p.gates[l][:2] for k, i in w.atoms if k == "g"))
    def lasting(p): return ({p.entered} - {None}) | p.wired
    def padded(p):
        """Each output has a pad wire of each owner: an input on a drawn value that no summand up to here reads and no earlier output holds."""
        seen = set()
        for name in sorted(p.outs, key=lambda k: p.depth["out", k]) if p.lasting() else ():
            w = p.outs[name]
            seen |= {a for k, i in w.atoms if k == "g" for l in p.reads(i) for x in p.gates[l][:2] for a in x.atoms}
            pads = {p.inputs[a[1]][0] for a in w.atoms - seen if a[0] == "in" and getattr(p.inputs[a[1]][2], "value", None) not in p.lasting() | {None}}
            if pads != set(p.owners(w)):
                return False
            seen |= w.atoms
        return True
    @functools.cache
    def meets(p):
        """Condition (O) for each set of signers."""
        def joins(l, own):
            A, B, seen = p.owners(p.gates[l][0]), p.owners(p.gates[l][1]), {own[0]}
            for _ in own:
                seen |= {j for i in seen for j in own if i in A and j in B or j in A and i in B}
            return len(seen) == len(own) and set(own) <= set(p.gates[l][2])
        earlier = set()
        for name in sorted(p.outs, key=lambda k: p.depth["out", k]):
            gates, owners = [i for k, i in p.outs[name].atoms if k == "g"], p.owners(p.outs[name])
            free = [l for l in gates if l not in earlier and not any(l in p.reads(i) for i in gates if i != l)]
            if not all(any(joins(l, own) for l in free) for n in range(2, len(owners) + 1) for own in itertools.combinations(owners, n)):
                return False
            earlier = earlier.union(*map(p.reads, gates))
        return True

    def adders(p, name, order, bits, top, pads=None, appear=False):
        """A balanced tree of ripple adders on bits[j] (wires, lowest first). Places from top on open as name0, name1 and so on, each plus pads[j][place - top]."""
        def add(s, root):
            if len(s) == 1:
                return bits[s[0]]
            x, y, c, z = add(s[:len(s) // 2], False), add(s[len(s) // 2:], False), None, []
            for i, (a, b) in enumerate(zip(x, y)):
                z.append(a ^ b if c is None else a ^ b ^ c)
                if root and i >= top:
                    p.out(name + str(i - top), functools.reduce(Wire.__xor__, [pads[j][i - top] for j in s], z[i]) if pads else z[i])
                if i + 1 < len(x) and root and appear and i >= top:
                    o = p.const(a.n, lambda outs, k=name + str(i - top): outs[k] ^ 1, [name + str(i - top)])
                    c = p.gate(a ^ o, b ^ o, sorted(s)) ^ o
                elif i + 1 < len(x):
                    c = p.gate(a, b, sorted(s)) if c is None else c ^ p.gate(a ^ c, b ^ c, sorted(s))
            return z
        add(list(order), True)

    def clear(p, vals):
        """The true outputs on the values of all signers."""
        outs, v = {}, {}
        ev = lambda w: functools.reduce(np.bitwise_xor, [v[a] for a in w.atoms] + [fn(outs) for _, fn in w.pub], np.zeros(w.n, np.int64))
        for a in sorted(p.depth, key=p.depth.get):
            k, i = a
            if k == "out":
                outs[i] = ev(p.outs[i])
            else:
                v[a] = p.inputs[i][2](vals[p.inputs[i][0]], outs) if k == "in" else ev(p.gates[i][0]) & ev(p.gates[i][1])
        return outs


class Plan:
    """Where each row and entry of signer j lies."""

    def __init__(a, y, p, j, shapes, hbits=None):
        nr, n, a.at, a.bit = lambda m: -(-m // y.slots), 0, {}, []
        def put(key, count, bits):
            nonlocal n
            a.at[key] = slice(n, n + count)
            a.bit += [n + i for i in range(count) if bits(i)]
            n += count
        a.own = [i for i, x in enumerate(p.inputs) if x[0] == j]
        [put(("in", i), nr(p.inputs[i][1]) * y.f.kappa, lambda i: True) for i in a.own]
        a.nin = n
        put("par", y.par, lambda i: True)
        [put(("g", l), nr(g[0].n) * (y.f.n + 2), lambda i: i % (y.f.n + 2) < y.f.n) for l, g in enumerate(p.gates) if j in g[2]]
        [put(("w", g), 3 * y.e, lambda i: False) for g in p.groups(j)]
        put("bit", 2 * y.e, lambda i: False)
        a.tested = n
        put("prox", y.e, lambda i: False)
        a.rows, a.hbits = n, hbits or ((a.nin + 1) // 2).bit_length()
        a.ent, m = {}, (a.nin + y.par) * y.K
        for bits in (True, False):
            for name, length, isbit, _ in p.extra[j]:
                if isbit == bits:
                    a.ent[name], m = slice(m, m + length), m + length
            if bits:
                a.bitrows = -(-m // y.msg)
                m = a.bitrows * y.msg
        for s, e in enumerate(shapes):
            a.ent["mask", s], m = slice(m, m + y.r * e.shape[1]), m + y.r * e.shape[1]
        a.n1, a.rows1, a.rows2 = m, -(-m // y.msg), -(-y.par * y.K * a.hbits // y.msg)

    def places(a, y, p, i):
        """The entries that hold the copies of input i, slot by slot."""
        s = np.arange(p.inputs[i][1])
        row, t, k = s // y.slots, s % y.f.kappa, s % y.slots // y.f.kappa
        return (a.at["in", i].start + row * y.f.kappa + t) * y.K + k


def derive(y, p, a, sym, cols):
    """Packed rows, mask pairs and wide masks from the symbols of one signer at some columns."""
    f, out = y.f, {}
    free = lambda r1, r2: f.mul(y.z[cols], r1) ^ f.mul(y.zx[cols], r2)
    for key, sl in a.at.items():
        s = sym[sl]
        if key[0] == "in":
            out[key] = np.bitwise_xor.reduce(f.mul(f.phi[1 << np.arange(f.kappa)][None, :, None], s.reshape(-1, f.kappa, s.shape[1])), 1)
        elif key[0] == "g":
            s = s.reshape(-1, f.n + 2, s.shape[1])
            out[key] = np.bitwise_xor.reduce(f.mul(f.phi[f.psi[1 << np.arange(f.n)]][None, :, None], s[:, :f.n]), 1)
            out["R", key[1]] = f.fold(np.moveaxis(s[:, :f.n], 1, 2)) ^ free(s[:, f.n], s[:, f.n + 1])
        elif key[0] == "w":
            out[key] = s[0::3] ^ free(s[1::3], s[2::3])
    out["bit"] = free(sym[a.at["bit"]][0::2], sym[a.at["bit"]][1::2])
    return out


def mask(y, w, d, width): return functools.reduce(np.bitwise_xor, [d[a] for a in w.atoms if a in d], np.zeros((-(-w.n // y.slots), width), np.int32))


def statement(y, p, a, j, shapes, hats, outs, coin2, coin3, v, ys):
    """The linear test on both matrices of j: coefficients on the entries, and the right side, for each repetition."""
    g, c1, c2, rhs = rng_of(("linear", j), coin3), np.zeros((y.r, a.n1), np.int64), np.zeros((y.r, y.par * y.K * a.hbits), np.int64), np.zeros(y.r, np.int64)
    def form(terms, w):
        nonlocal rhs
        for ref, coef in terms:
            c = (coef(w) if callable(coef) else w * (np.asarray(coef) % Q)) % Q
            if isinstance(ref, Wire):
                (_, i), = ref.atoms
                hat = hats.get(i, 0)
                c1[:, a.places(y, p, i)] += c * (1 - 2 * hat) % Q
                rhs = (rhs - (c * hat % Q).sum(1)) % Q
            else:
                c1[:, a.ent[ref]] += c
        c1[:] %= Q
    for terms, n, right in p.rel[j]:
        w = g.integers(0, Q, (y.r, n))
        form(terms(outs) if callable(terms) else terms, w)
        rhs = (rhs + (w * (right(outs) % Q) % Q).sum(1)) % Q
    sub, w = subsets(y, a, j, coin2), g.integers(0, Q, (y.r, y.par, y.K))
    c1[:, :a.nin * y.K] += np.einsum("pn,rpk->rnk", sub, w).reshape(y.r, -1) % Q
    c1[:, a.nin * y.K:(a.nin + y.par) * y.K] += w.reshape(y.r, -1)
    c2 -= (w[..., None] * np.array([pow(2, b + 1, Q) for b in range(a.hbits)]) % Q).reshape(y.r, -1)
    rhs = (rhs + (w * v[None] % Q).sum((1, 2))) % Q
    for s, e in enumerate(shapes):
        om, w, at = omega(y, p, j, s, coin2), g.integers(0, Q, (y.r, y.r, e.shape[1])), 0
        for forms, n, _, const in p.tags[j][s]:
            for c, terms in enumerate(forms):
                ww = mmq(np.ascontiguousarray(w[:, :, c]), np.ascontiguousarray(om[:, at:at + n]))
                form(terms, ww)
                rhs = (rhs - (ww * (const(outs)[c] % Q) % Q).sum(1)) % Q if const else rhs
            at += n
        c1[:, a.ent["mask", s]] += w.reshape(y.r, -1)
        rhs = (rhs + (w * ys[s][None] % Q).sum((1, 2))) % Q
    return c1 % Q, c2 % Q, rhs


def subsets(y, a, j, coin2): return rng_of(("subsets", j), coin2).integers(0, 2, (y.par, a.nin))
def omega(y, p, j, s, coin2): return rng_of(("omega", j, s), coin2).integers(0, Q, (y.r, sum(b[1] for b in p.tags[j][s])))
def columns(y, coin4): return np.sort(rng_of("columns", coin4).choice(y.M, y.open, replace=False)), np.sort(rng_of("columns q", coin4).choice(y.n0, y.cols, replace=False))
def chi(y, p, g, coin1): return {l: rng_of(("chi", l), coin1).integers(0, y.f.size, (y.e, -(-x.n // y.slots))) for l, (x, _, h) in enumerate(p.gates) if h == g}
def weights(y, a, j, coin1): return rng_of(("prox", j), coin1).integers(0, y.f.size, (y.e, a.tested)), rng_of(("bit", j), coin1).integers(0, y.f.size, (y.e, len(a.bit)))
def weights_q(y, a, j, coin3): return rng_of(("prox q", j), coin3).integers(0, Q, (y.r, a.rows1 + a.rows2)), rng_of(("bit q", j), coin3).integers(0, Q, (y.r, a.bitrows + a.rows2))


class Signer(Party):
    """The state of one signer in one session."""

    def __init__(s, ses, j, profile, layout, corrupt=False, before=None):
        """before is the same caller's signer of an earlier session."""
        super().__init__(ses.net, j, corrupt)
        s.ses, s.profile, s.layout, s.ended, s.joined, s.secret = ses, profile, layout, False, set(), s.fresh()
        s.lasting, s.locked, s.calls, s.kept = {}, set(), {}, {}  # Values that the caller enters, their locks, blocks of batches that have passed under their names, and the newest of them.
        if before:
            s.lasting, s.locked = before.lasting, before.locked if s.keeps("lock lasts") else set()

    def stored(s, request): return s.calls.get(s.ses.bid(*request.call), {}) if s.keeps("call named") else s.kept

    def join(s, number, request, layout=None, values=None):
        """request is a program. Copies of the layout and of values in the message are dropped."""
        try:
            s.need(join_ended=not s.ended, number=number not in s.joined, request=any(request is x for x in s.profile))
            y = s.layout if layout is None or s.keeps("layout") or "layout" not in s.net.drop else layout  # A cheater takes the layout that the honest signers take.
            s.need(sound=lambda: y.sound(s.layout.miss), condition_O=request.meets, padded=request.padded, lock=request.entered not in s.locked, lock_on_old=not set(request.old.values()) & s.locked)
            if not all(k in s.stored(request) for k in request.old):
                raise Refused("fields")
            s.joined.add(number)
            s.locked |= request.lasting()
            return Run(s, number, request, y, values)
        except Refused as e:
            s.net.refused.append((s.name, "join", e.args[0]))


QUIET = ("fields", "lock", "lock on old", "order", "in order", "first copy", "answer once", "masks once", "one set", "pass once", "session ended")  # These refusals read no secret and change nothing.


class Run(Party):
    """One batch at one signer. take stores a message, and make gives one. A refusal gives None."""

    def __init__(s, sg, number, p, y, values):
        super().__init__(sg.net, sg.name, sg.corrupt)
        s.sg, s.ses, s.p, s.y, s.j, s.T = sg, sg.ses, p, y, sg.name, p.T
        s.kept = dict(sg.stored(p)) if s.keeps("keys as they came") or s.corrupt else sg.stored(p)
        s.bid, s.others = s.ses.bid(number, p.name), [i for i in range(p.T) if i != sg.name]
        s.g = rng_of(("draw", s.bid), sg.secret)
        s.plan = {i: Plan(y, p, i, s.ses.shapes) for i in range(p.T)}
        s.a, s.lay, s.box, s.sent, s.coins, s.hat, s.outs, s.sums, s.done, s.passed = s.plan[s.j], p.layers(), {}, {}, {}, {}, {}, {}, 0, False
        s.vals = p.draw(s.j, s.g) | {k: v for k, v in sg.lasting.items() if k == p.entered} | {v: s.kept[k][0][0] for k, v in p.old.items()}
        s.vals |= values if values and not s.keeps("stored values") else {}
        s.masks = [s.g.integers(0, Q, (y.r, e.shape[1])) * s.keeps("mask blocks") for e in s.ses.shapes]
        a, sec = s.a, s.g.integers(0, y.f.size, (s.a.rows, y.K))
        sec[a.bit] &= 1
        for i in a.own:
            if not p.inputs[i][3]:
                sec[a.at["in", i]] = s.spread(p.inputs[i][2](s.vals, {}))
        s.sec, s.pieces, s.salts = sec, [s.g.bytes(32) for _ in range(4)], [s.g.bytes(32) for _ in range(5)]
        s.places = ["tags", "root", "flips", ("piece", 0), "com", "rows", *range(len(s.lay)), "first", ("piece", 1), "tie", ("piece", 2), "polys", ("piece", 3), "open", "echo"]
        s.reached = 0
        s.commit()

    def spread(s, bits):
        """The secrets of the bit rows that hold these bits."""
        y, b = s.y, np.zeros(-(-len(bits) // s.y.slots) * s.y.slots, np.int64)
        b[:len(bits)] = bits
        return b.reshape(-1, y.K, y.f.kappa).transpose(0, 2, 1).reshape(-1, y.K)
    def gather(s, sec, n): return sec.reshape(-1, s.y.f.kappa, s.y.K).transpose(0, 2, 1).reshape(-1)[:n]
    def names(s, what, owner): return what, s.bid, owner if s.on("owner in names") else None
    def on(s, rule):
        """A rule on how both ends form a name or a use."""
        s.net.met.add(rule)
        return rule not in s.net.drop
    def commit(s, rows=None):
        y, a = s.y, s.a
        s.rows = y.rows(s.sec, s.g) if rows is None else rows
        for rule, keys in (("parity masks", ["par"]), ("proximity mask", ["prox"]), ("bit mask", ["bit"])):
            if not s.corrupt and not s.keeps(rule):
                s.rows[a.at[keys[0]]] = s.sec[a.at[keys[0]]] = 0
        if not s.corrupt and not s.keeps("wide masks apart"):
            for g in s.p.groups(s.j)[1:]:
                s.rows[a.at["w", g]] = s.rows[a.at["w", s.p.groups(s.j)[0]]]
        if not s.corrupt and not s.keeps("two free rows"):
            for l in (k[1] for k in a.at if k[0] == "g"):
                s.rows[a.at["g", l]][y.f.n + 1::y.f.n + 2] = 0
        s.tree, s.d = Tree(s.names("rows", s.j), s.rows, s.g), derive(y, s.p, a, s.rows, np.arange(y.M))
    def blocks(s, shape): return np.hstack([np.atleast_2d(b[2](s.vals)) for b in s.p.tags[s.j][shape]] + [s.masks[shape].T]) % Q
    def has(s, kind, *more): return all((kind, i, *more) in s.box for i in s.others)
    def get(s, kind, i, *more): return s.sent[kind, *more] if i == s.j and (s.keeps("own from memory") or (kind, i, *more) not in s.box) else s.box[kind, i, *more]
    def order(s, *ok):
        if not all(ok):
            raise Refused("order")
    def guard(s, f, *a):
        try:
            s.need(session_ended=not s.sg.ended)
            return f(*a)
        except Refused as e:
            s.net.refused.append((s.j, f.__name__, e.args[0]))
            if e.args[0] not in QUIET and not e.args[0].endswith("first") and s.keeps("failure ends"):
                s.sg.ended = True

    def over(s, at):
        """All messages of this place in the order of the steps have left and come in. Keys come from the ideal tags and have no place."""
        if at == "tags":
            return all(("tags", i) in s.sent for i in s.others)
        if at == "flips":
            return s.multiplied() and all(("flips", i) in s.sent for i in s.others if s.p.edges(s.j, i))
        if isinstance(at, int):
            held = lambda a: s.p.inputs[a[1]][0] == s.j or ("late", s.p.inputs[a[1]][0], a[1]) in s.box if a[0] == "in" else ("sum", None, a) in s.box
            return ("layer", at) in s.sent and all(map(held, s.lay[at]))
        return all(k in s.sent and s.has(*k) for k in ([("root",), ("coms",)] if at == "root" else [at] if isinstance(at, tuple) else [(at,)]))
    def due(s, kind, frm, more):
        """The message is not ahead of its step. Corrections also follow the own flips, and a sum follows the own part. Copies that are dropped have no place."""
        at = s.p.depth["in", more[0]] if kind == "late" else s.p.depth[more[0]] if kind == "sum" else (kind, *more) if kind == "piece" else dict(coms="root", corr="flips").get(kind, kind)
        if at not in s.places:
            return True
        while s.reached < s.places.index(at) and s.over(s.places[s.reached]):
            s.reached += 1
        return s.reached >= s.places.index(at) and (kind != "corr" or ("flips", frm) in s.sent) and (kind != "sum" or ("layer", at) in s.sent)

    def take(s, kind, frm, x, *more): return s.guard(s._take, kind, frm, x, more)
    def _take(s, kind, frm, x, more):
        s.need(first_copy=(kind, frm, *more) not in s.box, in_order=lambda: s.due(kind, frm, more))
        y, a, sh = s.y, s.plan.get(frm), lambda v: np.shape(v)
        if kind == "late":
            s.order(more[0] in a.own and sh(x) == (s.p.inputs[more[0]][1],))
            s.need(late_bits=bool(((x == 0) | (x == 1)).all()))
        if kind == "sum":
            w = s.p.outs[more[0][1]] if more[0][0] == "out" else s.p.gates[more[0][1]][0]
            s.order(sh(x)[0] == -(-w.n // y.slots))
            s.need(degree_of_sums=sh(x)[1] == (y.n1 if more[0][0] == "out" else y.n2))
        if kind == "rows":
            s.order(x["prod"].keys() == set(s.p.groups(frm)))
            s.need(degree_of_test_rows=sh(x["prox"]) == (y.e, y.n1) and sh(x["bit"]) == (y.e, y.n2))
        if kind == "tie":
            s.need(degree_of_parity_rows=sh(x["par"]) == (y.par, y.n1))
            if "hbits" in x and not s.keeps("bits of h"):
                s.plan[frm] = Plan(y, s.p, frm, s.ses.shapes, x["hbits"])
        if kind == "polys":
            s.need(degree_of_polynomials=[sh(x[k])[1] for k in "PQS"] == [y.k0, 2 * y.k0 - 1, 2 * y.k0 - 1])
        s.box[kind, frm, *more] = x
        return True

    def make(s, kind, *more): return s.guard(s._make, kind, more)
    def _make(s, kind, more):
        s.need(**{{"open": "one_set", "pass": "pass_once"}.get(kind, "answer_once"): (kind, *more) not in s.sent})
        out = s.sent[kind, *more] = getattr(s, "_" + kind)(*more)
        return out

    def _tags(s, h):
        s.m = getattr(s, "m", {})
        s.m[h] = [s.join_old(s.j, k, s.ses.tag(s.j, h, s.bid, k, s.new(s.j, k, mmq(e % Q, s.blocks(k)))), 1, h) for k, e in enumerate(s.ses.shapes)]
        return True
    def spans(s, i, k):
        ends = np.cumsum([b[1] for b in s.p.tags[i][k]])
        return [slice(e - b[1], e) for e, b in zip(ends, s.p.tags[i][k])] + [slice(ends[-1], None)]
    def new(s, i, k, x): return np.hstack([x[:, c] for n, c in enumerate(s.spans(i, k)) if k or n not in s.p.old])
    def join_old(s, i, k, x, kind, partner):
        """Puts the stored tags or keys of old blocks among those of this batch."""
        out, at = [], 0
        for n, c in enumerate(s.spans(i, k)):
            old = not k and n in s.p.old
            width = 0 if old else s.y.r if c.stop is None else c.stop - c.start
            out.append(s.kept[n][kind][partner] if old else x[:, at:at + width])
            at += width
        return np.hstack(out)
    def keys(s, i, k): return s.join_old(i, k, s.ses.keys(i, s.j, s.bid, k), 2, i)
    def _root(s): return s.tree.root
    def _coms(s): return [hsh(48, s.names(("coin", k), s.j), s.salts[k], s.pieces[k]) for k in range(4)]
    def side(s, edges, k): return np.vstack([mask(s.y, s.p.gates[l][k], s.d, s.y.M) for l in edges])
    def count(s, e): return sum(-(-s.p.gates[l][0].n // s.y.slots) for l in e) * s.y.M * s.y.f.n
    def once(s, m): return m if s.on("one use of a transfer") else np.tile(m[..., :s.y.M * s.y.f.n], m.shape[-1] // (s.y.M * s.y.f.n))
    def _flips(s, i):
        s.need(roots_first=s.has("root") and s.has("coms"))
        e, n = s.p.edges(s.j, i), s.y.f.n
        r, m = s.ses.link(s.j, (s.bid, i, s.j), "get", s.count(e), n)
        s.got = {**getattr(s, "got", {}), i: (s.once(m), (s.side(e, 0)[..., None] >> np.arange(n) & 1).astype(np.int8).ravel())}
        return s.got[i][1] ^ s.once(r)
    def _corr(s, i):
        s.need(roots_first=s.has("root") and s.has("coms"))
        s.order(("flips", i) in s.box)
        e, f = s.p.edges(i, s.j), s.y.f
        if ("pairs", i) not in s.sent:
            s.sent["pairs", i] = s.once(s.ses.link(s.j, (s.bid, s.j, i), "send", s.count(e), f.n))
        m, fl = s.sent["pairs", i], s.box["flips", i]
        s.order(fl.shape == m[0].shape)
        s.sent["share", i] = f.fold(np.where(fl, m[1], m[0]).reshape(-1, s.y.M, f.n))
        return m[0] ^ m[1] ^ np.repeat(s.side(e, 1).ravel(), f.n)
    def products(s):
        y, pi = s.y, {l: s.y.f.mul(mask(s.y, g[0], s.d, s.y.M), mask(s.y, g[1], s.d, s.y.M)) for l, g in enumerate(s.p.gates) if s.j in g[2]}
        for i in s.others:
            for e, part in ((s.p.edges(i, s.j), lambda: s.sent["share", i]), (s.p.edges(s.j, i), lambda: y.f.fold((s.got[i][0] ^ s.got[i][1] * s.box["corr", i]).reshape(-1, y.M, y.f.n)))):
                at, x = 0, part() if e else None
                for l in e:
                    pi[l], at = pi[l] ^ x[at:at + len(pi[l])], at + len(pi[l])
        return pi
    def multiplied(s): return all((not s.p.edges(i, s.j) or ("share", i) in s.sent) and (not s.p.edges(s.j, i) or ("corr", i) in s.box) for i in s.others)
    def keyed(s):
        done = lambda i, k: not k and len(s.p.old) == len(s.p.tags[i][0]) and not s.keeps("keys on masks")  # All blocks are old, and only masks are new.
        return all(done(i, k) or s.ses.keys(i, s.j, s.bid, k) is not None for i in s.others for k in range(len(s.ses.shapes)))
    def layered(s): return ("rows",) in s.sent and all(("layer", i) in s.sent for i in range(len(s.lay)))
    def masked(s): return all(("late", x[0], i) in s.box for i, x in enumerate(s.p.inputs) if x[3] and x[0] != s.j)
    def _piece(s, k):
        s.order(0 <= k < 4)
        s.need(own_first=("piece", k - 1) in s.sent if k else ("root",) in s.sent and all(("tags", i) in s.sent and (("flips", i) in s.sent or not s.p.edges(s.j, i)) for i in s.others))
        s.need(commitments_first=s.has("coms"), own_first=[("coms",) in s.sent, ("first",) in s.sent and s.layered(), ("tie",) in s.sent, ("polys",) in s.sent][k])
        if k == 0: s.need(all_roots_first=s.has("root"), products_first=s.multiplied())
        if k == 1: s.need(sums_first=s.absorb(len(s.lay), 2), all_bits_first=s.masked(), copies_first=s.has("first"), keys_first=s.keyed())
        if k == 2: s.need(tie_first=s.has("tie"))
        if k == 3: s.need(sums_first=s.absorb(len(s.lay), 2), polynomials_first=s.has("polys"))
        return s.salts[k], s.pieces[k]
    def coin(s, k):
        if ("coin", None, k) in s.box and not s.keeps("coin formed"):
            return s.box["coin", None, k]
        if k not in s.coins or not s.keeps("first copy"):
            s.order(("piece", k) in s.sent, s.has("piece", k), s.has("coms"))
            s.need(piece_opens=lambda: all(hsh(48, s.names(("coin", k), i), *s.box["piece", i, k]) == s.box["coms", i][k] for i in s.others))
            s.coins[k] = toss(s.bid, k, [s.get("piece", i, k)[1] for i in range(s.T)])
        return s.coins[k]
    def flat(s, r): return [r["salt"], r["prox"], r["bit"]] + [r["prod"][g] for g in sorted(r["prod"])]
    def _com(s):
        y, f, a, c = s.y, s.y.f, s.a, s.coin(0)
        s.order(s.multiplied())
        s.pi, (wp, wb), b = s.products(), weights(y, a, s.j, c), s.rows[a.bit]
        prod = {g: functools.reduce(np.bitwise_xor, [f.dot(w, s.pi[l]) for l, w in chi(y, s.p, g, c).items()], s.d["w", g]) for g in s.p.groups(s.j)}
        s.test = dict(salt=s.salts[4], prod=prod, prox=(f.dot(wp, s.rows[:a.tested]) ^ s.rows[a.at["prox"]])[:, :y.n1], bit=(f.dot(wb, f.mul(b, b) ^ b) ^ s.d["bit"])[:, :y.n2])
        return hsh(48, s.names("test", s.j), *s.flat(s.test))
    def _rows(s):
        s.order(("com",) in s.sent)
        s.need(test_commitments_first=s.has("com"))
        return s.test
    def wide(s, x, d): return s.y.word(x) if x.shape[1] == d else x
    def step4(s):
        if not hasattr(s, "prod"):
            y = s.y
            s.order(s.has("rows"), s.has("com"), ("rows",) in s.sent)
            s.need(rows_open=lambda: all(hsh(48, s.names("test", i), *s.flat(s.box["rows", i])) == s.box["com", i] for i in s.others))
            prod = {g: functools.reduce(np.bitwise_xor, [s.get("rows", i)["prod"][g] for i in g]) for g in s.p.groups()}
            if ("prod", None) in s.box and not s.keeps("adds product rows"):
                prod = s.box["prod", None]
            s.need(product_degree=lambda: all(y.inside(w, y.n2) for w in prod.values()), bit_row_zero=lambda: not any(y.told(s.box["rows", i]["bit"], y.n2).any() for i in s.others))
            s.prod = prod
    def public(s, w): return functools.reduce(np.bitwise_xor, [s.hat[a] & 1 for a in w.atoms if a in s.hat] + [fn(s.outs) for _, fn in w.pub], np.zeros(w.n, np.int64))
    def row(s, w): return s.y.public(np.pad(s.public(w), (0, -w.n % s.y.slots)))
    def absorb(s, upto, lax=0):
        """Reads the sums and masked bits of all layers below upto. Masked bits that no gate reads may be missing if lax is 1, and if it is 2 also where an output holds them."""
        y, f, wait = s.y, s.y.f, set()
        for i in range(s.done if s.keeps("first copy") else 0, upto):
            for a in s.lay[i]:
                if a[0] == "in":
                    j = s.p.inputs[a[1]][0]
                    if ("late", j, a[1]) not in s.box and (j != s.j or ("layer", i) not in s.sent):
                        if lax and j != s.j and not s.corrupt and not any(a in x.atoms | w.atoms for x, w, _ in s.p.gates):
                            wait.add(a)
                            continue
                        return False
                    s.hat[a] = s.sent["layer", i][a] if j == s.j else s.box["late", j, a[1]]
                elif ("sum", None, a) not in s.box:
                    return False
                elif a[0] == "g":
                    x, w, _ = s.p.gates[a[1]]
                    s.hat[a] = s.public(x) & s.public(w) ^ f.unpack(y.told(s.box["sum", None, a], y.n2)).ravel()[:x.n]
                elif not s.p.outs[a[1]].atoms & wait:
                    w = s.p.outs[a[1]]
                    s.outs[a[1]] = s.public(w) ^ f.unpack(f.mul(y.told(s.box["sum", None, a], y.n1), f.phi[-1])).ravel()[:w.n]
                elif lax < 2:
                    return False
            s.done = s.done if wait else i + 1
        return True
    def _layer(s, i):
        s.order(0 <= i < len(s.lay), i == 0 or ("layer", i - 1) in s.sent)
        if s.keeps("tests first") or i:
            s.step4() if s.keeps("tests first") else None
        s.order(s.absorb(i, 1), hasattr(s, "pi") or s.corrupt, not (s.p.stop and s.p.stop(s.outs)))
        y, f, out = s.y, s.y.f, {}
        for a in s.lay[i]:
            if a[0] == "in" and a[1] in s.a.own:
                out[a] = s.p.inputs[a[1]][2](s.vals, s.outs) ^ s.gather(s.sec[s.a.at[a]], s.p.inputs[a[1]][1])
            elif a[0] == "g" and s.j in s.p.gates[a[1]][2]:
                x, w, _ = s.p.gates[a[1]]
                out[a] = s.pi[a[1]] ^ f.mul(s.row(x), mask(y, w, s.d, y.M)) ^ f.mul(s.row(w), mask(y, x, s.d, y.M)) ^ s.d["R", a[1]]
            elif a[0] == "out" and s.j in s.p.owners(s.p.outs[a[1]]):
                out[a] = mask(y, s.p.outs[a[1]], s.d, y.M)[:, :y.n1]
        return out
    def entries(s):
        a, e = s.a, np.zeros(s.a.n1, np.int64)
        e[:(a.nin + s.y.par) * s.y.K] = s.sec[:a.nin + s.y.par].ravel()
        for name, _, _, fn in s.p.extra[s.j]:
            e[a.ent[name]] = fn(s.vals, s.outs) % Q
        for k, m in enumerate(s.masks):
            e[a.ent["mask", k]] = m.ravel()
        return e
    def grow(s, k, rows):
        g = s.g if s.on("salts") else type("Z", (), dict(bytes=staticmethod(bytes)))
        return Tree(s.names(("matrix", k), s.j), rows, g)
    def _first(s, e=None):
        s.need(layers_first=s.layered(), masked_bits_first=s.masked(), all_sums_first=s.absorb(len(s.lay), 2))
        s.e1 = s.entries() if e is None else e
        s.m1 = s.y.matrix(s.e1, s.g)
        s.t1 = s.grow(1, s.m1)
        return s.t1.root
    def _tie(s):
        y, a, c = s.y, s.a, s.coin(1)
        s.order(("first",) in s.sent)
        sub, n = subsets(y, a, s.j, c), a.nin
        par = y.f.dot(sub, s.rows[:n]) ^ s.rows[a.at["par"]]
        v, cp = y.secrets(par[:, :y.n1]), s.e1[:(n + y.par) * y.K].reshape(-1, y.K)
        h = (sub @ cp[:n] + cp[n:] - v) * pow(2, -1, Q) % Q
        s.e2 = s.split(h)
        mp, mq, ms = s.g.integers(0, Q, (y.r, y.k0)), s.g.integers(0, Q, (y.r, 2 * y.k0 - 1)), s.g.integers(0, Q, (y.r, 2 * y.k0 - 1))
        if not s.corrupt and not s.keeps("degree of masks"):
            mq[:, y.k0:] = ms[:, y.k0:] = 0
        mq[:, 0] = -mq[:, y.k0] % Q
        low = ntt((ms[:, :y.k0] + np.pad(ms[:, y.k0:], ((0, 0), (0, 1)))) % Q)
        low[:, y.msg:] = 0
        ms[:, :y.k0] = (ms[:, :y.k0] - ntt(low, True)) % Q
        keep = [s.corrupt or s.keeps(k) for k in ("mask of P", "mask of Q", "mask of S")]
        s.m2 = np.vstack([y.matrix(s.e2, s.g)] + [y.values(m) * k for m, k in zip((mp, mq, ms), keep)])
        s.t2, s.fresh_masks = s.grow(2, s.m2), True
        ys = [(mmq(omega(y, s.p, s.j, k, c), np.ascontiguousarray(s.blocks(k)[:, :-y.r].T)) + m) % Q for k, m in enumerate(s.masks)]
        return dict(par=par[:, :y.n1], y=ys, root=s.t2.root)
    def split(s, h): return (h[..., None] >> np.arange(s.a.hbits) & 1).ravel()
    def claim(s, i):
        t, hats = s.get("tie", i), {a[1]: x for a, x in s.hat.items() if a[0] == "in"}
        if "hats" in t and not s.keeps("statement formed"):
            hats = t["hats"]
        return statement(s.y, s.p, s.plan[i], i, s.ses.shapes, hats, s.outs, s.coin(1), s.coin(2), s.y.told(t["par"], s.y.n1), t["y"])
    def three(s, a, i, m1, m2, at=None):
        """The values of the three tests on symbols of both matrices, at all columns or at some."""
        y, (c1, c2, rhs), (wp, wb) = s.y, s.claim(i), weights_q(s.y, a, i, s.coin(2))
        wb[:, :-(-(a.nin + y.par) * y.K // y.msg)] *= s.on("bit test on copies")
        wb[:, a.bitrows:] *= s.on("bit test on h")
        w, b = np.vstack([m1, m2[:a.rows2]]), np.vstack([m1[:a.bitrows], m2[:a.rows2]])
        lin = np.array([(np.vstack([y.spread(c1[r], at), y.spread(c2[r], at)]) * w % Q).sum(0) % Q for r in range(y.r)])
        k = m2[a.rows2:]
        return (mmq(wp, w) + k[:y.r]) % Q, (lin + k[y.r:2 * y.r]) % Q, (mmq(wb, b * (b - 1) % Q) + k[2 * y.r:]) % Q, rhs
    def _polys(s):
        s.order(("tie",) in s.sent)
        s.need(masks_once=lambda: s.fresh_masks)
        y, (p, q, b, _) = s.y, s.three(s.a, s.j, s.m1, s.m2)
        s.fresh_masks = False
        return dict(P=y.coefs(p, y.k0), Q=y.coefs(q, 2 * y.k0 - 1), S=y.coefs(b, 2 * y.k0 - 1))
    def _open(s):
        s.order(("polys",) in s.sent)
        c, cq = columns(s.y, s.coin(3))
        return dict(rows=s.tree.open(c), m1=s.t1.open(cq), m2=s.t2.open(cq))
    def digest(s):
        x = [s.bid] + [s.get(k, i) for k in ("root", "com", "first") for i in range(s.T)] + [c for i in range(s.T) for c in s.get("coms", i)]
        x += [v for i in range(s.T) for k in range(4) for v in s.get("piece", i, k)] + [v for i in range(s.T) for v in s.flat(s.get("rows", i))]
        x += [s.hat[a] if a[0] == "in" else s.box["sum", None, a] for lay in s.lay for a in lay]
        for i in range(s.T):
            t, o = s.get("tie", i), s.get("open", i)
            x += [t["par"], t["root"], *t["y"]] + [s.get("polys", i)[k] for k in "PQS"] + [o[k]["sym"] for k in ("rows", "m1", "m2")]
        return hsh(48, "digest", *x)
    def root(s, kind, i, o): return o["root"] if "root" in o and not s.keeps("roots from memory") else s.box["tie", i]["root"] if kind == "tie" else s.box[kind, i]
    def _echo(s):
        s.order(("open",) in s.sent, s.has("open"), s.has("polys"), s.has("tie"), s.has("first"), s.has("root"), s.absorb(len(s.lay)))
        s.step4()
        y, f, p, (c, cq), c0 = s.y, s.y.f, s.p, columns(s.y, s.coin(3)), s.coin(0)
        o = {i: s.get("open", i) for i in range(s.T)}
        s.order(*(o[i]["rows"]["sym"].shape == (s.plan[i].rows, y.open) and o[i]["m1"]["sym"].shape == (s.plan[i].rows1, y.cols) and o[i]["m2"]["sym"].shape == (s.plan[i].rows2 + 3 * y.r, y.cols) for i in o))
        s.need(paths=lambda: all(Tree.fits(s.names(n, i), s.root(r, i, o[i][k]), at, o[i][k]) for i in s.others for n, r, k, at in (("rows", "root", "rows", c), (("matrix", 1), "first", "m1", cq), (("matrix", 2), "tie", "m2", cq))))
        d = {i: derive(y, p, s.plan[i], o[i]["rows"]["sym"], c) for i in o}
        tot = lambda w: functools.reduce(np.bitwise_xor, [mask(y, w, d[i], y.open) for i in o])
        uv = {l: f.mul(tot(g[0]), tot(g[1])) for l, g in enumerate(p.gates)}
        gate = lambda l, x, w, g: (s.wide(s.box["sum", None, ("g", l)], y.n2)[:, c] == functools.reduce(np.bitwise_xor, [d[i]["R", l] for i in g], uv[l] ^ f.mul(s.row(x)[:, c], tot(w)) ^ f.mul(s.row(w)[:, c], tot(x)))).all()
        s.need(gates_fit=lambda: all(gate(l, *g) for l, g in enumerate(p.gates) if s.j in g[2]), outsiders_test=lambda: all(gate(l, *g) for l, g in enumerate(p.gates) if s.j not in g[2]),
               outputs_fit=lambda: all((s.wide(s.box["sum", None, ("out", k)], y.n1)[:, c] == tot(w)).all() for k, w in p.outs.items()),
               products_fit=lambda: all((s.prod[g][:, c] == functools.reduce(np.bitwise_xor, [f.dot(w, uv[l]) for l, w in chi(y, p, g, c0).items()] + [d[i]["w", g] for i in g])).all() for g in p.groups()))
        for i in s.others:
            a, sym, r, t, x = s.plan[i], o[i]["rows"]["sym"], s.box["rows", i], s.box["tie", i], s.box["polys", i]
            (wp, wb), b = weights(y, a, i, c0), sym[a.bit]
            s.need(proximity_fits=lambda: (s.wide(r["prox"], y.n1)[:, c] == f.dot(wp, sym[:a.tested]) ^ sym[a.at["prox"]]).all(),
                   bit_row_fits=lambda: (s.wide(r["bit"], y.n2)[:, c] == f.dot(wb, f.mul(b, b) ^ b) ^ d[i]["bit"]).all(),
                   parities_fit=lambda: (s.wide(t["par"], y.n1)[:, c] == f.dot(subsets(y, a, i, s.coin(1)), sym[:a.nin]) ^ sym[a.at["par"]]).all(),
                   parities_are_bits=lambda: y.told(t["par"], y.n1).max() <= 1)
            pv, qv, bv, rhs = s.three(a, i, o[i]["m1"]["sym"], o[i]["m2"]["sym"], cq)
            onh = lambda z: ntt(np.pad(z, ((0, 0), (0, -z.shape[1] % y.k0))).reshape(y.r, -1, y.k0).sum(1) % Q)
            s.need(sum_of_Q=lambda: (onh(x["Q"]).sum(1) % Q == rhs).all(), zeros_of_S=lambda: not onh(x["S"])[:, :y.msg].any(),
                   P_fits=lambda: (y.at(x["P"], cq) == pv).all(), Q_fits=lambda: (y.at(x["Q"], cq) == qv).all(), S_fits=lambda: (y.at(x["S"], cq) == bv).all())
        return {h: dict(digest=s.digest(), tags=[s.combine(s.m[h][k], s.j, k) for k in range(len(s.masks))]) for h in s.others}
    def combine(s, m, i, k):
        """The combinations of tags or keys, tree by tree."""
        return (mmq(np.ascontiguousarray(m[:, :-s.y.r]), np.ascontiguousarray(omega(s.y, s.p, i, k, s.coin(1)).T)) + m[:, -s.y.r:]) % Q
    def _pass(s):
        s.order(("echo",) in s.sent, s.has("echo"))
        s.need(digest=lambda: all(s.box["echo", i]["digest"] == s.digest() for i in s.others))
        gap = lambda i, k, e: (s.box["echo", i]["tags"][k] - s.combine(s.keys(i, k), i, k) - s.ses.digits[s.j][k][:, None] * mmq(e % Q, np.ascontiguousarray(s.box["tie", i]["y"][k].T))) % Q
        add = lambda x: x if s.keeps("tree by tree") else x.sum(0) % Q
        s.need(tags=lambda: not any(add(gap(i, k, e)).any() for i in s.others for k, e in enumerate(s.ses.shapes)))
        s.passed = True
        s.keep()
        return dict(values=s.vals, outputs=s.outs, tags={h: [m[:, :-s.y.r] for m in s.m[h]] for h in s.others},
                    keys={i: [s.keys(i, k)[:, :-s.y.r] for k in range(len(s.masks))] for i in s.others})
    def keep(s):
        s.sg.locked -= s.p.lasting()
        for n in range(len(s.p.tags[s.j][0]) if s.masks else 0):
            s.sg.kept[n] = s.sg.calls.setdefault(s.bid, {})[n] = s.blocks(0)[:, s.spans(s.j, 0)[n]], {h: s.m[h][0][:, s.spans(s.j, 0)[n]] for h in s.others}, {i: s.keys(i, 0)[:, s.spans(i, 0)[n]] for i in s.others}


def toss(bid, k, pieces): return hsh(32, ("toss", bid, k), bytes(functools.reduce(np.bitwise_xor, [np.frombuffer(x, np.uint8) for x in pieces])))


class Batch:
    """A coordinator that relays in the order of the steps. hook(kind, sender, receiver, message, more) may change a message or give None. at[step] runs before a step, and may give True to skip it."""

    def __init__(b, signers, number, p, hook=None, at=None, layout=None, values=None):
        b.r = {s.name: s.join(number, p, layout, (values or {}).get(s.name)) for s in signers}
        b.p, b.hook, b.at, b.seen = p, hook or (lambda k, i, j, x, m: x), at or {}, {}

    def give(b, kind, i, j, x, *more):
        x = b.hook(kind, i, j, x, more)
        if x is not None:
            b.r[j].take(kind, i, x, *more)
    def cast(b, kind, *more, who=None, to=None):
        out = {i: b.r[i].make(kind, *more) for i in (b.r if who is None else who)}
        for i, x in out.items():
            b.seen[kind, i, *more] = x
            [b.give(kind, i, j, x, *more) for j in (b.r if to is None else to) if j != i and x is not None]
    def pairs(b, kind, edge):
        for i in b.r:
            for j in b.r:
                x = b.r[i].make(kind, j) if i != j and edge(i, j) else None
                if x is not None:
                    b.seen[kind, i, j] = x
                    b.give(kind, i, j, x)
    def parts(b, n, who=None):
        for i in b.r if who is None else who:
            b.seen["layer", i, n] = b.r[i].make("layer", n)
    def sums(b, n):
        y, parts = next(iter(b.r.values())).y, {i: b.seen.get(("layer", i, n)) for i in b.r}
        if None in parts.values():
            return
        for a in b.p.layers()[n]:
            xs = [(i, x[a]) for i, x in parts.items() if a in x]
            if a[0] == "in":
                [b.give("late", xs[0][0], j, xs[0][1], a[1]) for j in b.r if j != xs[0][0]]
            else:
                b.seen["whole", a] = x = functools.reduce(np.bitwise_xor, [v for _, v in xs])
                [b.give("sum", None, j, x[:, :y.n2], a) for j in b.r]
    def steps(b):
        yield "tags", lambda: [b.r[i].make("tags", j) for i in b.r for j in b.r if i != j]
        for k in ("root", "coms"):
            yield k, functools.partial(b.cast, k)
        yield "flips", lambda: b.pairs("flips", b.p.edges)
        yield "corr", lambda: b.pairs("corr", lambda i, j: b.p.edges(j, i))
        yield "coin0", lambda: b.cast("piece", 0)
        for k in ("com", "rows"):
            yield k, functools.partial(b.cast, k)
        for n in range(len(b.p.layers())):
            yield ("parts", n), functools.partial(b.parts, n)
            yield ("sums", n), functools.partial(b.sums, n)
        for k, c in (("first", 1), ("tie", 2), ("polys", 3)):
            yield k, functools.partial(b.cast, k)
            yield "coin%d" % c, functools.partial(b.cast, "piece", c)
        yield "open", lambda: b.cast("open")
        yield "echo", b.echo
    def echo(b):
        for i in b.r:
            x = b.seen["echo", i] = b.r[i].make("echo")
            [b.give("echo", i, j, x[j]) for j in x or ()]
    def run(b, until=None):
        """Gives what each signer takes at its pass, or None."""
        if None in b.r.values():
            return dict.fromkeys(b.r)
        for name, step in b.steps():
            if name == until:
                return None
            if not (name in b.at and b.at[name](b)):
                step()
        return {i: r.make("pass") for i, r in b.r.items()}
