"""One proof system for every format: Ligero over GF(2^16), with the sibling's handle, word u and tag."""
import random

import numpy as np

from world import Circuit, add, const, lagrange, matmul, inv, mul, pack, real, scale, squeeze, vanishing, vmul

QUERIES, ZERO = 4, [0] * 8
SALTS = random.Random(2)          # seeded, so that runs repeat


class Format:
    """The shape and tables of a program, fixed by a first run. The table's rows hold W, then a, b and c of every constraint."""

    def __init__(self, name, program, k, sample, judged=True):
        self.name, self.program, self.k, self.judged = name, program, k, judged
        c = self.run(lambda tag, inp: ZERO, *sample)
        self.nv, self.nc, self.gates, self.public = len(c.val), len(c.rows), c.gates, c.public
        self.children, self.marks = c.children, c.marks
        self.rw, self.rq = -(-self.nv // k), -(-self.nc // k)
        self.rows, self.n = self.rw + 3 * self.rq, 4 * k
        self.coo = [np.array([(j, v, x) for j, r in enumerate(c.rows) for v, x in r[s].items()]).reshape(-1, 3).T for s in range(3)]
        self.ins = np.array([g[1] for g in c.gates], int).reshape(-1, 24)
        self.outs = np.array([g[2] for g in c.gates], int).reshape(-1, 8)
        self.encode = lagrange(0, k, range(self.n, 2 * self.n))
        self.double = lagrange(0, k, range(k, 2 * k))
        self.decode = lagrange(self.n, k, range(k))
        self.height = self.n.bit_length() - 1
        self.length = 16 + 4 * k + QUERIES * (self.rows + 8 * self.height) + 9 * judged

    def run(self, answer, *args):
        c = Circuit(answer)
        self.program(c, *args)
        return c

    def apply(self, s, z):
        out, (j, v, x) = np.zeros(self.rq * self.k, np.uint16), self.coo[s]
        np.bitwise_xor.at(out, j, vmul(x, z[v]))
        return out

    def table(self, z):
        """The committed table and the offsets, from the values z = W + Delta."""
        z, w = np.array(z, np.uint16), np.zeros(self.rw * self.k, np.uint16)
        w[:self.nv] = z
        w[self.outs] = z[self.ins[:, 8:16]] ^ z[self.ins[:, 16:]]
        return np.concatenate([w] + [self.apply(s, z) for s in range(3)]).reshape(self.rows, self.k), w[:self.nv] ^ z

    def weights(self, seed):
        """gamma, s, the weights of the public words, psi on W + Delta, and the weights on the whole table."""
        m, npub = self.rq * self.k, len(self.public) + 1
        q = squeeze(seed, self.rows + self.rq + npub + 3 * m + self.outs.size)
        gamma, s, pub, r, g = np.split(q, np.cumsum([self.rows, self.rq, npub, 3 * m]))
        psi = np.zeros(self.rw * self.k, np.uint16)
        for t, (j, v, x) in enumerate(self.coo):
            np.bitwise_xor.at(psi, v, vmul(x, r[t * m + j]))
        np.bitwise_xor.at(psi, [0] + self.public, pub)
        w, g = psi.copy(), g.reshape(-1, 8)               # the hash circuits read W itself
        for v in (self.outs, self.ins[:, 8:16], self.ins[:, 16:]):
            np.bitwise_xor.at(w, v, g)
        return gamma, s, pub, psi[:self.nv], np.concatenate([w, r]).reshape(self.rows, self.k)

    def hints(self, seed, positions):
        """The values of the format's tables that its verifier needs. A parent takes them on trust and exports them."""
        gamma, s, pub, _, w = self.weights(seed)
        at = matmul(w, self.encode[:, [p % self.n for p in positions[:QUERIES]]])
        return np.concatenate([gamma, s, pub, at.T.ravel()]).tolist()


def xor(a, axis=None):
    return np.bitwise_xor.reduce(a, axis=axis)


def chain(world, tag, state, data):
    data = list(data) + [0] * (-len(data) % 16)
    for i in range(0, len(data), 16):
        state = world.E(tag + (i // 16,), state + data[i:i + 16])
    return state


def prove(world, judge, f, z, shown=None, statement=None):
    """z holds W + Delta. A cheater may show the judge another z, or name another statement."""
    table, delta = f.table(z)
    code = matmul(table, f.encode)
    tree = [[chain(world, (f.name, "column"), ZERO, code[:, i].tolist()) for i in range(f.n)]]
    for h in range(f.height):
        tree.append([world.E((f.name, "node", h), ZERO + a + b) for a, b in zip(tree[h][::2], tree[h][1::2])])
    opening = (*(f.table(shown) if shown else (table, delta)), SALTS.randbytes(16))
    handle = world.O1(opening[0].tobytes() + opening[1].tobytes() + opening[2]) if f.judged else ZERO
    seed = chain(world, (f.name, "commit"), ZERO, (statement or [z[v] for v in f.public]) + tree[-1][0] + handle)
    gamma, s, _, psi, w = f.weights(seed)
    upper, a = matmul(table, f.double), f.rw
    g = xor(vmul(gamma[:, None], table), 0).tolist()
    lin = xor(vmul(w, table), 0).tolist() + xor(vmul(matmul(w, f.double), upper), 0).tolist()
    quad = vmul(upper[a:a + f.rq], upper[a + f.rq:a + 2 * f.rq]) ^ upper[a + 2 * f.rq:]
    quad = xor(vmul(s[:, None], quad), 0).tolist()
    positions = chain(world, (f.name, "answer"), seed, g + lin + quad)
    proof = tree[-1][0] + handle + g + lin + quad
    for p in positions[:QUERIES]:
        p %= f.n
        proof += code[:, p].tolist() + sum((tree[h][p >> h ^ 1] for h in range(f.height)), [])
    if f.judged:
        u = int(xor(vmul(psi, delta)))
        proof += [u] + judge(f, (f.name, handle, seed, u, g), opening)
    return proof, (seed, positions)


def verify(c, f, statement, proof, lie=False):
    """The verifier as constraints on the forms statement and proof. Returns the digest of its deferred claims."""
    k, take = f.k, iter(proof)
    nxt = lambda n: [next(take) for _ in range(n)]
    root, handle, g, lin, quad = nxt(8), nxt(8), nxt(k), nxt(2 * k), nxt(k)
    if not f.judged:
        c.equal(handle, const(ZERO))
    seed = c.chain((f.name, "commit"), const(ZERO), statement + root + handle)
    positions = c.chain((f.name, "answer"), seed, g + lin + quad)
    values = f.hints(c.evs(seed), c.evs(positions))
    if lie:                                               # a false table value that makes a wrong statement pass
        values = lie(values)
    hints = c.news(values)
    gamma, s, pub, at = np.split(np.array(hints), np.cumsum([f.rows, f.rq, len(f.public) + 1]))
    u = proof[-9] if f.judged else {}
    c.zero(add(*lin[:k], u, pub[0], c.dot(pub[1:], statement)))
    slope = lambda m: inv(_slope(m))
    for q in range(QUERIES):
        column, path = nxt(f.rows), nxt(8 * f.height)
        bits = c.bits(positions[q])[:f.height]
        node = c.chain((f.name, "column"), const(ZERO), column)
        for h, b in enumerate(bits):
            left, right = c.swap(b, node, path[8 * h:8 * h + 8])
            node = c.call((f.name, "node", h), const(ZERO) + left + right)
        c.equal(node, root)
        additive = lambda fn: add({0: fn(f.n)}, *(scale(b, fn(1 << i)) for i, b in enumerate(bits)))
        x = additive(lambda y: y)
        recip = [c.inv(add(x, const([j])[0])) for j in range(2 * k)]
        low, high = (additive(lambda y: mul(vanishing(m, y), slope(m))) for m in (k, 2 * k))
        c.need(low, c.dot(g, recip[:k]), c.dot(gamma, column))
        c.need(high, c.dot(lin, recip), c.dot(at[q * f.rows:(q + 1) * f.rows], column))
        a, b, d = (column[f.rw + i * f.rq:f.rw + (i + 1) * f.rq] for i in range(3))
        c.need(high, c.dot(quad, recip[k:]), c.dot(s, [add(c.mul(a[i], b[i]), d[i]) for i in range(f.rq)]))
    c.children.append((f, statement, proof, handle, seed, u, g))
    return c.chain((f.name, "claims"), const(ZERO), seed + positions + hints)


def _slope(m):
    y = 1
    for j in range(1, m):
        y = mul(y, j)
    return y


def read(z, forms):
    c = Circuit(None)
    c.val = z
    return c.evs(forms)


def children_tagged(world, children, z):
    return all(world.ver((g.name, read(z, h), read(z, seed), read(z, [u])[0], read(z, link)), read(z, proof[-8:]))
               for g, _, proof, h, seed, u, link in children if g.judged)


def make_judge(world, trusting=False, link=True):
    """The judge tags mu if it is true. As controls, it may take its caller's word for the gates, or skip the link."""
    def judge(f, mu, opening):
        _, handle, seed, u, g = mu
        table, delta, salt = opening
        gamma, _, _, psi, _ = f.weights(seed)
        w = table.ravel()[:f.nv]
        z, rest = (w ^ delta).tolist(), delta.copy()
        rest[f.outs] = 0
        true = (handle == world.O1(table.tobytes() + delta.tobytes() + salt) and not rest.any()
                and (g == xor(vmul(gamma[:, None], table), 0).tolist() or not link) and u == int(xor(vmul(psi, delta)))
                and children_tagged(world, f.children, z))
        if not trusting:
            for tag, ins, outs in f.gates:
                inp = [z[v] for v in ins]
                true &= [a ^ b for a, b in zip(world.E(tag, inp), real(inp))] == delta[outs].tolist()
        return world._O2(mu) if true else ZERO
    return judge


def check(world, f, statement, proof, blob, tables=True):
    """A validator runs the same constraints on calls of E, calls Ver once, and evaluates all deferred tables."""
    if len(proof) != f.length:
        return False
    c = Circuit(world.E)
    verify(c, f, c.news(statement), c.news(proof))
    return not c.false_rows() and children_tagged(world, c.children, c.val) and (exported(world, blob) == statement[-8:] or not tables)


def exported(world, blob):
    """blob lists (format, seed, positions, blob) for the children; the result is the digest that their parent exports."""
    state = ZERO
    for g, seed, positions, below in blob:
        claims = chain(world, (g.name, "claims"), ZERO, seed + positions + g.hints(seed, positions))
        state = world.E(("export",), state + exported(world, below) + claims)
    return state


def extract(record, f, statement, proof, found):
    """Reads only the record. Appends (format, statement, W + Delta) for the object and all below it; returns the faults."""
    by_digest = record["by digest"]
    level = [proof[:8]]
    for h in reversed(range(f.height)):
        inputs = [by_digest.get(((f.name, "node", h), tuple(d))) for d in level]
        if None in inputs:
            return ["node missing"]
        level = [list(half) for i in inputs for half in (i[8:16], i[16:])]
    columns = []
    for d in level[:f.k]:
        column = []
        for b in reversed(range(-(-f.rows // 16))):
            i = by_digest.get(((f.name, "column", b), tuple(d)))
            if i is None:
                return ["column missing"]
            d, column = i[:8], list(i[8:]) + column
        columns.append(column[:f.rows])
    table = matmul(np.array(columns, np.uint16).T, f.decode)
    z, faults = table.ravel()[:f.nv].tolist(), []
    for tag, ins, outs in f.gates:
        inp = tuple(z[v] for v in ins)
        if real(inp) != [z[v] for v in outs]:
            faults.append("hash circuit false")
        if (tag, inp) not in record:
            faults.append("gate missing")
            continue
        for v, y in zip(outs, record[tag, inp]):
            z[v] = y
    za = np.array(z, np.uint16)
    if (vmul(f.apply(0, za), f.apply(1, za)) != f.apply(2, za)).any() or [z[v] for v in f.public] != statement or z[0] != 1:
        faults.append("constraint false")
    found.append((f, statement, z))
    for g, s, p, *_ in f.children:
        faults += extract(record, g, read(z, s), read(z, p), found)
    return faults
