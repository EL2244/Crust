"""The engine of proofs/pingo-coin.md at its true sizes: seeds, points, the circuit, the folded check and the verdict."""
import hashlib
from itertools import combinations

import numpy as np

BLOCKS, ROUNDS = (8, 8, 9, 9, 9), 25
MUL = np.zeros((256, 256), np.uint8)  # GF(2^8) modulo z^8 + z^4 + z^3 + z + 1
for bit, a in enumerate([np.arange(256)] * 8):
    for _ in range(bit):
        a = (a << 1) ^ np.where(a & 128, 0x11B, 0)
    MUL ^= np.outer(a, np.arange(256) >> bit & 1).astype(np.uint8)
INV = (MUL == 1).argmax(axis=1).astype(np.uint8)
TAIL = {0: 4, 1: 2, 3: 1}  # GF(2^256) is GF(2^8)[Z] modulo Z^32 + Z^3 + 2Z + 4; an element is 32 bytes
ONE = np.eye(1, 32, dtype=np.uint8)[0]
xor = lambda a, axis=0: np.bitwise_xor.reduce(a, axis=axis)


def times(a, b, add=False):
    """Products in GF(2^256) along the last axis, or their sum."""
    out = np.zeros((63,) if add else np.broadcast_shapes(a.shape, b.shape)[:-1] + (63,), np.uint8)
    for i in range(32):
        p = MUL[a[..., i:i + 1], b]
        out[..., i:i + 32] ^= xor(p.reshape(-1, 32)) if add else p
    for k in range(62, 31, -1):
        for d, c in TAIL.items():
            out[..., k - 32 + d] ^= MUL[c, out[..., k]]
    return out[..., :32]


def power(a, n):
    out = ONE
    for bit in bin(n)[2:]:
        out = times(out, out)
        out = times(out, a) if bit == "1" else out
    return out


def basis(n, at):
    """The Lagrange weights of the nodes 0 .. n - 1 at an element of GF(2^256)."""
    out = np.tile(ONE, (n, 1))
    for m in range(n):
        i = np.arange(n) != m
        out[i] = MUL[INV[np.arange(n)[i] ^ m][:, None], times(out[i], at ^ MUL[m, ONE])]
    return out


def weight_at(at, node, nodes):
    """The Lagrange weight of one node at an element of GF(2^8)."""
    out = 1
    for m in set(nodes) - {node}:
        out = MUL[out, MUL[at ^ m, INV[node ^ m]]]
    return out


def H(*parts, size=64):
    raw = (p.tobytes() if isinstance(p, np.ndarray) else p if isinstance(p, bytes) else repr(p).encode() for p in parts)
    return hashlib.shake_256(b"".join(len(x).to_bytes(8, "little") + x for x in raw)).digest(size)


bits = lambda shape, *label: np.unpackbits(np.frombuffer(H(*label, size=-(-int(np.prod(shape)) // 8)), np.uint8))[:np.prod(shape)].reshape(shape)
field = lambda n, *label: np.frombuffer(H(*label, size=32 * n), np.uint8).reshape(n, 32)
link = lambda n, *label: (lambda x: (x[:2].tobytes(), x[2:]))(field(n + 2, "chain", *label))  # one call gives the digest and n coins


def alias(ratio):
    """Sixteen masses in proportion to 2^(-ratio j / 256): thresholds of 43 bits, aliases, and the largest relative error."""
    from mpmath import mp, mpf
    mp.prec = 200
    w = [mpf(2)**(-mpf(j) * ratio / 256) for j in range(16)]
    n = [int(x / sum(w) * 2**47 + 0.5) for x in w]
    n[0] += 2**47 - sum(n)
    error, masses = max(abs(a / mpf(2)**47 * sum(w) / x - 1) for a, x in zip(n, w)), list(n)
    small, large, thr, to = [j for j in range(16) if n[j] < 2**43], [j for j in range(16) if n[j] >= 2**43], [0] * 16, list(range(16))
    while small:
        s, g = small.pop(), large.pop()
        thr[s], to[s], n[g] = n[s], g, n[g] - (2**43 - n[s])
        (small if n[g] < 2**43 else large).append(g)
    return thr, to, float(error), masses


TABLES = alias(1), alias(16)


def forms(values, width):
    """For each bit of a table of 16 values, lowest first, the products of cell bits whose sum it is."""
    f = np.array([[v >> b & 1 for v in values] for b in range(width)])
    for b in range(4):
        f[:, [m for m in range(16) if m >> b & 1]] ^= f[:, [m ^ 1 << b for m in range(16) if m >> b & 1]]
    return [np.flatnonzero(row) for row in f]


def sizes(n):
    """Blocks at each level for a vector of n places."""
    levels = next(l for l in range(1, 20) if 8**l >= n)
    return [-(-n // 8**(levels - 1))] + [8] * (levels - 1)


class Key:
    def __init__(self, T, f, seed):
        self.T, self.f, self.S = T, f, range(1, T + 1)
        self.sets = {U: H(seed, U, size=32) for U in combinations(self.S, f)}
        self.pairs = {p: H(seed, "pair", p, size=32) for p in combinations(self.S, 2)}
        self.phi = {(U, j): weight_at(j, 0, (0,) + U) for U in self.sets for j in range(T + 1)}
        self.L = {j: weight_at(0, j, self.S) for j in self.S} | {0: 1}

    def point(self, j, draw, *label, without=None, sets=None):
        """The point of signer j (j = 0: the value) of a value drawn over the sets that miss 'without'."""
        return xor([MUL[self.phi[U, j], draw(self.sets[U], U, *label)] for U in sets or self.sets if j not in U and without not in U])

    def pad(self, j, draw, *label, peers=None):
        return xor([draw(k, p, *label) for p, k in self.pairs.items() if j in p and (peers is None or sum(p) - j in peers)])


def circuit(w, r, active, chain, far, shown):
    """The places of round r: (name, products, linear part, whether it has a mask). w holds the wires, shown the opened bits."""
    out, add = [], lambda *names: xor([w[n] for n in names] + [w[0]])
    for t, (thr, to, *_) in enumerate(TABLES):
        begin = len(out)
        m = lambda terms: add(*[("m", t, x) for x in terms])
        for x in range(16):
            if r == (x.bit_count() + 1) // 2 and x.bit_count() > 1:
                low = 3 if x == 15 else x & -x
                out.append((("m", t, x), [(w["m", t, low], w["m", t, x ^ low])], w[0], 1))
        digit, start = forms(thr, 43)[::-1], np.cumsum((0,) + BLOCKS)
        pick = lambda B: [(add(("p", t, B, s), ("p", t, B, s + 1)), m(digit[start[B] + s])) for s in range(BLOCKS[B])]
        for B, size in enumerate(BLOCKS):
            if r < size:
                out.append((("p", t, B, r + 1), [(w["p", t, B, r], w["r", t, B, r])], w[0], 1))
            if r == size and B:
                out.append((("S", t, B), pick(B), w[0], 1))
            if r == 7 + B and 0 < B < 4:
                out.append((("P", t, B), [(w["P", t, B - 1] if B > 1 else w["p", t, 0, 8], w["p", t, B, size])], w[0], 1))
        if r == 11:
            out.append((("keep", t), pick(0) + [(w["P", t, B - 1] if B > 1 else w["p", t, 0, 8], w["S", t, B]) for B in range(1, 5)], w[0], 1))
        if r == 12:
            out += [(("E", 4 * t + b), [(w["keep", t], w["m", t, 1 << b] ^ m(x))], m(x), 1) for b, x in enumerate(forms(to, 4))]
        out[begin:] = sorted(out[begin:], key=lambda p: "mpSP".find(p[0][0]))  # the order of Table 2
    if r < chain:
        out.append((("q", r + 1), [(w["q", r], w["c", r])], w[0], 1))
    if r <= 13:
        column = [w["b", s, r - 1] for s in range(len(active[0]))] + [w[n] for n in w if n and n[:2] == ("carry", r - 1)]
        total = column.pop(0)
        while column:
            x, y = column.pop(0), column.pop(0) if column else w[0]
            out += [(("carry", r, len(column)), [(total ^ y, x ^ y)], y, 1)] if r < 13 else []
            total = total ^ x ^ y
        w["w", r - 1] = total
    if r >= 13:
        l = r - 13
        if l >= 8:
            w["E", l] = add(*[("q", k + s) for k in range(chain) for s in (0, 1) if k >> l - 8 & 1], *[("q", chain)] * (far >> l - 8 & 1))
        u = add(("w", l), ("E", l))
        if l:
            out.append((("s", l), [(w["w", l - 1], w["E", l - 1])], u ^ MUL[1 ^ shown[l - 1], add(("w", l - 1), ("E", l - 1))], 0))
        else:
            out.append((("s", 0), [], u, 0))
    return out


def inputs(key, j, pid, K, active, chain, flip=lambda name: 0, sets=None, fair=None):
    """The drawn wires of K attempts, in blocks of equal size with the listed active sets. 'fair' forces the fair bits."""
    fair = iter(key.point(j, lambda *a: bits((94 + chain, K), *a), pid, "fair", sets=sets) if fair is None else fair)
    w = {0: np.zeros(K, np.uint8), ("q", 0): np.ones(K, np.uint8)}
    for t in range(2):
        w |= {("m", t, 0): w["q", 0]} | {("m", t, 1 << b): next(fair) for b in range(4)}
        for B, size in enumerate(BLOCKS):
            w |= {("r", t, B, s): next(fair) for s in range(size)}
            w |= {("p", t, B, 0): w["q", 0], ("p", t, B, 1): w["r", t, B, 0]}
    w |= {("c", s): next(fair) for s in range(chain)}
    w["q", 1] = w["c", 0]
    for s in range(len(active[0])):
        draw = lambda i: lambda *a: bits((key.T + 1, 13, K // len(active)), *a)[i]
        block = [key.point(j, draw(A[s]), pid, "bit", b, without=A[s], sets=sets) for b, A in enumerate(active)]
        w |= {("b", s, l): x ^ flip(("b", s, l)) for l, x in enumerate(np.concatenate(block, axis=1))}
    return w


def signer(key, j, pid, K, active, chain, far, drop=(), flip=lambda name: 0, log=None, fair=None):
    """One signer: yields each message, takes each reply, and returns (verdict, d, digest). 'drop' names rules that are left out."""
    w, g, shown, rows, log = inputs(key, j, pid, K, active, chain, flip, fair=fair), H("name", pid), [], [], {} if log is None else log
    label = lambda: pid if "view in pads" in drop else g
    hide = lambda draw, *x: 0 if j == 0 or "pads" in drop else key.pad(j, draw, *x)
    odd = lambda e, like, top=255: "length" not in drop and (e.shape != like.shape or (e > top).any())  # a bit takes a byte, with seven bits of fill
    for r in range(1, ROUNDS + 1):
        places = circuit(w, r, active, chain, far, shown)
        mu = key.point(j, lambda *a: bits((len(places), K), *a), pid, "mask", r)
        mu = np.array([(x ^ flip(p[0])) * p[3] for x, p in zip(mu, places)], np.uint8)
        term = np.array([xor([MUL[x, y] for x, y in p[1]] + [p[2]]) for p in places]) ^ mu
        log[r], log["g"] = [p[0] for p in places], g
        e = yield (MUL[key.L[j], term] & 1) ^ hide(lambda *a: bits(term.shape, *a), "pad", label(), r)
        if odd(e, term, 1):
            return False, None, g
        for p, m, x in zip(places, mu, e):
            w[p[0]] = x ^ m
            shown += [] if p[3] else [x]
            rows += [(p[1], p[2] ^ m ^ x)] if p[3] or "openings in the batch" not in drop else []
        g, weight = link(len(rows) * K * (r == ROUNDS), r, g, e if "replies in the weights" not in drop else 0)
    weight = weight.reshape(-1, K, 32)
    log.update(w=w, weight=weight, left=[x for p, _ in rows for x, _ in p], row=[n for n, (p, _) in enumerate(rows) for _ in p])
    X = np.concatenate([MUL[x[:, None], o] for (p, _), o in zip(rows, weight) for x, _ in p] + [key.point(j, lambda *a: field(1, *a), pid, "last")])
    X[-1] *= "last mask" not in drop
    Y = np.concatenate([y for p, _ in rows for _, y in p] + [[0]]).astype(np.uint8)[:, None] * ONE
    Z, log["coins"] = xor([xor(MUL[z[:, None], o]) for (_, z), o in zip(rows, weight)]), []
    for r, L in enumerate(plan := sizes(len(X)), ROUNDS + 1):
        size = int(np.prod(plan[r - ROUNDS:]))
        X, Y = (np.concatenate([v, np.zeros((L * size - len(v), 32), np.uint8)]).reshape(L, size, 32) for v in (X, Y))
        at = lambda v, n: v[n] if n < L else xor([MUL[weight_at(n, i, range(L)), v[i]] for i in range(L)])
        inner = (lambda a, b: xor(MUL[a, b[:, :1]])) if r == ROUNDS + 1 else (lambda a, b: times(a, b, add=True))
        mu = key.point(j, lambda *a: field(2 * L - 2, *a), pid, "mask", r)
        term = np.array([inner(at(X, n), at(Y, n)) for n in range(1, 2 * L - 1)]) ^ mu
        log["g"], log["L"] = g, L
        e = yield MUL[key.L[j], term] ^ hide(lambda *a: field(2 * L - 2, *a), "pad", label(), r)
        if odd(e, term):
            return False, None, g
        g, (zeta,) = link(1, r, g, e if "replies in the coins" not in drop else 0)
        assert zeta[1:].any() or zeta[0] > 14  # a signer stops at a node
        log["coins"].append((L, zeta))
        G = np.concatenate([[Z ^ xor((e ^ mu)[:L - 1])], e ^ mu])
        X, Y = (xor(times(basis(L, zeta)[:, None], v)) for v in (X, Y))
        Z = times(basis(2 * L - 1, zeta), G, add=True)
    x = yield MUL[key.L[j], X[0]] ^ hide(lambda *a: field(1, *a)[0], "pad", label(), "open")
    if odd(x, ONE):
        return False, None, g
    g, (gamma,) = link(1, "open", g, x)
    delta = times(gamma, X[0] ^ x) ^ times(x, Y[0]) ^ Z
    name = lambda v, rule: 0 if rule in drop else v
    blind = lambda v: ONE if "blind" in drop else key.point(j, lambda *a: field(1, *a)[0], g, "blind", name(v, "target in blinds"))
    part = {v: MUL[key.L[j], times(blind(v), delta)] ^ hide(lambda *a: field(1, *a)[0], "verdict", g, name(v, "target in pads")) for v in key.S}
    log["own"], log["delta"] = part.pop(j), delta
    reply = yield part
    if odd(reply, ONE):
        return False, None, g
    return bool((reply == log["own"]).all()), sum(b.astype(int) << l for l, b in enumerate(shown)), g


def run(key, pid, *shape, drop=(), move=lambda r, reply, sent, logs: None, other=()):
    """The coordinator adds the messages, and 'move' may change its replies. The signers in 'other' run on another name.

    The run ends once a signer has ended, and a signer that still waits has not passed."""
    logs = {j: {} for j in key.S}
    party = {j: signer(key, j, (pid, j in other), *shape, drop=drop, log=logs[j]) for j in key.S}
    sent, r, seen, out = {j: next(p) for j, p in party.items()}, 1, [], {}
    while not out:
        last = isinstance(sent[1], dict)
        reply = {v: xor([sent[j][v] for j in key.S if j != v]) if last else xor(list(sent.values())) for v in key.S}
        move("verdict" if last else r, reply, sent, logs)
        seen.append((sent, reply))
        sent, r = {}, r + 1
        for j, p in party.items():
            try:
                sent[j] = p.send(reply[j])
            except StopIteration as end:
                out[j] = end.value
    return {j: out.get(j, (False, None, None)) for j in key.S}, logs, seen


def clear(key, pid, *shape, replies=None, flip=lambda name: 0, fair=None):
    """The circuit on values: the true reply at each place, on the given replies or else on the true ones."""
    log, true = {}, {}
    party = signer(key, 0, (pid, False), *shape, flip=flip, log=log, fair=fair)
    sent = next(party)
    for r in range(1, ROUNDS + 1):
        true |= dict(zip(log[r], sent))
        if r < ROUNDS or shape[0] == 1:
            sent = party.send(sent if replies is None else replies[r - 1])
    return true, log
