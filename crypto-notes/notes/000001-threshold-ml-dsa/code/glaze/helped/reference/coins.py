"""Section 6 of specs/pingo.md: the engine for the coins, at all signers and the coordinator."""
from functools import reduce

import numpy as np

from base import H, le
from circuit import ROUNDS, circuit, coin, counts
from values import INV, L, MUL, elements, fmul, lift, octets, raw, rho, weight, xors


def basis(count, s):
    """The Lagrange weights of the nodes 0 to count - 1 at s in F."""
    line = lambda m, u: MUL[INV[m ^ u]][s ^ lift(u)]
    return np.array([reduce(fmul, (line(m, u) for u in range(count) if u != m)) for m in range(count)])


def at_node(V, m):
    """The blocks V, on the axis after the places, read at the node m."""
    nodes = range(V.shape[1])
    return reduce(np.bitwise_xor, (MUL[weight("k", tuple(u for u in nodes if u != i), m, i)][V[:, i]] for i in nodes))


class Coins:
    """actives lists the active places of each block. Iteration gives, round by round and Verdict last,
    the messages and the replies by place. It then leaves the masked coins d and the digest g."""

    def __init__(c, signers, pid, actives, K, nE, far):
        c.S, c.pid, c.far, c.n, c.T = signers, pid, far, len(actives) * K, signers.T
        c.L = np.array([L("k", j, c.T) for j in range(c.T)], np.uint8)
        masked, products = counts(nE, len(actives[0]))
        whole = 1 + products * c.n
        lv = next(l for l in range(99) if 8**l >= whole)
        c.b = [-(-whole // 8**(lv - 1))] + [8] * (lv - 1)
        rows, width, last = 94 + nE + masked, 8 * -(-c.n // 64), sum(2 * b - 2 for b in c.b) + 1
        drawn = signers.shared("coin-draw", pid, lambda d, U: np.concatenate(
            [np.unpackbits(raw(rows * width)(d).reshape(rows, width), 1, c.n, "little").ravel(), elements(d.read(32 * last)).ravel()]))
        c.fair = drawn.xor[:(94 + nE) * c.n].reshape(-1, c.n)
        wires = drawn.kpoints[:, :rows * c.n].reshape(c.T, rows, c.n).swapaxes(0, 1)
        c.wires, c.masks, c.level = wires[:94 + nE], wires[94 + nE:], drawn.kpoints[:, rows * c.n:].reshape(c.T, last, 32)
        bits = [signers.bits("bit", pid + le(b, 2), K, active) for b, active in enumerate(actives)]
        c.beta = np.concatenate([x.kpoints for x in bits], 1).transpose(2, 3, 0, 1)
        c.rho = np.concatenate([rho(x) for x in bits])

    def send(c, r, terms, count):
        """Send and Reply, for the packed terms of each place with count bits. It keeps g_r and the stream of the coins."""
        size = -(-count // 8)
        pads = c.S.pads("coin-pad", range(c.T), le(r, 2) + c.g, raw(size))
        keep = np.packbits(np.arange(8 * size) < count, bitorder="little")
        sent = [(np.frombuffer(x, np.uint8) ^ pads[j]) & keep for j, x in enumerate(terms)]
        e = xors(sent)
        assert len(e) == size and not (e & ~keep).any(), "(N1)"
        c.coins = H("coin-chain", le(r, 2), c.g, e.tobytes())
        c.g = c.coins.read(64)
        return [x.tobytes() for x in sent], e.tobytes()

    def weigh(c, x): return [octets(MUL[c.L[j]][x[j]]) for j in range(c.T)]

    def __iter__(c):
        c.g, new, shown, d = c.pid, None, [], []
        run, masks = circuit(c.wires, c.beta, c.far), iter(c.masks)
        for r in range(1, ROUNDS + 1):
            outputs = run.send(new)
            rest = np.array([linear ^ (next(masks) if masked else 0) for _, linear, masked in outputs])
            forms = rest ^ np.array([reduce(np.bitwise_xor, (MUL[x, y] for x, y in products), 0 * rest[0]) for products, _, _ in outputs])
            terms = [np.packbits(MUL[c.L[j]][forms[:, j]] & 1, bitorder="little").tobytes() for j in range(c.T)]
            sent, reply = c.send(r, terms, len(outputs) * c.n)
            e = np.unpackbits(np.frombuffer(reply, np.uint8), 0, len(outputs) * c.n, "little").reshape(-1, 1, c.n)
            new = [x ^ y ^ linear for x, y, (_, linear, _) in zip(e, rest, outputs)]
            shown += zip((products for products, _, _ in outputs), rest ^ e)
            d += [x[0] for x, (_, _, masked) in zip(e, outputs) if not masked]
            yield sent, [reply] * c.T
        c.d = [int(x) for x in 2**np.arange(13) @ np.array(d)]
        assert c.d == [(coin(x.tolist(), c.far) + int(y.sum())) % 2**13 for x, y in zip(c.fair.T, c.rho)], "d is the coin plus the masks"

        w = elements(c.coins.read(32 * len(shown) * c.n)).reshape(-1, c.n, 32)
        X = [MUL[x[..., None], v] for v, (products, _) in zip(w, shown) for x, _ in products] + [c.level[:, -1:]]
        Y = [lift(y) for products, _ in shown for _, y in products]
        Z = xors([xors(MUL[x[..., None], v], 1) for v, (_, x) in zip(w, shown)])
        full = c.b[0] * 8**(len(c.b) - 1)
        X, Y = (np.pad(V, ((0, 0), (0, full - V.shape[1]), (0, 0))) for V in (np.concatenate(X, 1), np.concatenate(Y, 1)))
        at = 0
        for i, b in enumerate(c.b, 1):
            X, Y = X.reshape(c.T, b, -1, 32), Y.reshape(c.T, b, -1, 32)
            mask, at = c.level[:, at:at + 2 * b - 2], at + 2 * b - 2
            G = np.stack([fmul(at_node(X, m), at_node(Y, m), 1) for m in range(1, 2 * b - 1)], 1)
            sent, reply = c.send(ROUNDS + i, c.weigh(G ^ mask), 256 * (2 * b - 2))
            G = elements(reply) ^ mask
            G = np.concatenate([(Z ^ xors(G[:, :b - 1], 1))[:, None], G], 1)
            s = elements(c.coins.read(32))[0]
            assert s[1:].any() or s[0] > 14, "(N2)"
            X, Y = (fmul(basis(b, s)[None, :, None], V, 1) for V in (X, Y))
            Z = fmul(basis(2 * b - 1, s)[None], G, 1)
            yield sent, [reply] * c.T

        X, Y = X[:, 0], Y[:, 0]
        sent, reply = c.send(ROUNDS + len(c.b) + 1, c.weigh(X), 256)
        x, gamma = elements(reply), elements(c.coins.read(32))
        Delta = fmul(gamma, X ^ x) ^ fmul(x, Y) ^ Z
        yield sent, [reply] * c.T

        blinded = c.weigh(fmul(c.S.elements("coin-blind", c.g, c.T).kpoints, Delta[:, None]))
        pads = [c.S.pads("coin-verdict", range(c.T), c.g + le(v, 2), raw(32)) for v in range(c.T)]
        m = np.array([np.frombuffer(x, np.uint8).reshape(c.T, 32) ^ [pad[j] for pad in pads] for j, x in enumerate(blinded)])
        replies = [xors(np.delete(m[:, v], v, 0)).tobytes() for v in range(c.T)]
        assert all(len(x) == 32 and x == m[v, v].tobytes() for v, x in enumerate(replies)), "(N1), (N3)"
        yield [np.delete(m[j], j, 0).tobytes() for j in range(c.T)], replies
