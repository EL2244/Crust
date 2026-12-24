"""Section 5 of specs/glaze-helped-ahead.md: the engine for the powers, and the joint rounds."""
from itertools import zip_longest

import numpy as np

from base import H, cut, le, num
from values import L, P, fe, fes, obj, wire


def below_P(data, count):
    values = obj(map(num, cut(data, 32)))
    assert len(data) == 32 * count and all(values < P)
    return values


class Powers:
    """lam and z hold the points by place, of the blind and of the folding coin of each series. mu[u] holds those of lam z^u."""

    def __init__(e, S, pid, lam, z): e.S, e.pid, e.g, e.z, e.mu = S, pid, pid, z, [np.outer(lam, [1] * z.shape[1])]

    def send(e, r, forms):
        """The messages and the reply of round r. It keeps the wires and the rest of the call of the chain."""
        S, count = e.S, forms.shape[1]
        mask = S.fields("helped-power-mask", e.pid + le(r, 2), count).points
        pads = S.pads("helped-power-pad", range(S.T), le(r, 2) + e.g, fes(count), P)
        sent = [(L("p", j, S.T) * (forms[j] - mask[j]) + pads[j]) % P for j in range(S.T)]
        reply = wire(sum(sent) % P)
        e.chain = H("helped-power-chain", le(r, 2), e.g, reply)
        e.g, e.wires = e.chain.read(64), (below_P(reply, count) + mask) % P  # (D2)
        return [wire(x) for x in sent], [reply] * S.T

    def rounds(e):
        """Messages and replies by place."""
        S, mu = e.S, e.mu
        for u in range(1, 31):
            yield e.send(u, mu[u - 1] * e.z)
            mu.append(e.wires)
        w = np.array([[fe(e.chain) for u in range(2, 31)] for s in range(e.z.shape[1])], object)
        yield e.send(31, sum((mu[1] * mu[u - 1] - mu[0] * mu[u]) @ w[:, u - 2:u - 1] for u in range(2, 31)))
        blind = S.fields("helped-power-blind", e.g, S.T).points
        pads = [S.pads("helped-power-verdict", range(S.T), e.g + le(v, 2), fe, P) for v in range(S.T)]
        y = [(L("p", j, S.T) * blind[j] * e.wires[j] + obj(x[j] for x in pads)) % P for j in range(S.T)]
        replies = [le(sum(y[j][v] for j in range(S.T) if j != v) % P, 32) for v in range(S.T)]
        yield [wire(np.delete(y[j], j)) for j in range(S.T)], replies
        assert all((below_P(x, 1)[0] + y[v][v]) % P == 0 for v, x in enumerate(replies)), "(D2), (D3)"


def joint(T, *engines):
    """The rounds of the engines side by side. An engine with no such round has an empty part."""
    for parts in zip_longest(*engines, fillvalue=([b""] * T, [b""] * T)):
        yield tuple([b"".join(x) for x in zip(*side)] for side in zip(*parts))
