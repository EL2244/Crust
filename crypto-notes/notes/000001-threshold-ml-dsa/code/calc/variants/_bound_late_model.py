"""One honest active signer beside f cheaters, at eight roots of X^256 + 1 (proofs/glaze-bound-late.md, the rows on radii in Tables A to C).

Shells, the loop for a radius, its shifts and the tilt have their true sizes, in floats, on the row for 5 of 5. A block has one attempt, and a request names all blocks of a pool.
The cheaters take their own parts off each release, so the view holds the honest response, with the noise of the cells on its second part. Counts of tries go into net.time.
"""
import copy

import numpy as np
from scipy.stats import chi

from _inputs_kit import Party, Refused, flow, step

DIM, ROOTS, B, LEVEL, ROOM = 257, 8, 0.0658, 1.07, 0.011
TAIL = np.array([1, 3 / 4, 1 / 2, 3 / 8, 1 / 4, 5 / 32, 3 / 32, 3 / 64, 3 / 128, 5 / 512, 2.0**-8, 2.0**-10, 2.0**-13, 2.0**-17, 2.0**-23, 2.0**-32, 0])
END = np.concatenate([[8.0], chi.isf(TAIL[1:16], DIM), [chi.isf(2.0**-86, DIM)]])
SHIFTS = (1, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 2, 2, 0)
CELL = np.sqrt(np.repeat([0.0, 5592406 / (20250**2 / 3 - 5592406)], [5, 6]))


def chance(l, r): return np.exp(chi.logpdf(r, DIM)) * (END[l + 1] - END[l]) / (32 * (TAIL[l] - TAIL[l + 1]))
def seeded(*a): return np.random.default_rng(int.from_bytes(flow(16, *a), "little"))
def normal(rng, *shape): return rng.standard_normal(shape) + 1j * rng.standard_normal(shape)


GRID = [np.linspace(END[l], END[l + 1], 4001) for l in range(16)]
PEAK = np.array([chance(l, GRID[l]).max() for l in range(16)])
SQUARE = np.array([(chance(l, GRID[l]) * GRID[l]**2).sum() / chance(l, GRID[l]).sum() for l in range(16)]) / DIM - 1


def loop(l, shift, coins):
    """Line 2 of Latent in the shells l, with a coin that drops shift bits. coins(j, todo) gives the two uniform values of try j."""
    out, count, todo, j = np.zeros(len(l)), np.zeros(len(l), int), np.arange(len(l)), 0
    while len(todo):
        x, y = coins(j, todo)
        r = END[l[todo]] + (END[l[todo] + 1] - END[l[todo]]) * x
        keep = y < chance(l[todo], r) * 2.0**shift[todo]
        out[todo[keep]], count[todo[keep]], todo, j = r[keep], j + 1, todo[~keep], j + 1
    return out, count


class Signer(Party):
    """form is that of the key, and shifts are those that the build holds."""

    def __init__(s, net, form, shifts):
        super().__init__(net, "signer")
        s.form, s.own, s.stage = form, net.rng.bytes(32), "new"
        x = normal(net.rng, ROOTS, 11)
        s.line = x / np.linalg.norm(x, axis=1, keepdims=True)
        s.rest, s.build = s.line * np.sqrt(1 - ROOM), np.array(shifts)

    def at(s, stage, then):
        now, s.stage = s.stage, "ended"
        if now != stage:
            raise Refused("turn")
        s.stage = then

    @step()
    def load(s):
        s.at("new", "ended")
        s.shifts = s.build if s.form == "full" or not s.keeps("one rate in the bound form") else np.zeros(16, int)
        if s.form == "full":
            s.need(each_chance_under_nine_tenths=(PEAK * 2.0**s.shifts < 0.9).all())
        s.stage = "loaded"
        return True

    def radii(s, upto):
        """The loops for the shells up to upto, from the start of the stream of step 3."""
        n, rng = len(upto), seeded(s.own, s.pid, 4, "radii")
        out, counts, shared = np.zeros((n, 16)), np.zeros((n, 16), int), {}

        def again(j, todo):
            if j not in shared:
                shared[j] = seeded(s.own, s.pid, 4, j).random((2, n))
            return shared[j][:, todo]
        for l in range(16):
            coins = (lambda j, todo: rng.random((2, len(todo)))) if s.keeps("bits of its own for each try") else again
            out[:, l], counts[:, l] = loop(np.full(n, l), np.full(n, s.shifts[l]), coins)
        return out, counts * (np.arange(16) <= upto[:, None])

    @step("pid", "blocks")
    def roots(s, pid, blocks):
        s.at("loaded", "rooted")
        s.pid, rng = pid, seeded(s.own, pid, 4)
        g, s.u = np.concatenate([rng.standard_normal((blocks, 2 * ROOTS + 1)), np.sqrt(rng.chisquare(DIM - 2 * ROOTS - 1, (blocks, 1)))], 1), rng.random(blocks)
        s.direction = g / np.linalg.norm(g, axis=1, keepdims=True)
        if s.form == "full":
            s.net.time.append(("roots", s.radii(np.full(blocks, 15))[1]))
        return True

    @step("shift")
    def commit(s, shift):
        """shift stands for the public value that tr gives. A uniform direction needs no rotation."""
        s.at("rooted", "committed")
        s.rng = np.random.default_rng(int.from_bytes(s.fresh(), "little"))
        s.shell = ((s.u + shift) % 1)[:, None].__lt__(TAIL[1:16]).sum(1)
        if s.form == "full":
            all_, counts = s.radii(np.full(len(shift), 15) if s.keeps("all sixteen loops again") else s.shell)
            s.radius = all_[np.arange(len(shift)), s.shell]
            s.net.time.append(("commit", counts.sum(1)))
            if not s.keeps("a pick by masks"):
                s.net.time.append(("address", s.shell.copy()))
            s.drawn = all_
        else:
            s.radius, counts = loop(s.shell, s.shifts[s.shell], lambda j, todo: s.rng.random((2, len(todo))))
            s.net.time.append(("commit", counts))
            if not s.keeps("constants read by masks"):
                s.net.time.append(("address", s.shell.copy()))
        s.g = s.radius[:, None] * s.direction
        return True

    @step("c")
    def score(s, c):
        """c holds kappa times the challenge at the roots. The score goes to the ideal coin, which gives the window only."""
        s.at("committed", "scored")
        s.c, g0 = c, s.g[:, :ROOTS] + 1j * s.g[:, ROOTS:2 * ROOTS]
        pad = np.sqrt(B * B - (abs(c)**2).sum(1))
        theta = -(c.conj() * g0).real.sum(1) - pad * s.g[:, 2 * ROOTS] - B * B / 2
        s.passes = theta + s.net.rng.exponential(size=len(c)) >= LEVEL
        return s.passes

    @step("called")
    def answer(s, called):
        s.at("scored", "ended")
        if not s.passes[called].all():
            raise Refused("window")
        g0, n = s.g[called, :ROOTS] + 1j * s.g[called, ROOTS:2 * ROOTS], normal(s.rng, len(called), ROOTS, 11)
        along = np.einsum("rj,nrj->nr", s.line.conj(), n) * (1 - np.sqrt(ROOM))
        z = n - along[:, :, None] * s.line + (g0 + s.c[called])[:, :, None] * s.rest
        return z + CELL * normal(s.rng, len(called), ROOTS, 11)


def releases(net, form, shifts, blocks):
    """One pool under a coordinator that calls each attempt in the window. It gives the signer, the called blocks and the responses."""
    s = Signer(net, form, shifts)
    if not (s.load() and s.roots(pid=net.rng.bytes(32), blocks=blocks) and s.commit(shift=net.rng.random(blocks))):
        return None
    called = np.flatnonzero(s.score(c=normal(net.rng, blocks, ROOTS) * B * np.sqrt(0.4 / 128)))
    return s, called, s.answer(called=called)


def twins(net, blocks):
    """A signer of the full form and a copy from before step 5 answer the same calls, on one coin. It gives the signer and both lists of responses. No test on cm stands in their way here."""
    s = Signer(net, "full", SHIFTS)
    s.load(), s.roots(pid=net.rng.bytes(32), blocks=blocks)
    both, shift, c = (s, copy.deepcopy(s, {id(net): net})), net.rng.random(blocks), normal(net.rng, blocks, ROOTS) * B * np.sqrt(0.4 / 128)
    coin = [x.commit(shift=shift) for x in both] and net.rng.bit_generator.state
    for x in both:
        net.rng.bit_generator.state = coin
        called = np.flatnonzero(x.score(c=c))
    return s, *(x.answer(called=called) for x in both)


def nearest(s, z, weight):
    """The mean cosine between the line of the rest and the leading direction of the weighted second moment."""
    z = z / np.sqrt(1 + CELL**2)
    m = np.einsum("n,nri,nrj->rij", weight, z, z.conj(), optimize=True) / (2 * len(z)) - weight.mean() * np.eye(11)
    size, v = np.linalg.eigh(m)
    lead, true = v[np.arange(ROOTS), :, abs(size).argmax(1)], s.line / np.sqrt(1 + CELL**2)
    return (abs((lead.conj() * true).sum(1)) / np.linalg.norm(true, axis=1)).mean()
