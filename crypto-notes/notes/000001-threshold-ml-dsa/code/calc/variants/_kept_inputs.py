"""Parts of kept_pieces_inputs.py: a log of hash calls, trees, an ideal proof, keys and steering at the sizes of ML-DSA-65 (Table A of proofs/kept-pieces.md)."""
import hashlib
from itertools import combinations
from math import lcm

import numpy as np

import kept_pieces_toy as K
from _inputs_kit import Net, Party, Refused, controls, flow, step

ML, ST, ps, Q, P, times, ball, cell = K.ML, K.ST, K.ps, K.Q, K.P, K.times, K.ball, K.cell
ROWS = {(3, 3): (1612e5, 22369, 1.746, 31), (3, 4): (1669e5, 22748, 1.985, 48), (3, 5): (1707e5, 22997, 2.267, 75), (5, 5): (1072e5, 23747, 2.024, 244)}      # V, hid, M, K of suite 1
NONE, SIZES = bytes(48), 20      # SIZES stands for the counts of a proof. With the count 0 each statement passes.


class World(Net):
    """It also holds the log, with the time of each first call, and the events that a game would count. Only plays and the game read it."""

    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.now, n.log, n.asked, n.proofs, n.events, n.slots, n.tests, n.answers, n.approved = 0, {}, {}, set(), set(), {}, {}, {}, set()

    def tick(n):
        n.now += 1
        return n.now

    def on(n, rule):
        n.met.add(rule)
        return rule not in n.drop

    def h(n, *x, owner=None):
        d = flow(32, *x)
        n.log.setdefault(d, [n.tick(), x, owner, np.inf])
        return d

    def opens(n, d): n.log[d][3] = min(n.log[d][3], n.tick())

    def pre(n, d, t, me):
        """The preimage that the log held at time t. Closed leaves of the party me have none."""
        e = n.log.get(d)
        return e[1] if e and e[0] <= t and (me is None or e[2] != me or e[3] <= t) else None

    def values(n, xs, log=True):
        if log:
            for x in xs:
                n.asked.setdefault(x, n.tick())
        return [hashlib.shake_256(x).digest(48) for x in xs]

    def leaf(n, kind, gid, party, nm, at, value, salt, owner=None):
        return n.h("leaf", kind, gid, party if n.on("leaf party") else 0, nm if n.on("leaf name") else 0, at if n.on("leaf address") else 0, value, salt, owner=owner)

    def read(n, root, pos, depth, kind, gid, party, nm, at, t, me):
        """Extraction: the value at this position under the root, or None."""
        d = root
        for bit in range(depth - 1, -1, -1):
            x = n.pre(d, t, me)
            if not x or x[0] != "node" or pos >> depth:
                return None
            d = x[1 + (pos >> bit & 1)]
        x = n.pre(d, t, me)
        return x[6] if x and x[:3] == ("leaf", kind, gid) and x[3] in (0, party) and x[4] in (0, nm) and x[5] in (0, at) else None

    def prove(n, digest, view, party, nm, long, rows, sizes, block=0):
        """The ideal proof. A row is (address, slot, rule less mask, value, verdict). It gives a string only if the block under this digest meets them. A block has one row of masks for each slot, so of two rows on one slot it reads the last."""
        x = n.log[digest][1]
        u, xi = x[6]
        if sizes and (x[3] not in (0, party) or x[4] not in (0, nm) or x[5] not in (0, block) or any(not 0 <= s < len(u) or K.verdict((v + u[s]) % P, ball(ct), xi if long else None) != said for _, s, v, ct, said in {r[1]: r for r in rows}.values())):
            return None
        out = flow(32, "proof", digest, view if n.on("view") else 0, party, nm, block, long, rows, sizes)
        n.proofs.add(out)
        return out

    def accepts(n, proof, digest, view, party, nm, long, rows, sizes, block): return proof in n.proofs and proof == flow(32, "proof", digest, view if n.on("view") else 0, party, nm, block, long, rows, sizes)

    # ---- what the game counts, from the true values of honest parties ----
    def tested(n, y, ct):
        seen = n.tests.setdefault(y.tobytes(), set())
        seen.add(ct)
        if len(seen) > 1:
            n.events.add("two tests")

    def unmasked(n, digest, slot, at, shown, rule):
        old = n.slots.setdefault((digest, slot), (at, shown, rule))
        if old[0] != at and ((old[1] - shown - old[2] + rule) % P == 0).all() and (old[2] != rule).any():
            n.events.add("rules")

    def answered(n, y, c, z, share):
        """z is a response with all masks taken off, times L. Two on one nonce are divided as an adversary would."""
        for c2, z2 in n.answers.setdefault(y.tobytes(), []):
            if (c != c2).any() and (np.rint(K.back(K.F(ML.centred(z - z2))/K.F(c - c2))).ravel() == share).all():
                n.events.add("key")
        n.answers[y.tobytes()].append((c, z))

    def forged(n, g, msg, sig):
        good = bool(sig) and ML.stock_verify(ps, g.pk, b"", msg, sig)
        if good and msg not in n.approved:
            n.events.add("forgery")
        return good


class Tree:
    def __init__(t, net, leaves):
        t.depth = depth(len(leaves))
        t.rows = [list(leaves) + [bytes(32)]*(2**t.depth - len(leaves))]
        while len(t.rows[-1]) > 1:
            r = t.rows[-1]
            t.rows.append([net.h("node", r[i], r[i + 1]) for i in range(0, len(r), 2)])
        t.root = t.rows[-1][0]

    def path(t, pos): return [r[pos >> d ^ 1] for d, r in enumerate(t.rows[:-1])]


def depth(count): return max(1, (count - 1).bit_length())


def climb(net, d, pos, path):
    for k, x in enumerate(path):
        d = net.h("node", x, d) if pos >> k & 1 else net.h("node", d, x)
    return d


def base(ok):
    """A test that no play drops: lengths, ranges, tests of the base and values that a state does not hold."""
    if not ok:
        raise Refused("base")


def vector(v, size, top): return isinstance(v, np.ndarray) and v.shape == (size,) and 0 <= v.min() and v.max() < top


class Signer(Party):
    """What both sections share: draws, leaves and the tests of Table A."""

    def __init__(s, net, g, i, corrupt=False):
        super().__init__(net, i, corrupt)
        s.g, s.i, s.kappa, s.states = g, i, net.rng.bytes(32), {}

    def tester(s, x, var, M, long, slack, band, noise=0.0):
        t = K.Tester(x, var, M, long, slack, band, noise)
        t.key = s.kappa
        return t

    def draw(s, *label, size=32): return flow(size, "draw", s.kappa, label)
    def masks(s, tk, at, slots): return K.stream(s.kappa, "block", tk, at).integers(0, P, (slots, 257))

    def outcome(s, t, y, E, rule, ct, proves):
        c = ball(ct)
        out = t.outcome(y, E, c)
        if not s.corrupt:
            s.net.tested(y, (ct, float(E)))
            if (times(c, t.x)**2/t.var).sum() > s.g.nu2*s.g.var[0]/t.var[0]:
                s.net.events.add("long shift")
        a = np.where(rule[:256] > P//2, rule[:256] - P, rule[:256])
        backed = K.verdict(rule, c, t.xi) == {"firm": "yes", "no": "no"}.get(out) and abs(int(c @ a))*K.DELTA <= 3
        return out if backed or not proves else "soft"

    def under(s, rule, root, count, pos, d, op):
        """The digest d has a path to the root. count is the number of leaves that the description gives."""
        if s.keeps("position"):
            base(len(op["path"]) == depth(count))
        else:
            pos = op.get("pos", pos)
        s.need(**{rule: lambda: climb(s.net, d, pos, op["path"]) == root})

    def leaf(s, rule, root, count, pos, kind, party, nm, at, op, size, top):
        base(isinstance(op, dict) and vector(op["v"], size, top))
        s.under(rule, root, count, pos, s.net.leaf(kind, s.g.gid, party, nm, at, op["v"], op["salt"]), op)
        return op["v"]

    def proof(s, pf, view, party, nm, long, rows, block=0):
        """rows hold the formed slots. A copy of slots, form or counts in the message is dropped while the rule is kept."""
        if not s.keeps("slot") and "slots" in pf:
            rows = [(a, pf["slots"].get(a, k), v, ct, said) for a, k, v, ct, said in rows]
        long, sizes = (long, SIZES) if s.keeps("proof sizes") else (pf.get("long", long), pf.get("sizes", SIZES))
        s.need(proof=lambda: s.net.accepts(pf["pi"], pf["digest"], view, party, nm, long, rows, sizes, block))


class Key(K.Group):
    """A dealt key of T of N on stock pieces. full = False steers over 8 offsets and picks the first challenge that passes, for plays that make no signature."""

    def __init__(g, net, T, N, full):
        V, hid, g.M, g.top = ROWS[T, N]
        g.net, g.T, g.N, g.full, g.L, g.var, g.memo, g.files = net, T, N, full, lcm(*range(1, min(T, N - T + 1) + 1)), np.repeat([32*V, V], [1280, 1536]), {}, {}
        rho, g.gid = net.rng.bytes(32), net.rng.bytes(32)
        g.ahat, g.piece = ML.expand_a(ps, rho), {U: net.rng.integers(-4, 5, 2816) for U in combinations(range(1, N + 1), T - 1)}
        g.t1, t0 = ML.power2round(sum(g.image(x) for x in g.piece.values()) % Q)
        g.pk, g.key, g.pair = ML.pk_encode(rho, g.t1), ST.Key(ps, g.ahat, t0, hid, 1, 3), {p: net.rng.bytes(32) for p in combinations(range(1, N + 1), 2)}
        g.nu2 = 1.84*49*(20/3/g.var).sum()*sum(len(set(range(1, T + 1)) - set(U))**-2 for U in g.piece if 1 not in U)      # nu_max^2: 0.108^2 at 3 of 5 and 0.094^2 at 5 of 5

    def share(g, i, S): return sum(g.L//len(set(S) - set(U))*x for U, x in g.piece.items() if i not in U)      # L times the share
    def mu(g, msg): return ML.message_hash(g.pk, b"", msg)

    def shift(g, file):
        """The file names one more monomial of the offset."""
        if file not in g.files:
            u = np.zeros(1280, np.int64)
            u[512 + file[0]] = 1
            g.files[file] = u, ML.mat_vec(g.ahat, u, K.Z)
        return g.files[file]

    def place(g, w):
        least, ST.least_score = ST.least_score, lambda a, b, r, _: least(a, b, r, 512 if g.full else 8)
        try:
            return K.Group.place(g, w)
        finally:
            ST.least_score = least

    def point(g, cells, file=None): return (K.opened(cells) + (g.shift(file)[1] if file else 0)) % Q

    def run(g, mu, w, first=False, log=True):
        """Steer, or the program of lanes if first. Gives the inputs that count and the pick (index, value) or None."""
        if (mu, w.tobytes()) not in g.memo:
            g.memo[mu, w.tobytes()] = g.inputs(mu, w)
        x = g.memo[mu, w.tobytes()]
        v = g.net.values(x, log)
        if first:
            r = K.first_fit(v)
            return x[:r[0] + 1 if r else 8], r
        if not g.full:
            return x, next(((k, ct) for k, ct in enumerate(v) if ST.admissible(ps, ball(ct))), None)
        if (mu, w.tobytes(), 1) not in g.memo:
            g.memo[mu, w.tobytes(), 1] = g.steer(mu, w, v)
        return x, g.memo[mu, w.tobytes(), 1]

    def join(g, w, pick, zs, file=None): return g.combine(w, *pick, list(zs) + ([g.shift(file)[0]] if file else []))


def rule(said):
    """A rule of a cheater's choice. "mixed" follows the sum of the signs of the challenge."""
    return np.append(np.full(256, 2**20*(said == "mixed")), {"yes": 2**28, "no": -2**28, "mixed": 0}[said]) % P


def value(net, r, said, ok):
    """A value that passes ok, on which the rule r has this verdict."""
    return next(x for x in iter(lambda: net.rng.bytes(48), None) if ok(x) and K.verdict(r, ball(x)) == said)


def play(want, f, *a, **k):
    """A play works if its event shows. Under all rules any event counts."""
    def run(net):
        f(net, *a, **k)
        return want in net.events if net.drop else bool(net.events)
    return run
