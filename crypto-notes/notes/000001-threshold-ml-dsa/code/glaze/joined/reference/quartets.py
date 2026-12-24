"""The pool of sections J6 and T3."""
import re
from multiprocessing import Pool
from types import SimpleNamespace

import numpy as np

import argument
import draws
import tasks
from insecure import P, SLOTS, Session, pack
from rows import NOTE, TOSSED, J, le, need
from glaze_joined import cut, inv, put
from glaze_tossed import T, T48, node

TEXTS = open(NOTE + "/code/calc/variants/comb-128.txt").read(), open(NOTE + "/proofs/glaze-lean.md").read().split("*A comb of 64 points.*")[1].split("\x60" * 3)[1]
COMB = {len(c): tuple(c) for c in ([int(v) for v in re.findall(r"\d+", t)] for t in TEXTS)}
UNIT, HALF, KEY_BLOCK = 3 << 37, inv(2), 2**32 - 1
WORKERS = 4
shape = lambda r: argument.TOSSED if r.kind == TOSSED else argument.PLAIN


def spread(f, jobs):
    with Pool(WORKERS) as pool:
        return pool.starmap(f, jobs, 1)


def root(x):
    """The root below P/2 (Tonelli and Shanks)."""
    need(x and pow(x, P // 2, P) == 1, "C7")
    e, odd = 17, P >> 17
    c, t, r = pow(7, odd, P), pow(x, odd, P), pow(x, (odd + 1) // 2, P)
    while t != 1:
        i = next(i for i in range(1, e) if pow(t, 1 << i, P) == 1)
        b = pow(c, 1 << e - i - 1, P)
        e, c, t, r = i, b * b % P, t * b * b % P, r * b % P
    return min(r, P - r)


class Layout:
    """at[x] holds the ciphertexts and the slots of x over all coins. x names a source, or a source and one of its twins."""

    def __init__(l, coins, n, w):
        l.count, l.pairs, l.at, k = -(-coins // SLOTS), [], {}, np.arange(coins)
        kinds = [(1, [[i] for i in range(n - 2)] + [["s3"]]), (0, [[n - 2, n - 1]]), (1, [["s0", "s1", "s2"]]), (3 + 2 * w, [["s4"], ["s5"]])] + [(4, [["s6"]])] * w
        for twins, units in kinds:
            sources = len(units[0])
            for r, names in enumerate(units):
                group, slot = divmod(k * len(units) + r, SLOTS)
                for i, x in enumerate(names + [(names[-1], j) for j in range(twins)]):
                    l.at[x] = l.count + group * (sources + twins) + i, slot
            for _ in range(-(-coins * len(units) // SLOTS)):
                at, l.count = l.count, l.count + sources + twins
                l.pairs += [(at + i, at + i) for i in range(sources)] + [(at + i, at + j) for i in range(sources) for j in range(i + 1, sources)]
                l.pairs += [(at + sources - 1, at + sources + j) for j in range(twins)]
        need(l.count <= 176 and len(l.pairs) <= 192, "the caps")
        l.signs = [*range(n)] + [f"s{i}" for i in range(6 + w)]

    def pair(l, x, y): return np.array([l.pairs.index(p) for p in zip(l.at[x][0], l.at[y][0])]), l.at[x][1]

    def opened(l):
        out = {}
        for e, slot in (p for x in l.signs for p in zip(*l.pair(x, x))):
            out.setdefault(e, []).append(slot)
        return out


def program(s, l, r):
    """Gives the shares of E, one line for each member. Rank 0 holds each constant."""
    n, w, cf = r.chain, r.comb // 128, J.walsh(COMB[r.comb])
    one = np.array([[int(a == 0)] * len(l.at[0][1]) for a in s.all], object)
    value = lambda x: s.values[:, l.at[x][0], l.at[x][1]].astype(object)
    product = lambda x, y: s.products[(slice(None), *l.pair(x, y))].astype(object)
    f = {x: np.array([inv(root(int(v))) for v in s.squares[l.pair(x, x)]], object) for x in l.signs}
    sign, both = lambda x: value(x) * f[x] % P, lambda x, y: product(x, y) * f[x] * f[y] % P

    def by(asked):
        """One round. Each entry holds a value, a sign and the number of its twin, and gives their product."""
        t = s.open(np.hstack([y - value((x, j)) for y, x, j in asked] + [one[:, :0]])).reshape(len(asked), one.shape[1])
        return [(u * value(x) + product(x, (x, j))) * f[x] % P for u, (_, x, j) in zip(t, asked)]
    low = (one + sign(n - 2)) * HALF
    v = (low + (low + sign(n - 1) * HALF + both(n - 2, n - 1) * HALF) * HALF * (1 + r.far * inv(UNIT) - n)) % P
    M = {0: one, 1: sign("s0"), 2: sign("s1"), 4: sign("s2"), 3: both("s0", "s1"), 5: both("s0", "s2"), 6: both("s1", "s2")}
    F = lambda A: sum(cf[A | U] * M[U] for U in range(8)) % P
    for step in range(max(n - 2, 4 + w)):
        if step == 0:
            merges = [(0, M[3], "s2", 0)]
        elif step == 1:
            merges = [(F(A), F(A | 1 << 5 - b), f"s{5 - b}", j) for b in (0, 1) for j in range(2 << w) for A in [b << 3 | (j >> w) << 4 + b | (j & w) << 6]]
        elif step == 2 and w:
            merges = [(x[2 * j], x[2 * j + 1], "s6", j) for j in range(4)]
        elif step == 2 + w:
            merges = [(x[0], x[1], "s4", 2 + 2 * w), (x[2], x[3], "s5", 2 + 2 * w)]
        else:
            merges = [(x[0], x[1], "s3", 0)] if step == 3 + w else []
        chain = [(one + v, n - 3 - step, 0)] * (step < n - 2)
        out = by(chain + [m[1:] for m in merges])
        if chain:
            v = (one + v + out.pop(0)) * HALF % P
        if merges:
            x = [(m[0] + y) % P for m, y in zip(merges, out)]
        if step == 0:
            M[7] = x[0]
    E, bits = (v * UNIT + x[0]) % P, np.array([s.values.sum(0)[l.at[x]] % P < P // 2 for x in l.signs]).T.tolist()
    true = [(r.far if all(b[:n]) else b.index(False) * UNIT) + COMB[r.comb][sum(x << e for e, x in enumerate(b[n:]))] for b in bits]
    need(all(E.sum(0) % P == np.array(true, object) % P), "the law of a coin")
    return E


def held(p, a):
    """The values of the leaf of attempt a."""
    b = a // p.key.row.Kb
    _, vector, j, j2 = draws.fix(J.context(p.sid, p.key.i, b), p.seeds[b], a)
    return dict(a=vector, j=j, j2=j2, E=p.E[a // 4 * 4:][:4], mu=p.mu[a // 4 * 4:][:4])


def leaves(p, b): return [p.blocks[b].leaf(a, held(p, a)) for a in range(b * p.key.row.Kb, (b + 1) * p.key.row.Kb)]


def tree(ctx, leaves):
    """All levels of the tree of a block, from the leaves up."""
    levels = [leaves + [bytes(48)] * (-len(leaves) % 2 ** (len(leaves) - 1).bit_length())]
    while len(levels[-1]) > 1:
        levels.append([J.leaf_node(ctx)(*x) for x in cut(levels[-1], 2)])
    return levels


def commit(p, b):
    ctx = J.context(p.sid, p.key.i, b)
    if b == KEY_BLOCK:
        return argument.Block(argument.KEY, ctx, p.key_seed, p.key.kappa, p.nu)
    return argument.Block(shape(p.key.row), ctx, p.seeds[b], p.key.kappa, p.nu)


def listed(p, b):
    """Half (under the toss) and node of block b."""
    block = p.blocks[b]
    top = tree(block.ctx, leaves(p, b))[-1][0]
    if not p.early:
        return None, J.R("block", J.string(block.ctx), block.tested(), top).read(48)
    half = T48("half", block.ctx, block.tested(argument.gamma(block.l, p.early, block.ctx)), top)
    return half, node(block.ctx, half, secret(p, b))


secret = lambda p, b: T("call-secret", p.blocks[b].ctx, p.seeds[b]).read(32)
key_statement = lambda p, i, t: (J.D("key-statement", p.toss, le(i, 2), put(t)), J.upsilon(p.toss, i), t)
def prove_key(p, t): return p.key_block.prove_key(*key_statement(p, p.key.i, t))
def key_holds(p, i, t, proof): return argument.verify_key(J.context(p.sid, i, KEY_BLOCK), *key_statement(p, i, t), proof)


def pool(meter, group, keys, blocks, seeds, number):
    """Gives the ready pool of each member."""
    r, S = group.row, keys[0].set
    task, coins = tasks.joined(group, S, blocks), -(-blocks * r.Kb // 4) * 4
    l = Layout(coins, r.chain, r.comb // 128)
    need(list(S) == sorted(set(S)) and len(S) == r.size and S[-1] < r.N and 1 <= blocks <= 2**16, "the request")
    hedge = lambda k: J.D("hedge", k.pairs[k.i], k.g, le(k.i, 2), b"\0", task + le(number, 8), seeds("pool", k.i, number, 64))
    starts = [cut(J.H("pool-coins", hedge(k)).read(192), 64) for k in keys]
    s = Session(meter, task, S, lambda i, j: keys[S.index(i)].pairs[j], [x[:2] for x in starts], l.count, l.pairs, l.opened())
    E, mu = program(s, l, r), -s.values[:, :-(-coins // SLOTS)].reshape(len(S), -1)[:, :coins].astype(object)
    return listing(s, group, keys, blocks, [x[2] for x in starts], *padded(keys, s.sid, E, mu))


def padded(keys, sid, E, mu):
    for a, k in enumerate(keys):
        for b in range(a + 1, len(keys)):
            d = J.H("pads", k.pairs[keys[b].i], sid, le(k.i, 2), le(keys[b].i, 2))
            x = np.array([d.below(P) for _ in range(2 * E.shape[1])], object).reshape(-1, 2, 4)
            for share, pad in ((E, x[:, 0].ravel()), (mu, x[:, 1].ravel())):
                share[a], share[b] = share[a] + pad, share[b] - pad
    return E, mu


def listing(s, group, keys, blocks, strings, E, mu):
    """The rounds from Roots or List to the end of the session s, on the 64 bytes and the padded shares of each member."""
    S, tossed, all = keys[0].set, group.row.kind == TOSSED, []
    for a, k in enumerate(keys):
        d = (T("roots", strings[a], s.sid, le(k.i, 2)) if tossed else J.H("list", strings[a], s.sid, le(k.i, 2)))
        all.append(SimpleNamespace(key=k, set=S, sid=s.sid, early=d.read(32 * tossed), secret=d.read(32), key_seed=d.read(32), nu=[d.below(P) for _ in range(4)],
                                   seeds=cut(d.read(32 * blocks), 32), E=list(E[a] % P), mu=list(mu[a] % P)))
    made = iter(spread(commit, [(p, b) for p in all for b in (*range(blocks), KEY_BLOCK)]))
    for p in all:
        p.blocks, p.key_block = [next(made) for _ in range(blocks)], next(made)

    def first_secret(secrets):
        s.turn(secrets, b"".join(secrets))
    if tossed:
        roots = [b"".join(x.root for x in p.blocks) + T("early-commit", s.sid, le(p.key.i, 2), p.early).read(64) for p in all]
        s.turn(roots, b"".join(roots))
        early = T("early", group.g, group.sn, s.dg, b"".join(p.early for p in all)).read(64)
        first_secret([p.early for p in all])
        for p in all:
            p.early, p.roots = early, [cut(x[:-64], 48) for x in roots]
    made = iter(spread(listed, [(p, b) for p in all for b in range(blocks)]))
    entries = []
    for p in all:
        p.halves, nodes = zip(*[next(made) for _ in range(blocks)])
        entries.append(b"".join(nodes) + p.key_block.tested() + J.D("toss-commit", s.sid, le(p.key.i, 2), p.secret))
    s.turn(entries, b"".join(entries))
    secrets = [p.secret for p in all]
    toss = J.D("toss", group.g, group.sn, s.dg, b"".join(secrets))
    s.turn(secrets, b"".join(secrets)) if tossed else first_secret(secrets)
    lam = np.array(J.lambdas(toss), object)
    for p in all:
        p.toss, p.l = toss, ((np.array(p.mu, object).reshape(-1, 4) + np.array(p.E, object).reshape(-1, 4) @ lam) % P).tolist()
    ties = [((np.array(J.upsilon(toss, p.key.i), object) @ J.hat(p.key.kappa) + p.nu) % P).tolist() for p in all]
    proofs = [put(t) + x for t, x in zip(ties, spread(prove_key, zip(all, ties)))]
    links = np.array([p.l for p in all], object).sum(0) % P
    s.turn([pack(p.l) + x for p, x in zip(all, proofs)], pack(links) + b"".join(proofs))
    digests = spread(key_holds, [(all[0], i, t, x[22:]) for i, t, x in zip(S, ties, proofs)])
    need(digests == [x[48 * blocks:][:48] for x in entries], "a key block")
    s.final()
    for p in all:
        p.last, p.links, p.ties, p.nodes = s.dg, links.tolist(), ties, [cut(x[:48 * blocks], 48) for x in entries]
    return all
