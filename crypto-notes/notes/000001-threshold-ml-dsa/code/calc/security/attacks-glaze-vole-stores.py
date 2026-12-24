"""Glaze with proofs by vector OLE: three rules on stores of correlations, each dropped alone (proofs/glaze-vole.md, steps 1 and 3, rule S3).

Run: python3 attacks-glaze-vole-stores.py   (seconds)
Parts 1 and 2 have the true sizes: the prime P, the field K of degree 5, 136 blocks of 3,613 or 3,614 places, trees of depth 12 and the map on length 122,849.
Ideal there: the start of a store is dealt, a transfer gives the chosen value, and a seed gives weights and map through a generator.
1. Each position once. The verifier falls silent after the third message of a batch, and the next batch stands on the same positions.
   Two copies of a prover that draw anew send such a pair too, but no copy is run. Trees are left out, since neither these messages nor the values u read them.
2. The sum s over all leaves, on eight trees with their check.
3. No tree of the next run before this run has ended. This is the play early_trees of variants/glaze_vole_inputs.py, with digits of 4 bits and keys of 32 bits,
   carried on to the check of the open run.
Each move is also made under the rule, as a control.
"""
import hashlib
import importlib
import sys
from pathlib import Path
from types import SimpleNamespace as NS

import numpy as np

from _mldsa65 import report

P, LENGTH, DEPTH = 240 * 8380417 * 2**13 + 1, 122849, 12
ENDS = np.arange(35) * LENGTH // 34
SIZE = np.tile(np.diff(ENDS), 4)
field = lambda seed, *shape: np.random.default_rng(seed).integers(0, P, shape)


def mul(a, b):
    """The product modulo P, on words of 64 bits."""
    return ((((a * (b >> 30) % P << 15) + a * (b >> 15 & 32767)) % P << 15) + a * (b & 32767)) % P


def inverse(a):
    out, e = np.ones_like(a), P - 2
    while e:
        out, a, e = mul(out, a) if e & 1 else out, mul(a, a), e >> 1
    return out


def kmul(a, b):
    """The product in K, where X^5 = 2."""
    out = np.zeros(np.broadcast_shapes(a.shape, b.shape), np.int64)
    for i in range(5):
        for j in range(5):
            out[..., (i + j) % 5] += mul(a[..., i], b[..., j]) * (1 + (i + j > 4))
    return out % P


def weights(seed, s): return field([seed, 0, s], SIZE[s], 5)


def outputs(seed, places, values, at):
    """The map of step 3, at the positions 'at'."""
    h, spot = field([seed, 1], 3, LENGTH), np.tile(ENDS[:-1], 4) + places
    out = ((at[:, None] == spot[:34]) * values[:34]).sum(1)
    for b in range(3):
        part = slice(34 * b + 34, 34 * b + 68)
        out = out + mul(h[b][(at[:, None] - spot[part]) % LENGTH], values[part]).sum(1)
    return out % P


# 1. Each position once.
def batch(rng, under):
    """The prover's draws on 136 rows of six positions, and its messages up to the third step."""
    own = NS(places=rng.integers(0, SIZE), values=rng.integers(1, P, 136))
    sent = NS(d=(own.values - under[:, 0]) % P, seed=int(rng.integers(2**62)), map=int(rng.integers(2**62)))
    sent.star = np.array([mul(weights(sent.seed, s)[own.places[s]], own.values[s]) - under[s, 1:] for s in range(136)]) % P
    return own, sent


def both(first, second, s):
    """Place and value of the second batch in block s. The difference Y of the two vectors x* is beta chi_alpha - beta' chi'_alpha'.
    So chi_alpha and chi'_alpha' lie on one line once Y is divided out, and a table lookup finds the pair."""
    Y, delta, chi = (first.star[s] - second.star[s]) % P, int(first.d[s] - second.d[s]) % P, [weights(x.seed, s) for x in (first, second)]
    down = [(mul(x[:, 1:3], Y[0]) - mul(x[:, :1], Y[1:3])) % P for x in chi]
    slope = [mul(x[:, 1], inverse(x[:, 0])) for x in down]
    for j, k in zip(*np.intersect1d(*slope, return_indices=True)[1:]):
        one, two = int(down[0][j, 0]), int(down[1][k, 0])
        value = delta * one * pow(two - one, -1, P) % P
        if not ((mul(chi[0][j], (value + delta) % P) - mul(chi[1][k], value) - Y) % P).any():
            return k, value
    return 0, 0


def on_known(sent, under, s):
    """The same for a batch on positions whose values the verifier knows."""
    value = int(sent.d[s] + under[s, 0]) % P
    hit = np.flatnonzero((mul(weights(sent.seed, s), value) == (sent.star[s] + under[s, 1:]) % P).all(1))
    return hit[0] if len(hit) else 0, value


def stalled(again, seed):
    rng, rows, leaf = np.random.default_rng(seed), np.arange(816), np.arange(816, 816 + 786)
    start = rng.integers(0, P, (2, 136, 6))
    _, first = batch(rng, start[0])
    two, second = batch(rng, start[0 if again else 1])
    three, third = batch(rng, outputs(second.map, two.places, two.values, rows).reshape(136, 6))
    witness = rng.integers(-9, 10, 786)
    opened = (witness - outputs(third.map, three.places, three.values, leaf)) % P
    # The verifier reads first, second, third and opened.
    places, values = np.array([both(first, second, s) for s in range(136)]).T
    under = outputs(second.map, places, values, rows).reshape(136, 6)
    later = np.array([on_known(third, under, s) for s in range(136)]).T
    guess = (opened + outputs(third.map, *later, leaf)) % P
    return (((places == two.places) & (values == two.values)).sum(), ((later[0] == three.places) & (later[1] == three.values)).sum(), (guess == witness % P).sum())


# 2. The sum over all leaves.
def children(name, level, place, node):
    data = hashlib.shake_256(repr((name, level, place)).encode() + node).digest(64 if level < DEPTH - 1 else 240)
    if level < DEPTH - 1:
        return data[:32], data[32:]
    words = [w for i in range(0, 240, 6) for w in [int.from_bytes(data[i:i + 6], "little") % 2**44] if w < P]
    return np.array(words[:5]), np.array(words[5:10])


def add(level, nodes):
    if level == DEPTH - 1:
        return sum(nodes) % P
    return np.bitwise_xor.reduce([np.frombuffer(x, np.uint8) for x in nodes]).tobytes()


def tree(whole, past, s):
    """One tree with its check. It gives whether the prover reads Delta, whether the check passes, and whether k = m + u Delta holds on the block."""
    rng, n = np.random.default_rng(s), SIZE[s]
    delta, u, m = rng.integers(0, P, 5), rng.integers(0, P, 6), rng.integers(0, P, (6, 5))
    k = (m + mul(u[:, None], delta)) % P
    place, value = (4095 if past else int(rng.integers(n))), int(rng.integers(1, P))
    # The verifier.
    nodes, sums = [rng.bytes(32)], []
    for level in range(DEPTH):
        nodes = [x for j, node in enumerate(nodes) for x in children(s, level, j, node)]
        sums.append((add(level, nodes[0::2]), add(level, nodes[1::2])))
    v = np.array(nodes)
    total = (k[0] + mul(delta, (value - u[0]) % P) - v[:4096 if whole else n].sum(0)) % P
    # The prover, with the sum of the side off its path at each level.
    known = {}
    for level in range(DEPTH):
        known = {2 * j + c: x for j, node in known.items() for c, x in enumerate(children(s, level, j, node))}
        off = (place >> (DEPTH - 1 - level)) ^ 1
        same = [x for j, x in known.items() if j % 2 == off % 2]
        known[off] = add(level, [sums[level][off % 2], *same]) if level < DEPTH - 1 else (sums[level][off % 2] - sum(same)) % P
    covered = sum(x for j, x in known.items() if whole or j < n)      # all known leaves that the sum holds
    guess = mul((total + covered - m[0]) % P, pow(value, -1, P))
    known[place] = (m[0] - total - covered) % P
    mine, chi, powers = np.array([known[j] for j in range(n)]), weights(s, s), np.eye(5, dtype=np.int64)
    star = ((mul(chi[place], value) if place < n else 0) - u[1:]) % P
    theirs = (kmul(chi, v[:n]).sum(0) - kmul(powers, (k[1:] + mul(star[:, None], delta)) % P).sum(0)) % P
    ours = (kmul(chi, mine).sum(0) - kmul(powers, m[1:]).sum(0)) % P
    noise = (np.arange(n) == place)[:, None] * mul(delta, value)
    return (guess == delta).all(), (theirs == ours).all(), not ((mine + noise - v[:n]) % P).any()


# 3. The next trees wait for the end of a run.
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "variants"))
toy = importlib.import_module("_glaze_vole_store_plays")


def early(net, bad):
    """The cheater lies on one row for each digit, reads the digits from the checks of the next trees, and answers the check of the open run."""
    w, x, h = toy.pair(net, bad, False)      # the network, the cheater, and the number of the honest holder
    at = toy.SLOTS * toy.SLOT
    x.lie["columns"] = toy.lie([at + toy.DP * b for b in range(toy.NT)])
    number = w.run(1, 2, until="answer")
    run, grown, key = toy.job(w, bad, h, "chooser", number), toy.tries(w, h, "grow", to=bad), [0] * toy.NT
    if grown:
        data, tweak = toy.peek(w, bad, h, "prune", grown)[0], x.tweak(x.chains[h], h, bad, "run", number[0] + 1)
        for b in range(toy.NT):
            rows = range(at + toy.DP * b, at + toy.DP * b + toy.DP)
            choice, seeds = [toy.side(run, b, rows[0])] + list(run.y[rows[1:]]), x.known(run, rows[1:])
            key[b] = next(v for v in range(16) if toy.prune(tweak, b, data, choice, [toy.shifted(run, b, rows[0], v)] + seeds)[2])
    x.lie["run sums"] = lambda sums, j: (sums[0], sums[1] ^ np.array([toy.MUL[toy.bar(j.w, z ^ j.y), v] for z, v in zip(j.z, key)]))
    true = toy.job(w, h, bad, "holder", number).key.tolist()
    return key == true, bool(toy.tries(w, h, "check", msg=w.ask(bad, "answer", msg=w.msg)))


if __name__ == "__main__":
    print("1. A batch after a silent verifier")
    for kind, again, text in (("event", True, "on the same positions"), ("control", False, "on new positions")):
        got = stalled(again, 1)
        report(kind, "%s: noise of %d of 136 blocks, of %d of 136 in the batch after it, and %d of 786 values of an opened leaf" % (text, *got), got == (136, 136, 786) if again else any(got))
    print("2. A prover that punctures leaf 4,095")
    assert all(tree(True, False, s) == (False, True, True) for s in range(2))
    for kind, whole, text in (("event", False, "the sum stops at the end of the block"), ("control", True, "it runs over all leaves")):
        got = np.sum([tree(whole, True, s) for s in range(8)], 0)
        report(kind, "%s: Delta in %d of 8 trees, and the check passes in %d" % (text, *got[:2]), min(got[:2]) == 8 if kind == "event" else got[0])
    print("3. Trees on rows that are not yet checked")
    for kind, drop in (("event", ["trees wait"]), ("control", [])):
        got = np.sum([early(toy.World(seed, drop), bad) for seed in range(3) for bad in (1, 2)], 0)
        report(kind, "%s: the key in %d of 6 runs, and the check on false columns passes in %d" % ("the holder grows them" if drop else "it waits", *got), min(got) == 6 if drop else max(got))
