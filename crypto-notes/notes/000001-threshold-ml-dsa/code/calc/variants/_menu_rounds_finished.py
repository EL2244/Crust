"""Finished coins from the lasting key, on the joined menus (proofs/glaze-finished-points.md): bytes of a pool and of a first signature."""
from _glaze_menu_join import *
import _corner_coins_ahead as ahead
import _corner_eager as eager
import _lasting_fit as fitter
import _lasting_samples as smp
from _corner_eager import FIT, WAYS, chunks, side

levers, engine, costs, wired = eng.levers, samples.engine, samples.costs, eng.wired
ahead.classes = eager.classes = samples.classes
ROWS = {x[0]: made(*x) for x in LISTED}
FREE, T = 15 / 8, 17
hosted = lambda r: isinstance(r, host.Hosted)
each_of = lambda r: (1 - exp(-W)) / exp(r.level / 1000) * (r.keep if hosted(r) else 1)
quorum = lambda makers, t=T: (makers + t + 1) // 2
cells_of_row = lambda r: getattr(r, "cells", 352 * r.fmt.k)


class Whole(int):
    """The bits of a residue modulo Q, which a sum does not lengthen."""
    __add__ = lambda s, other: int(s)


ANCHORED = [dict(y, zbits=Whole(132)) for y in levers.CLASSES if not y["hashed"]]
PLAIN = [y for y in levers.CLASSES if not y["hashed"]]


@functools.cache
def programs(chain, points):
    """Each program as name, sources, masks, openings beside the squares, sizes of its units and rounds."""
    out, bits = [], 64 if points == 60 else points
    b, first, second, more = wired.COMBS[bits]
    for name, v in wired.PLANS.items():
        if v[5] >= eng.values(chain):
            masks, rounds, zero, _, _ = wired.shape(name, bits)
            out.append((name, chain + b, masks, zero, (1 + v[0] + len(v[1]) + len(v[2]), b + first + second + len(more)), rounds))
    return out


def pool(chain, points, makers, coins, prog, width, links=True, t=T):
    """A session among the makers with its check: bytes of one maker, the chance of a false carry and the rounds from the nonces."""
    _, a, q, zero, units, rounds = prog
    if max(units) > width:
        return None
    s, o, lg, far = makers, makers - 1, ceil(log2(makers)), makers - t
    bundles = up(max(coins * (1 if sum(units) <= width else 2), up(coins * (a + q), width)), 256)
    count = bundles * (width + 5) + up(10 * width + 5, 256)
    row = next((y for y in (ANCHORED if links else PLAIN) if 256 * count <= y["slots"]), None)
    if row is None:
        return None
    n, bits, m, carried = 256 * count, 132 - row["t"], row["m"], 32 * bundles * width * (width + 1) // 2 + 5 * bundles * width / 8
    opened, openings = coins * (a + zero), coins * (q + 1 - zero) + 10 * width + 1280 * bundles + far * (coins + 5) + 5
    places, summed = m + 12, 16.5 * (m + 10)
    pair = smp.counters("Q", places) + 32
    on_points = 5 * FREE + chunks(coins + 10, FIT[0]) + 27.5 + 96
    f = dict(start=(64 + 16 * o * links, 64 * s + 16 * o * links), samples=(n * bits / 8, (n * bits + n * lg / s) / 8), project=(m * row["zbits"] / 8, m * (row["zbits"] + lg) / 8),
             tests=(2 * places + summed + o * pair + 82.5 + o * 96, o * (2 * places + pair) + summed + o * 178.5), check=(82.5 + o * 96, o * 178.5), toss=ahead.TOSS(s),
             products=(carried * (engine.bt(s) - 43), carried * lg / s), openings=(5.5 * (opened + openings),) * 2,
             points=(FREE * (coins + 5) + o * on_points + 27.5 + o * 96, o * (FREE * (coins + 5) + on_points + 27.5 + 96)))
    return dict(cost=costs.add(*f.values()), parts=f, lost=float(8 * carried * fitter.slip(row, s)), ready=10 + rounds, coins=coins, name=prog[0], width=width, samples=count,
                products=bundles * width * (width + 1) // 2, summed=5 * bundles * width, slots=n, values=a + q)


@functools.cache
def best_pool(chain, points, makers, links=True, cap=256):
    """The session with the fewest bytes for a coin, on at most cap samples."""
    out = []
    for prog, width in itertools.product(programs(chain, points), range(4, 17)):
        _, a, q, _, units, _ = prog
        if max(units) <= width:
            for bundles in range(max(1, (cap - 1) // (width + 5) - 2), (cap - 1) // (width + 5) + 1):
                coins = min(256 * bundles // (1 if sum(units) <= width else 2), 256 * bundles * width // (a + q))
                out += [y for y in [pool(chain, points, makers, coins, prog, width, links)] if y and y["samples"] <= cap]
    return min(out, key=lambda y: sum(y["cost"]) / y["coins"] / (1 - y["lost"]))


def coin_price(r, makers, links=True, cap=256, coin=None):
    y = best_pool(*(coin or (r.chain, r.comb)), makers, links, cap)
    return np.array(y["cost"]) / y["coins"] / (1 - y["lost"]), y


@functools.cache
def proof(r, slices, apart, old=False):
    """One proof: listed early, listed late, handed early, handed late. With slices the late counters take the full margin, and with apart the key has a leaf of its own."""
    leaf, first_, second, _ = constants._counts(r)
    fine_ = hasattr(r, "con") and r.con.a > 12
    first_, second, zed = (73, second + 3, ceil(66 * 26 / 8)) if fine_ else (first_, second + (hasattr(r, "con") and r.con.values == 1), samples.ZED)
    early, late_ = leaf - 128 * apart + 3 * old + first_ + 21, second - 21
    count = chunks(early + 20, FIT[0]) + chunks(late_, FIT[1]) if slices else chunks(early + late_ + 20, FIT[0])
    return smp.sample("P", early) + zed + 32, smp.sample("P", late_) + 24, (smp.sample("P", 20) if old else 20 * FREE) + count, 20 * 5.5 + 96


@functools.cache
def stage_of(r, j, n, way):
    """One stage: the chance to sign, rounds after Score, answers on eager attempts, answers on others, and proofs of others."""
    each, (full, e) = each_of(r), divmod(n, r.k)
    top = lambda k: [(1 - each * i / 4) ** k - (1 - each * (i + 1) / 4) ** k for i in range(4)]
    ways = [(1.0, (), ())] if not e else [(p, (i,), ()) for i, p in enumerate(top(e))] + [((1 - each) ** e * p, (), (i,)) for i, p in enumerate(top(r.k - e))] + [((1 - each) ** r.k, (), ())]
    out = np.zeros(5)
    for w, x, y in ways:
        a, b = side(r, full, x, way, True), side(r, j - full - (e > 0), y, way, False)
        out += w * np.array([1 - a[0] * b[0], a[1] + a[0] * b[1] - a[5] * b[6], a[2], a[0] * b[2], a[0] * b[3] + (a[4] - a[5]) * b[7]])
    return out


def first(r, makers, j, n, way, bound, sent=False, links=True, cap=256, coin=None, old=None):
    """A set that is named with its message. A stage has j blocks, and its first n attempts are eager. With bound the next stage is committed one stage ahead.
    old is the price of a quartet on session keys, and then the count is that of proofs/glaze-samples-short.md: quartets, check shares, a vote for each block in a round of its own, and no change of the menus."""
    s, v, k, cells, h = r.signers, r.t - 1, r.k, cells_of_row(r), HASH[r.fmt.name]
    depth, voted, q = max(1, ceil(log2(k))), s < quorum(makers), up(k, 4)
    per, y = coin_price(r, makers, links, cap, coin) if old is None else (np.array(old) * q / k, dict(coins=4096 * k / q))
    signs, rounds, now, lazy, more = stage_of(r, j, n, way)
    stages = max(1 + bound, ceil(log(0.01) / log(1 - signs))) if signs < 0.99 else 1 + bound
    blocks, tested, touched, part = j * stages, now + lazy, up(n, k), n % k > 0
    leaves, guest = (lambda x: (x[0], x[1] + x[2] - 110 + 24))(host.host_bytes(r)) if hosted(r) else (0, 0)
    opening = cells + 64 * depth + 32 * s + 26 + leaves
    picks = tested * opening if sent else more * opening + n * (cells - h + leaves) + touched * (32 * s + 26) + 64 * depth * part
    votes = np.array([32 * s, 32 * (quorum(makers) - 1)]) * voted * (1 if old is None else j)
    checks = (0, 0) if old is None else (j * (110 * q + 96), j * (22 * q + 64 * s) + tested * s * (88 * q + 32))
    found = []
    for e, apart in itertools.product(range(blocks.bit_length() + 1), (0, 1)) if old is None else ((0, 0),):
        (la, ll, ha, hl), path, key = proof(r, n > 0 or old is None, apart, old is not None), 48 * (depth + e), (smp.sample("P", 128), 5 * FREE + chunks(133, FIT[0]) + 27.5 + 96)
        one, shared = la + ll + ha + hl + path, (48 * depth * part + 96 * e) * (n > 0)
        opened = hosted(r) * (not sent) * (shared + (more - lazy) * path)      # paths in the openings of a host, beside those of answered proofs
        head = np.array(costs.add(costs.listed(s, 48 * up(blocks, 2 ** e) + 96 + 64 * apart), (bound * j * (k * cells + 48), 0)))
        if old is None:
            head = head + (32 * (s - 1), 32 * (s - 1) + 2 * blocks * k) + apart * np.array([key[0] + v * key[1], (v - hosted(r)) * sum(key)])
        stage = [j * (k * (cells + 5.5 + per[0]) + 96) + n * (la + ll + v * (ha + hl)) + shared + more * (la + ll + v * (ha + hl) + path) + tested * 640 * r.fmt.l,
                 j * (k * (h + per[1]) + 100) + picks + opened + tested * (v * one + 5.5 * s + 22 * (s - v) + (guest + path - one) * hosted(r))]
        found.append((head + (np.array(stage) + votes + checks) / signs, e, apart))
    cost, e, apart = min(found, key=lambda x: sum(x[0]))
    late_vote = voted and old is not None
    return dict(cost=cost, rounds=2 + bound - late_vote + (3 - bound + late_vote + rounds) / signs, j=j, n=n, way=way, bound=bound, node=e, apart=apart, coins=j * k / signs, listed=blocks * k, pool=j * k * per / signs,
                proofs=(n + more) / signs, calls=tested / signs, serves=y["coins"] * signs / (j * k), signs=signs)


def blend(found, rounds):
    """The fewest bytes both ways within this mean of rounds, where the coordinator may draw one of two schedules by lot."""
    out, front, names = best(found, rounds), [], ("cost", "coins", "listed", "pool", "proofs", "calls")
    slope = lambda a, b: (sum(b["cost"]) - sum(a["cost"])) / max(b["rounds"] - a["rounds"], 1e-12)
    for x in sorted(found, key=lambda x: x["rounds"]):
        if not front or sum(x["cost"]) < sum(front[-1]["cost"]):
            while len(front) > 1 and slope(front[-2], front[-1]) >= slope(front[-1], x):
                front.pop()
            front.append(x)
    for a, b in ((a, b) for a, b in zip(front, front[1:]) if a["rounds"] < rounds < b["rounds"]):
        w = (b["rounds"] - rounds) / (b["rounds"] - a["rounds"])
        out = dict(a, **{m: w * a[m] + (1 - w) * b[m] for m in names}, rounds=rounds, j=(a["j"], b["j"]), n=(a["n"], b["n"]))
        out["serves"] = a["serves"] * a["coins"] / out["coins"]
    return out


def sweep(r, makers, none=False, step=0.15, **o):
    mean = 1 / each_of(r)
    js = sorted({max(1, round(mean * f / r.k)) for f in np.arange(0.3, 7, 0.15)})
    steps = lambda j: [0] if none else sorted({min(j * r.k, round(mean * f)) for f in np.arange(0, 7, step)})
    return [first(r, makers, j, n, w, b, **o) for j in js for n in steps(j) for w in (WAYS if j > 1 else WAYS[:1]) for b in (0, 1)]


show = lambda x: "none" if x is None else "%.0f; %.0f (%.1f)" % (*np.array(x["cost"]) / 1e3, x["rounds"])
