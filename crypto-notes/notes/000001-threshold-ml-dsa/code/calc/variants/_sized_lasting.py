"""The first signature of a new signer set on the lasting engine key, with small blocks side by side (proofs/glaze-sized-forms.md).
A pool has stages of j blocks of k attempts. A stage is committed, revealed and scored at once, and its passing blocks are called by rising score until one signs."""
import itertools

import _glaze_joined as joined
import _lasting_late as late
import _lasting_pool as engine
import _small_pool as squares
import glaze_tossed_sizes as tossed
import small_pool_prices as small
from _glaze_joined import *
from _glaze_sized import LESS, TILT, Sized
from glaze_joined_prices import mean_block

EXTRA, ENTRIES, PLAIN, OLD_TOSSED = tossed.EXTRA, 813 + 1286, 32392, 21131
# Rows for the plain form of finished coins, found by the programs of _glaze_sized.py, on blocks of whole quartets.
FINISHED = [
    Sized(81, F65, 17, 25, 21, 117500, 28500, 50000, 9909, 114, 1507000000, 64, 0, 3251, 15, 24, 968, 2730, TILT, 4, 44, 1),
    Sized(82, F65, 13, 19, 16, 112500, 27500, 50000, 9233, 140, 1413000000, 64, 0, 2640, 13, 12, 992, 5461, TILT, 3, 44, 1),
    Sized(83, F87, 17, 25, 21, 95000, 23500, 50000, 3634, 48, 710000000, 64, 100, 1197, 9, 4, 1016, 5500, LESS, 4, 44, 1),
    Sized(84, F87, 13, 19, 16, 95000, 23500, 45000, 3345, 44, 680000000, 64, 112, 957, 8, 4, 1016, 5500, LESS, 3, 44, 1),
]
total = lambda x: log2(sum(2.0 ** (min(y, 0) + 200) for y in x)) - 200


@functools.cache
def layouts(log_n=13):
    """Merged blocks under the tossed proof that meet all counts of Corollary Q7 but the two tossed errors."""
    out = []
    for s, beta, q, eta in ((s, b, q, e) for s in range(12, 48) for b in range(2, 9) for q in range(5, 13) for e in range(4, 14)):
        size, e, _, x = argument(ENTRIES, 470, EXTRA, s, beta, q, eta, log_n, (8, 0), SHORT)
        d, masks = 3 * s + 7, up(3 * s + 3, s)
        if total([e[1], e[2], SHORT, -255, -s * log2(P)]) < -192.6 and e[0] < 0 and masks >= 2 and d + 1 - (masks - 1) * s >= 5 and 2 * up(131, s) <= x["rows"] and x["nu"] == beta * x["nc"]:
            out.append(dict(x, size=size - 4, set=(s, beta, q, eta), test=e[0], call=e[3], points=e[2], hashed=total([e[1], e[2], SHORT, -255, -s * log2(P)]),
                            words=lb(2 ** log_n, q - 1) + 64 * log2((q - 1) / 2 ** log_n), hashes=2 ** log_n * x["wide"] / (2 ** 14 * block()[3]["wide"])))
    return out


@functools.cache
def classes(r, k, rule):
    """The chance that a block passes, the chances of the four quarters of its best score, and the chance that a call in each quarter signs."""
    each = 1 / mean_block(r.level)
    c, least = joined._quarters(r.fmt.name, *rule[:2])
    share = np.exp(joined._basis(max(r.dev2, least), r.dev0)[:5] @ c)
    over = lambda x: ((1 - each * x) ** k - (1 - each) ** k) / (1 - (1 - each) ** k)
    fail = 1 - hints(r.fmt, rule, r.dev2, r.dev0)
    return 1 - (1 - each) ** k, [over(j / 4) - over((j + 1) / 4) for j in range(4)], [(1 - fail * s / share.mean()) * math.prod(boxes(r.fmt, r.dev1)) for s in share]


@functools.cache
def stage(r, k, j, left, rule):
    """One stage with left calls: the mean number of calls, and for each number of calls left the chance to end with no signature."""
    p, q, f = classes(r, k, rule)
    state, calls, mass = {(j, left): 1.0}, 0.0, 1.0
    for a, sign in zip(q, f):
        share, new = p * a / mass, {}
        for (n, g), w in state.items():
            for x in range(n + 1):
                u = w * comb(n, x) * share ** x * (1 - share) ** (n - x)
                made = min(x, g)
                calls += u * sum((1 - sign) ** i for i in range(made))
                new[n - x, g - made] = new.get((n - x, g - made), 0) + u * (1 - sign) ** made
        state, mass = new, mass - p * a
    out = {}
    for (_, g), w in state.items():
        out[g] = out.get(g, 0) + w
    return calls, out


@functools.cache
def walk(r, k, j, stages, groups, rule):
    """A pool: mean stages, mean calls and the chance that it does not sign."""
    state, used, calls, dead = {groups: 1.0}, 0.0, 0.0, 0.0
    for _ in range(stages):
        new = {}
        for g, w in state.items():
            c, out = stage(r, k, j, min(g, j), rule)
            used, calls = used + w, calls + w * c
            for x, u in out.items():
                rest = g - min(g, j) + x
                if rest:
                    new[rest] = new.get(rest, 0) + w * u
                else:
                    dead += w * u
        state = new
    return used, calls, dead + sum(state.values())


def parts(r, k, toss, proof):
    """Bytes of a block at Commit, Reveal and Score, and of a call, as glaze_joined_prices.py counts them."""
    s, cells, depth = r.signers, 352 * r.fmt.k, max(1, ceil(log2(k)))
    one, more = proof + 48 * depth + 2, 128 * toss
    return (k * (cells + 5.5) + 96, k * HASH[r.fmt.name] + 100), (one + 20 + 640 * r.fmt.l + more, (r.t - 1) * one + 59.5 * s + cells + 64 * depth + 26 + more * s)


def session(r, form, k, blocks, groups, toss, tree, row, spare):
    slots, opened, openings = late.shape(form, r.chain, r.comb, k, blocks, groups, tree, spare)
    x = engine.ROWS[row if form == "late" else "final"]
    if slots > x["slots"] // x["deg"] * x["deg"] or groups > 64 or not late.served(r.chain, r.comb, tree):
        return None
    y = engine.session(r.signers, slots, opened, openings, row if form == "late" else "final", (6 if toss else 10) * groups if form == "late" else 0)
    lost = 0 if form == "late" else x["lanes"] * x["digits"] * r.signers * (up(slots, x["deg"]) + 1) * x["mu"] / x["hL"]
    return costs.add(y[:2], costs.listed(r.signers, (96 if toss else 48) * blocks + (192 if toss else 96))), y[2] - 1, y[3], slots, lost / (1 - lost)


def design(r, form, k, j, stages, groups, toss, proof, tree, ahead, again, row="late 256", rule=RULE, spare=5, later=0):
    """ahead pools are made at once, when the count of rounds starts, so no pool is ready before it. With again, further pools follow one by one until a signature forms. Without it the signing bytes are those of stages with no end.
    One stage runs beside the sessions that start together, so a failure at K6 wastes its session, and a stage only once for each start."""
    x = session(r, form, k, j * stages, groups if form == "late" else 0, toss, tree, row, spare)
    if x is None:
        return None
    (pool_, multiply, final, slots, lost), (each, call) = x, parts(r, k, toss, proof)
    if form == "late":
        eps, check = 5.5 * late.call_openings(r.chain, r.comb, tree, spare), engine.check_call(r.signers, 3 if toss else 5, row)
        call = call[0] + eps + check[0] - 16.5, call[1] + eps + check[1] - 16.5 * (r.t - 1)
    start, more, rounds = late.first_rounds(form, r.chain, multiply, final, tree, toss)
    ready, (used, calls, miss) = (start + later - rounds) * (1 + lost), walk(r, k, j, stages, groups, rule)
    if again:
        pools, first = ahead + miss ** ahead / (1 - miss), (1 - miss ** ahead) / (1 - miss)
        used, calls = used / (1 - miss), calls / (1 - miss)
        time = ready * (1 + pools - ahead) + more * (used - 1 - (pools - ahead)) + rounds * calls
    else:
        pools, (used, calls, _) = ahead, walk(r, k, j, 60, 10 ** 6, rule)
        time = ready + more * (used - 1) + rounds * calls
    cost = [pools * w * (1 + lost) + ((1 + pools - ahead) * lost + used) * j * e + calls * c for w, e, c in zip(pool_, each, call)]
    return dict(cost=cost, rounds=time, miss=miss ** ahead, slots=slots, pools=pools, blocks=pools * j * stages, attempts=used * j * k, listed=pools * j * stages * k, calls=calls,
                k=k, j=j, stages=stages, groups=groups, tree=tree, ahead=ahead, lost=lost, form=form, toss=toss)


def designs(r, form, toss, proof, again, k=None, js=range(1, 25), trees=(False, True), aheads=(1, 2, 3, 4, 5), **o):
    """All pools on blocks of k. With again false, only those whose pools made at once sign with chance 0.99."""
    found = []
    for j, tree, g, ahead in itertools.product(js, trees, range(1, 7) if form == "late" else (10 ** 6,), aheads[:2] if again else aheads):
        for stages in range(1, 17):
            x = design(r, form, k or r.k, j, stages, g, toss, proof, tree, ahead, again, **o)
            if x is None:
                break
            if again or x["miss"] <= 0.01:
                found.append(x)
                if not again:
                    break
    return found


def best(found, most=999, both=1):
    """The fewest bytes, sent and received together or sent alone, within most rounds."""
    return min((x for x in found if x["rounds"] <= most), key=lambda x: x["cost"][0] + both * x["cost"][1], default=None)


def on_squares(r, toss, proof, k=None, js=range(1, 25), most=999):
    """The same set on one pool of squares with session keys, its tree and a key block, for a signature with chance 0.99."""
    found, k = [], k or r.k
    for j in js:
        stages = next(b for b in range(1, 400) if walk(r, k, j, b, 10 ** 6, RULE)[2] <= 0.01)
        flags, _, x = squares.best(4 * up(j * stages * k, 4), r.chain, r.comb, small.weights(r.signers), tree=True)
        pool_ = costs.add(small.session(r.signers, x), costs.listed(r.signers, (96 if toss else 48) * j * stages + 96 * toss + KEY_PROOF + 70))
        (used, calls, _), (each, call) = walk(r, k, j, 60, 10 ** 6, RULE), parts(r, k, toss, proof)
        found.append(dict(cost=[w + used * j * e + calls * c for w, e, c in zip(pool_, each, call)], rounds=12 + 2 * toss + squares.rounds(r.chain, flags, True) + 3 * used + (4 if toss else 2) * calls))
    return best(found, most)


def played(r, x, runs=40000):
    """The same schedule by lot, for pools that repeat: mean pools, stages and calls."""
    rng, (p, q, f), out = np.random.default_rng(2), classes(r, x["k"], RULE), np.zeros(3)
    for _ in range(runs):
        done = False
        while not done:
            out[0], left = out[0] + 1, x["groups"]
            for _ in range(x["stages"]):
                out[1] += 1
                for c in np.sort(rng.choice(4, rng.binomial(x["j"], p), p=q))[:left]:
                    out[2], left, done = out[2] + 1, left - 1, rng.random() < f[c]
                    if done:
                        break
                if done or not left:
                    break
    return out / runs
