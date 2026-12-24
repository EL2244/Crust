"""Bytes and rounds of the joint test on samples when all coins of a pool are checked ahead of the message by one folded check."""
import _lasting_fit as fitter
import lasting_samples_levers as levers
from _glaze_sized import F65, F87
from _sized_samples import *

# Rows for further sizes, found by the search of _glaze_sized_fit.py. They are priced only: no theorem lists them.
PRICED = [
    Sized(91, F87, 17, 25, 18, 97500, 24000, 50000, 4991, 51, 862000000, 64, 160, 1550, 10, 4, 1014, 4096, LESS, 4, 44, 1),
    Sized(92, F87, 17, 25, 19, 95000, 23500, 50000, 4388, 46, 792000000, 64, 130, 1389, 10, 4, 1016, 4096, LESS, 4, 44, 1),
    Sized(93, F87, 17, 25, 21, 95000, 23500, 50000, 3634, 48, 710000000, 64, 100, 1197, 9, 3, 1016, 5461, LESS, 4, 44, 1),
    Sized(94, F87, 17, 25, 25, 100000, 23500, 50000, 2793, 23, 630000000, 64, 0, 993, 9, 2, 1016, 8192, LESS, 4, 44, 1),
    Sized(95, F65, 17, 25, 19, 117500, 28500, 50000, 10741, 151, 1622000000, 64, 0, 3388, 15, 25, 968, 2621, TILT, 0, 44, 1),
]
TOSS = lambda s: (192 + 32 * (s - 1), 192 * s + 32 * (s - 1))


def shape(r, coins, blocks, width, degree, link, tree=False, fold=True):
    """Samples that the check reads, spare and plain samples, products, those of which one coefficient is sent, and openings. With fold false, each lane takes a spare square for each value."""
    s, q, pairs, rounds = levers.coin(r.chain, r.comb, tree, True)
    full = up(2 * coins, 256)
    more = up(max(up(coins * pairs, 2) - (256 * full - 2 * coins), 0), 256)
    read, links = max(up(coins * (s + q), 256), 4 * (full + more)), 4 * blocks * up(coins // blocks, link)
    if not fold:
        spare, plain = up(degree * coins * (s + q), 256), coins + links + degree
        return dict(samples=read + spare + up(plain, 256), products=read + spare + (6 if r.comb == 128 else 4) * full + 2 * more, opened=coins * s, last=coins + links,
                    openings=coins * (q + 1) + links + degree * (1 + coins * (s + q)), rounds=rounds, read=read, bundles=0, summed=0)
    sizes = [width] * (read // width) + [read % width] * (read % width > 0)
    return dict(samples=read + degree * len(sizes) + up(coins + links + 2 * width * degree, 256), products=sum(k * (k + 1) // 2 for k in sizes), summed=degree * read, opened=coins * s, last=coins + links,
                openings=coins * (q + 1) + links + 2 * width * degree + 256 * degree * len(sizes), rounds=rounds, read=read, bundles=len(sizes))


def pool(r, k, blocks, width=16, degree=5, link=4, tree=False, fold=True):
    """Bytes of a session with its check, the chance of a false carry, and the rounds from the nonces until the pool is ready. The degree 5 takes hashed weights and one toss, and lower degrees two tosses more, or one more without fold."""
    s, x = r.signers, shape(r, k * blocks, blocks, width, degree, link, tree, fold)
    row = next((y for y in levers.CLASSES if 256 * x["samples"] <= y["slots"] and not y["hashed"]), None)
    if row is None:
        return None
    n, bits, m, lg, whole, tosses = 256 * x["samples"], 132 - row["t"], row["m"], ceil(log2(s)), 256 * up(x["last"], 256), 1 + (degree < 5) * (1 + fold)
    test_, check = levers.tests(s, 1, 5, m, 1)
    f = [(64, 64 * s), (n * bits / 8, (n * bits + whole * lg + (n - whole) * lg / s) / 8), (m * row["zbits"] / 8, m * (row["zbits"] + lg) / 8), (5.5 * x["openings"],) * 2, test_, (check, check),
         tuple(tosses * y for y in TOSS(s)), costs.listed(s, 48 * blocks + 96), ((32 * x["products"] + x["summed"] / 8) * (engine.bt(s) - 43) + 5.5 * x["opened"], 5.5 * x["opened"] + (32 * x["products"] + x["summed"] / 8) * lg / s)]
    return dict(x, cost=costs.add(*f), lost=(256 * x["products"] + x["summed"]) * fitter.slip(row, s), ready=7 + x["rounds"] + 2 + fold + tosses - 1, slots=n)


def call(r, k, link=4, less=(0, 0)):
    """Bytes of a block, and of the two rounds of a call. less holds bytes that a shorter proof takes off its listed and its handed part."""
    leaf, first_, second, _ = counts(r)
    listed, handed = smp.proof(leaf + min(link, k) - 1 + first_ + second, 4)
    listed, handed = listed - less[0], handed - less[1]
    (each, whole), s, one = parts(r, k, False, listed + ZED + SALT + handed), r.signers, listed + ZED + SALT + handed + 48 * max(1, ceil(log2(k))) + 2
    answer = 640 * r.fmt.l, (r.t - 1) * one + 22 * s
    return each, (whole[0] + (r.t - 2) * handed - answer[0], whole[1] - answer[1]), answer


@functools.cache
def lists(r, k, j, top=5):
    """The chances of the first top passing blocks of a stage, as tuples of quarters by rising score."""
    p, q, _ = classes(r, k, RULE)
    out, state, mass = {}, {((), j): 1.0}, 1.0
    for c, a in enumerate(q):
        share, new = p * a / mass, {}
        for (seen, n), w in state.items():
            for x in range(n + 1):
                u = w * comb(n, x) * share ** x * (1 - share) ** (n - x)
                if u > 1e-13:
                    key = (seen + (c,) * x)[:top]
                    (out if len(key) == top else new)[key if len(key) == top else (key, n - x)] = (out.get(key, 0) if len(key) == top else new.get((key, n - x), 0)) + u
        state, mass = new, mass - p * a
    for (seen, _), w in state.items():
        out[seen] = out.get(seen, 0) + w
    return out


@functools.cache
def staged(r, k, j, ride, both):
    """One stage: the chance to sign, and the means of proofs sent, answers and rounds after Score. A call whose chance to miss the format is ride or more takes the next proof beside its answer,
    and from both on the next block is proved and answered beside it."""
    f, out = classes(r, k, RULE)[2], np.zeros(4)
    for seen, w in lists(r, k, j).items():
        i, proved, alive = 0, 0, w
        while i < len(seen):
            two = 1 - f[seen[i]] >= both and i + 1 < len(seen)
            end = i + 1 + two
            if proved < end:
                out[1:] += alive * np.array([end - proved, 0, 1])
                proved = end
            ahead = 1 - f[seen[i]] >= ride and proved < len(seen) and proved == end
            miss = math.prod(1 - f[c] for c in seen[i:end])
            out += alive * np.array([1 - miss, ahead, end - i, 1])
            proved, alive, i = proved + ahead, alive * miss, end
    return tuple(out)


def checked(r, k=None, js=range(1, 31), widths=(4, 8, 12, 16), degrees=(5,), links=(1, 2, 4, 8), fold=True, less=(0, 0), ways=(0.0, 0.02, 0.05, 0.1, 0.2, 0.3, 2.0)):
    """All schedules for a set that signs often, on full sessions made ahead: bytes, those after the message, and rounds after the message."""
    found, k = [], k or r.k
    for width, degree, link in itertools.product(widths if fold else (4,), degrees, sorted({min(x, k) for x in links})):
        top = max(b for b in range(1, 2 ** 14) if 20 * b * k < 65536 and pool(r, k, b, width, degree, link, False, fold))
        x, blocks = min(((y, b) for b in range(top * 7 // 8, top + 1) if (y := pool(r, k, b, width, degree, link, False, fold))), key=lambda z: sum(z[0]["cost"]) / z[1])
        each, prove, answer = call(r, k, link, less)
        for j, ride, both in ((j, a, b) for j in js for a in ways for b in ways if b >= a and (j > 1 or a == 2.0)):
            sign, proofs, answers, rounds = staged(r, k, j, ride, both)
            late_ = [(j * e + proofs * u + answers * v) / sign for e, u, v in zip((5.5 * k + 48, each[1]), prove, answer)]
            cost = [(j * (w / blocks / (1 - x["lost"]) + e) + proofs * u + answers * v) / sign for w, e, u, v in zip(x["cost"], each, prove, answer)]
            found.append(dict(cost=cost, after=late_, rounds=(2 + rounds) / sign, j=j, k=k, ride=ride, both=both, width=width, degree=degree, link=link, blocks=blocks, made=blocks / j * sign,
                              attempts=j * k / sign, proofs=proofs / sign, answers=answers / sign, pool=x))
    return found


def mixed(found, rounds):
    """The fewest bytes, both ways together, at this mean of rounds or under it, where the coordinator may draw one of two schedules on one kind of pool by lot for each message."""
    out = best(found, rounds)
    for key in {(x["width"], x["degree"], x["link"]) for x in found}:
        front = []
        for x in sorted((x for x in found if (x["width"], x["degree"], x["link"]) == key), key=lambda x: x["rounds"]):
            if not front or sum(x["cost"]) < sum(front[-1]["cost"]):
                front.append(x)
        for a, b in itertools.product(front, front):
            if a["rounds"] < rounds < b["rounds"]:
                w = (b["rounds"] - rounds) / (b["rounds"] - a["rounds"])
                mean = lambda name: w * np.array(a[name]) + (1 - w) * np.array(b[name])
                if out is None or mean("cost").sum() < sum(out["cost"]):
                    out = dict(a, **{n: mean(n) for n in ("cost", "after", "attempts", "proofs", "answers")}, rounds=rounds, j=(a["j"], b["j"]))
    return out


@functools.cache
def staged_late(r, k, j, ride, both, deep):
    """The same for the late check, whose call is Prove, Weigh and Answer: the chance to sign, and the means of these three steps and of rounds.
    The next block is proved beside Answer, or with deep beside Weigh, and then weighed beside Answer."""
    f, out, unit = classes(r, k, RULE)[2], np.zeros(5), np.eye(5)
    for seen, w in lists(r, k, j).items():
        i, proved, weighed, alive = 0, 0, 0, w
        while i < len(seen):
            end = i + 1 + (1 - f[seen[i]] >= both and i + 1 < len(seen))
            ahead = 1 - f[seen[i]] >= ride and end < len(seen)
            if proved < end:
                out, proved = out + alive * ((end - proved) * unit[1] + unit[4]), end
            if weighed < end:
                more = deep and ahead and proved == end
                out, weighed, proved = out + alive * ((end - weighed) * unit[2] + unit[4] + more * unit[1]), end, proved + more
            miss = math.prod(1 - f[c] for c in seen[i:end])
            weigh = ahead and deep and proved > end
            prove = ahead and (proved == end or deep and proved == end + 1 < len(seen) and 1 - f[seen[end]] >= ride)
            out = out + alive * np.array([1 - miss, prove, weigh, end - i, 1])
            alive, i, proved, weighed = alive * miss, end, proved + prove, weighed + weigh
    return tuple(out)


@functools.cache
def late_pool(r, share):
    """Bytes for a block of the best full session of the late check with share groups for a block, in hundredths."""
    at = lambda b: (lambda g: g <= 64 and levered(r, r.k, b, g, False, 1))(max(1, up(share * b, 100)))
    top = max(b for b in range(1, 2200) if 20 * b * r.k < 65536 and at(b))
    return min(([c / b for c in x[0]] for b in range(max(1, top * 7 // 8), top + 1) if (x := at(b))), key=sum)


def late_ways(r, ways=(0.0, 0.02, 0.05, 0.1, 0.2, 0.3, 2.0)):
    """The late check on the same schedules, with stages across pools and as many groups as calls."""
    (s, q, _, _), (each, prove, answer), check, found = levers.coin(r.chain, r.comb, False, True), call(r, r.k, 1), levers.tests(r.signers, 1, 5, 67, 1)[1], []
    df, links = 5.5 * 5 * (s + q), 22 * r.signers
    steps = (prove[0] + df, prove[1]), (check, df + links), (answer[0], answer[1] - links + check)
    for j, ride, both, deep in ((j, a, b, d) for j in range(1, 31) for a in ways for b in ways for d in (0, 1) if b >= a and (j > 1 or a == 2.0) and not (d and a == 2.0)):
        sign, *made, rounds = staged_late(r, r.k, j, ride, both, deep)
        block = late_pool(r, ceil(100 * made[0] / j))
        found.append(dict(cost=[(j * (block[i] + each[i]) + sum(n * x[i] for n, x in zip(made, steps))) / sign for i in (0, 1)], rounds=(2 + rounds) / sign, j=j, width=0, degree=0, link=0, after=(0, 0), attempts=0, proofs=0, answers=0))
    return found
