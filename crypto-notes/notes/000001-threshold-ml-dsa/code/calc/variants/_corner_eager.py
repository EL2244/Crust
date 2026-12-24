"""Bytes, rounds and work of the joint test on samples with proofs beside scores (proofs/glaze-samples-eager.md).
A stage binds j blocks, and its first n attempts are proved with their scores. Such an attempt is answered in one round, and any other in two."""
import _corner_coins_ahead as ahead
import _glaze_sized as sized
from _corner_coins_ahead import *

BASE = {r.no: r for r in sized.ROWS + PRICED}
# slack in 10^6 units, level and chain of the wide rows, found by corner_eager_proofs_rows.py --fit; the scripts add 300 to the number of the base to tell them apart
SENT = [BASE[n]._replace(no=n + 300, slack=10 ** 6 * x, level=y, chain=z) for n, x, y, z in (
    (68, 1914, 1953, 11), (91, 1586, 1569, 10), (92, 1444, 1407, 10), (93, 1275, 1212, 9), (94, 1105, 1005, 9), (64, 1788, 1798, 11), (65, 1085, 967, 8), (54, 2306, 2424, 13), (63, 1298, 1122, 9), (62, 1554, 1302, 9),
    (61, 1224, 651, 8), (44, 3912, 4475, 18), (49, 4166, 4761, 19), (57, 3262, 3764, 17), (95, 2921, 3418, 16), (58, 2496, 3006, 14), (45, 2090, 2660, 13), (43, 2671, 2903, 14), (42, 3446, 3408, 16), (41, 2536, 1772, 11))]
KEY, EARLY, CHOSEN, LANES = 128, 21, 15, 5      # values of kappa; later values that read no challenge; chosen masks; masks of the column test
FIT = (1.11 * 28 / 20) ** (-1 / 28), 1 - 2 * (smp.C["W"] + 2 ** 126) * 256 / smp.Q / 256      # the chance that a place leaves a shift free, at its own margin and at the full one
chunks = lambda n, free: (n // 28 * free ** -28 + (n % 28 > 0) * free ** -(n % 28)) * 20 / 8


@functools.cache
def proof(r, link, once=True, chosen=True, short=0):
    """One proof: listed ahead, listed after the message, handed to one verifier ahead, handed after it."""
    leaf, first_, second, _ = counts(r)
    early, late_, tail = leaf + link - 1 - KEY * once + first_ + EARLY, second - EARLY, LANES * 5.5 + 96 - short
    if chosen:
        return smp.sample("P", early) + ZED + SALT, smp.sample("P", late_) + 24, smp.sample("P", LANES) + chunks(early + LANES, FIT[0]) + chunks(late_ + CHOSEN, FIT[1]), smp.sample("P", CHOSEN) + tail
    return smp.sample("P", early) + ZED + SALT, smp.sample("P", late_) + 24, smp.sample("P", LANES + CHOSEN) + chunks(early + LANES + CHOSEN, FIT[0]), CHOSEN * 5.5 + chunks(late_, FIT[0]) + tail


@functools.cache
def key_step(r):
    """kappa once for a pool: its samples, listed to all, and toward each of T - 1 verifiers five masks, counters, sums, hash and tag. A party receives the lists of all members, its own among them."""
    one = smp.sample("P", LANES) + chunks(KEY + LANES, FIT[0]) + LANES * 5.5 + 96
    return smp.sample("P", KEY) + (r.t - 1) * one, r.signers * smp.sample("P", KEY) + (r.t - 1) * one


@functools.cache
def coins(r, link, fold=True):
    """A full session with its check: bytes for a block, and the blocks."""
    out = []
    for width in (8, 12, 16) if fold else (4,):
        top = max(b for b in range(1, 2 ** 14) if 20 * b * r.k < 65536 and pool(r, r.k, b, width, 5, link, False, fold))
        out += [([w / b / (1 - y["lost"]) for w in y["cost"]], b) for b in range(top * 7 // 8, top + 1) if (y := pool(r, r.k, b, width, 5, link, False, fold))]
    return min(out, key=lambda z: sum(z[0]))


def groups(seen, f, both):
    """Passing blocks by rising score, cut into groups that answer at once: a group grows, up to three, while it misses the format with chance both or more."""
    out = []
    for c in seen:
        if out and len(out[-1]) < 3 and math.prod(1 - f[x] for x in out[-1]) >= both:
            out[-1].append(c)
        else:
            out.append([c])
    return out


@functools.cache
def side(r, blocks, extra, way, proved):
    """Calls on the passing blocks of one kind: the chance that none signs, rounds, answers, proofs, the masses before and after a last group beside which a further group may be proved,
    the chance that some block passes and the size of the first group. A group is proved beside the answers of the one before if these miss with chance ride or more."""
    (both, ride), f, out = way, classes(r, r.k, RULE)[2], np.zeros(8)
    for seen, w in (lists(r, r.k, blocks) if blocks else {(): 1.0}).items():
        parts_, alive, ready = groups(sorted(seen + extra)[:5], f, both), w, proved
        for at, now in enumerate(parts_):
            miss, last = math.prod(1 - f[c] for c in now), at + 1 == len(parts_)
            out[1:4] += alive * (1 + (not ready)), alive * len(now), alive * len(now) * (not ready)
            ready = proved or miss >= ride
            out[3] += alive * len(parts_[at + 1]) * (ready and not proved) if not last else 0
            out[4:6] += np.array([alive, alive * miss]) * (last and miss >= ride)
            alive *= miss
        out[0], out[6], out[7] = out[0] + alive, out[6] + w * bool(parts_), out[7] + w * len((parts_ or [[]])[0])
    return out


def stage_of(r, j, n, way):
    """One stage: the chance to sign, rounds after Score, answers on eager attempts, answers on others, and proofs of others."""
    each, (full, e) = 1 / mean_block(r.level), divmod(n, r.k)
    top = lambda k: [(1 - each * i / 4) ** k - (1 - each * (i + 1) / 4) ** k for i in range(4)]
    ways = [(1.0, (), ())] if not e else [(p, (i,), ()) for i, p in enumerate(top(e))] + [((1 - each) ** e * p, (), (i,)) for i, p in enumerate(top(r.k - e))] + [((1 - each) ** r.k, (), ())]
    out = np.zeros(5)
    for w, x, y in ways:
        a, b = side(r, full, x, way, True), side(r, j - full - (e > 0), y, way, False)
        out += w * np.array([1 - a[0] * b[0], a[1] + a[0] * b[1] - a[5] * b[6], a[2], a[0] * b[2], a[0] * b[3] + (a[4] - a[5]) * b[7]])
    return out


def price(r, j, n, way=(2, 2), link=4, fold=True, once=True, chosen=True, short=0, sent=False, at=stage_of, block=None):
    """A set that signs often, on checked pools made ahead. With sent, a party checks a pick only when it answers."""
    s, v, k, cells, depth, link = r.signers, r.t - 1, r.k, 352 * r.fmt.k, max(1, ceil(log2(r.k))), min(link, r.k)
    (per, blocks), (la, ll, ha, hl) = block or coins(r, link, fold), proof(r, link, once, chosen, short)
    signs, rounds, eager, lazy, more = at(r, j, n, way)
    touched, part, one, key = up(n, k), n % k > 0, la + ll + ha + hl + 48 * depth, key_step(r) if once else (0, 0)
    opening = cells + 64 * depth + 32 * s + 26
    first_ = [j * (per[0] + k * cells + 48 + key[0] / blocks) + n * (la + v * ha) + 48 * depth * part, j * (per[1] + key[1] / blocks)]
    picks = (eager + lazy) * opening if sent else more * opening + n * (cells - HASH[r.fmt.name]) + touched * (32 * s + 26) + 64 * depth * part
    after = [j * (48 + 5.5 * k) + n * (ll + v * hl) + more * (la + ll + v * (ha + hl) + 48 * depth) + (eager + lazy) * 640 * r.fmt.l,
             j * (k * HASH[r.fmt.name] + 100) + picks + (eager + lazy) * (v * one + 5.5 * s + 22 * (s - v))]
    proofs, tested = n + more, eager + lazy
    return dict(cost=np.array(first_) / signs + np.array(after) / signs, after=np.array(after) / signs, rounds=(2 + rounds) / signs, j=j, n=n, way=way, link=link, attempts=j * k / signs,
                proofs=proofs / signs, calls=tested / signs, blocks=blocks, made=blocks / j * signs, most=n)


WAYS = ((2, 2), (2, 0), (0.2, 0.05), (0.1, 0), (0.05, 0.05), (0.02, 0), (0.02, 2), (0.005, 0))


def sweep(r, links=(1, 4), step=0.1, **o):
    mean = mean_block(r.level)
    js = sorted({max(1, round(mean * f / r.k)) for f in np.arange(0.2, 6.5, 0.1)})
    steps = lambda j: sorted({min(j * r.k, round(mean * f)) for f in np.arange(0, 6.5, step)} | ({b * r.k for b in range(j + 1)} if j < 12 else set()))
    return [price(r, j, n, w, link, **o) for link in {min(x, r.k) for x in links} for j in js for n in steps(j) for w in (WAYS if j > 1 else WAYS[:1])]


def blend(found, rounds):
    """The fewest bytes both ways at this mean of rounds, where the coordinator may draw one of two schedules by lot."""
    out, names = best(found, rounds), ("cost", "after", "attempts", "proofs", "calls", "made", "most")
    for link in {x["link"] for x in found}:
        front = []
        for x in sorted((x for x in found if x["link"] == link), key=lambda x: x["rounds"]):
            if not front or sum(x["cost"]) < sum(front[-1]["cost"]):
                slope = lambda a, b: (sum(b["cost"]) - sum(a["cost"])) / max(b["rounds"] - a["rounds"], 1e-12)
                while len(front) > 1 and slope(front[-2], front[-1]) >= slope(front[-1], x):
                    front.pop()
                front.append(x)
        for a, b in ((a, b) for a, b in zip(front, front[1:]) if a["rounds"] < rounds < b["rounds"]):
            w = (b["rounds"] - rounds) / (b["rounds"] - a["rounds"])
            if out is None or w * sum(a["cost"]) + (1 - w) * sum(b["cost"]) < sum(out["cost"]):
                out = dict(a, **{m: w * a[m] + (1 - w) * b[m] for m in names}, rounds=rounds, j=(a["j"], b["j"]), n=(a["n"], b["n"]), way=(a["way"], b["way"]))
    return out
