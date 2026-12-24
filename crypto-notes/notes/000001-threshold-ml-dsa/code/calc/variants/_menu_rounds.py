"""Bytes and rounds of the joined menus on ready pools: coins checked ahead by the fold, and proofs beside scores (proofs/glaze-menu-rounds.md).
A stage binds j blocks, and its first n attempts are proved with their scores. Opts switches the changes of the menu, so that the count returns the cells of the two base files."""
from _glaze_menu_join import *
import _corner_coins_ahead as ahead
import _corner_eager as eager
import _corner_short as short
import _lasting_fit as fitter
import _lasting_samples as smp
from _corner_eager import FIT, WAYS, blend, chunks, groups, side

levers, engine, costs, wired = eng.levers, samples.engine, samples.costs, eng.wired
ahead.classes = eager.classes = samples.classes
ROWS = {x[0]: made(*x) for x in LISTED}
CELLS = {x[0]: x[5] for x in LISTED}
Opts = namedtuple("Opts", "links free plans widths nodes slices", defaults=(True, True, True, tuple(range(4, 17)), (0, 1, 2, 3, 4, 5), True))
FULL, PLAIN_EP, PLAIN_CA = Opts(), Opts(False, False, False, (8, 12, 16), (0,)), Opts(False, False, False, (4, 8, 12, 16), (0,), False)
hosted = lambda r: isinstance(r, host.Hosted)
each_of = lambda r: (1 - exp(-getattr(r, "con", Con()).w)) / exp(r.level / 1000) * (r.keep if hosted(r) else 1)
# a twin is its base with these fields of Con: the relation on samples with one more limb; or, priced only, the finer one on 70 rows
WIDE_SA, WIDE_FINE = dict(a=12, rot=13, values=1), dict(a=13, rot=15, values=20)
kind = lambda r: {0: "plain", 1: "wide", 14: "finer", 20: "wide finer"}[getattr(r, "con", Con()).values]
# base, slack in 10^6 units, level, chain and block of the twins, found by menu_rounds_rows.py --fit; in print a wide twin has the number of its base plus 100 and a short one plus 200, and here plus 1,000 and 5,000
FITTED = ((451, 3637, 4148, 18, 7), (452, 2972, 3417, 16, 4), (453, 2659, 3093, 15, 4), (454, 2439, 2875, 14, 4), (455, 2274, 2714, 14, 4), (456, 2030, 2481, 13, 4), (457, 1875, 2348, 12, 4), (461, 3578, 3953, 17, 6),
          (462, 2986, 3344, 15, 10), (463, 3543, 3878, 17, 6), (471, 3632, 4015, 17, 7), (472, 2900, 3240, 15, 9), (473, 2555, 2964, 14, 4), (474, 2328, 2732, 14, 4), (475, 2128, 2520, 13, 4), (476, 1888, 2281, 12, 4),
          (477, 1795, 2226, 12, 4), (481, 1649, 1624, 10, 3), (482, 1379, 1291, 9, 2), (483, 1315, 1223, 9, 2), (484, 1237, 1132, 9, 2), (485, 1180, 1062, 9, 2), (486, 1107, 973, 9, 2), (487, 1050, 895, 8, 2))
twin = lambda no, x, y, z, k, con=WIDE_SA: (lambda r: r._replace(no=no + 1000, slack=10 ** 6 * x, level=y, chain=z, k=k, con=r.con._replace(**con)))(ROWS[no])
TWINS = {x[0]: twin(*x) for x in FITTED}
# priced only: twins on the finer relation with 70 rows, twins with a host at the full variance, and rows with widths of their own (found by _menu_rounds_fit.py)
PRICED = {x[0] + 2000: twin(*x, WIDE_FINE)._replace(no=x[0] + 2000) for x in ((461, 1667, 3902, 17, 6), (451, 1689, 4098, 17, 6), (453, 1322, 3055, 15, 4), (457, 1058, 2322, 12, 3))}
PRICED.update({n + 3000: Both(*TWINS[n], 1, 10)._replace(no=n + 3000, level=y, chain=z) for n, y, z in ((453, 3018, 14), (455, 2654, 13), (457, 2299, 12))})
PRICED.update({n + 4000: TWINS[n]._replace(no=n + 4000, **dict(zip(Sized._fields[5:17], x))) for n, x in (
    (481, (102500, 28000, 50000, 5090, 60, 1610000000, 128, 142, 1575, 10, 3, 986)), (485, (102500, 27000, 50000, 3068, 25, 1157000000, 60, 91, 1025, 9, 2, 1004)),
    (453, (125000, 33000, 55000, 9376, 131, 2575000000, 60, 0, 2990, 14, 4, 908)), (461, (125000, 33000, 55000, 13345, 229, 3587000000, 60, 0, 3964, 17, 8, 908)))})
PRICED[4461] = lift(PRICED[4461], cells=gridded.row_bytes((768, 788, 829, 985, 1227, 654)))      # counts that meet the leaf condition at these widths; the tries of the host need up to one byte more
NAMES = {n: "%d %s" % (n % 1000, ("on the finer relation", "with a host", "on widths of its own")[n // 1000 - 2]) for n in PRICED}


class Whole(int):
    """The bits of a residue modulo Q, which a sum does not lengthen."""
    __add__ = lambda s, other: int(s)


ANCHORED = [dict(y, zbits=Whole(132), m=y["m"] + 2 * y["hashed"]) for y in levers.CLASSES]
slip = functools.cache(lambda i, s: float(fitter.slip(levers.CLASSES[i], s)))


@functools.cache
def programs(chain, points, plans=True):
    """Each program as name, sources, masks, values opened at Multiply beside squares, sizes of its units, and rounds."""
    out, size = [], 64 if points == 60 else points
    bits, first, second, more = wired.COMBS[size]
    if plans == "short":      # the wires of the short session, all blocks at once
        (big, two, _, _), (a, zero, later, _, rounds) = short.plan(chain, size), short.shape(chain, size)
        return [("short", a, zero + later, zero, tuple(map(len, big)) + (2,) * len(two), rounds)]
    for name, v in wired.PLANS.items() if plans else ():
        if v[5] >= eng.values(chain):
            masks, rounds, zero, _, _ = wired.shape(name, size)
            out.append((name, chain + bits, masks, zero, (1 + v[0] + len(v[1]) + len(v[2]), bits + first + second + len(more)), rounds))
    a, q, _, rounds = constants.coin(chain, points, False, True)
    return out + [("line", a, q, 0, {60: (4, 2, 2, 2), 64: (3, 3, 2, 2), 128: (4, 3, 2, 2)}[points], rounds)]


def rows_of(parts_, width):
    """The places that the units of one coin fill in each of its stacks: by falling size, each in the first stack with room."""
    used = []
    for u in sorted(parts_, reverse=True):
        at = next((i for i, x in enumerate(used) if x + u <= width), None)
        if at is None:
            used.append(u)
        else:
            used[at] += u
    return used if max(used) <= width else None


def layout(coins_, values, used, width):
    """Sizes of the bundles. The read samples end at the last one that holds a value."""
    stacks = coins_ * len(used)
    last = (stacks - 1) // 256
    read = max(last * width + max(used[i % len(used)] for i in range(max(256 * last, stacks - len(used)), stacks)), up(coins_ * values, 256))
    return [width] * (read // width) + [read % width] * (read % width > 0)


def pool(r, blocks, prog, width, link, node, o=FULL):
    name, a, q, zero, parts_, rounds = prog
    s, c, p = r.signers, blocks * r.k, r.signers - 1
    lg, sets, sizes = ceil(log2(s)), 4 * blocks * up(r.k, link), layout(c, a + q, rows_of(parts_, width), width)
    count = sum(sizes) + 5 * len(sizes) + up(c + sets + 10 * width, 256)
    at = next((i for i in range(3) if 256 * count <= levers.CLASSES[i]["slots"]), None)
    if at is None:
        return None
    row = (ANCHORED if o.links else levers.CLASSES)[at]
    n, bits, m, whole = 256 * count, 132 - row["t"], row["m"], 256 * up(c + sets, 256)
    prods, summed, opened = sum(x * (x + 1) // 2 for x in sizes), 5 * sum(sizes), c * (a + zero)
    openings = c * (q + 1 - zero) + sets + 10 * width + 1280 * len(sizes)
    if o.free:
        places, sd = m + 12, 16.5 * (m + 10)
        one = smp.counters("Q", places) + 32
        tests, check = (2 * places + sd + p * one + 82.5 + p * 96, p * (2 * places + one) + sd + p * 178.5), (82.5 + p * 96, p * 178.5)
    else:
        tests, check = (lambda x: (x[0], (x[1], x[1])))(levers.tests(s, 1, 5, m, 1))
    carry = 32 * prods + summed / 8
    f = [(64 + 16 * p * o.links, 64 * s + 16 * p * o.links), (n * bits / 8, (n * bits + whole * lg + (n - whole) * lg / s) / 8), (m * row["zbits"] / 8, m * (row["zbits"] + lg) / 8), (5.5 * openings,) * 2, tests, check,
         ahead.TOSS(s), costs.listed(s, 48 * up(blocks, 2 ** node) + 96), (carry * (engine.bt(s) - 43) + 5.5 * opened, 5.5 * opened + carry * lg / s)]
    return dict(cost=costs.add(*f), lost=(256 * prods + summed) * slip(at, s), ready=10 + rounds, prods=prods, summed=summed, samples=count, read=sum(sizes), name=name, width=width, blocks=blocks, values=a + q)


@functools.cache
def _coins(signers, chain, points, k, link, node, o):
    r, out = namedtuple("R", "signers chain comb k")(signers, chain, points, k), []
    for prog in programs(chain, points, o.plans):
        for width in o.widths:
            if rows_of(prog[4], width):
                top = least(0, 2 ** 14, lambda b: pool(r, b, prog, width, link, node, o) is None) - 1
                out += [pool(r, b, prog, width, link, node, o) for b in range(max(1, top * 7 // 8), top + 1, max(1, top // 160))] + [pool(r, top, prog, width, link, node, o)]
    y = min(out, key=lambda y: sum(y["cost"]) / y["blocks"] / (1 - y["lost"]))
    return [w / y["blocks"] / (1 - y["lost"]) for w in y["cost"]], y


coins = lambda r, link, node, o=FULL: _coins(r.signers, r.chain, r.comb, r.k, link, node, o)


def stages(r, link, once=True):
    """Values that read no challenge, late values and bytes of z."""
    leaf, first_, second, _ = constants._counts(r)
    rows, more, bits = {"plain": (59, 0, 25), "wide": (59, 1, 25), "finer": (66, 3, 26), "wide finer": (70, 3, 26)}[kind(r)]
    return leaf + link - 1 - 128 * once + rows + 7 + 21, second + more - 21, ceil(rows * bits / 8)


@functools.cache
def proof(r, link, o=FULL):
    """One proof: listed ahead, listed after the message, handed to one verifier ahead, handed after it."""
    early, late_, zed = stages(r, link, o.slices)
    la, ll = smp.sample("P", early) + zed + 32, smp.sample("P", late_) + 24
    if not o.slices:
        return la, ll, smp.sample("P", 20) + smp.counters("P", early + late_ + 20), 20 * 5.5 + 96
    if o.free:
        return la, ll, 20 * 15 / 8 + chunks(early + 20, FIT[0]) + chunks(late_, FIT[1]), 20 * 5.5 + 96
    return la, ll, smp.sample("P", 5) + chunks(early + 5, FIT[0]) + chunks(late_ + 15, FIT[1]), smp.sample("P", 15) + 27.5 + 96


@functools.cache
def key_step(r, o=FULL):
    one = (5 * 15 / 8 if o.free else smp.sample("P", 5)) + chunks(133, FIT[0]) + 27.5 + 96
    return (smp.sample("P", 128) + (r.t - 1) * one, (r.signers - hosted(r)) * smp.sample("P", 128) + (r.t - 1 - hosted(r)) * one) if o.slices else (0, 0)


@functools.cache
def host_call(r, link):
    """Cells of refused leaves with their salts and nodes, and the host's proof as one verifier gets it."""
    cells, listed, handed = host.host_bytes(r)
    return cells, listed + handed + smp.sample("P", link - 1) + 0.14 * (link - 1) - 20 * 5.5 + 24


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


def price(r, j, n, way, link, node, sent=False, o=FULL):
    """A set that signs often, on ready pools, with spare commitments ready: Commit and Lead of a stage add no round, and bytes after the message leave them out.
    With sent, a party forms a pick only when it answers."""
    s, v, k, h = r.signers, r.t - 1, r.k, HASH[r.fmt.name]
    cells, depth = r.cells, max(1, ceil(log2(k)))
    (per, y), (la, ll, ha, hl), key = coins(r, link, node, o), proof(r, link, o), key_step(r, o)
    signs, rounds, now, lazy, more = stage_of(r, j, n, way)
    touched, part, path, tested = up(n, k), n % k > 0, 48 * (depth + node), now + lazy
    one, shared = la + ll + ha + hl + path, 48 * depth * part + 48 * node * min(touched, 2)
    leaves, guest = host_call(r, link) if hosted(r) else (0, 0)
    opening = cells + 64 * depth + 32 * s + 26 + leaves
    first_ = [j * (per[0] + k * cells + 48 + key[0] / y["blocks"]) + n * (la + v * ha) + shared, j * (per[1] + key[1] / y["blocks"])]
    picks = tested * opening if sent else more * opening + n * (cells - h + leaves) + touched * (32 * s + 26) + 64 * depth * part + hosted(r) * (shared + (more - lazy) * path)
    after = [j * (48 + 5.5 * k) + n * (ll + v * hl) + more * (la + ll + v * (ha + hl) + path) + tested * 640 * r.fmt.l,
             j * (k * h + 100) + picks + tested * (v * one + 5.5 * s + 22 * (s - v) + (guest + path - one) * hosted(r))]
    return dict(cost=np.array(first_) / signs + np.array(after) / signs, after=np.array(after) / signs, rounds=(2 + rounds) / signs, j=j, n=n, way=way, link=(link, node), attempts=j * k / signs,
                proofs=(n + more) / signs, calls=tested / signs, blocks=y["blocks"], made=y["blocks"] / j * signs, most=n, pool=y)


def sweep(r, sent=False, o=FULL, links=(1, 2, 4, 8), step=0.1, none=False):
    mean = 1 / each_of(r)
    js = sorted({max(1, round(mean * f / r.k)) for f in np.arange(0.2, 6.5, 0.1)})
    steps = lambda j: [0] if none else sorted({min(j * r.k, round(mean * f)) for f in np.arange(0, 6.5, step)} | ({b * r.k for b in range(j + 1)} if j < 12 else set()))
    plan = [(j, n, w) for j in js for n in steps(j) for w in (WAYS if j > 1 else WAYS[:1])]
    front = lambda xs: [x for x, low in zip(xs, np.minimum.accumulate([sum(x["cost"]) for x in xs])) if sum(x["cost"]) <= low]
    return [x for link in {min(y, r.k) for y in links} for e in o.nodes for x in front(sorted((price(r, *p, link, e, sent, o) for p in plan), key=lambda x: x["rounds"]))]


# ---- the late check of the file on menus, on the same schedules
@functools.cache
def late_block(r, share, prog, node, links):
    eng.levers.CLASSES = ANCHORED if links else PLAIN_CLASSES
    at = lambda b: (lambda g: g <= 64 and eng.session.__wrapped__(r, r.k, b, g, prog, eng.ALL, node, key=True))(max(1, up(share * b, 100)))
    top = least(0, 2 ** 14, lambda b: not at(b)) - 1
    found = [([(w + z + 16 * (r.signers - 1) * links) / b for w, z in zip(x[0], x[3])], x) for b in range(max(1, top * 3 // 4), top + 1, max(1, top // 60)) if (x := at(b))]
    eng.levers.CLASSES = PLAIN_CLASSES
    return min(found, key=lambda y: sum(y[0])) if found else None


PLAIN_CLASSES = levers.CLASSES


def late_ways(r, links=True, ways=(0.0, 0.05, 0.2, 2.0)):
    found, mean, s = [], 1 / each_of(r), r.signers
    js = sorted({max(1, round(mean * f / r.k)) for f in np.arange(0.2, 6.5, 0.1)})
    for j, ride, both, deep in ((j, a, b, d) for j in js for a in ways for b in ways for d in (0, 1) if b >= a and (j > 1 or a == 2.0) and not (d and a == 2.0)):
        sign, *made_, rounds = ahead.staged_late(r, r.k, j, ride, both, deep)
        for prog, node in itertools.product(eng.programs(r.chain, r.comb, eng.ALL), (0, 2, 4)):
            x = late_block(r, ceil(25 * made_[0] / j) * 4, prog, node, links)
            if x:
                block, (_, each, call, *_) = x
                df, check = 5.5 * 5 * (prog[1] + prog[2] + bool(prog[3])), (82.5 + (s - 1) * 96, (s - 1) * 178.5)
                opening = r.cells + 64 * max(1, ceil(log2(r.k))) + 26 + 37.5 * s + (host.host_bytes(r)[0] if hosted(r) else 0)
                steps = (call[0] - check[0] - 640 * r.fmt.l, opening), (check[0], df + 22 * s), (640 * r.fmt.l, call[1] - opening - df - 22 * s)
                found.append(dict(cost=np.array([(j * (block[i] + each[i]) + sum(n * y[i] for n, y in zip(made_, steps))) / sign for i in (0, 1)]), rounds=(2 + rounds) / sign, j=j, n=0, way=(ride, both, deep), link=(prog[0], node),
                                  **dict.fromkeys(("after", "proofs", "calls", "made", "most"), 0), attempts=j * r.k / sign))
    return found


pair = lambda x: "none" if x is None else "%.0f; %.0f" % tuple(np.array(x["cost"] if isinstance(x, dict) else x) / 1e3)
