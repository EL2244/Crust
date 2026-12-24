"""Bytes and rounds of the first signature of a set that is named with its message, on the joined menus with the short session (proofs/glaze-menu-rounds.md).
A pool has stages of j blocks. A Way names the choices of a task and of the coordinator, and first(r, way) gives kB, rounds and counts where pools repeat until one signs."""
from _glaze_menu_join import *
import _corner_coins_ahead as ahead
import _corner_short as short
import _lasting_samples as smp
import _menu_rounds as pools
import _menu_rounds_paired as paired

levers, engine, costs, wired = eng.levers, samples.engine, samples.costs, eng.wired
ahead.classes = samples.classes
ROWS = {x[0]: made(*x) for x in LISTED}
MULTIPLY = {"tossed": 5, "hashed": 4, "lists": 3, "lanes": 3}
LANES = {4096: 43, 16384: 53, 65536: 62}
hosted = lambda r: isinstance(r, host.Hosted)
Form = namedtuple("Form", "links free stock nodes key", defaults=(True,) * 5)


def lanes(row, s, links):
    """Rows of chi for the test in one round: the vectors that pass K3 (or K3') times Q^-k stay under 2^-196."""
    m, was = row["m"], row["m"] - 2 * links
    radius = sqrt((s - (7 / 8 if links else 1)) * row["b1"] * m / was) * (1 + 2.0 ** -20) + sqrt(m)
    count = m / 2 * log2(math.pi) - math.lgamma(m / 2 + 1) / LN2 + m * log2(radius)
    return ceil((count + 196) / log2(smp.Q))


@functools.cache
def classes_of(links):
    return tuple(dict(y, m=y["m"] + 2 * y["hashed"] * links) for y in levers.CLASSES)


@functools.cache
def programs(chain, points):
    """Each program as name, sources, masks, the shape of a plan, and rounds: those of MN, and the wires of SH."""
    a, first_, later, _, rounds = short.shape(chain, 64 if points == 60 else points)
    more = [("lead", 23, 26, None, 1)] * (chain == 17 and points != 128) + [("pairs", a, first_ + later - 4, None, rounds)] * (points == 128)
    return eng.programs(chain, points, eng.ALL) + [("short", a, first_ + later, None, rounds)] + more


@functools.cache
def layout(chain, points, k, blocks, groups, prog, early):
    """Slots, samples, products, samples that come back whole, values that a coin opens, and differences in a call."""
    name, a, q, unit, _ = prog
    c = blocks * k
    if name == "short":
        n, prods, last, slots = short.layout(chain, 64 if points == 60 else points, c, 4 * (c if early else blocks), (6 * c if early else 5 * groups) * (a + q + 1))
        return None if prods > 3 * n else (slots, n, prods, last, a + q + 1 + early * (6 * (a + q + 1) + 4), 5 * (a + q) * (not early))
    if name in ("lead", "pairs"):      # priced only: one long unit on a band, whose other slot numbers hold units of six
        wide_, cross, sixes = (13, 30, 6) if name == "lead" else (14, 22, len(short.plan(chain, points)[0]) - 1)
        lane, bands = a + q + (name == "lead"), up(c, 256)
        slots, rest = c * (a + q + 1) + 4 * (c if early else blocks) + (6 * c if early else 5 * groups) * (lane + 1), up(max(sixes * c - (256 * bands - c), 0), 256)
        n = max(up(slots, 256), wide_ * bands + 6 * rest)
        return slots, n, n + cross * bands + 11 * rest, up(c * 5 if early else blocks * (k + 4), 256), a + q + 1 + early * (6 * (lane + 1) + 4), 5 * lane * (not early)
    if unit:
        lane, bands = a + q + 1, up(2 * c, 256)
        slots = c * (a + q + 1) + 4 * (c if early else blocks) + (6 * c if early else 5 * groups) * (lane + 1)
        n = max(up(slots, 256), unit[1] * bands)
        return slots, n, n + unit[2] * bands, up(c * 5 if early else blocks * (k + 4), 256), a + q + 1 + early * (6 * (lane + 1) + 4), 5 * lane * (not early)
    row = namedtuple("Coin", "chain comb k")(chain, points, k)
    slots, n, prods, _, _ = levers.layout(row, blocks, groups, name == "tree", True, 5)
    return slots, n, prods, up(blocks * (k + 4), 256), a + q + 1, 5 * (a + q)


@functools.cache
def folded(chain, points, k, j, stages, width, link):
    """The same for the coin on pairs, with a fold for each stage."""
    values, _, _, units = paired.shape(chain, 7 if points == 128 else 6)
    if units[0] > width:
        return None
    c, links = j * k, 4 * j * up(k, link)
    used = paired.stacks(units, c, width)
    opens, bundles = c * (values + 1) + links + 10 * width + 5 * used, up(used * stages, 256)
    n, prods = max(bundles * (width + 5), up(stages * opens, 256)), bundles * (width * (width + 1) // 2 + 5 * width)
    rooms = []
    for u in units:
        at = next((i for i, x in enumerate(rooms) if x + u <= width), len(rooms))
        rooms += [0] * (at == len(rooms))
        rooms[at] += u
    held = lambda b, e: sum(e >= width or rooms[y % len(rooms)] > e for y in range(256 * b, min(256 * b + 256, used * stages)))
    need, last = stages * (c + links), 0
    while need > 0 and last < n:
        at, last = n - 1 - last, last + 1
        need -= 256 - (held(*divmod(at, width + 5)) if at < bundles * (width + 5) else 0)
    return None if prods > 8.5 * n else (stages * opens, n, prods, last, opens / c, 0)


def tests(s, row, groups, test, f):
    """The early test with its masks, projections and claims; one Check; listed and handed values on samples."""
    o, m, lg = s - 1, row["m"], ceil(log2(s))
    z = (16.5 * m,) * 2 if f.links else (m * row["zbits"] / 8, m * (row["zbits"] + lg) / 8)
    if not f.free:
        t, check = levers.tests(s, groups, 5, m, 1)
        if test == "lists":
            m, handed = 3 * up(m, 3), 2 + 10 * groups
            pair = smp.sample("Q", handed) + smp.counters("Q", 2 * m + handed) + 33 + 128
            return (smp.sample("Q", 2 * m) + 16.5 * m + o * pair, o * (smp.sample("Q", 2 * m) + 16.5 * m + pair)), (check, check), 2 * m + handed
        return costs.add(t, z), (check, check), m + 8 + 10 * groups
    check = 82.5 + o * 96, o * 178.5
    if test in ("tossed", "hashed"):
        places = m + 2 + 10 * groups
        pair, summed = smp.counters("Q", places) + 32, 16.5 * (places - 2)
        return costs.add((2 * places + summed + o * pair + 82.5 + o * 96, o * (2 * places + pair) + summed + o * 178.5), z), check, places
    m, k = (3 * up(m, 3),) * 2 if test == "lists" else (m, LANES[row["slots"]])
    places = m + k + 10 * groups
    pair = 4 + smp.counters("Q", places + 2) + 32 + 33 + 96
    return costs.add((18.5 * places + 16.5 * k + o * pair, o * (2 * places + 16.5 * k + pair) + 16.5 * places), z if test == "lanes" else (0, 0)), check, places + 2


def nonces(r, f):
    """Bytes of the nonces of one session, with the names of the links in form (b)."""
    s = r.signers
    return 64 + 16 * ((r.n if f.stock else s) - 1) * f.links, 64 * s + 16 * (s - 1) * f.links


@functools.lru_cache(400000)
def session(r, blocks, groups, prog, test, early, f, j=0):
    """Bytes that wait for no word, less the nodes; openings of one block; slots, samples and products; one Check; differences of a call."""
    x = folded(r.chain, r.comb, r.k, j, groups, *prog[3]) if early == 2 else layout(r.chain, r.comb, r.k, blocks, groups, prog, early)
    if x is None:
        return None
    slots, count, prods, last, opens, df = x
    row = next((y for y in classes_of(f.links) if 256 * count <= y["slots"] and y["hashed"] == (test != "tossed")), None)
    if row is None or groups > 64:
        return None
    s, lg, bits = r.signers, ceil(log2(r.signers)), 132 - row["t"]
    t, check, values = tests(s, row, groups, test, f)
    fixed = costs.add(nonces(r, f), (32 * count * bits, 32 * (count * bits + last * lg + (count - last) * lg / s)), t, ahead.TOSS(s), costs.listed(s, 96),
                      (32 * prods * (engine.bt(s) - 43), 32 * prods * lg / s), (27.5 * groups * (not early),) * 2, r.opt.more[2] if hasattr(r, "opt") else (0, 0))
    return fixed, 5.5 * r.k * opens, slots, count, prods, check, 5.5 * df, values, row["m"], row["slots"]


@functools.cache
def signing(r, node, key, free, link=1):
    """Bytes of a block at Commit, and at Reveal and Score; of Prove and of Answer with no difference and no Check; and of the key, once for a pool."""
    values = sum(eng.counts(r)[:3]) - 128 * key + link - 1
    listed, handed = smp.proof(values, 4)
    handed -= 110 * free
    each, call = samples.parts(r, r.k, False, listed + samples.ZED + samples.SALT + handed + 48 * node)
    call = call[0] + (r.t - 2) * handed, call[1] + hosted(r) * (48 * node - 110 * free + smp.sample("P", link - 1))
    one = listed + samples.ZED + samples.SALT + handed + 48 * (node + max(1, ceil(log2(r.k)))) + 2
    guest = sum(host.host_bytes(r)[1:]) - 110 * free + smp.sample("P", link - 1) + 48 * (node + max(1, ceil(log2(r.k)))) + 2 if hosted(r) else one
    answer = 640 * r.fmt.l, (r.t - 2) * one + guest + 22 * r.signers
    once = (smp.sample("P", 128) + 32 + 48 * node, smp.counters("P", 128) + 32) if key else (0, 0)
    score = 5.5 * r.k + 48, each[1]
    return (each[0] - score[0], 0), score, (call[0] - answer[0], call[1] - answer[1]), answer, (once[0] + (r.t - 1) * once[1], (r.t - 1 - hosted(r)) * sum(once))


@functools.cache
def stage(r, j, left, steps, way):
    """One stage with left groups, where a call has steps rounds. After a block whose chance to miss the format is way[0] or more, the next one starts way[1] rounds later.
    It gives the means of each step, of rounds of calls and of the chance of a call, and for each number of groups left the chance to end unsigned with and with no call."""
    f, done, turns, called, out = samples.classes(r, r.k, RULE)[2], np.zeros(steps), 0.0, 0.0, {}
    for seen, w in ahead.lists(r, r.k, j, 4).items():
        seen, at = seen[:left], [0]
        for c in seen[:-1]:
            at.append(at[-1] + (way[1] if 1 - f[c] >= way[0] else steps))
        alive = lambda t: math.prod(1 - f[c] for c, a in zip(seen, at) if a + steps <= t)
        for a in at[:len(seen)]:
            done += w * np.array([alive(a + t) for t in range(steps)])
        turns += w * sum(alive(t) for t in range(at[-1] + steps)) * bool(seen)
        called += w * bool(seen)
        key = left - len(seen), bool(seen)
        out[key] = out.get(key, 0) + w * alive(99)
    return done, turns, called, out


@functools.cache
def walk(r, j, stages, groups, steps, way):
    """A pool: the chance to reach each stage, and to reach it after a call; the means of steps and of rounds of calls; the chance of a call in each stage; a call in the pool; and the chance of no signature."""
    state, reach, after, done, turns, calls, none, dead = {groups: 1.0}, [], [0.0], np.zeros(steps), 0.0, [], 1.0, 0.0
    for _ in range(stages):
        new, late_, made_ = {}, 0.0, 0.0
        reach.append(sum(state.values()))
        for g, w in state.items():
            d, t, c, out = stage(r, j, min(g, j, 4), steps, way)
            done, turns, made_ = done + w * d, turns + w * t, made_ + w * c
            for (x, was), u in out.items():
                rest = g - min(g, j, 4) + x
                if rest:
                    new[rest], late_ = new.get(rest, 0) + w * u, late_ + w * u * was
                else:
                    dead += w * u
        state = new
        after.append(late_), calls.append(made_)
    return reach, after[:stages], done, turns, calls, 1 - (1 - samples.classes(r, r.k, RULE)[0]) ** (j * stages), dead + sum(state.values())


# short twins: window in tenths of a nat, level and chain; all other columns are those of the base
SHORT = {451: (28, 4080, 16), 461: (31, 3886, 16), 463: (32, 3812, 16), 471: (30, 3948, 16)}
short_twin = lambda no: ROWS[no]._replace(con=ROWS[no].con._replace(w=SHORT[no][0] / 10), level=SHORT[no][1], chain=SHORT[no][2])
Way = namedtuple("Way", "prog test early j stages groups calls at_once bound pools")


def first(r, w, f=Form()):
    """bound: 0 commits a stage when it is reached, 1 one stage ahead, 2 also reveals and scores it beside a call. at_once stages open at Multiply, and pools are made at once."""
    x = session(r, w.j * w.stages, w.groups, w.prog, w.test, w.early, f, w.j * (w.early == 2))
    if x is None:
        return None
    fixed, program, slots, count, prods, check, df, values, m, cap = x
    steps, rounds, j, link = 3 - (w.early > 0), w.prog[4], w.j, w.prog[3][1] if w.early == 2 else 1
    reach, after, done, turns, calls, called, miss = walk(r, j, w.stages, 99 if w.early == 2 else w.groups, steps, w.calls)
    ready = max(MULTIPLY[w.test] + rounds + 1, 5) + (not f.stock)
    more = max(3 - (w.bound > 0), (rounds + 2) / w.at_once if w.at_once < w.stages else 0)
    runs = 1 / (1 - miss)
    pools = w.pools + miss ** w.pools * runs
    used, opened = sum(reach), w.at_once + sum(reach[b - w.at_once + 1] for b in range(w.at_once, w.stages)) if w.at_once < w.stages else w.stages
    sent, scored = (1 + sum(reach[:-1]), used + sum(calls[:-1]) - sum(after)) if w.bound == 2 else (1 + sum(reach[:-1]), used) if w.bound else (used, used)
    time = ready * (1 + pools - w.pools) + more * (used * runs - 1 - (pools - w.pools)) + turns * runs - (w.bound == 2) * min(more, steps) * sum(after) * runs
    idle = (pools - runs) * min(w.at_once, w.stages)
    out = None
    for node in {(j * w.stages).bit_length() - 1, (j * w.stages).bit_length()} if f.nodes else (0,):
        for key in {False, f.key}:
            commit, score, prove, answer, once = signing(r, node, key, f.free, link)
            lists = costs.listed(r.signers, 48 * up(j * w.stages + key, 2 ** node))
            each = [prove, answer] if w.early == 2 else [(prove[0] + check[0], prove[1]), (answer[0], answer[1] + check[1])] if w.early else [(prove[0] + df, prove[1]), (check[0], df + 22 * r.signers), (answer[0], answer[1] - 22 * r.signers + check[1])]
            parts_ = [[pools * (fixed[i] + lists[i]) + (opened * runs + idle) * j * program, runs * j * (sent * commit[i] + scored * score[i]), runs * (sum(d * e[i] for d, e in zip(done, each)) + called * once[i] + (w.early == 2) * sum(calls) * check[i])] for i in (0, 1)]
            if out is None or sum(map(sum, parts_)) < sum(out["cost"]):
                out = dict(cost=[sum(p) for p in parts_], parts=parts_, node=node, key=key, waits=[fixed[i] + lists[i] + min(w.at_once, w.stages) * j * program + j * commit[i] for i in (0, 1)])
    return dict(out, rounds=time, way=w, ready=ready, path=ready + steps, pools=pools, miss=miss, attempts=runs * j * r.k * sent, scored=runs * j * r.k * scored, listed=pools * j * w.stages * r.k, proofs=done[0] * runs, calls=done[-1] * runs,
                slots=slots, samples=count, prods=prods, values=values, m=m, cap=cap, k=r.k)


TURN = (2, 0)


def search(r, f=Form(), names=("tree", "line", "plan", "short"), tests_=("tossed", "hashed", "lanes"), earlies=(0, 1, 2), bounds=(0,), ways=None, sides=(1,), plans_early=False, words=True, top=40, waits=False):
    """All ways whose means of rounds lie under top, less those that a way with fewer bytes and rounds beats. With waits, rounds count from Reveal of the first stage.
    With no stock each way is also priced with the nonces of the next pool collected ahead, as in the count of MN."""
    p, _, sign = samples.classes(r, r.k, RULE)
    most, front = max(3, ceil(5.5 / p)), []
    folds = [("pairs in a fold", 0, 0, (w, x), 1) for w in range(6, 17) for x in {min(r.k, y) for y in (4, 8)}]
    for prog, test, early in itertools.product(programs(r.chain, r.comb) + folds, tests_, earlies):
        if (early == 2) != (prog in folds) or early < 2 and (prog[0] not in names and ("plan" not in names or not prog[3]) or early and prog[0] in ("tree", "line") or early and prog[3] and not plans_early):
            continue
        found, steps = [], 3 - (early > 0)
        calls = ways or [TURN, (0, 0)] + [(t, d) for t in ((0,) if min(sign) > 0.93 else (0, 0.1, 0.2)) for d in range(1, steps)] + [(0.15, 0)] * int(min(sign) <= 0.93)
        for j, g in itertools.product(range(1, most + 1), range(1, 5)):
            for stages in [g] if early == 2 else range(1, max(2, min(17, ceil(9 / p / j) + 2))):
                if g > j * stages or session(r, j * stages, g, prog, test, early, f, j * (early == 2)) is None:
                    continue
                opens = {99} | ({1, 2} if words or early or prog[0] == "short" else {2} if j == 1 and prog[4] <= 4 else set())
                for c, a, b, n in itertools.product(calls if min(g, j) > 1 or early == 2 and j > 1 else [TURN], opens, bounds, sides):
                    if (a < stages or a == 99) and (stages > 1 or not b) and not (b and a == 1):
                        found.append(first(r, Way(prog, test, early, j, stages, g, c, a, b, n), f))
        if words and not f.stock:      # a repeated pool then waits for no round of nonces, and one more set of them leaves
            more = nonces(r, f)
            found += [dict(x, rounds=x["rounds"] - x["pools"] + x["way"].pools, cost=costs.add(x["cost"], more), parts=[[y[0] + z, *y[1:]] for y, z in zip(x["parts"], more)]) for x in found]
        front += pareto([dict(x, rounds=x["rounds"] - waits * (x["ready"] - 2)) for x in found if x["rounds"] <= top])
    return pareto(front)


def by_lot(r, x, runs=60000):
    """The rounds of a way with one pool at a time and no stage bound ahead, played by lot."""
    rng, (p, q, f), w, total = np.random.default_rng(3), samples.classes(r, r.k, RULE), x["way"], 0.0
    steps, more = 3 - (w.early > 0), max(3, (w.prog[4] + 2) / w.at_once if w.at_once < w.stages else 0)
    for _ in range(runs):
        done = False
        while not done:
            left = 99 if w.early == 2 else w.groups
            for st in range(w.stages):
                total += more if st else x["ready"]
                seen, at, end = np.sort(rng.choice(4, rng.binomial(w.j, p), p=q))[:min(left, 4)], 0, 0
                for c in seen:
                    end = at + steps
                    done = rng.random() < f[c]
                    if done:
                        break
                    at += w.calls[1] if 1 - f[c] >= w.calls[0] else steps
                total, left = total + end, left - len(seen)
                if done or not left:
                    break
    return total / runs


@functools.cache
def checked(r, blocks, prog, width, link, test, f):
    """A small pool whose coins are all checked ahead by the fold of CA, on a plan, the program of Y or the wires of SH in one bundle or more, where the read samples end at the last one that holds a value: bytes, and rounds until it is ready."""
    name, a, q, unit, rounds = prog
    if unit:
        v, (b, one, two, more) = wired.PLANS[name], wired.COMBS[64 if r.comb == 60 else r.comb]
        units = tuple(sorted((1 + v[0] + len(v[1]) + len(v[2]), b + one + two + len(more)), reverse=True))
    else:
        units = pools.programs(r.chain, r.comb, name == "short" and name)[0][4]
    if units[0] > width:
        return None
    c, s, links = blocks * r.k, r.signers, 4 * blocks * up(r.k, link)
    sizes = pools.layout(c, a + q, pools.rows_of(units, width), width)
    n = sum(sizes) + 5 * len(sizes) + up(c + links + 10 * width, 256)
    row = next((y for y in classes_of(f.links) if 256 * n <= y["slots"] and y["hashed"] == (test == "hashed")), None)
    if row is None:
        return None
    lg, bits, last, carries = ceil(log2(s)), 132 - row["t"], up(c + links, 256), sum(16 * x * (x + 1) + 5 * x / 8 for x in sizes)
    t, check, _ = tests(s, row, 1, test, f)
    return costs.add((64 + 16 * (r.n - 1) * f.links, 64 * s + 16 * (s - 1) * f.links), (32 * n * bits, 32 * (n * bits + last * lg + (n - last) * lg / s)), t, check, ahead.TOSS(s), costs.listed(s, 96),
                     (carries * (engine.bt(s) - 43), carries * lg / s), (5.5 * (c * (a + q + 1) + links + 10 * width + 1280 * len(sizes)),) * 2), MULTIPLY[test] + 1 + rounds + 3


def waiting(r, f=Form()):
    """A set that is named ahead and signs once, on such a pool with Key, slices, no eager attempt and its first stage committed: bytes, those ahead, and rounds after the message.
    A later stage takes a round for its Commit. A pool that repeats is made after the message, on nonces in stock, with Commit, Reveal and Score of its first stage beside its last rounds."""
    p, found = samples.classes(r, r.k, RULE)[0], []
    for prog, test, width, link, j, stages, way in itertools.product([x for x in programs(r.chain, r.comb) if x[3] or x[0] in ("line", "short")], ("tossed", "hashed"), range(4, 17), {min(r.k, 4)}, range(1, ceil(5.5 / p) + 1), range(1, 7), (TURN, (0, 1), (0.1, 1), (0, 0))):
        x = checked(r, j * stages, prog, width, link, test, f)
        if x:
            node = (j * stages).bit_length() - 1
            (commit, score, prove, answer, _), (reach, _, done, turns, _, _, miss) = signing(r, node, True, True, link), walk(r, j, stages, 99, 2, way)
            margin = sum(pools.proof(r, link)[2:]) - smp.proof(sum(eng.counts(r)[:3]) - 129 + link, 4)[1] + 110
            prove, answer = (prove[0] + (r.t - 1) * margin, prove[1]), (answer[0], answer[1] + (r.t - 1 - hosted(r)) * margin)
            fixed, runs = costs.add(x[0], pools.key_step(r), costs.listed(r.signers, 48 * up(j * stages, 2 ** node))), 1 / (1 - miss)
            found.append(dict(cost=[runs * (fixed[i] + sum(reach) * j * (commit[i] + score[i]) + done[0] * prove[i] + done[1] * answer[i]) for i in (0, 1)], waits=[fixed[i] + j * commit[i] for i in (0, 1)],
                              rounds=2 + x[1] * miss * runs + runs * (3 * (sum(reach) - 1) + turns), ready=x[1], what="%d x %d x %d, %s, %s, width %d" % (stages, j, r.k, prog[0], test, width)))
    return pareto(found)


def pareto(found):
    out = []
    for x in sorted(found, key=lambda x: (x["rounds"], sum(x["cost"]))):
        if not out or sum(x["cost"]) < sum(out[-1]["cost"]):
            out.append(x)
    return out


def drawn(found, most):
    """The fewest bytes both ways at this mean of rounds or under it, where the coordinator may draw one of two ways by lot. mix lists the ways with their chances."""
    out, hull = best(found, most), []
    out = out and dict(out, mix=[(1.0, out)])
    for x in pareto(found):
        slope = lambda a, b: (sum(b["cost"]) - sum(a["cost"])) / max(b["rounds"] - a["rounds"], 1e-12)
        while len(hull) > 1 and slope(hull[-2], hull[-1]) >= slope(hull[-1], x):
            hull.pop()
        hull.append(x)
    for a, b in zip(hull, hull[1:]):
        if a["rounds"] < most < b["rounds"]:
            w = (b["rounds"] - most) / (b["rounds"] - a["rounds"])
            out = dict(a, cost=[w * u + (1 - w) * v for u, v in zip(a["cost"], b["cost"])], rounds=most, mix=[(w, a), (1 - w, b)])
    return out


mean = lambda x, f: sum(w * np.array(f(y), float) for w, y in x["mix"])
about = lambda x: "none" if x is None else "%d x %d x %d, %d groups, %s, %s%s, calls %s, at once %d, bound %d, pools %d, node %d%s" % (
    x["way"].stages, x["way"].j, x["k"], x["way"].groups, x["way"].prog[0], x["way"].test, ("", ", early differences", ", width %d, link %d" % (x["way"].prog[3] or (0, 0))[:2])[x["way"].early], x["way"].calls, min(x["way"].at_once, x["way"].stages), x["way"].bound, x["way"].pools, x["node"], ", key" * x["key"])

if __name__ == "__main__":
    import time
    for no in map(int, sys.argv[1:]):
        t = time.time()
        z = search(ROWS[no])
        print(no, "; ".join(show(best(z, m)) for m in (7.5, 8, 9, 10, 12, 16, 22)), "%.0f s" % (time.time() - t))
        for m in (7.5, 8, 10, 12, 16, 22):
            print("   ", m, about(best(z, m)), flush=True)
