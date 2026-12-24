"""Shorter coins, tests and proofs on the lasting key (section 6 of proofs/glaze-menu.md): the count of bytes and rounds.

An Eng says which changes a task may name: free places with summed differences, the wired program, the key's places once for a pool, one node for several blocks,
words that open several blocks (with the nonces of the next session sent ahead), and hashed projections (from Y). firsts_e(r, again, eng) and often_e(r, most, eng) stand for firsts() and often() with
lever=(1, True), on any Sized or Menu row. use(eng) puts them in the place of those of _glaze_menu.py, so that fit() and cells_of() read them.
"""
import lasting_samples_levers as levers
import _menu_engine_program as wired
import _sized_samples as samples
from _sized_samples import *

Eng = namedtuple("Eng", "free wired key node words hashed", defaults=(True,) * 6)
NONE, ALL = Eng(*(False,) * 6), Eng()
values = lambda n: sum(k >= 0 for k in wired.SUMS[n]["count"])


@functools.cache
def programs(chain, points, eng):
    """Each program as name, sources, masks, the shape of a wired one, and rounds. For each number of rounds the wired plan with the fewest masks is kept."""
    out = [(name, a, q, None, rounds) for name in ("tree", "line") if points in (64, 128) for a, q, _, rounds in [levers.coin(chain, points, name == "tree", True)] if q // 2 <= a]
    if eng.wired and chain in wired.SUMS:
        for rounds in (3, 4, 5):
            fit = [(wired.shape(x, points), x) for x, v in wired.PLANS.items() if v[3] == rounds and v[5] >= values(chain)]
            out += [(x, chain + wired.COMBS[points][0], y[0], y[2:], rounds) for y, x in sorted(fit)[:1]]
    return out


@functools.lru_cache(200000)
def session(r, k, blocks, groups, prog, eng, node, paid=1.0, key=False, hashed=False):
    """Bytes of a session, of a block, of a call and of the first call of a pool, the slots and the rounds of the program."""
    name, a, q, unit, rounds = prog
    s, c, lg = r.signers, blocks * k, ceil(log2(r.signers))
    if unit:
        lane, bands = a + q + 1, up(2 * c, 256)
        slots = c * (a + q + 1) + 4 * blocks + groups * 5 * (lane + 1)
        count = max(up(slots, 256), unit[1] * bands)
        prods, opened, openings = count + unit[2] * bands, c * (a + unit[0]), c * (q + 1 - unit[0]) + groups * 5
    else:
        lane, (slots, count, prods, opened, openings) = a + q, levers.layout(r._replace(k=k), blocks, groups, name == "tree", True, 5)
    row = next((y for y in levers.CLASSES if 256 * count <= y["slots"] and y["hashed"] == hashed), None)
    if row is None or groups > 64:
        return None
    n, bits, m, whole, o = 256 * count, 132 - row["t"], row["m"], 256 * up(blocks * (k + 4), 256), s - 1
    if eng.free:
        places, summed = m + 2 + 10 * groups, 16.5 * (m + 10 * groups)
        pair = smp.counters("Q", places) + 32
        tests = (2 * places + summed + o * pair + 82.5 + o * 96, o * (2 * places + pair) + summed + o * 178.5)
        check = (82.5 + o * 96, o * 178.5)
    else:
        tests, check = levers.tests(s, groups, 5, m, 1)
        check = check, check
    nodes = up(blocks + key, 2 ** node)
    f = [(64, 64 * s), (n * bits / 8, (n * bits + whole * lg + (n - whole) * lg / s) / 8), (m * row["zbits"] / 8, m * (row["zbits"] + lg) / 8), (5.5 * openings * paid,) * 2, tests,
         (192 + 32 * o, 192 * s + 32 * o), costs.listed(s, 48 * nodes + 96), (32 * prods * (engine.bt(s) - 43) + 5.5 * opened * paid, 5.5 * opened * paid + 32 * prods * lg / s)]
    values = sum(counts(r)[:3]) - 128 * key
    listed, handed = smp.proof(values, 4)
    handed -= 20 * 5.5 * eng.free
    once = (smp.sample("P", 128) + 32 + 48 * node, smp.counters("P", 128) + 32) if key else (0, 0)
    (each, call), more = samples.parts(r, k, False, listed + ZED + SALT + handed + 48 * node), 5.5 * 5 * lane
    extra = r.opt.more[2] if hasattr(r, "opt") else (0, 0)
    guest = hasattr(r, "leaves")  # one prover is then the host, whose path climbs to the node, whose masks may be free, and which has no leaf of the key
    return (costs.add(*f, extra), each, (call[0] + (r.t - 2) * handed + more + check[0], call[1] + more + check[1] + guest * (48 * node - 20 * 5.5 * eng.free)),
            (once[0] + (r.t - 1) * once[1], (r.t - 1 - guest) * sum(once)), slots, rounds, prods / count)


def first_e(r, k, j, stages, groups, prog, eng, node, at_once, ahead, again, key, hashed):
    """A new set. at_once stages open after Multiply, and each further one on a word when an earlier stage has not signed."""
    alive = lambda b: walk(r, k, j, b + 1, groups, RULE)[0] - walk(r, k, j, b, groups, RULE)[0] if b else 1.0  # the chance that stage b + 1 is reached
    paid = 1.0 if at_once >= stages else (at_once + sum(alive(b - at_once + 1) for b in range(at_once, stages))) / stages
    x = session(r, k, j * stages, groups, prog, eng, node, paid, key, hashed)
    if x is None:
        return None
    pool_, each, call, once, slots, rounds, ratio = x
    ready, more = 7 - hashed + rounds, 3 if at_once >= stages else max(3, (rounds + 2) / at_once)
    used, calls, miss = walk(r, k, j, stages, groups, RULE)
    called = 1 - (1 - samples.classes(r, k, RULE)[0]) ** (j * stages)
    if again:
        pools, used, calls = ahead + miss ** ahead / (1 - miss), used / (1 - miss), calls / (1 - miss)
        time, firsts_ = ready * (1 + pools - ahead) + more * (used - 1 - (pools - ahead)) + 3 * calls, called / (1 - miss)
    else:
        pools, (used, calls, _), firsts_ = ahead, walk(r, k, j, 60, 10 ** 6, RULE), min(ahead, 1 + (calls > 1) * miss)
        time = ready + more * (used - 1) + 3 * calls
    return dict(cost=[pools * w + used * j * e + calls * c + firsts_ * z for w, e, c, z in zip(pool_, each, call, once)], rounds=time, miss=miss ** ahead, slots=slots, pools=pools,
                attempts=used * j * k, listed=pools * j * stages * k, calls=calls, k=k, j=j, stages=stages, groups=groups, program=prog[0], masks=prog[2], R=rounds, node=node, at_once=at_once, ahead=ahead,
                key=key, hashed=hashed, ratio=ratio, parts=[[n * y for y in z] for n, z in ((pools, pool_), (used * j, each), (calls, call), (firsts_, once))])


def firsts_e(r, again, eng=ALL, k=None, js=range(1, 13), aheads=(1, 2), **_):
    found = []
    for prog, j, g, ahead, hashed in itertools.product(programs(r.chain, r.comb, eng), js, range(1, 4 if again else 5), aheads, {False, eng.hashed}):
        for stages in range(1, 17):
            ways = {99} | ({1, 2} if eng.words else {2} if j == 1 and prog[4] <= 4 else set())
            nodes = {0, (j * stages).bit_length() - 1, (j * stages).bit_length()} if eng.node else (0,)
            xs = [best([y for y in (first_e(r, k or r.k, j, stages, g, prog, eng, e, a, ahead, again, key, hashed) for e in nodes for key in {False, eng.key}) if y]) for a in ways if a == 99 or a < stages]
            xs = [x for x in xs if x]
            if not xs:
                break
            if again or xs[0]["miss"] <= 0.01:
                found += xs
                if again and eng.words:  # the nonces of the next session leave beside a round of this one
                    found += [dict(x, rounds=x["rounds"] - x["pools"] + ahead, cost=[x["cost"][0] + 64, x["cost"][1] + 64 * r.signers]) for x in xs]
                if not again:
                    break
    return found


def often_e(r, most, eng=ALL, k=None, js=range(1, 6), **_):
    found, k = [], k or r.k
    for prog, j, g in itertools.product(programs(r.chain, r.comb, eng), js, (1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64)):
        fit = [s for s in (2 ** e * a for e in range(8) for a in (1, 1.25, 1.5, 1.75)) if s == int(s) and session(r, k, j * int(s), g, prog, eng, 0)]
        for s, e in itertools.product(map(int, fit[-6:]), range(5) if eng.node else (0,)):
            (pool_, each, call, once, slots, _, ratio), (used, calls, made) = session(r, k, j * s, g, prog, eng, e, key=eng.key), drained(r, k, j, s, g)
            found.append(dict(cost=[(w + z + used * j * a + calls * c) / made for w, a, c, z in zip(pool_, each, call, once)], rounds=(2 * used + 3 * calls) / made, made=made,
                              j=j, stages=s, groups=g, k=k, slots=slots, pool=pool_, program=prog[0], masks=prog[2], node=e, ratio=ratio))
    return best(found, most)


def use(eng=ALL):
    import _glaze_menu as menu
    menu.firsts = lambda r, again, js=range(1, 13), aheads=(1, 2), **k: firsts_e(r, again, eng, js=js, aheads=aheads)
    menu.often = lambda r, most, js=range(1, 6), **k: often_e(r, most, eng, js=js)
    menu.both.cache_clear()
