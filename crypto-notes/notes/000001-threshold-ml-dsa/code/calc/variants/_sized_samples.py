"""Signatures on the lasting engine key with commitments by one sample, on blocks side by side (proofs/glaze-sized-samples.md).
Stages, walks and rounds are those of _sized_lasting.py, and the bytes of samples those of lasting_samples_prices.py."""
import _lasting_samples as smp
from _lasting_samples_relation import counts
from _sized_lasting import *

ZED, SALT = ceil(59 * 25 / 8), 32


def fields(r, k, blocks, groups, tree):
    """Bytes of a session, of a block and of a call, and the slots, or None past the caps."""
    slots, opened, openings = late.shape("late", r.chain, r.comb, k, blocks, groups, tree)
    if slots > engine.COMMON["slots"] or groups > 64 or not late.served(r.chain, r.comb, tree):
        return None
    f = {a: (x, y) for a, x, y in engine.fields(r.signers, slots, opened, openings, "late 256", 10 * groups)}
    f["corrections"], f["early test"], f["lists"] = smp.upload(r.signers, groups, 5), smp.early(r.signers), costs.listed(r.signers, 48 * blocks + 96)
    listed, handed = smp.proof(sum(counts(r)[:3]), 4)
    (each, call), eps, check = parts(r, k, False, listed + ZED + SALT + handed), 5.5 * late.call_openings(r.chain, r.comb, tree), smp.check(r.signers, 5)
    return costs.add(*f.values()), each, (call[0] + (r.t - 2) * handed + eps + check[0], call[1] + eps + check[1]), slots


def levered(r, k, blocks, groups, tree, hashed, early=False):
    """The same with carries, crosses, classes and sums, and with hashed weights or one block ahead if asked, as lasting_samples_levers.py counts them."""
    import lasting_samples_levers as levers
    s, (slots, c, prods, opened, openings), (a, q, _, rounds) = r.signers, levers.layout(r._replace(k=k), blocks, groups, tree, True, 5), levers.coin(r.chain, r.comb, tree, True)
    row = next((y for y in levers.CLASSES if 256 * c <= y["slots"] and not y["hashed"]), None)
    if row is None or groups > 64 or q // 2 > a:
        return None
    n, bits, m, lg, whole, (p, share, sign) = 256 * c, 132 - row["t"], row["m"], ceil(log2(s)), 256 * up(blocks * (k + 4), 256), classes(r, k, RULE)
    paid = (1 + sum((1 - p * float(np.dot(share, sign))) ** j for j in range(blocks - 1))) / blocks if early and rounds <= 4 else 1
    test_, check = levers.tests(s, groups, 5, m, hashed)
    f = [(64, 64 * s), (n * bits / 8, (n * bits + whole * lg + (n - whole) * lg / s) / 8), (m * row["zbits"] / 8, m * (row["zbits"] + lg) / 8), (5.5 * openings * paid,) * 2, test_,
         ((2 - hashed) * (192 + 32 * (s - 1)), (2 - hashed) * (192 * s + 32 * (s - 1))), costs.listed(s, 48 * blocks + 96), (32 * prods * (engine.bt(s) - 43) + 5.5 * opened * paid, 5.5 * opened * paid + 32 * prods * lg / s)]
    listed, handed = smp.proof(sum(counts(r)[:3]), 4)
    (each, call), more = parts(r, k, False, listed + ZED + SALT + handed), 5.5 * 5 * (a + q) + check
    return costs.add(*f), each, (call[0] + (r.t - 2) * handed + more, call[1] + more), slots, 11 - hashed + rounds


def first(r, k, j, stages, groups, tree, ahead, again, lever=None):
    """A new set, as design() of _sized_lasting.py. lever is None, or whether weights are hashed and whether single blocks open one ahead."""
    x = fields(r, k, j * stages, groups, tree) if lever is None else levered(r, k, j * stages, groups, tree, lever[0], lever[1] and j == 1)
    if x is None:
        return None
    (pool_, each, call, slots), (start, more, rounds) = x[:4], late.first_rounds("late", r.chain, 6, 0, tree, False) if lever is None else (x[4], 3, 3)
    ready, (used, calls, miss) = start - rounds, walk(r, k, j, stages, groups, RULE)
    if again:
        pools, used, calls = ahead + miss ** ahead / (1 - miss), used / (1 - miss), calls / (1 - miss)
        time = ready * (1 + pools - ahead) + more * (used - 1 - (pools - ahead)) + rounds * calls
    else:
        pools, (used, calls, _) = ahead, walk(r, k, j, 60, 10 ** 6, RULE)
        time = ready + more * (used - 1) + rounds * calls
    return dict(cost=[pools * w + used * j * e + calls * c for w, e, c in zip(pool_, each, call)], rounds=time, miss=miss ** ahead, slots=slots, pools=pools, attempts=used * j * k,
                listed=pools * j * stages * k, blocks=pools * j * stages, calls=calls, k=k, j=j, stages=stages, groups=groups, tree=tree, ahead=ahead)


def firsts(r, again, k=None, js=range(1, 25), trees=(False, True), aheads=(1, 2, 3, 4, 5), lever=None):
    found = []
    for j, tree, g, ahead in itertools.product(js, trees, range(1, 7), aheads[:2] if again else aheads):
        for stages in range(1, 17):
            x = first(r, k or r.k, j, stages, g, tree, ahead, again, lever)
            if x is None:
                break
            if again or x["miss"] <= 0.01:
                found.append(x)
                if not again:
                    break
    return found


@functools.cache
def drained(r, k, j, stages, groups):
    """A session that serves message after message until its stages or groups are out: mean stages, calls and signatures."""
    state, used, calls, made = {groups: 1.0}, 0.0, 0.0, 0.0
    for _ in range(stages):
        new = {}
        for g, w in state.items():
            top = min(g, j)
            c, out = stage(r, k, j, top, RULE)
            used, calls, made = used + w, calls + w * c, made + w * (1 - sum(out.values()))
            spent = {top - x: u for x, u in out.items()}
            for n, u in signed_at(r, k, j, top).items():
                spent[n] = spent.get(n, 0) + u
            for n, u in spent.items():
                if g > n:
                    new[g - n] = new.get(g - n, 0) + w * u
        state = new
    return used, calls, made


@functools.cache
def signed_at(r, k, j, top):
    """The chance that a stage signs at its n-th call."""
    miss = [1.0] + [sum(stage(r, k, j, n, RULE)[1].values()) for n in range(1, top + 1)]
    return {n: miss[n - 1] - miss[n] for n in range(1, top + 1)}


def often(r, most, k=None, js=range(1, 9), lever=False):
    """A set that signs often, on full sessions made ahead: bytes, and rounds after the message. A stage counts two rounds and a call three. The Commit of a stage and the next session add none, so rounds hold with spare commitments ready."""
    found, k = [], k or r.k
    at = (lambda b, g: levered(r, k, b, g, False, 1)) if lever else (lambda b, g: fields(r, k, b, g, False))
    for j, g in itertools.product(js, (1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64)):
        fit = [s for s in (2 ** e * a for e in range(8) for a in (1, 1.25, 1.5, 1.75)) if s == int(s) and at(j * int(s), g)]
        for s in map(int, fit[-6:]):
            (pool_, each, call, slots), (used, calls, made) = at(j * s, g)[:4], drained(r, k, j, s, g)
            found.append(dict(cost=[(w + used * j * e + calls * c) / made for w, e, c in zip(pool_, each, call)], rounds=(2 * used + 3 * calls) / made, made=made, j=j, stages=s, groups=g, k=k, slots=slots, pool=pool_))
    return best(found, most)
