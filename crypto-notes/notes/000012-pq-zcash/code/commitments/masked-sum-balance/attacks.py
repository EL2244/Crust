"""Honest runs, and each attack with each rule switched off in turn."""

import random
from collections import Counter
from itertools import product

from model import *

# fmt: off
RULES = [
    "challenge hashed", "mask bound", "outputs bound", "range", "count", "nonempty", "exact only alone", "nonzero",
    "own sum", "once", "lock", "lock has digest", "lock has index", "pads bound", "list length", "terms counted",
    "ledger data", "assets", "sign", "lengths", "value proved", "distinct", "shape", "code enabled", "all pads",
    "list bound", "entries opened",
]
# fmt: on
salt = lambda: random.randbytes(32)
amount = lambda: random.randrange(1 << 20, 1 << 46)


def payment(m, assets=1):
    """Notes for m parts that balance with a fee of 1."""
    parts = [[note(amount(), random.randrange(assets)), note(-amount(), random.randrange(assets))] for _ in range(m)]
    rest = net(sum(parts, []) + [note(-1)])
    parts[-1] += [note(-b, a) for a, b in rest.items()]
    return parts


def honest(code, m):
    w = World()
    parties = session(w, code, payment(m, CODES[code].assets))
    body = Body(code, {FEE_ASSET: 1}, [p.start() for p in parties], "memo")
    return w.accepts(assemble(body, unlock([p.respond(body) for p in parties])))


def honest_pads(form, m):
    """Returns the largest number of hash calls that a part's relation makes for its pads."""
    w = World()
    parties = session(w, "pads", payment(m))
    entries = {k: v for p in parties for k, v in p.pad_hashes().items()}
    roots, zs, proofs, data = zip(*[p.respond_with_pads(form, entries) for p in parties])
    counts = [len(p.notes) for p in parties]
    assert w.accepts_pads(form, roots[0], {FEE_ASSET: 1}, counts, zs[:-1], data, proofs)
    most = 0
    for i in range(m):
        calls.clear()
        w.pad_part((m, i, form, roots[0], counts[i], zs[i], data[i]), w.witnesses[proofs[i]])
        most = max(most, calls["pair"] + calls["list"])
    return most


# ---- attacks on balance. A win is an accepted transaction whose values do not sum to p.


def build(w, code, openings, public=None):
    return Body(code, public or {}, [(w.descriptor(code, o), len(o.notes)) for o in openings], salt())


def submit(w, body, openings, **extra):
    tx = assemble(body, [w.answer(body, i, o, extra.get("gamma")) for i, o in enumerate(openings)])
    return w.accepts(tx, **extra) and w.imbalance(body.public, tx.proofs)


def mint(w, code, notes, **extra):
    """One part with a zero mask."""
    o = Opening(salt(), CODES[code].mask_sum([]), notes)
    return submit(w, build(w, code, [o]), [o], **extra)


def chosen_challenge(w):
    return mint(w, "vector", [note(-5)], gamma=(0, 0))


def late_mask(w):
    c, o = CODES["vector"], Opening(salt(), ((0, 0),), [note(-5)])
    body = build(w, "vector", [o])
    late = c.neg(c.phi(c.challenge(w.digest(body)), net(o.notes)))
    return submit(w, body, [o._replace(mask=(late,))])


def late_output(w):
    c, o = CODES["reciprocal"], Opening(salt(), ((0,),), [note(-5), note(-1)])
    body = build(w, "reciprocal", [o._replace(mask=((7,),))])
    gamma = c.challenge(w.digest(body))
    x = c.add((7,), c.phi(gamma, {FEE_ASSET: -5}))[0]
    assets = {b: (gamma[0] - b * pow(x, -1, c.modulus)) % c.modulus for b in range(1, 400)}
    usable = [b for b in assets if assets[b] < c.assets]
    late_output.fractions.append(len(usable) / len(assets))
    last = note(-usable[0], assets[usable[0]])
    return submit(w, body, [Opening(o.salt, ((7,),), [o.notes[0], last])])


late_output.fractions = []


def wide_amount(w):
    return mint(w, "vector", [note(-CODES["vector"].modulus)])


def negative_amount(w):
    return mint(w, "vector", [note(0)._replace(amount=-CODES["vector"].modulus)])


def other_sign(w):
    return mint(w, "vector", [note(-1)._replace(sign=-CODES["vector"].modulus)])


def wide_balance(w):
    o = Opening(salt(), ((0, 0),), [note(0)])
    return submit(w, build(w, "vector", [o], {FEE_ASSET: -CODES["vector"].modulus}), [o])


def other_asset(w):
    return mint(w, "vector", [note(5, 1), note(-5)])


def other_public_asset(w):
    o = Opening(salt(), ((0, 0),), [note(-5)])
    return submit(w, build(w, "vector", [o], {1: -5}), [o])


def wrapping_notes():
    whole, rest = divmod(CODES["vector"].modulus, V_MAX)
    return [note(-V_MAX) for _ in range(whole)] + [note(-rest)]


def many_terms(w):
    return mint(w, "vector", wrapping_notes())


def uncounted_terms(w):
    o = Opening(salt(), ((0, 0),), wrapping_notes())
    return submit(w, Body("vector", {}, [(w.descriptor("vector", o), 1)], salt()), [o])


def weak_code(w):
    return any(lucky_challenge(w) for _ in range(2000))


def claim(w, code, z, notes, data=None):
    """One part that claims the masked value z, and the ledger data if given."""
    o = Opening(salt(), () if code == EXACT else ((0, 0),), notes)
    body, data = build(w, code, [o]), data or tachygrams(notes)
    y = w.digest(body)
    gamma = None if code == EXACT else CODES[code].challenge(y)
    return w.accepts(Transaction(body, [], [data], [w.prove(w.part, (code, y, gamma, *body.parts[0], z, data), o)]))


def false_value(w):
    return claim(w, "vector", (0, 0), [note(-5)])


def false_exact_value(w):
    return claim(w, EXACT, [], [note(-5)])


def other_data(w):
    """The notes balance, but the ledger is shown another output."""
    return claim(w, "vector", (0, 0), [note(5), note(-5)], tachygrams([note(5), note(-9)]))


def twin_parts(w):
    """One spend counts twice, where the ledger does not compare the parts' nullifiers."""
    o = Opening(salt(), ((0, 0),), [note(5)])
    body = build(w, "vector", [o, o], {FEE_ASSET: 10})
    return w.accepts(assemble(body, [w.answer(body, i, o) for i in range(2)]))


def two_outputs(w):
    openings = [Opening(salt(), ((0, 0),), [note(-5)]) for _ in range(2)]
    body = build(w, "vector", openings)
    return body, *zip(*[w.answer(body, i, o) for i, o in enumerate(openings)])


def extra_value(w):
    """Every part's masked value is sent, so that no proof meets the value that validators compute."""
    body, zs, proofs, data = two_outputs(w)
    return w.accepts(Transaction(body, zs, data, proofs))


def missing_proof(w):
    body, zs, proofs, data = two_outputs(w)
    return w.accepts(Transaction(body, zs[:1], data, proofs[:1]))


def no_parts(w):
    return w.accepts(Transaction(Body("vector", {FEE_ASSET: 5}, [], ""), [], [], []))


def exact_twice(w):
    openings = [Opening(salt(), (), [note(-5)]) for _ in range(2)]
    body = build(w, EXACT, openings, {FEE_ASSET: -5})
    data = [tachygrams(o.notes) for o in openings]
    proofs = [
        w.prove(w.part, (EXACT, w.digest(body), None, *part, [(FEE_ASSET, -5)], t), o)
        for part, t, o in zip(body.parts, data, openings)
    ]
    return w.accepts(Transaction(body, [], data, proofs)) and w.imbalance(body.public, proofs)


def zero_masks(w):
    openings = [Opening(salt(), ((0,),), [note(-5)]) for _ in range(2)]
    return submit(w, build(w, "power", openings), openings)


def one_sum(w):
    """Item 4. The first transaction's error is the second one's mask, negated."""
    c, first = CODES["vector"], Opening(salt(), ((0, 0),), [note(-5)])
    body = build(w, "vector", [first])
    x = w.answer(body, 0, first)[0]
    second = Opening(salt(), (c.neg(x),), [note(0)])
    other = build(w, "vector", [second])
    return w.accepts(assemble(other, [w.answer(other, 0, second)]), error=c.neg(x)) and submit(
        w, body, [first], error=x
    )


def cheat_with_pads(w, notes, shift):
    parties = session(w, "pads", notes)
    entries, pads = parties[0].pad_hashes(), parties[1].pad_openings()
    r = (int.from_bytes(pads[0][1], "little") + shift) % 2**64
    answers = [
        parties[0].respond_with_pads("chain", entries),
        pad_answer(w, 2, 1, "chain", entries, notes[1], {0: (pads[0][0], r.to_bytes(8, "little"))}),
    ]
    roots, zs, proofs, data = zip(*answers)
    return w.accepts_pads("chain", roots[0], {}, [1, len(notes[1])], zs[:1], data, proofs) and w.imbalance(
        {}, proofs, lambda witness: witness[0]
    )


def other_pad(w):
    return cheat_with_pads(w, [[note(7)], [note(-8)]], -1)


def wide_amount_with_pads(w):
    return cheat_with_pads(w, [[note(7)], [note(-7), note(-(2**64))]], 0)


def close_pads(w, form, values, entries, pads, rests=None, zs=None, sent=-1):
    """Parts of one note each, with the given pads, other digests and masked values."""
    m, notes = len(values), [[note(v)] for v in values]
    full = dict(entries) if form == "chain" else {}
    root = pad_root(m, form, entries, full)
    signed = lambda i: sum(int.from_bytes(r, "little") * (1 if j > i else -1) for j, (_, r) in pads[i].items())
    zs = zs or [(values[i] + signed(i)) % 2**64 for i in range(m)]
    data = [tachygrams(x) for x in notes]
    proofs = [
        w.prove(
            w.pad_part, (m, i, form, root, 1, zs[i], data[i]), (notes[i], pads[i], {**full, **(rests or {}).get(i, {})})
        )
        for i in range(m)
    ]
    return w.accepts_pads(form, root, {}, [1] * m, zs[:sent], data, proofs) and w.imbalance(
        {}, proofs, lambda witness: witness[0]
    )


def pads_of(m, values={}):
    """Openings of all pairs, with pads of zero unless given, as digests and as each part holds them."""
    opened = {(i, j): (salt(), values.get((i, j), 0).to_bytes(8, "little")) for i in range(m) for j in range(i + 1, m)}
    return (
        {p: H("pair", *o) for p, o in opened.items()},
        [{j: opened[pair(i, j)] for j in range(m) if j != i} for i in range(m)],
    )


def split_pad(w):
    """One byte of the pad is read as part of the salt."""
    entries, pads = pads_of(2, {(0, 1): 5})
    s, r = pads[1][0]
    pads[1][0] = s + r[:1], r[1:]
    return close_pads(w, "chain", [-5, 0], entries, pads)


def shifted_list(w):
    """Part 3 reads the list with an empty entry and a long one, and so opens (0, 2) in the place of (0, 3)."""
    entries, pads = pads_of(4, {(0, 3): 5})
    pads[3][0] = pads[2][0]
    e = entries
    return close_pads(
        w, "chain", [-5, 0, 0, 0], e, pads, {3: {(0, 1): b"", (0, 2): e[0, 1], (1, 2): e[0, 3] + e[1, 2]}}
    )


def shifted_tree(w):
    """The same, in the node of rows 0, 1 and columns 2, 3."""
    entries, pads = pads_of(4, {(0, 3): 5})
    pads[3][0] = pads[2][0]
    e = entries
    return close_pads(w, "tree", [-5, 0, 0, 0], e, pads, {3: {(0, 2, 1): b"", (1, 2, 1): e[0, 3] + e[1, 2]}})


def dropped_pad(w):
    entries, pads = pads_of(3, {(0, 1): 5})
    del pads[1][0]
    return close_pads(w, "chain", [-5, 0, 0], entries, pads)


def false_value_with_pads(w):
    return close_pads(w, "chain", [-5, 0], *pads_of(2), zs=[0, 0])


def extra_value_with_pads(w):
    return close_pads(w, "chain", [-5, 0], *pads_of(2), sent=2)


def close_star(w, values, views, root=None):
    """The star form. views gives the list and the openings that each part uses."""
    notes, root = [[note(v)] for v in values], root or H("list", *views[0][0])
    data = [tachygrams(x) for x in notes]
    proofs = [
        w.prove(w.star_part, (len(values), i, root, 0, 1, data[i]), (notes[i], *views[i])) for i in range(len(values))
    ]
    return w.accepts_star(root, {}, [1] * len(values), data, proofs), w.imbalance({}, proofs, lambda x: x[0])


def star(*values):
    openings = [(salt(), v) for v in values]
    return [H("pair", *o) for o in openings], openings


def honest_star(m):
    values = [amount() for _ in range(m - 1)]
    entries, openings = star(*values)
    accepted, error = close_star(
        World(), [-sum(values)] + values, [(entries, openings)] + [(entries, [o]) for o in openings]
    )
    return accepted and not error


def extra_entry(w):
    """An entry that no part opens pays for an output."""
    return all(close_star(w, [-12, 7], [star(7, 5)] * 2))


def shifted_star(w):
    """Part 2 opens the entry of part 1, and no part opens the next."""
    (a, b, c), o = star(7, 12, 1)
    return all(
        close_star(w, [-20, 7, 7, 1], [([a, b, c], o), ([a, b, c], o), ([b"", a, b + c], o), ([a, b, c], o[2:])])
    )


def other_list(w):
    return all(close_star(w, [-12, 7], [star(12), star(7)]))


def entry_not_opened(w):
    return all(close_star(w, [-12, 7], [star(12)] * 2))


def entry_misread(w):
    entries, openings = star(7)
    return all(close_star(w, [-12, 7], [(entries, [(openings[0][0], 12)]), (entries, openings)]))


def false_star_sum(w):
    return all(close_star(w, [-12, 7], [star(7)] * 2))


# ---- attacks on hiding. Parties 0 and 1 are honest, and Carol, party 2, wins by finding v_0.


class Carol:
    def __init__(self, w, code):
        self.w, self.c, self.code = w, CODES[code], code
        self.parties = session(w, code, payment(3))
        self.entries = [p.start() for p in self.parties]
        self.total = 1 - net(self.parties[2].notes)[FEE_ASSET]
        self.replies = []

    def ask(self, i, draft):
        """Show party i a draft. Returns the challenge in the first coordinate."""
        body = Body(self.code, {FEE_ASSET: 1}, self.entries, draft)
        self.replies.append((i, self.w.digest(body), self.parties[i].respond(body)))
        return self.c.challenge(self.replies[-1][1])[0]

    def opened(self):
        """The first coordinate of every answer, less Carol's pad. She tries every share sent."""
        me, out = self.parties[2], []
        sent = [s for _, _, (_, shares) in self.replies for s in (shares or {}).values()]
        for i, y, (answer, shares) in self.replies:
            if shares is not None:
                mine = lock_share(self.w, me.keys[i], me.sid, i, y)
                answer = next(filter(None, (decrypt(xor(mine, s), answer) for s in sent)), None)
                require(answer)
            pad = self.c.lam(self.c.challenge(y), self.c.pad(me.keys[i], me.sid))
            out.append((answer[0][0] - pad[0]) % self.c.modulus)
        return out

    def wins(self, numerator, denominator):
        q = self.c.modulus
        v = net(self.parties[0].notes)[FEE_ASSET]
        return numerator * pow(denominator, -1, q) % q == v % q


def one_mask_twice(w, stateful=()):
    """Item 1. Both honest parties are shown both drafts, so that the lock opens."""
    carol = Carol(w, "vector")
    for i in stateful:
        carol.parties[i].keeps_state = True
    g = [carol.ask(0, "a"), carol.ask(1, "a"), carol.ask(0, "b")]
    try:
        carol.ask(1, "b")
    except Refused:
        pass
    z = carol.opened()
    return carol.wins(z[0] - z[2], g[0] - g[2])


def different_challenges(w, code="vector"):
    """Item 2."""
    carol = Carol(w, code)
    g = [carol.ask(0, "a") ** carol.c.masks, carol.ask(1, "b") ** carol.c.masks]
    return carol.wins(sum(carol.opened()) - g[1] * carol.total, g[0] - g[1])


def two_masks_twice(w, stateful=()):
    """Item 3. The second divided difference of a quadratic is its leading coefficient."""
    carol = Carol(w, "vector, two masks")
    for i in stateful:
        carol.parties[i].keeps_state = True
    x = [carol.ask(0, "a"), carol.ask(0, "b"), carol.ask(1, "c")]
    z = carol.opened()
    z[2] = carol.total * x[2] ** 2 - z[2]
    return carol.wins(
        (z[2] - z[1]) * (x[1] - x[0]) - (z[1] - z[0]) * (x[2] - x[1]), (x[2] - x[1]) * (x[1] - x[0]) * (x[2] - x[0])
    )


def one_pad_twice(w):
    """A second value under the same pads shows the difference of the two values."""
    parties = session(w, "pads", payment(3))
    entries = {k: v for p in parties for k, v in p.pad_hashes().items()}
    first = parties[0].respond_with_pads("chain", entries)[1]
    v = net(parties[0].notes)[FEE_ASSET]
    parties[0].notes = [note(3)]
    return (first - parties[0].respond_with_pads("chain", entries)[1] + 3 - v) % 2**64 == 0


ATTACKS = {
    chosen_challenge: ["challenge hashed"],
    late_mask: ["mask bound"],
    late_output: ["outputs bound"],
    wide_amount: ["range"],
    many_terms: ["count"],
    no_parts: ["nonempty"],
    exact_twice: ["exact only alone"],
    zero_masks: ["nonzero"],
    one_sum: ["own sum"],
    one_mask_twice: ["once"],
    different_challenges: ["lock", "lock has digest", "lock has index"],
    two_masks_twice: ["once"],
    other_pad: ["pads bound"],
    wide_amount_with_pads: ["range"],
    extra_entry: ["list length"],
    one_pad_twice: ["once"],
    negative_amount: ["range"],
    other_sign: ["sign"],
    wide_balance: ["range"],
    other_asset: ["assets"],
    other_public_asset: ["assets"],
    uncounted_terms: ["terms counted"],
    weak_code: ["code enabled"],
    false_value: ["value proved"],
    false_exact_value: ["value proved"],
    other_data: ["ledger data"],
    twin_parts: ["distinct"],
    extra_value: ["shape"],
    missing_proof: ["shape"],
    split_pad: ["lengths"],
    shifted_list: ["lengths"],
    shifted_tree: ["lengths"],
    dropped_pad: ["all pads"],
    false_value_with_pads: ["value proved"],
    extra_value_with_pads: ["shape"],
    shifted_star: ["lengths"],
    other_list: ["list bound"],
    entry_not_opened: ["entries opened"],
    entry_misread: ["entries opened"],
    false_star_sum: ["value proved"],
}
SLOW = many_terms, uncounted_terms, weak_code


def wins(attack, *off, runs=5, **options):
    def run():
        try:
            return bool(attack(World(*off), **options))
        except Refused:
            return False

    return sum(run() for _ in range(runs))


# ---- limits that remain with every rule on


def exposed_keys(code):
    """Item 6."""
    w, c = World(), CODES[code]
    parties = session(w, code, payment(3))
    body = Body(code, {FEE_ASSET: 1}, [p.start() for p in parties], "")
    tx = assemble(body, unlock([p.respond(body) for p in parties]))
    gamma = c.challenge(w.digest(body))
    mask = c.mask_sum([(1, c.pad(k, parties[0].sid)) for k in parties[0].keys.values()])
    return c.add(tx.zs[0], c.neg(c.lam(gamma, mask))) == c.phi(gamma, net(parties[0].notes))


def no_blame(code, seed):
    """Item 7. Party 0 or party 1 cheats, and all messages are the same."""

    def run(cheater):
        random.seed(seed)
        w, c = World(), CODES[code]
        parties = session(w, code, payment(3))
        shift = (c.element(salt() * 8),) + (c.zero(),) * (c.masks - 1)
        pads = [{j: c.pad(k, p.sid) for j, k in p.keys.items()} for p in parties]
        if cheater == 1:
            pads[0][1] = pads[1][0] = c.mask_sum([(1, pads[0][1]), (1, shift)])
        entries = [p.start(pads[p.i], shift if p.i == cheater else None) for p in parties]
        body = Body(code, {FEE_ASSET: 1}, entries, "")
        replies = [p.respond(body) for p in parties]
        assert not w.accepts(assemble(body, unlock(replies)))
        return body, replies

    return run(0) == run(1)


def best_fraction(group, challenges, values, encode):
    """The largest fraction of challenges that one imbalance and one mask pass."""
    return max(max(Counter(encode(g, d, u) for g in challenges).values()) for d in values for u in group) / len(
        challenges
    )


def small_codes():
    """Item 5 and Lemma 1: 1/|K| <= best fraction <= the error, over all masks and imbalances."""
    q, assets, challenges = 17, range(4), range(8, 17)
    inv = lambda x: pow(x, -1, q)
    pairs = [
        (a, b, x, y)
        for a, b in product(assets, repeat=2)
        if a < b
        for x, y in product(range(-3, 4), repeat=2)
        if x or y
    ]
    reciprocal = lambda g, d, u: (g * u + d[2] * inv(g - d[0]) + d[3] * inv(g - d[1])) % q
    yield "ring, k = 6, b = 3", 64, 2**-4, best_fraction([0], range(64), range(1, 8), lambda g, d, u: g * d % 64)
    yield "vector, 17, l = 1", q, 1 / q, best_fraction([0], range(q), range(1, q), lambda g, d, u: g * d % q)
    yield "vector, two masks", q, 2 / q, best_fraction(
        range(q), range(q), range(1, q), lambda g, d, u: (g * u + g * g * d) % q
    )
    yield "reciprocal, N = 2", q, 2 / 9, best_fraction([0], challenges, pairs, reciprocal)
    yield "reciprocal, two masks", q, 3 / 9, best_fraction(range(q), challenges, pairs, reciprocal)
    yield "power, L = 6", q - 1, 6 / 9, best_fraction(
        [0], challenges, pairs, lambda g, d, u: pow(g - d[0], d[2], q) * pow(g - d[1], d[3], q) % q
    )


def lucky_challenge(w):
    o = Opening(salt(), ((40,),), [note(-5)])
    return submit(w, build(w, "toy", [o]), [o])


def held(results):
    results = list(results)
    assert all(results)
    return results


if __name__ == "__main__":
    random.seed(1)
    print("honest runs, m = 2, 3, 4, 16")
    for code in list(CODES)[:-1]:
        print(f"  {code:24}", *held(honest(code, m) for m in (2, 3, 4, 16)))
    print("committed pads: honest runs, and a part's hash calls for its pads")
    sizes = list(range(2, 18)) + [32]
    print("  m    ", *[f"{m:4}" for m in sizes])
    for form in ("chain", "tree"):
        print(f"  {form:5}", *[f"{honest_pads(form, m):4}" for m in sizes])
    print("star form: honest runs, m = 2, 3, 4, 16", *held(honest_star(m) for m in (2, 3, 4, 16)))

    print(
        "attacks: wins with every rule on, in 5 runs (1 for the three slow ones),"
        " and the rules whose absence lets them win"
    )
    for attack, rules in ATTACKS.items():
        runs = 1 if attack in SLOW else 5
        found = {rule: wins(attack, rule, runs=runs) for rule in RULES}
        assert all(found[rule] == runs * (rule in rules) for rule in RULES)
        print(f"  {attack.__name__:24}{wins(attack, runs=runs)}   {', '.join(rules)}")
    print("  each wins every run without one of its rules, and no run without any other rule")
    print(
        "different challenges against two masks, without the lock:",
        wins(different_challenges, "lock", code="vector, two masks"),
        "of 5",
    )
    print(
        "only party 0 forgets: one mask with the lock",
        wins(one_mask_twice, "once", stateful=[1]),
        "of 5, two masks",
        wins(two_masks_twice, "once", stateful=[1]),
        "of 5",
    )
    mean = sum(late_output.fractions) / len(late_output.fractions)
    print(f"late output: fraction of amounts whose asset lies in A, {mean:.2f}")

    print("limits, with every rule on")
    print("  exposed keys remove the mask:", *held(exposed_keys(c) for c in list(CODES)[:-1]))
    print("  the two cheaters' runs are identical:", *held(no_blame(c, 2) for c in list(CODES)[:-1]))
    print("  small codes: 1/|K|, best fraction of challenges, error of Lemma 1")
    for name, size, error, best in small_codes():
        assert 1 / size <= best <= error
        print(f"    {name:24}{1 / size:.3f} {best:.3f} {error:.3f}")
    random.seed(3)
    print(
        "  modulo 101, a fixed imbalance passes in", wins(lucky_challenge, "code enabled", runs=20200), "of 20200 tries"
    )
