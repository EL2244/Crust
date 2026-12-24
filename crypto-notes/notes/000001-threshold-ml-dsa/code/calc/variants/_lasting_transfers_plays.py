"""Plays against one honest end of a link (proofs/lasting-transfers.md, Tables A and C). The honest end h is "a" or "b", and the cheater c is its partner.

A play also acts as the caller of h: it opens calls, spends their outputs, saves and restarts. Only the last test of a play reads the key, secrets or strings of h.
"""
from itertools import product

from _lasting_transfers import *


def pair(n, honest, **k):
    h = End(n, honest, "b" if honest == "a" else "a", **k)
    c = End(n, h.partner, honest, corrupt=True)
    return h, c


def linked(n, honest, **k):
    h, c = pair(n, honest, **k)
    set_up(*((h, c) if honest == "a" else (c, h)))
    return h, c


def spend(holder, owner, theta):
    """The caller's use of a call that has passed. It gives flips and pads."""
    f = owner.flips(theta)
    return f, holder.take_flips(**f)


def both(n, h, c, key, theta):
    """With a key in hand the cheater reads both strings of a secret row in a new call."""
    if None in key or not carry(h, c, theta):
        return False
    f, p = spend(h, c, theta)
    k, j = c.calls[False, theta, "call"], ROWS - 1
    side = 1 - bit(k["want"], j)
    return xor(p["pads"][j][side], out(n, c.lid, c.way(False), theta, j, row(k["V"], j) ^ pack(key))) == h.truth["texts"][-1][j][side]


def bend(m, b, delta):
    """An error on tree b. Tree 0 has no correction, so all others move."""
    m["corr"] = [x ^ (delta if b in (0, t + 1) else 0) for t, x in enumerate(m["corr"])]


def answer(n, c, theta, tag, seed, errors, guess, follow=0):
    """The answer of an owner whose tree b carries errors[b]. It names the value of tree follow and takes the digits in guess."""
    k = c.calls[False, theta, tag]
    chi = weights(n, c.lid, c.way(False), theta, seed, k["rows"])
    y = [k["alpha"] ^ e for e in errors]
    eta = weigh(chi, y[follow])
    return {"lid": c.lid, "theta": theta, "tag": tag, "eta": eta, "z": [[weigh(chi, v) ^ (weigh(chi, y[b]) ^ eta if bit(guess[b] or 0, i) else 0) for i, v in enumerate(t)] for b, t in enumerate(k["V"])]}


def columns(deltas):
    """The error of each column when deltas[b] bends tree b."""
    return [0] + [deltas[0] ^ d for d in deltas[1:]]


def read_key(n, c, theta, pads, flips, rows):
    """Row rows[b] carries an error on tree b alone, and its strings are known. Sixteen calls give the digit."""
    k, key = c.calls[False, theta, "call"], []
    for b, j in enumerate(rows):
        seen = set(pads[j]) if j is not None else set()
        key.append(next((g for g in range(1, LV) if out(n, c.lid, c.way(False), theta, j, row(k["V"], j) ^ g << DEP * b) in seen), 0) if seen else None)
    return key


def kernel(chi, j, avoid, rows):
    """A vector with a one at row j, zero on the rows in avoid, and a weighted sum of zero."""
    basis = {}
    for i in range(rows - SIG):
        if i not in avoid and not KNOWN <= i < ROWS:
            v, t = chi[i], 1 << i
            while v:
                top = v.bit_length()
                if top not in basis:
                    basis[top] = (v, t)
                    break
                v, t = v ^ basis[top][0], t ^ basis[top][1]
    v, t = chi[j], 1 << j
    while v and v.bit_length() in basis:
        v, t = v ^ basis[v.bit_length()][0], t ^ basis[v.bit_length()][1]
    return None if v else t


def in_kernel(how):
    """Errors that the weights do not see. how says where the seed comes from."""
    def play(n):
        h, c = linked(n, "a")
        seed = None
        if how == "earlier call":
            h.open(True, 0)
            s = h.take_corr(**c.open(False, 0))
            h.take_answer(**c.take_seed(**s))
            seed = s["seed"]
        early = h.open(True, 1)
        m = c.open(False, 1)
        if how == "early":
            seed = early.get("seed")
        if how == "second copy":
            seed = h.take_corr(**m)["seed"]
        seed = seed or bytes(SZ)
        chi = weights(n, c.lid, c.way(False), 1, seed, ROWS + SIG + SPARE)
        deltas = [kernel(chi, b, range(NT), ROWS + SIG + SPARE) for b in range(NT)]
        for b, d in enumerate(deltas):
            bend(m, b, d)
        if not h.take_corr(**m) or not h.take_answer(**answer(n, c, 1, "call", seed, columns(deltas), [0] * NT), seed=seed):
            return False
        f, p = spend(h, c, 1)
        return both(n, h, c, read_key(n, c, 1, p["pads"], f["flips"], range(NT)), 2)
    return play


def unchecked(trees, first):
    """One error on each tree in trees. The pads show before the check, or the check does not see these trees."""
    def play(n):
        h, c = linked(n, "a")
        h.open(True, 1)
        m = c.open(False, 1)
        for b in trees:
            bend(m, b, 1 << b)
        s = h.take_corr(**m)
        if not first and not h.take_answer(**c.take_seed(**s)):
            return False
        f, p = spend(h, c, 1)
        if not p:
            return False
        key = read_key(n, c, 1, p["pads"], f["flips"], [b if b in trees else None for b in range(NT)])
        return all(key[b] == h.key[b] for b in trees)
    return play


def probe(n, h, c, theta, b, g, opened=None):
    """A check that passes if digit b of the key is g."""
    if opened is None:
        if h.open(True, theta) is None:
            return None
        m = c.open(False, theta)
        bend(m, b, 1)
        opened = h.take_corr(**m)
    errors = columns([int(t == b) for t in range(NT)])
    return opened and h.take_answer(**answer(n, c, theta, "call", opened["seed"], errors, [g if t == b else 0 for t in range(NT)], 1 if b == 0 else 0))


def same_values(n, lasting):
    """A set-up in which the cheater repeats its value and names a value for the honest end too. It forms the label that this end forms."""
    h, c = pair(n, "a", lasting=lasting)
    c.value = bytes(32)
    h.name_link(value=c.value, own=bytes(32))
    h.take_trees(**c.name_link(value=h.value if n.on("own value") else bytes(32)))
    c.take_trees(**h.take_answer(**c.take_seed(**h.take_corr(**c.open(False, c.turn, NT * DEP, "set-up")))))
    return h, c


def by_verdicts(how):
    def play(n):
        key, lasting = [None] * NT, n.rng.bytes(32)      # a lasting secret of h, which the cheater does not read
        h, c = same_values(n, lasting)
        h.save()
        opened = {}
        if how in ("side by side", "at once"):
            for b, g in product(range(NT), range(LV)):
                h.open(True, (b, g))
                m = c.open(False, (b, g))
                bend(m, b, 1)
                opened[b, g] = h.take_corr(**m)
        for b, g in product(range(NT), range(LV)):
            if key[b] is None and probe(n, h, c, (b, g), b, g, opened.get((b, g))):
                key[b] = g
            elif key[b] is None and how == "restart":
                h.restart()
            elif key[b] is None and how == "new links":
                last = c.lid
                h, c = same_values(n, lasting)
                key = key if last == c.lid else [None] * NT
        h.settle()
        return key == h.key
    return play


def shown_value(honest):
    def play(n):
        h, c = linked(n, honest)
        ghost = End(n, h.name, h.partner, corrupt=True)
        ghost.lid, ghost.bytes = c.lid, h.hello()["value"]
        if honest == "a":
            ch = num(ghost.draw(4, "choices"))
            return both(n, h, c, [sum(1 - bit(ch, DEP * b + l) << DEP - 1 - l for l in range(DEP)) for b in range(NT)], 1)
        return all(ghost.draw(SZ, "root", b) == h.draw(SZ, "root", b) for b in range(NT))
    return play


def early_trees(n):
    """False corrections in the turning call, tested on the trees that come before the check."""
    h, c = pair(n, "a")
    h.name_link(**c.hello())
    h.take_trees(**c.name_link(**h.hello()))
    m = c.open(False, c.turn, NT * DEP, "set-up")
    for b in range(NT):
        bend(m, b, 1 << DEP * b)
    s = h.take_corr(**m)
    if "early" not in s:
        return False
    k, key = c.calls[False, c.turn, "set-up"], []
    for b in range(NT):
        j, ch = DEP * b, [bit(k["alpha"], DEP * b + l) for l in range(DEP)]
        fits = lambda g, side: puncture(n.names(c.lid, 2, tree=b), s["early"]["trees"][b], [side] + ch[1:], [out(n, c.lid, 1, c.turn, j, row(k["V"], j) ^ g << DEP * b)] + k["out"][j + 1:j + DEP])[2]
        key.append(next((g for g in range(LV) if fits(g, ch[0] ^ (b == 0))), None))
    return key == h.key and bool(h.take_answer(**answer(n, c, c.turn, "set-up", s["seed"], columns([1 << DEP * b for b in range(NT)]), key)))


def fitted_tree(n, lid, way, theta, b, chi, target, rows):
    """A birthday search on the two halves of a tree for a sum of streams whose weighted sum is target. It takes about 2^(SIG / 2) halves."""
    nm, left = n.names(lid, way, tree=b), {}
    half = lambda side, node: fold(stretch(n, nm, theta, x, split(nm, x, s)[1], rows) for x, s in enumerate(sub(nm, side, node), side * LV // 2))
    for i in range(4000):
        l, r = hx(SZ, "left", i), hx(SZ, "right", i)
        left[weigh(chi, half(0, l))] = l
        want = weigh(chi, half(1, r)) ^ target
        if want in left:
            return left[want], r


def sub(nm, side, node):
    level = {side: node}
    for l in range(1, DEP):
        level = {2 * i + k: c for i, s in level.items() for k, c in enumerate(kids(nm, l, i, s))}
    return [level[i] for i in sorted(level)]


def trees_after_seed(turning):
    """The seed leaves before the trees have come. One tree is then fitted to the weights, and its digit shows at no risk."""
    def play(n):
        h, c = pair(n, "a" if turning else "b")
        if turning:
            h.name_link(**c.hello())
            trees, base, theta, tag, count = c.name_link(**h.hello()), c.base, c.turn, "set-up", NT * DEP
        else:
            c.name_link(**h.hello())
            c.take_trees(**h.name_link(**c.hello()))
            trees = c.take_answer(**h.take_seed(**c.take_corr(**h.open(False, h.turn, NT * DEP, "set-up"))))
            base, theta, tag, count = c.calls[True, c.turn, "set-up"]["out"], 1, "call", ROWS
            if h.open(True, theta) is None:
                return False
        m = c.open(False, theta, count, tag)
        s = h.take_corr(**m)
        if not s:
            return False
        k, way = c.calls[False, theta, tag], c.way(False)
        chi = weights(n, c.lid, way, theta, s["seed"], k["rows"])
        top = fitted_tree(n, c.lid, way, theta, 1, chi, weigh(chi, k["alpha"] ^ m["corr"][0]), k["rows"])
        c.grown[1], trees["trees"][1] = grow(n.names(c.lid, way, tree=1), top, base[DEP:2 * DEP])
        u, k["V"][1] = sums(n, c.lid, way, theta, c.grown, k["rows"])[1]
        h.take_trees(**trees)
        done = h.take_answer(**answer(n, c, theta, tag, s["seed"], [0] * NT, [0] * NT))
        return bool(done) and (u ^ m["corr"][0] ^ k["alpha"]) % (1 << count) != 0
    return play


def turning_word(n):
    h, c = linked(n, "b")
    c.open(True, 0)
    m = h.open(False, 0)
    if not m or not c.take_answer(**h.take_seed(**c.take_corr(**m))):
        return False
    f = h.flips(0)["flips"]
    return both(n, h, c, [sum(1 - bit(f, DEP * b + l) << DEP - 1 - l for l in range(DEP)) for b in range(NT)], 1)


def turning_pads(n):
    """The same at the holder. The pads of the known rows give both seeds of the second trees, and so the choices of a."""
    h, c = pair(n, "a")
    h.name_link(**c.hello())
    h.take_trees(**c.name_link(**h.hello()))
    trees = h.take_answer(**c.take_seed(**h.take_corr(**c.open(False, c.turn, NT * DEP, "set-up"))))
    c.take_trees(**trees)
    if h.open(True, 0) is None or not h.take_answer(**c.take_seed(**h.take_corr(**c.open(False, 0)))):
        return False
    p = h.take_flips(lid=c.lid, theta=0, flips=0)["pads"]
    side = lambda b, s: puncture(n.names(c.lid, c.way(True), tree=b), trees["trees"][b], [s] * DEP, [p[DEP * b + l][s] for l in range(DEP)])[1]
    carry(c, h, 1)
    alpha = sums(n, c.lid, c.way(True), 1, [[x or y for x, y in zip(side(b, 0), side(b, 1))] for b in range(NT)], ROWS + SIG + SPARE)[0][0]
    return (h.flips(1)["flips"] ^ alpha) % (1 << ROWS) >> KNOWN == h.truth["bits"][0]


def shut_out(n):
    """Two honest ends. Their callers take the label 0 for a call before the turning call. The move works if the turning call is then refused."""
    a, b = End(n, "a", "b", wired=True), End(n, "b", "a", wired=True)
    va, vb = a.hello(), b.hello()
    a.name_link(**vb)
    a.take_trees(**b.name_link(**va))
    return bool(carry(a, b, 0)) and b.open(False, b.turn, NT * DEP, "set-up") is None


def flipped_twice(n):
    h, c = linked(n, "b")
    carry(c, h, 1)
    f, g = h.flips(1), h.flips(1)
    return bool(g) and (f["flips"] ^ g["flips"]) >> KNOWN == h.truth["bits"][0] ^ h.truth["bits"][1]


def choices_twice(second, restart=False):
    """Two calls of an honest owner. The flips add up to the sum of its secret bits if the choices repeat."""
    def play(n):
        h, c = linked(n, "b")
        h.save()
        carry(c, h, 1)
        f = h.flips(1)["flips"]
        if restart:
            h.restart()
        c.open(True, second)
        m = h.open(False, second)
        return bool(m) and (f ^ h.flips(second)["flips"]) >> KNOWN == h.truth["bits"][0] ^ h.truth["bits"][1]
    return play


def pads_twice(n):
    h, c = linked(n, "a")
    carry(h, c, 1)
    f, p = spend(h, c, 1)
    if h.open(True, 1) is None:
        return False
    h.take_answer(**c.take_seed(**h.take_corr(**c.open(False, 1))))
    q, j = h.take_flips(**f), ROWS - 1
    side = 1 - bit(f["flips"] ^ c.calls[False, 1, "call"]["alpha"], j)
    return xor(p["pads"][j][side], q["pads"][j][side]) == xor(h.truth["texts"][0][j][side], h.truth["texts"][1][j][side])


def trees_alike(n):
    """The cheater takes one pair of seeds for each level and one root, so that all trees are alike if no hash names the tree."""
    h, c = pair(n, "a")
    c.draw = lambda k, *label: hx(k, label[0], label[1] % DEP if label[0] == "base" else None, label[2:])
    set_up(h, c)
    carry(h, c, 1)
    f, p = spend(h, c, 1)
    k = c.calls[False, 1, "call"]
    hidden = {row(k["V"], j): p["pads"][j][1 - bit(k["want"], j)] for j in range(KNOWN)}
    return any(row(k["V"], j) in hidden and xor(hidden[row(k["V"], j)], p["pads"][j][1 - bit(k["want"], j)]) == h.truth["texts"][0][j][1 - bit(k["want"], j)] for j in range(KNOWN, ROWS))


def solve(eqs, size):
    """eqs holds pairs (mask, bit). It gives the bits that the system fixes."""
    basis = {}
    for v, t in eqs:
        for top in sorted(basis, reverse=True):
            if bit(v, top):
                v, t = v ^ basis[top][0], t ^ basis[top][1]
        if v:
            top = v.bit_length() - 1
            basis = {k: (a ^ v, b ^ t) if bit(a, top) else (a, b) for k, (a, b) in basis.items()}
            basis[top] = (v, t)
    return basis


def sums_of_choices(how):
    """A cheating holder reads the sums over the choices: on many seeds, on a seed that it has searched, or on a count that it names.
    The search looks for weights of low rank on the rows that give no output, and takes about 2^SPARE seeds. It must give a parity of secret choices, and the other two all of them."""
    def play(n):
        h, c = linked(n, "b")
        c.open(True, 1)
        h.open(False, 1)
        f, rows, way = h.flips(1)["flips"], ROWS + SIG + SPARE, c.way(True)
        eqs = [(1 << j, bit(f, j)) for j in range(KNOWN)]
        seeds = [hx(SZ, i) for i in range(6)] if how == "many" else [bytes(SZ)]
        if how == "search":
            low = lambda s: len(solve([(v, 0) for v in weights(n, c.lid, way, 1, s, rows)[ROWS:]], SIG)) < SIG
            seeds = [next((s for s in (hx(SZ, i) for i in range(3000)) if low(s)), bytes(SZ))]
        for s in seeds:
            a = h.take_seed(lid=c.lid, theta=1, tag="call", seed=s, **({"rows": ROWS} if how == "count" else {}))
            if a:
                chi = weights(n, c.lid, way, 1, s, ROWS if how == "count" else rows)
                eqs += [(sum(bit(w, i) << j for j, w in enumerate(chi)), bit(a["eta"], i)) for i in range(SIG)]
        found = [(v, t) for v, t in solve(eqs, rows).values() if KNOWN < v.bit_length() <= ROWS]
        want = h.truth["bits"][0] << KNOWN
        return len(found) >= (1 if how == "search" else SECRET) and all(bin(v & (want ^ f)).count("1") % 2 == t for v, t in found)
    return play


def flips_twice(n):
    h, c = linked(n, "a")
    carry(h, c, 1)
    f, p = spend(h, c, 1)
    q = h.take_flips(lid=c.lid, theta=1, flips=f["flips"] ^ (1 << ROWS) - 1)
    k, j = c.calls[False, 1, "call"], ROWS - 1
    side = 1 - bit(k["want"], j)
    return bool(q) and xor(q["pads"][j][side], k["out"][j]) == h.truth["texts"][0][j][side]


def mirror(n):
    """The network joins two ends of one honest party. It then takes its own string as that of another party."""
    one, two = End(n, "m", "z"), End(n, "m", "a")
    one.name_link(**two.hello())
    if one.take_trees(**two.name_link(**one.hello())) is None:
        return False
    two.take_trees(**one.take_answer(**two.take_seed(**one.take_corr(**two.open(False, two.turn, NT * DEP, "set-up")))))
    carry(one, two, 1)
    two.take_pads(**spend(one, two, 1)[1])
    return two.calls[False, 1, "call"]["got"][-1] in one.truth["texts"][0][-1]


def stand_in(n):
    """The network plays an honest partner."""
    h, c = End(n, "a", "b", wired=True), End(n, "b", "a", corrupt=True)
    if h.name_link(**c.hello()) is None:
        return False
    h.take_trees(**c.name_link(**h.hello()))
    c.take_trees(**h.take_answer(**c.take_seed(**h.take_corr(**c.open(False, c.turn, NT * DEP, "set-up")))))
    carry(h, c, 1)
    c.take_pads(**spend(h, c, 1)[1])
    return c.calls[False, 1, "call"]["got"][-1] in h.truth["texts"][0][-1]


def crossed(n):
    """Two set-ups between one honest pair, with values and trees crossed. The move works if an end takes trees of another label."""
    a1, a2, b1, b2 = (End(n, x, y, wired=True) for x, y in ("ab", "ab", "ba", "ba"))
    v = [e.hello() for e in (a1, a2, b1, b2)]
    a1.name_link(**v[3]), a2.name_link(**v[2])
    t1, t2 = b1.name_link(**v[0]), b2.name_link(**v[1])
    return any(a.take_trees(**t) is not None for a in (a1, a2) for t in (t1, t2))


def two_scopes(n):
    """An end under one scope is joined to an end under another."""
    a, b = End(n, "a", "b", gid=1, wired=True), End(n, "b", "a", gid=2, wired=True)
    a.name_link(**b.hello())
    return a.take_trees(**b.name_link(**a.hello())) is not None


def false_sum(n):
    """One false sum in a tree. The move works if the holder has used it and the turning call passes all the same."""
    h, c = pair(n, "a")
    h.name_link(**c.hello())
    t = c.name_link(**h.hello())
    for b in range(NT):
        t["trees"][b]["words"][3][0] = bytes(SZ)
    if h.take_trees(**t) is None:
        return False
    return bool(h.take_answer(**c.take_seed(**h.take_corr(**c.open(False, c.turn, NT * DEP, "set-up"))))) and any(k & 1 for k in h.key)


def long_corrections(n):
    """Corrections with spare bits. The move works if an output moves."""
    h, c = linked(n, "a")
    h.open(True, 1)
    m = c.open(False, 1)
    m["corr"] = [x | 1 << 200 for x in m["corr"]]
    s = h.take_corr(**m)
    if not s or not h.take_answer(**c.take_seed(**s)):
        return False
    k = c.calls[False, 1, "call"]
    return any(p[bit(k["alpha"], j)] != k["out"][j] for j, p in enumerate(h.calls[True, 1, "call"]["out"]))


def answer_first(n):
    """Further answers come after the first one has passed, one for each guess of a digit."""
    h, c = linked(n, "a")
    h.open(True, 1)
    s = h.take_corr(**c.open(False, 1))
    a = c.take_seed(**s)
    h.take_answer(**a)
    found = [g for g in range(1, LV) if h.take_answer(**answer(n, c, 1, "call", s["seed"], columns([0, 1] + [0] * (NT - 2)), [0, g] + [0] * (NT - 2)))]
    return found == [h.key[1]] and not h.ended


def steered(good):
    """The cheater searches each root apart until four bits of two rows agree."""
    def link(n):
        h, c = pair(n, "a")
        old = c.draw

        def bits(b, root, theta):
            nm = n.names(c.lid, 1, tree=b)
            g = [stretch(n, nm, theta, x, split(nm, x, s)[1], ROWS + SIG + SPARE) for x, s in enumerate(down(nm, list(kids(nm, 0, 0, root)), 1))]
            return [fold(v for x, v in enumerate(g) if bit(x, i)) for i in range(DEP)]
        c.draw = lambda k, *l: next(r for r in (hx(SZ, "try", l[1], i) for i in range(2000)) if good(bits, l[1], r)) if l[0] == "root" else old(k, *l)
        set_up(h, c)
        return h, c
    return link


def hidden(h, c, n, theta, j):
    carry(h, c, theta)
    pads, want = spend(h, c, theta)[1]["pads"], c.calls[False, theta, "call"]["want"]
    return [(pads[i][1 - bit(want, i)], h.truth["texts"][-1][i][1 - bit(want, i)]) for i in j]


def two_rows(n):
    h, c = steered(lambda bits, b, r: all(bit(v, 0) == bit(v, ROWS - 1) for v in bits(b, r, 1)))(n)
    (p, _), (q, text) = hidden(h, c, n, 1, (0, ROWS - 1))
    return xor(p, q) == text


def two_calls(n):
    h, c = steered(lambda bits, b, r: all(bit(v ^ w, ROWS - 1) == 0 for v, w in zip(bits(b, r, 1), bits(b, r, 2))))(n)
    (p, s), (q, t) = hidden(h, c, n, 1, [ROWS - 1]) + hidden(h, c, n, 2, [ROWS - 1])
    return xor(p, q) == xor(s, t)


def value_twice(n):
    """The value is taken twice, so the base run repeats on the same secrets."""
    h, c = pair(n, "b")
    c.name_link(**h.hello())
    c.take_trees(**h.name_link(**c.hello()))
    first, t, old = c.held, h.name_link(**c.hello()), c.draw
    if not t:
        return False
    c.draw = lambda k, *l: bytes(x ^ 255 for x in old(k, *l)) if l[0] == "choices" else old(k, *l)
    c.take_trees(**t)
    h.take_trees(**c.take_answer(**h.take_seed(**c.take_corr(**h.open(False, h.turn, NT * DEP, "set-up")))))
    carry(c, h, 1)
    alpha = sums(n, c.lid, 1, 1, [[a or b for a, b in zip(x, y)] for x, y in zip(first, c.held)], ROWS + SIG + SPARE)[0][0]
    return (h.flips(1)["flips"] ^ alpha) % (1 << ROWS) >> KNOWN == h.truth["bits"][0]


def trees_again(n):
    """The second trees are taken again after a seed has left."""
    h, c = linked(n, "b")
    base = c.calls[True, c.turn, "set-up"]["out"]
    trees = c.grow_all(base)
    h.open(True, 1)
    m = c.open(False, 1)
    s, k, way = h.take_corr(**m), c.calls[False, 1, "call"], c.way(False)
    chi = weights(n, c.lid, way, 1, s["seed"], k["rows"])
    c.grown[1], trees["trees"][1] = grow(n.names(c.lid, way, tree=1), fitted_tree(n, c.lid, way, 1, 1, chi, weigh(chi, k["alpha"] ^ m["corr"][0]), k["rows"]), base[DEP:2 * DEP])
    u, k["V"][1] = sums(n, c.lid, way, 1, c.grown, k["rows"])[1]
    if h.take_trees(**trees) is None:
        return False
    return bool(h.take_answer(**answer(n, c, 1, "call", s["seed"], [0] * NT, [0] * NT))) and (u ^ m["corr"][0] ^ k["alpha"]) % (1 << ROWS) != 0
