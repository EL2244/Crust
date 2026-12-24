"""Plays of plain_forms_inputs.py against short masks, masks at helpers and twins."""
from itertools import product

from _plain_forms_band import *

TWINS = dict(masks="signers", N=5, joint="twins", kappa=2, anchors=[(1, 2), (3, 4)], blind=5)
BIT, TRIT = (0, "2", 0, 2, NW + 8), (0, "2", 0, 3, NW + 8)


def same_masks(**kw):
    """A nonce serves two attempts under equal masks, and the two low parts give s2. Signer 3 cheats, and the other dither follows modulo 16."""
    def play(net):
        g, seen = Group(net, "short", masks="signers", I=1, I2=1, **kw), {}
        g.p[3].numbers = lambda x: seen.update(x) or x
        for _ in range(6):
            got, carry = [], {}
            for _ in range(2):
                for att in g.batch([carry]) or ():
                    mine = seen[("copy", 0, "2"), 3]
                    g.short(att, g.approve())
                    at = g.seen[att]
                    low = (at["low"][0] + 16 * at["D"]) % Q
                    got.append(((low - mine - (low + at["w1"] - mine) % 16) % Q, at["c"]))
                    carry = {k: x for k, x in g.free(att).items() if k[0] == "xi"}
                if not carry:
                    break
            if len(got) == 2 and np.array_equal(centre(divide((got[0][0] - got[1][0]) * inv(-16 % Q) % Q, got[0][1] - got[1][1])), g.key.s2):
                return True
        return False
    return play


def low_part(how):
    """All masks of an attempt are known, so the low part of a refused attempt shows."""
    def play(net):
        g, got = Group(net, "short", bad=(1,) if how == "few" else (2,), masks="helpers" if how == "few" else "helpers first", I=1, W2=9, I2=1), {}
        p, (c,) = g.prof, net.bad
        for _ in range(3):
            for att in g.batch(({},) * 2, lambda s, x: got.update(g.p[c].work["mine"]) or x) or ():
                told = [got[att[1]]] + ([g.p[1].release(att=att, psi=0)] if how == "asked" else [])
                g.short(att, g.approve())
                at, t = g.seen[att], net.atts[att]
                if all(told) and g.stock(att) is None:
                    v = (at["low"][0] + 16 * at["D"]) % Q + at["w1"] - 8 * G - sum(x["u2"] for x in told)
                    if np.array_equal((G * at["w1"] + v * I16 - sum(x["m2"] for x in told) + p["c2"]) % Q, (times_a(g.key.A, t["y"] % Q) - times_c(at["c"], g.key.s2)) % Q):
                        return True
        return False
    return play


def early_bits(net):
    """The bits of the honest helper open with the nonce. Signer 2 cheats."""
    g = Group(net, "short", bad=(2,), W=9, I=1)
    for _ in range(300):
        for att in g.batch(({},) * 4) or ():
            mine = dict(g.p[2].atts[att])
            g.short(att, g.approve())
            at = g.seen[att]
            if at.get("early", {}).get(3):
                z = g.response(at, {2: dict(term=8 * mine["m"] + mine["u"], bits=at["early"][2]), 3: dict(term=0, bits=at["early"][3])})
                if g.beyond(att, z, mine["m"] + at["helped"]):
                    return True
    return False


def moved(net):
    """The request names other holders for a carried nonce. A new holder draws its own dither, so the response is long on most places."""
    g = Group(net, "short")
    for _ in range(12):
        att = g.batch()[0]
        g.short(att, g.approve())
        for att in g.free(att) and g.batch([g.free(att)], owners=[1, 3]) or ():
            z = g.short(att, g.approve())
            if g.foreign(att, z) and far(z):
                return True
    return False


def ones(g):
    """The cheater enters ones for all bits of v in the low mask, and moves its term by as much."""
    c = min(g.net.bad)

    def on(stage, x):
        if stage == "lists":
            for a, mine in g.p[c].work["mine"].items():
                v, mask = mine["parts2"]
                x[a, "2", c], mine["m2"] = mask ^ 1, mine["m2"] - v + sum(g.p[c].weights("2")[:len(mask)])
        return x
    return on


def second_copy(g):
    """The cheater enters other dithers for the tie than for the adders."""
    c = min(g.net.bad)

    def numbers(x):
        for name in [k for k in x if k[0][:1] + k[0][2:] == ("copy", "2")]:
            x[name] = g.p[c].work["mine"][name[0][1]]["u2"] = (x[name] + 1) % 16
        return x
    g.p[c].numbers = numbers


def shifted(g):
    """The cheating leader enters the bits of another cell for each wide mask."""
    g.p[1].numbers = lambda x: {k: v ^ 1 << 22 if k[0][2] in ("eta", "eta2") else v for k, v in x.items()}


def replies(stage, radix, change):
    """False replies to squares, kept squares or cubes in the low mask."""
    return at_stage(stage, lambda x, g: {d: change(v) % Q if d[1] == "2" and d[3] == radix else v for d, v in x.items()})


def first_place(value): return lambda v: np.where(np.arange(len(v)) == 0, value(v), v)


def offset(g, c, target, late):
    """Dealer c adds 1 to the single form of the first slot of one twin. late: it computes the weight of this twin ahead, and takes it off the single form of its dealing for the blind."""
    def twist(d, use, values):
        if (d, use) == (target, "pi"):
            values[0, 0] += 1
        if d == "blind" and late:
            values[0] -= draw(g.p[c].work["rid"], ("form", target, "pi"), (DEG, 1, target[4] // 2))[:, 0, 0]
        return values % Q
    g.p[c].twist = twist


def uneven(how):
    """The cheater deals a twin for a trit of the low mask whose forms differ."""
    return lies(24, 1, kind="short", opts=lambda g: offset(g, 5, TRIT, how == "late"), **TWINS)


def known_offset(how):
    """The single form of a twin is off by 1. The coordinator guesses the root of the square and replies for the single form, so a batch that passes shows the residue.
    late: the blind cancels the error. list: the cheater takes the error out of its own list, which is among the first f + 1 that give the value."""
    def play(net):
        c = 1 if how == "list" else 5
        g, got = Group(net, "short", bad=(c,), **(TWINS | dict(W2=9, I2=2))), {}

        def on(stage, x):
            if stage == "form" and how == "list":
                x[1]["points"][:, 1] = (x[1]["points"][:, 1] - g.p[1].alpha(BIT, "pi", BIT[4] // 2)[:, 0, 0] * inv(weight(1, (1, 2)))) % Q
                x[1]["macs"] = g.p[1].list_macs({1: x[1]["points"]}, True)
            if stage == "squares" and BIT in x:
                got["pi"] = (square_roots(x[BIT][:1]) + 1) % Q
                x[BIT][:1] = got["pi"] ** 2 % Q
            return x
        offset(g, c, BIT, how == "late")
        for _ in range(8):
            for att in g.batch(on=on) or ():
                return np.array_equal(got["pi"], net.value(net.runs[att[0]], (BIT, "pi"))[0][:1])
        return False
    return play


def true_zero(g):
    """A plant: the residue for the first bit of the low mask is 0 at one place, which has chance 1/q. Nobody lies."""
    for x in g.p.values():
        def source(label, n, sets, binary=False, inner=x.source):
            point, value = inner(label, n, sets, binary)
            if label[1:] == ("pi",) and label[0][1:4] == ("2", 0, 2):
                point[0] = 0
            return point, value
        x.source = source


def move(x):
    """The coordinator moves one packed point of honest party 4."""
    x[5][4][BIT, "pi"][0, 0] = (x[5][4][BIT, "pi"][0, 0] + 1) % Q
    return x


def off_packed(net):
    """A moved packed point u turns the slots into squares plus multiples of 2u + 1. The coordinator tries each u, and replies with true squares. The slots of the packed list are read from its first three points, and party 4 is not among them."""
    g, got = Group(net, "short", **(TWINS | dict(W2=9, I2=2))), {}

    def on(stage, x):
        if stage == "squares" and BIT in x:
            (a, b, c), u = (weight(t, (0, -1, 5), 4) for t in (0, -1, 5)), np.arange(Q)
            known = c * int(g.p[5].work["wires"][BIT, "piP"][0]) % Q
            squares = lambda u: [(x[BIT][s] - weight(4, (1, 2, 3, 4, 5), -s) * ((2 * u + 1) % Q)) % Q for s in (0, 1)]
            A, C = (k * k % Q * v % Q for k, v in zip((a, b), squares(u)))
            for u in np.nonzero((((u - known) ** 2 % Q - A - C) ** 2 - 4 * A * C % Q) % Q == 0)[0]:
                root = square_roots(np.array(squares(u)))
                for signs in product((1, -1), repeat=2):
                    if np.array_equal(root * root % Q, squares(u)) and (a * signs[0] * root[0] + b * signs[1] * root[1] + known - u) % Q == 0:
                        got["pi"] = np.array(signs) * root % Q
            x[BIT][:2] = got["pi"] ** 2 % Q if got else x[BIT][:2]
        return move(x) if stage == "deals" else x
    for _ in range(8):
        got.clear()
        for att in g.batch(on=on) or ():
            return np.array_equal(got["pi"], net.value(net.runs[att[0]], (BIT, "pi"))[0][:2])
    return False


def joint_bits(how, **kw):
    """In a batch that passes, the points sent for squares show the signs of all residues of one digit, alone or beside those of a second digit or an earlier batch."""
    def play(net):
        g, got, d, e = Group(net, "short", **(TWINS | dict(I=2, W2=9, I2=4) | kw)), {}, BIT, (0, "2", 1, 2, NW + 8)
        batch = lambda: g.batch(on=lambda s, x: got.update(g.p[5].work["wires"]) or x) or ()
        old = how == "batches" and (g.seen[batch()[0]]["log"], got[d, "piP"])
        for att in batch():
            log = g.seen[att]["log"]
            if old:
                got[e, "piP"], log["replies"][e] = old[1], old[0]["replies"][d]
                for j in log["squares"]:
                    log["squares"][j][e] = old[0]["squares"][j][d]
            root, found = {x: square_roots(log["replies"][x]).reshape(-1, 2) for x in (d, e)}, np.zeros((NW // 2 + 4, 2), np.int64)
            square = lambda x, signs, j: fit({0: signs[0] * root[x][:, 0] % Q, -1: signs[1] * root[x][:, 1] % Q, 5: got[x, "piP"]}, 2, at=j)[0] ** 2 % Q
            for s1 in product((1, -1), repeat=2):
                for s2 in product((1, -1), repeat=2) if how != "one" else [None]:
                    hit = np.all([(square(d, s1, j) - log["squares"][j][d] - (square(e, s2, j) - log["squares"][j][e] if s2 else 0)) % Q == 0 for j in (1, 2, 3, 4)], 0)
                    found[hit] = np.array(s1) * root[d][hit] % Q
            return np.array_equal(found.reshape(-1), net.value(net.runs[att[0]], (d, "pi"))[0])
        return False
    return play


def mixed(net):
    """A twin holds the residues of a bit and of a trit, so both slots show a square and a cube, in a batch that passes."""
    g = Group(net, "short", **(TWINS | dict(W2=3, I2=6, mixed=True)))
    for att in g.batch() or ():
        log, bit, trit = g.seen[att]["log"], (0, "2", 0, 2, 2 * NW + 16), (0, "2", 1, 3, 2 * NW + 16)
        return np.array_equal(log["cubes"][trit] * inverse(log["replies"][bit]) % Q, net.value(net.runs[att[0]], (bit, "pi"))[0])
    return False


def blind_sums(coordinates, **kw):
    """In a batch that passes, the lists of the test of form show sums on the residues under the squares."""
    def play(net):
        g = Group(net, "short", **(TWINS | kw))
        g.p[5].twist = lambda d, use, values: (d == "blind" and setattr(g, "blind", values[0].copy())) or values
        for att in g.batch() or ():
            log, run = g.seen[att]["log"], net.runs[att[0]]
            told = fit({j: x["points"][:, 1] for j, x in log["lists"].items()}, 1)[0] - (g.blind if g.prof["blind"] == 1 else 0)
            true = sum((a[:, 0] * net.value(run, x)[0][0::2] % Q).sum(1) for x, a in log["alpha"].items()) % Q
            return np.array_equal((told % Q)[list(coordinates)], true[list(coordinates)])
        return False
    return play
