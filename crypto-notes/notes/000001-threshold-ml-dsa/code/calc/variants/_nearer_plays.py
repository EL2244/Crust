"""Moves on descriptions, key generation and stores for nearer_inputs_toy.py."""
from _nearer_signers import *
from _shared_lack import high, low, totals

TRIO, DUO, NINE = ((1, 2, 3), (4, 5), (6, 7)), ((1, 2), (3, 4), (5, 6)), ((1, 2), (3, 4), (5, 6), (7, 8, 9))
MADE = {}


def born(net, kind, t, n, sets=None, corrupt=(), builds={}, keys=None, **change):
    """A run of key generation on a description that the adversary names. Gives description, runs, record and certificate, or None."""
    keys = keys or [enrol(net) for _ in range(n)]
    d = describe(kind, t, n, keys, sets, **change)
    out = generate(net, d, keys, corrupt, builds)
    return out and (d, out[0], out[0][0].string[1:1 + out[0][0].size], out[1])


def made(kind, t, n, sets=None):
    """An honest key, made once under all rules. Gives description, strings, record and certificate."""
    if (kind, t, n, sets) not in MADE:
        d, runs, rec, cert = born(World(87), kind, t, n, sets)
        MADE[kind, t, n, sets] = d, [r.string for r in runs], rec, cert
    return MADE[kind, t, n, sets]


def loaded(net, key, S, corrupt=(), second=()):
    """Signers that start on their stores. Those in second run another build."""
    d, strings, rec, cert = key
    who = {i: Signer(net, i, i in corrupt) for i in S}
    for i in second:
        who[i].build = 1
    return who if all(p.load(description=d, string=strings[i - 1], certificate=cert) for i, p in who.items()) else None


class Thief(Lead):
    """The adversary: public values, and the seeds in the stores of the corrupt parties."""

    def __init__(s, net, d, record, certificate, stores):
        super().__init__(net, d, record, certificate)
        s.have, s.seeds, s.held, s.memo = np.zeros(len(s.masks), bool), np.zeros((len(s.masks), 32), np.uint8), s.masks, {}
        for x in stores:
            s.have[x.own], s.seeds[x.own] = True, x.seeds

    def knows(s, group): return bool(s.have[s.masks & mask_of(group) == mask_of(group)].all())
    def known(s): return {u: s.draw("piece", u, s.root(u)) for u, _ in s.pieces() if s.knows(u)}

    def solve(s, part):
        """The coefficients of a covering that no known piece holds, by linear algebra on t."""
        lack = np.flatnonzero(~np.isin(places(s.n, s.a, tuple(s.d["list"])), [mask_of(u) for u in part]).all(axis=1))
        total, one, two = sum(part.values()), lack[lack < N1], lack[lack >= N1] - N1
        rows = np.setdiff1d(np.arange(N2), two)[:len(one) + 8]
        if len(rows) <= len(one):
            return total
        m = np.array([image(s.A, np.eye(1, N1 + N2, p, dtype=np.int64)[0])[rows] for p in one] + [(s.t - image(s.A, total))[rows] % Q]).T
        for c in range(len(one)):
            r = c + np.flatnonzero(m[c:, c])[0]
            m[[c, r]] = m[[r, c]]
            m[c] = m[c] * pow(int(m[c, c]), -1, Q) % Q
            m = np.where(np.arange(len(m))[:, None] == c, m, (m - m[:, c:c + 1] * m[c]) % Q)
        total[one] += ml.centred(m[:len(one), -1])
        total[N1:] += ml.centred(s.t - image(s.A, total))
        return total

    def key(s):
        """The key, if the known pieces give it."""
        part, zero = s.known(), np.zeros(N1 + N2, np.int64)
        if s.ramp:
            tries = [sum(part.values(), zero) // 1024]
        elif s.kind == "covering":
            tries = [s.solve(part)]
        else:
            tries = (sum((w * p for w, p in zip(ws, part.values())), zero) for ws in product((1, 0, 2), repeat=len(part)))
        return next((x for x in tries if abs(x).max() < 1000 and (image(s.A, x) == s.t).all()), None)

    def signs(s, x, tries=60):
        """True if a stock verifier takes a signature from the short vector x, made with wide nonces and no test."""
        for _ in range(tries if x is not None else 0):
            y = np.rint(s.net.rng.standard_normal(N1 + N2) * np.repeat([105000, 19500], [N1, N2])).astype(np.int64)
            pick = st.steer(st.Key(PS, s.A, s.t0, 19500, flips=6), hashed(s.pk, b"", b"not approved"), image(s.A, y))
            sig = pick and st.combine(PS, s.A, s.t1, pick[1], pick[2], pick[3], (pick[0] + y[:N1] + ml.times(pick[3], x[:N1])) % Q)
            if sig:
                return ml.stock_verify(PS, s.pk, b"", b"not approved", sig)
        return False


def stolen(kind, t, n, sets, corrupt, builds={}, **change):
    """The corrupt parties follow key generation, and their stores then give the key and a forgery."""
    def play(net):
        out = born(net, kind, t, n, sets, corrupt, builds, **change)
        if not out:
            return False
        d, runs, rec, cert = out
        thief = Thief(net, d, rec, cert, [runs[c - 1] for c in corrupt])
        return bool(Verifier(net, "v").take(description=d, kid=thief.kid, record=rec, certificate=cert)) and thief.signs(thief.key())
    return play


def lacks(row, active):
    """True if the lack per attempt passes 2^-65, where the rows keep about 2^-74."""
    b, top = row["B"] / 10**4, row["level"] / 100
    return max(high(u, top) + low(d, top, row["chain"]) for u, d in totals(active, row["f"], b, margin(b))) > 2.0**-65


def mixed(level, chain):
    """The B of four sets, 5 of 5, under the given level and chain: those of another row, or its own level with a shorter chain."""
    def play(net):
        out = born(net, "four sets", 5, 5, None, (1, 3), level=level, chain=chain)
        return bool(out) and lacks(out[0], 3)
    return play


def kappa_shows(net, key, S, corrupt, names):
    """The adversary takes the mask off the kappa of an honest signer."""
    who = loaded(net, key, S, corrupt)
    thief = Thief(net, key[0], *key[2:], [who[c] for c in corrupt]) if who else None
    if not who or not thief.pool(who, S, (1,), names, until="roots"):
        return False
    h = next(i for i in names if i not in corrupt)
    groups = {U: [p for r, p in enumerate(S, 1) if r not in U] for U in combinations(range(1, len(S) + 1), thief.f)}
    view = View(S, thief.f, {U: thief.sigma(g) for U, g in groups.items() if thief.knows(g)}, {})
    return bool((thief.entries[S.index(h)][0][0] - view.kappa_mask(0, h, (thief.pid, 0)) == obj(who[h].part[thief.turns[0]]["kappa"])).all())


def open_seeds(n, sets, S, corrupt, names, **change):
    """A description under which the groups behind set seeds have more than g members."""
    def play(net):
        out = born(net, "teams", 5, n, sets, corrupt, **change)
        return bool(out) and kappa_shows(net, (out[0], [r.string for r in out[1]], *out[2:]), S, corrupt, names)
    return play


def bare(kind, t, n, sets, part):
    """Values of an honest contribution show, once the masks toward corrupt parties are taken off."""
    def play(net):
        d, runs, rec, cert = born(net, kind, t, n, sets, (1, 4))
        spy, h = runs[0], runs[1]
        op = spy.ops[h.i - 1]
        seen = (unpack(op[:4800], 10), 1024) if part == 0 else (unpack(op[-5888:], 23), Q)
        seen = (seen[0] - sum(runs[c - 1].shift(h.i, c)[part] for c in (1, 4))) % seen[1]
        return bool((seen[-512:] == h.bare[part][-512:]).all() and h.bare[part].any())
    return play


def other_row(change):
    """A store holds the string of one key beside another description with the same lasting keys."""
    def play(net):
        d, strings, rec, cert = made("narrow", 7, 10)
        true, mixed_ = Signer(net, 1), Signer(net, 1)
        true.load(description=d, string=strings[0], certificate=cert)
        if not mixed_.load(description=d | change, string=strings[0], certificate=cert):
            return False
        a, b = true.derive()[1], mixed_.derive()[1]
        return (a != b).any() and np.corrcoef(a[:, N1:].ravel(), b[:, N1:].ravel())[0, 1] > 0.99
    return play


def planted(how):
    """The cheaters plant a record, or bring one from a description of their own, and sign it at their places."""
    def play(net):
        keys = [enrol(net) for _ in range(6)]
        d = describe("teams", 5, 6, keys, DUO)
        own = describe("teams", 5, 6, keys[:2] + [enrol(net) for _ in range(4)], DUO)
        trusted = d | dict(level=50) if how == "row" else d
        rec = H("description", own if how == "did" else trusted) + net.rng.bytes(224) + ml.pack(net.rng.integers(0, Q, N2), 23)
        kid = H("id", rec)
        cert = [keys[j % 2]["sk"].sign(kid + bytes([j + 1]), CERTIFY) for j in range(6)]
        return Verifier(net, "v").take(description=trusted, kid=kid, record=rec, certificate=cert)
    return play


def second(net):
    """Party 2 has run round 1 on one description and stands in a second one beside cheaters only. They hand it the parcel that party 4 sent it in that round."""
    keys = [enrol(net) for _ in range(6)]
    d = describe("teams", 5, 6, keys, DUO)
    first = [Run(net, i, k).one(description=d) for i, k in enumerate(keys, 1)]
    mine = [keys[1] if j == 2 else enrol(net) for j in range(1, 7)]
    runs = [Run(net, i, k, i != 2) for i, k in enumerate(mine, 1)]
    sent = [r.one(description=describe("teams", 5, 6, mine, DUO)) for r in runs]
    if None in sent:
        return False
    sent[3] = first[3]
    return runs[1].two(digests=[x[0] for x in sent], parcels={j: x[1][2] for j, x in enumerate(sent, 1) if j != 2})


REBALANCED = dict(kind="rebalanced", widths=WIDTHS["rebalanced"], **ROWS["rebalanced", 7, 10])
ALONE = {3: 0, 4: 1, 5: 0, 6: 1}
KEYS = (("row", "a whole row; fewer active signers on four sets give the key", [stolen("four sets", 5, 5, None, C, active=2) for C in ((1, 3), (2, 5))]),
        ("row", "a printed row; under a larger T kappa shows", [open_seeds(7, TRIO, (1, 2, 4, 5, 6, 7), (1, 4), (1, 4, 6), T=6)]),
        ("row", "a whole row; widths of zero give the key", [stolen("narrow", 7, 10, None, (1, 2, 3), widths=(0, 0))]),
        ("row", "a whole row; mixed numbers raise the lack above 2^-65", [mixed(82, 11), mixed(108, 11)]),
        ("g", "g from the row; above N - f it gives the key", [stolen("teams", 5, 7, TRIO, C, g=6) for C in ((1, 4), (2, 3))]),
        ("g", "g from the row; under T - f kappa shows", [open_seeds(6, DUO, (1, 2, 3, 4, 5), (1, 3), (1, 3, 5), g=2)]),
        ("lists", "printed blocks; others give the key", [stolen("four sets", 5, 5, ((3, 4, 5), (1, 2, 5), (1, 2, 4)), (1, 3)), stolen("Fano plane", 5, 7, ((2, 3, 4, 7), (1, 5, 6, 7)), (1, 2))]),
        ("lists", "the printed covering; one set gives the key", [stolen("covering", 7, 10, (246,), (1, 2, 3))]),
        ("lists", "printed numbers of a ramp; pieces of zero give the key", [stolen("narrow", 7, 10, (4, "0", "41.25", RAMP[10, 4][3]), (1, 2, 3))]),
        ("numbers", "members are parties; a team of a number above N gives the key", [stolen("teams", 5, 6, ((1, 2, 3), (4, 5, 6), (7,)), (1, 4))]),
        ("disjoint", "disjoint teams; a cheater in two gives the key", [stolen("teams", 5, 7, ((1, 2, 3), (1, 4, 5), (6, 7)), (1, 6)), stolen("teams", 5, 6, ((1, 2), (1, 3), (4, 5, 6)), (1, 4))]),
        ("disjoint, cover", "disjoint pairs; the same", [stolen("pairs", 9, 9, ((1, 2), (1, 3), (1, 4), (1, 5, 6)), (1, 5))]),
        ("count", "f + 1 teams; f give the key", [stolen("teams", 5, 6, ((1, 2, 3), (4, 5, 6)), (1, 4))]),
        ("count, cover", "f - 1 pairs; f - 2 give the key", [stolen("pairs", 9, 9, ((1, 2), (3, 4), (5, 6, 7)), (1, 3, 5, 6))]),
        ("not empty", "no empty team; one gives the key", [stolen("teams", 5, 6, ((1, 2, 3), (4, 5, 6), ()), (1, 4))]),
        ("at most g", "at most g members; a larger team gives the key", [stolen("teams", 5, 7, ((1,), (2,), (3, 4, 5, 6, 7)), (1, 2)), stolen("teams", 5, 7, ((1, 3), (2,), (4, 5, 6, 7)), (1, 2))]),
        ("sizes", "two and three members; a triangle of two gives the key", [stolen("pairs", 9, 9, ((1, 2, 3), (4, 5), (6, 7), (8, 9)), (1, 4, 6, 8))]),
        ("carrier", "one carrier; on a team of g two builds give the key", [stolen("teams", 5, 6, x, (1, 2), b) for x in (((1,), (2,), (3, 4, 5, 6)), ((1,), (3, 4, 5, 6), (2,))) for b in (ALONE, {j: 1 - v for j, v in ALONE.items()})]),
        ("carrier", "one carrier; on a side of the triangle the same", [stolen("pairs", 9, 9, NINE, (1, 3, 5, 7), b) for b in ({8: 1}, {9: 1})]),
        ("image masks", "2,048 masks modulo q; under 1,536 part of an image shows", [bare("covering", 7, 10, None, 1)]),
        ("fraction masks", "3,840 masks of ten bits; under 2,816 part of a fraction shows", [bare("narrow", 7, 10, None, 0)]),
        ("did", "the record names the description; a store loads under another row", [other_row(REBALANCED)]),
        ("signatures", "N signatures; a planted record passes at a verifier that is given its kid", [planted("own")]))
IDLE_KEYS = (("one description", "the refusal of a second description", [second]),
             ("cover", "teams or pairs that cover all parties", [stolen("teams", 5, 7, ((1,), (2,), (3,)), (1, 2)), stolen("pairs", 9, 9, ((1, 2), (3, 4), (5, 6, 7)), (1, 3, 5, 6))]),
             ("count", "the count of pairs alone", [stolen("pairs", 9, 9, ((1, 2), (3, 4), (5, 6, 7)), (1, 3, 5, 6))]),
             ("V1 at a reader", "the test of the description at a load or a verifier", [other_row(dict(widths=(3500, 900))), planted("row")]),
             ("did", "the name of the description at a verifier", [planted("did")]))
