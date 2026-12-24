"""A second dealer and an opened seed of masks for the stateless signer of four parties (proofs/stateless-four.md, Table C and the last three rows of Table 3).

Run:  python3 four_dealers_inputs.py   (about two minutes)

Parties take messages only. Links, slots, the adder on bits, the proofs, the MAC on masks, tags, facts and steps 6 to 9 follow sections 2 and 3 and Table C.
Proofs and the MAC on masks work in a field of 32 bits, the key is dealt, and SHAKE256 stands for F and G'. Runs have the sizes of ML-DSA-65 and splits in words of 64 coefficients.
Only the plays on the name of a dealer take polynomials of 8 values and splits by single coefficients, so that their linear system stays small.
E_2 joins the halves of both dealers by XOR into planes of zeros, and D forms them alike. E_2 checks the proof of a dealer on the halves as this dealer sent them.
A request names the role, so a party can hold two roles. A cheater reads its own keys and what it is sent, and takes new approved messages until its view shows one that suits the move.
Each play must fail under all rules and work with the rules of its row dropped. Last come the drops for which no play was found.
"""
import sys
from itertools import product as each

from _four_moves import *

ROLES, shown = (0, 1, 2, 3), []
cut = lambda S, words: (tuple(S), tuple(w for w in range(words) if w not in S))
HALF = {"nonces": cut(range(10), 20), "attempts": cut(range(12), 24)}


class Place(World):
    named = OPTION


make = lambda seed, drop: Place(seed, drop, FULL)


def honest_run(n, opened):
    """Random roles, plans and splits give g, w1 and the signature computed in the clear."""
    L, M, _ = world(n, None, opened)
    ok, sig, L.plan, has = True, None, str(n.rng.choice(["turn", "pairs"])), lambda f: (M, f) in L.jar
    while ok and not sig:
        nu = next(x for x in range(99) if not has(("high", x)))
        a = next(x for x in range(99) if not has(("low", nu, x)))
        for kind, items, words in (("nonces", (nu,), 20), ("attempts", ((nu, a), (nu, a + 1)), 24))[bool(a):]:
            roles, S = tuple(int(j) for j in n.rng.permutation(4)), [w for w in range(words) if n.rng.random() < (0, .5, .5, 1)[L.sessions % 4]]
            _, _, stops, sig = L.run(M, kind, roles, items, cut(S, words))
            want = [n.rounding(n.mu(M), nu)] if kind == "nonces" else [n.attempt(n.mu(M), it)[0] for it in items]
            ok = ok and not stops and all((L.ps[roles[e]].seen["w"] == want).all() for e in (1, 2))
    return ok and n.verify(M, sig) and H(sig) == H(n.clear(M)) and not any(len(v) > 1 for v in n.pads.values())


def world(n, J, opened=False):
    """A coordinator, a message with g of nonce 0 in the jar, and the cheater J."""
    n.opened, n.tag = opened, H(n.tag, opened)
    L = Lead(n, J)
    return L, fresh(L), L.ps[J or 0]


def fresh(L):
    M = L.word()
    L.run(M, "nonces", ROLES, (0,), HALF["nonces"])
    return M


def from_s2(n, s2):
    """s_1 from A s_1 = t - s_2, by five of the six rows at each place of the NTT."""
    R = np.concatenate([n.A[:5], transform((n.t - s2).reshape(6, 256) % Q)[:5, None]], 1)
    for i in range(5):
        R[i] = R[i] * inverse_q(R[i, i]) % Q
        for j in range(5):
            if j != i:
                R[j] = (R[j] - R[j, i] * R[i]) % Q
    return transform(R[:, 5], True).reshape(-1)


def second_challenge(n, L, M, J, tries):
    """J is E_1. A true session and false ones show the low part of its missing piece. From s_2 the stored t gives s_1."""
    for split, lies in [(HALF["attempts"], None)] + tries:
        for J.lie in lies() if lies else [honest]:
            L.run(M, "attempts", ROLES, ((0, 0),), split, upto=10, file=False)
    s2 = low_key(n, J)
    return s2 is not None and is_s1(n, from_s2(n, s2))


def bad_split(kind):
    def play(n):
        L, M, J = world(n, 1)
        S, T = HALF["attempts"]
        return second_challenge(n, L, M, J, [((S, T[1:]) if kind == "gap" else (S + T[:1], T), None)])
    return play


def false_output(n):
    L, M, J = world(n, 1)
    return second_challenge(n, L, M, J, [(HALF["attempts"], lambda: [lambda what, v, **e: {**v, ("s", 3): flip(v["s", 3], 1000)} if what == "top" else v])])


def false_seed(opened):
    def play(n):
        L, M, J = world(n, 1, opened)
        y = n.rng.bytes(32 if opened else 768)
        return second_challenge(n, L, M, J, [(HALF["attempts"], lambda: [lambda what, v, **e: (y, v[1]) if what == "unmask" else v])])
    return play


def roots(f):
    """The roots in the field of a polynomial, which is given by its coefficients from the lowest on."""
    def mod(a, m):
        a, k = a.copy(), len(m) - 1
        for i in range(len(a) - 1, k - 1, -1):
            a[i - k:i + 1] ^= mul(m, a[i])
        return np.trim_zeros(a[:k], "b")
    monic = lambda a: mul(a, inverse(a[-1]))
    add = lambda a, b: np.trim_zeros(np.append(a, np.zeros(max(len(b) - len(a), 0), np.uint32)) ^ np.append(b, np.zeros(max(len(a) - len(b), 0), np.uint32)), "b")
    square = lambda a, m: mod(np.stack([mul(a, a), 0 * a], 1).reshape(-1), m)

    def gcd(a, b):
        while len(b):
            a, b = monic(b), mod(a, monic(b))
        return a

    def split(g):
        for i in range(32 if len(g) > 2 else 0):      # the trace of x^i X takes two values on the roots
            t = total = mod(np.array([0, 1 << i], np.uint32), g)
            for _ in range(31):
                t = square(t, g)
                total = add(total, t)
            parts = gcd(g, total), gcd(g, add(total, np.array([1], np.uint32)))
            if len(parts[0]) > 1 < len(parts[1]):
                return split(parts[0]) + split(parts[1])
        return list(g[:len(g) - 1])
    f = monic(np.trim_zeros(f, "b"))
    x = t = np.array([0, 1], np.uint32)
    for _ in range(32):
        t = square(t, f)
    return split(gcd(f, add(t, x)))


def two_macs(n):
    """Two tags under one key give its point as a root of a polynomial, and then tags on other masks."""
    L, M, J = world(n, 1)

    def lies():
        eta, tags = J.seen["eta"], [x[1] for x in J.seen["given"].values() if x[1] is not None]
        parts = lambda ps: [join([p[at] for p in ps]) for at in J.seen["at"].values()] if len(tags) == 2 else [join(ps)]
        new = eta[:3] + [flip(eta[3], 0)]
        for delta in roots(np.append(np.uint32(tags[0] ^ tags[1]), blocks(parts(eta)[0]) ^ blocks(parts(eta)[1]))) if len(tags) == 2 else [np.uint32(1)]:
            raw = lambda x: mac(delta.tobytes() + bytes(4), x)
            yield lambda what, v, t=[t ^ raw(a) ^ raw(b) for t, a, b in zip(tags, parts(eta), parts(new))], **e: (join(new), t) if what == "unmask" else v
    return second_challenge(n, L, M, J, [(HALF["attempts"], lies)])


def seed_gives_key(n):
    """The seed that E_2 opened is tried as the source of the key of the MAC on the masks of E_1."""
    L, M, J = world(n, 1, True)
    lies = lambda: [lambda what, v, y=n.rng.bytes(32), got=J.seen["opened"], **e: (y, [mac(flow(8, got, "mac"), join(n.eta(y, e["top"], e["M"])))]) if what == "unmask" else v]
    return second_challenge(n, L, M, J, [(HALF["attempts"], lies)])


def dealt(n, L, M, J, sessions):
    """J is E_1 and holds the halves (1). Two deals under one pad tie words of dealt bits together. Gives all dealt bits of the first round, up to one common word."""
    ws, seen, up = [x for x, *_ in PLANS["turn", "nonces"].deals[0]], {}, {}

    def find(x):
        p = 0
        while x in up:
            x, p = up[x][0], p ^ up[x][1]
        return x, p

    for roles, split in sessions:
        log = L.run(M, "nonces", roles, (0,), split, upto=0)[0]
        V = J.seen["V"][0]
        half = np.packbits(n.stream(J.seed[roles[2]], V, V, 0, len(ws), 1280), axis=1).view("<u8")
        for (d, _), (ct, _) in log[0].items():
            T = split[d // 3]
            for k, v in enumerate((np.frombuffer(ct, "<u8") ^ half[:, list(T)].reshape(-1)).tolist()):
                me = (ws[k // len(T)], T[k % len(T)])
                you, w = seen.setdefault((V, roles[d], k), (me, v))
                (x, p), (y, q) = find(me), find(you)
                if x != y:
                    up[x] = (y, p ^ q ^ v ^ w)
    at = {w: [find((w, c)) for c in range(20)] for w in ws}
    return {w: np.unpackbits(np.array([p for _, p in v], "<u8").view(np.uint8)) for w, v in at.items()} if len({x for v in at.values() for x, _ in v}) == 1 else None


GROUPS = tuple(zip(PLANS["turn", "nonces"].start.tolist(), PLANS["turn", "nonces"].digits + (3,)))


def fitting(A, got):
    """For each group of places and each value that the hidden index may have there, the coefficients on which it fits the carries and products of a = A + B."""
    out, k = np.zeros((7, 8, 1280), bool), lambda i: got["k", i] if i else 0
    for d, (p, u) in enumerate(GROUPS):
        for B in range(1 << u):
            a = ((A >> p) + B + k(p)) % (1 << u)
            tests = [((A >> p) % (1 << i) + B % (1 << i) + k(p)) >> i == k(p + i) for i in range(1, u + 1) if p + i < 20]
            tests += [got["mono", d, s] == (a & s == s) for s in range(1, 1 << u) if s & s - 1] if p < 17 else [got["pre", 2] == (a & 3 == 3)]
            out[d, B] = np.all(tests, 0)
    return out


def pads(moves):
    """The dealt carries and products fix bits of the hidden index. Each of the three other parties takes a turn as E_2."""
    def play(n):
        L, M, J = world(n, 1)
        fits, count, g = True, [], J.seen["w"][0]
        for D, E2, D2 in ((0, 2, 3), (2, 3, 0), (3, 0, 2)):
            got = dealt(n, L, M, J, [x for _ in range(40) for x in moves(D, E2, D2, cut(sorted(int(w) for w in n.rng.permutation(20)[:n.rng.integers(6, 11)]), 20))])
            if got is None:
                return False
            both = [fitting(n.idx(J.seed[E2], n.mu(M), "nonces", (0,)), {w: v ^ x for w, v in got.items()}) for x in (0, 1)]
            fits = fits & np.where(np.tile(both[0].any(1).all(0).reshape(20, 64).all(0), 20), *both)      # one bit of the common word for each place in a word
            count.append(sum((fits[d, [B for B in range(8) if B >> i & 1]].any(0) != fits[d, [B for B in range(8) if not B >> i & 1]].any(0)).mean() for d, (_, u) in enumerate(GROUPS) for i in range(u)))
        known = sum(n.idx(k, n.mu(M), "nonces", (0,)) for k in J.seed.values()) + 1
        left = [[B for xs in each(*(np.flatnonzero(x[:, c]) for x in fits)) for B in [sum(int(x) << p for x, (p, _) in zip(xs, GROUPS))] if (B + known[c] >> 17) % 8 == g[c]] for c in range(1280)]
        shown.append(count + [sum(len({B >> i & 1 for B in x}) == 1 for x in left for i in range(20)) / 1280])      # the opened g fixes the top bit
        return all(x in y for x, y in zip(index_of(n, 1, M), left)) and shown[-1][-1] > 19
    return play


def deals_and_evaluates(n):
    """J is E_1 and the second dealer. It deals on made-up values in place of the seed that it lacks, reads the pairs of E_2 on both proofs of dealers, and answers each with (0, z)."""
    L, M, J = world(n, 1)
    split, roles, items, views = HALF["attempts"], (0, 1, 2, 1), ((0, 0),), []
    L.run(M, "attempts", ROLES, items, split, upto=10, file=False)
    facts, J.pair[1], J.seed[1], J.piece[1] = L.facts(M, ROLES, items), bytes(32), bytes(32), np.zeros(n.z.w, np.int64)
    log = L.run(M, "attempts", roles, items, split, upto=7, file=False, facts=facts, edit=lambda i, x, d: views.append(d) or d if x == 2 else d)[0]
    if len(log) < 8 or (2, 1) not in log[7]:
        return False
    V = functools.reduce(n.view, views, n.first(dict(M=M, kind="attempts", plan="turn", roles=roles, split=split, items=items)))
    m = seal(n, J.pair[2], V, V, 1, 2, text({d: ((0, p[1]), h) for d, (p, h) in parse(seal(n, J.pair[2], V, V, 2, 1, log[7][2, 1][0])[0])[0].items()}))
    L.run(M, "attempts", roles, items, split, upto=10, file=False, facts=facts,
          edit=lambda i, x, d: dict(inbox={**d["inbox"], **({1: m} if x == 2 else {})}, slots={**d["slots"], (1, 2): H(n.tag, m)}) if i == 7 else d)
    s2 = low_key(n, J)
    return s2 is not None and is_s1(n, from_s2(n, s2))


def no_slots(n):
    L, M, J = world(n, 3)
    return low_index(n, J, M, public_summand(n, L, M, J, ROLES, cut((), 20)), 0)


def verdicts(j, true):
    """J is a dealer. It flips a monomial whose coefficient in P is a bit of r, and reads the stop of E_1. As the first verifier it takes the halves that it sent, or the true ones."""
    def play(n):
        L, M, J = world(n, j)
        w, out = ("mono", 1, 6), []
        for c in range(12):
            J.lie = lambda what, v, **e: {**v, w: flip(v[w], c)} if what == "halves" and e["r"] == 0 or what == "joined" and true else v
            out.append(L.run(M, "nonces", ROLES, (0,), cut(range(bool(j), 20), 20), file=False)[2].get(1))
        r = (index_of(n, 0, M) + index_of(n, 3, M) + 1)[:12] >> 2 & 1
        return len({(x, int(y)) for x, y in zip(out, r)}) == len(set(out)) == 2
    return play


def solve(rows):
    """Rows over GF(2) as integers, with the right side in bit 0. Gives the unknowns that they fix, or None if they do not agree."""
    pivots = {}
    for v in rows:
        while v > 1 and v.bit_length() in pivots:
            v ^= pivots[v.bit_length()]
        if v == 1:
            return None
        if v:
            pivots[v.bit_length()] = v
    out = {}
    for k in sorted(pivots):
        v, rest_ = pivots[k], pivots[k] ^ 1 << k - 1
        for j in [j for j in range(2, k) if rest_ >> j - 1 & 1 and j in pivots]:
            v ^= pivots[j]
        pivots[k] = v
        if v ^ 1 << k - 1 < 2:
            out[k - 1] = v & 1
    return out


def one_pad_two_proofs(n):
    """J is E_2. The first levels of both dealers, added, are linear in the halves of E_1. These halves follow from wires and opened values that stay the same in each session on the nonce."""
    big, n = n, Place(int(n.rng.integers(1 << 30)), n.drop, SMALL)
    n.met, n.refused, L = big.met, big.refused, Lead(n, 2)
    M, J, plan, names, rows = L.word(), L.ps[2], PLANS["turn", "nonces"], {}, []
    shape, slots, nodes = plan.shape["dealer"], [w for _, y, z, _ in plan.dealt for w in (y[0], z[0])], range(17, 32)
    for _ in range(4):
        L.run(M, "nonces", ROLES, (0,), cut(sorted(int(c) for c in n.rng.permutation(16)[:8]), 16), upto=8, file=False)
        s, col = J.seen, {0: np.frombuffer(xor(J.seen["given"][0][0][:60], J.seen["given"][3][0][:60]), "<u4")}
        for d in (0, 3):
            w = spread(weigh(H("coins start", n.salt(J.seed[1], s["V"][0]), n.prover(d, s["Vp"])), shape, 1), shape, 1)
            W = lanes(plan.dealer_side(2, s["sent"][d])[0], s["at"][d])
            for x, c in enumerate(s["at"][d]):
                co = np.array([mul(w, small(lagrange(1, 16, t)[x], at(W, t))) for t in nodes]).T
                for u, v in zip(slots, co):
                    if u != ("k", 0):
                        i = names.setdefault((u, c), len(names) + 1)
                        col[i] = col.get(i, 0) ^ v
                        col[0] = col[0] ^ v * (s["h"][u][c] ^ (s["e"][u[1]][c] if u[0] == "m" else 0))
        table = np.zeros((480, len(slots) * 16 + 8), np.uint8)
        for i, v in col.items():
            table[:, i] = np.unpackbits(v.astype("<u4").view(np.uint8))
        rows += [int.from_bytes(r.tobytes(), "little") for r in np.packbits(table, axis=1, bitorder="little")]
    got, a = solve(rows), planes(index_of(n, 1, M) + index_of(n, 2, M), 19)
    return got is not None and all(got.get(names[("a", i), c]) == a[i][c] for i in range(19) for c in range(16))


def same_masks(n):
    """J is E_2. It flips the last exchange, and two output shares under one mask show the top bits of a."""
    L, M, J = world(n, 2, True)
    got = []
    for J.lie in (honest, lambda what, v, **e: {o: flip(p) for o, p in v.items()} if what == "share" and e["i"] == 6 else v):
        L.run(M, "nonces", ROLES, (0,), HALF["nonces"], upto=8, file=False)
        got.append(J.seen["heard"])
    a = planes(index_of(n, 1, M) + index_of(n, 2, M), 20)
    return (got[0]["s", 1] ^ got[1]["s", 1] ^ J.seen["h"]["a", 17] == a[17]).all() and (got[0]["s", 2] ^ got[1]["s", 2] ^ J.seen["h"]["pre", 2] == a[17] & a[18]).all()


def skipped(how):
    """J sees the first pass as E_2, gets a false fact that this attempt failed, and sees a second pass on the same nonce."""
    def play(n):
        L, M, J = world(n, 3)
        roles, half = (0, 1, 3, 2), HALF["attempts"]
        a = first_pass(L, M, J, roles, HALF)[0]
        while how == "planted" and not n.out(J.seen["low part"] - 400, 800):      # it looks for a value near an end of the window
            M = L.word()
            a = first_pass(L, M, J, roles, HALF)[0]
        f, items = ("low", 0, a), tuple((0, a + i) for i in range(1, 15))
        for c in range(768, 828) if how == "planted" else ():      # as the second dealer it flips the last carry of a, until the attempt fails under the new challenge
            J.lie = lambda what, v, **e: {**v, ("k", 18): flip(v["k", 18], c)} if what == "halves" and e["r"] == 0 else v
            _, told, stops, _ = L.run(M, "attempts", ROLES, ((0, a),), half, upto=10)
            if told or stops:
                break
        J.lie = honest
        facts = L.facts(M, roles, items)
        if how != "planted":
            facts[1].append((f, ("macs", [(3, n.fact(J.pair[1], n.mu(M), f, 3, 1))] * how)))
        L.run(M, "attempts", roles, items, half, facts=facts)
        return is_s1(n, response_key(n, J))
    return play


def wrong_length(change):
    def play(n):
        L, M, J = world(n, 3)
        J.lie = lambda what, v, **e: change(v) if what == "deal" and e["r"] == 0 else v
        told = L.run(M, "nonces", ROLES, (0,), HALF["nonces"], file=False)[1]
        return any(f[2] != pack(n.rounding(n.mu(M), 0)) for fs in told.values() for f in fs)
    return play


swaps = pads(lambda D, E, D2, S: [((D, 1, E, D2), S), ((D2, 1, E, D), S)])
TABLE = [
    ("split gap", "each coefficient has a dealer: a false w1, then the key", [bad_split("gap")]),
    ("split once", "each coefficient has one dealer: a false w1, then the key", [bad_split("overlap")]),
    ("fact count", "two MACs on a fact: two passes on one nonce, the key", [skipped(1)]),
    ("fact distinct", "of distinct parties: two passes on one nonce, the key", [skipped(2)]),
    ("mac alone", "the MAC comes from D alone: a forged mask, then the key", [two_macs]),
    ("cover all", "the proof of an evaluator covers all coefficients: a false w1, then the key", [false_output]),
    ("second proof, cover all", "the proof of the second dealer, with the cover of all coefficients: a false w1 at two honest evaluators, a false fact, then the key", [skipped("planted")]),
    ("eta mac", "the MAC on masks, sent or formed from a seed: a false w1, then the key", [false_seed(False), false_seed(True)]),
    ("seed alone", "the seed of the masks gives nothing else: it gives the key of a MAC, then the key", [seed_gives_key]),
    ("four roles", "four distinct roles: one honest party deals twice under one pad, and over 19 of the 20 bits of the hidden index show, in the mean", [pads(lambda D, E, D2, S: [((D, 1, E, D), S)])]),
    ("four roles", "four distinct roles: the cheater is E_1 and the second dealer, a false w1, then the key", [deals_and_evaluates]),
    ("view split", "V_0 names the split: over 19 of the 20 bits of the hidden index show, in the mean", [pads(lambda D, E, D2, S: [((D, 1, E, D2), S)])]),
    ("view roles", "V_0 names the roles: the same", [swaps]),
    ("slots second", "slots of the second dealer: the low 17 bits of the hidden index show", [no_slots]),
    ("prover name, pad name", "the name of the dealer in V_P, with its name in the label of the pads of its proof: on 16 coefficients four sessions show the low 19 bits of the hidden sum", [one_pad_two_proofs]),
    ("seed view", "the seed of the masks reads V: the bit a_17 and the product of a_17 and a_18 show", [same_masks]),
]
IDLE = [
    ("view fourth", "the fourth role in V_0", [swaps, pads(lambda D, E, D2, S: [((D, 1, E, x), S) for x in (0, 2, 3)])]),
    ("prover name", "the name of the dealer in V_P alone", [one_pad_two_proofs]),
    ("pad name", "the name in the label of pads alone", [one_pad_two_proofs]),
    ("second proof", "the proof of the second dealer", [verdicts(3, False), skipped("planted")]),
    ("one reason", "one reason for all proofs", [verdicts(3, False), verdicts(0, False), verdicts(0, True)]),
    ("count halves", "the count of dealt halves", [wrong_length(lambda v: v[:-1]), wrong_length(lambda v: v[:4]), wrong_length(lambda v: v + b"\1")]),
]

if __name__ == "__main__":
    twice = lambda rows: [(r, t, ps * 2) for r, t, ps in rows]      # each play runs on two keys
    controls(check, twice(TABLE), twice(IDLE), [lambda n, o=o: honest_run(n, o) for o in (False, True) * 3], make)
    print("bits of the hidden index that two deals under one pad fix, of 20, as means over %d plays on 1,280 coefficients: %.1f, %.1f and %.1f after one, two and three parties as E_2, and %.1f with g" % (len(shown), *np.mean(shown, 0)))
    print("A CHECK FAILED" if bad else "all checks hold")
    sys.exit(bool(bad))
