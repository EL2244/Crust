"""Key generation of Frazil for large groups in the form with a link (proofs/frazil-large.md, section 5): holders that take messages, and plays for the rows of Tables A and B.

Run:  python3 link_key_inputs.py   (about one minute)

Part 1 makes keys and signs with them for a stock verifier. Part 2 plays moves of the coordinator and two cheaters among seven holders, or nine. Each must fail under all rules
and work with the rules of its row dropped. In the four plays on A3 and A4 all callers give a faulty profile. Then come rules without which no play was found. Part 3 has two checks on values, each with a control.
"""
from _link_key import *

some = lambda n, once: any(once() for _ in range(n))
SIZES = {7: (5, 4, 5), 9: (6, 5, 6), 11: (7, 6, 7), 13: (9, 7, 9)}
NINE, FEW = dict(M=9, k=3), np.arange(LINES) < 10
solved = lambda m, b: solve(m % q, b % q)


def signs(name, n, **more):
    def run(net):
        W = World(net, **more)
        assert W.generate() and not W.differ() and all(meets(W.run["s"]))
        g, good, odd, sets = W.signer(*SIZES[W.G.M]), 0, 0, set()
        for i in range(n):
            x = None
            while not x or not x.sig:
                S = sorted(g.rng.permutation(g.M)[:g.T].tolist())
                x = g.run(b"message %d" % i, S)
                odd += x.odd + (x.sig is False)
                sets.add(tuple(S))
            g.K.verifier.verify(x.sig, b"message %d" % i)
            good += 1
        print(f"   {name}: {good} of {n} verify, under {len(sets)} signer sets; results against the verdict: {odd}; refusals: {len(net.refused)}", flush=True)
        return not odd and not net.refused
    return run


# What a play has reached. is_key and refused read the truth. So do the last tests of some plays, the wait for a key in outside, and the signer, whose kit("p") picks by a hidden coin.
def is_key(W, s): return len(s) >= 1280 and bool((centre(s % q, q) == W.run["s"][:len(s)]).all())
def digits(Y): return (Y[:, None] >> 4 * np.arange(5) & 15).ravel()[:2816] - 4
def refused(W, g, x):
    (a, kit), (c, w), s = x.pos[0], x.st[x.S[0]].picks[0][3:], W.run["s"]
    return not kit.b[first((2 ** 47 * int(c @ (star(a.x[:1280], s[:1280]) + 2 * star(a.x[1280:], s[1280:]))) + G64 * int(w @ gamma(s)) + kit.rho) % 2 ** 64)]


def known_lines(net, told=None, **pro):
    """The cheaters hold all residues of the lines, and each difference shows five coefficients."""
    W = World(net, **pro)
    v = W.generate(**(dict(dealers=told) if told else {}))
    return bool(v) and is_key(W, digits((v["d"] + sum(x for j in (1, 2) for x, _ in W.p[j].b["own"].values()) - 2 ** 20 + 8191) % q))


def shared(net, packed):
    """Two lines read one residue, and their differences show the gap between two groups of five coefficients."""
    W = World(net, share=True, packed=packed)
    v = W.generate()
    Y = v and (np.pad(W.run["s"] + 4, (0, 4)).reshape(LINES, 5) * 16 ** np.arange(5)).sum(1)
    return bool(v) and (centre((v["d"][::2] - v["d"][1::2]) % q, q) == Y[::2] - Y[1::2]).all()


def open_square(net):
    W = World(net)
    v = W.generate()
    if not v:
        return False
    t = centre(trits(v["cube"] * qpow(v["square"], q - 2) % q, v["square"], v["cube"])[picks(v["cube"])], q)
    return is_key(W, 3 * t[:2816] + t[2816:])


def replayed(net):
    """One name runs twice. After a false reply to the squares a^3 + a opens, and the true run gives a^3."""
    W = World(net)
    W.generate(dict(square=lambda x, v: (x + 1) % q))
    old = W.view
    v = W.generate(salts=old["salts"])
    if not v:
        return False
    a = (old["cube"] - v["cube"]) % q
    t = centre(trits(a, a * a % q, v["cube"])[picks(v["cube"])], q)
    return is_key(W, 3 * t[:2816] + t[2816:])


def one_square_mask(net):
    """One mask for all squares. One of three roots of the first cube gives the mask under which all squares fit their cubes."""
    W = World(net)
    v = W.generate()
    for k in range(3 * bool(v)):
        root = pow(int(v["cube"][0]), ROOT, q) * pow((DIV - 1) * pow(2, -1, q), k, q) % q
        a2 = (v["square"] + root * root - v["square"][0]) % q
        if (qpow(a2, 3) == qpow(v["cube"], 2)).all():
            t = centre(trits(v["cube"] * qpow(a2, q - 2) % q, a2, v["cube"])[picks(v["cube"])], q)
            return is_key(W, 3 * t[:2816] + t[2816:])


def one_ring_mask(net):
    W = World(net)
    v = W.generate()
    gap = v and (v["keep"][0] - v["keep"][0][0]).astype(I)
    return bool(v) and abs(gap).max() < 9 and is_key(W, gap - gap.min() - 4)


def past_cap(net):
    W = World(net, cap=2)
    return all([W.generate() for _ in range(3)])


def false_copy(net, how=None, move=(), **more):
    """All honest holders store a key whose copy in the ring is another integer."""
    def once():
        W, mv = World(net, **more), dict(move)
        if how == "add":
            W.p[1].lie = lambda V: (V + 8 * FEW) % q
        if how == "carry":
            W.p[1].xi = W.p[2].xi = (q - 1) * FEW
        if how == "kernel":      # ten gaps on which all nine sums of the link vanish
            def fit(v):
                lam = W.E.weights(v["coin"] or bytes(32))
                gap = np.r_[solved(lam[:, :9], -lam[:, 9])[:, 0], 1, np.zeros(LINES - 10, I)]
                W.p[1].lie = lambda V: (V + gap) % q
            mv["before"] = fit
        return bool(W.generate(mv)) and W.differ()
    return some(3, once)


def outside(net, cap=None, **more):
    """A key that misses the key test is stored."""
    want = (lambda s: not all(meets(s))) if cap is None else lambda s: not meets(s)[cap] and meets(s)[1 - cap]
    W = World(net, want=want)
    return bool(W.generate(**more)) and want(W.run["s"])


def one_mask(net):
    W = World(net)
    v = W.generate()
    g = gamma(W.run["s"])
    return bool(v) and (int(v["D"][0]) - int(v["D"][1])) % 2 ** 64 == int(g[0] - (g[1:] ** 2).sum()) % 2 ** 64


def short_mask(net):
    W = World(net)
    v = W.generate()
    return bool(v) and abs(int(v["D"][1]) - int((gamma(W.run["s"])[1:] ** 2).sum())) < 2 ** 44


def short_ring(net):
    """With no lie, the verdict is not that of the test on the true number."""
    W = World(net, corrupt=())
    if not W.generate():
        return False
    g = W.signer(*SIZES[7])
    return some(16, lambda: (lambda x: x.stage == 3 and bool(x.z) == refused(W, g, x))(g.run(b"%d" % next(IDS), None, [(g.attempt(), g.kit("p"))])))


def turn_gaps(net):
    """One mask for both turns shows the differences of neighbours in s1."""
    W = World(net)
    v = W.generate()
    if not v:
        return False
    gap = ((v["turn"][0] - v["turn"][1]) % q).T.reshape(5, 256)
    last = gap.sum(1) % q * pow(2, -1, q) % q
    return is_key(W, (np.cumsum(gap, 1) - last[:, None]).ravel())


def passes(W, n):
    g = W.signer(*SIZES[W.G.M])
    runs = (g.run(b"%d" % i, None, [(g.attempt(), g.kit("p"))]) for i in range(n))
    return g, [(b"%d" % i, x) for i, x in enumerate(runs) if x.tested == [1]]


def third_slot(net):
    """The slot that holds no part of mu shows half of c s1 in each response."""
    W = World(net, **NINE)
    if not W.generate():
        return False
    g, got = passes(W, 4)
    eq = [(np.r_[rotations(c)[2::2], -rotations(c)[:1]], (g.over(x.S, False)[2] @ np.array([x.Z[j] for j in x.S]) % q).reshape(5, 128).T) for _, x in got for c in [x.st[0].picks[0][3]]]
    for one, two in zip(eq, eq[1:]):
        try:
            if is_key(W, solved(np.r_[one[0], two[0]], np.r_[one[1], two[1]]).T.ravel()):
                return True
        except IndexError:
            pass
    return False


def no_signature(net):
    """A key is stored, six or more responses open, and none gives a signature."""
    W = World(net, corrupt=())
    if not W.generate():
        return False
    g, got = passes(W, 8)
    z = lambda x: (g.over(x.S, False)[:g.kz] @ np.array([x.Z[j] for j in x.S]) % q).T.ravel() + x.pos[0][0].e + x.st[0].picks[0][0]
    return len(got) > 5 and not any(g.K.finish(m, z(x), *x.st[0].picks[0][1:4]) for m, x in got)


def harm(net, move=(), **more):
    """A key is stored with copies that differ, or outside the test."""
    W = World(net, **more)
    return bool(W.generate(move)) and (W.differ() or not all(meets(W.run["s"])))


HONEST = (signs("5 of 7, two slots, packed residues", 12, corrupt=()), signs("the same beside two holders that make no test", 10), signs("single residues, two spares in use", 10, packed=False, zeros=(5, 4000)),
          signs("the turns ahead of rho", 8, early=True), signs("6 of 9, three slots, two of them in bundles", 10, **NINE), signs("7 of 11, f = 1, five slots, with a residue that no line needs", 6, M=11, f=1, k=5, corrupt=(1,)),
          signs("9 of 13, f = 4, three slots", 8, M=13, f=4, k=3, corrupt=(1, 2, 3, 4)))
P = lambda play, *a, **k: [lambda net: play(net, *a, **k)]
TWICE, TOLD = P(known_lines, dealers=(1, 2, 2)), P(known_lines, (1, 2, 2))
TABLE = (
    ("f + 1 dealers", "A3, f + 1 dealers: the key", P(known_lines, dealers=(1, 2))),
    ("distinct in the profile, distinct at the request", "A3, distinct dealers, with B3 on lines: the key", TWICE),
    ("own residue", "A4, a residue for each line: the gaps between 282 pairs of lines", P(shared, True) + P(shared, False)),
    ("own salt", "A6, the own salt: the key, from two runs of one name", P(replayed)),
    ("leave", "A7, the leave of the caller: three runs under a cap of two", P(past_cap)),
    ("formed dealers, distinct at the request", "A8, formed dealers, with B3 on lines: the key", TOLD),
    ("own pass", "A9, the own pass: copies that differ", P(false_copy, "add")),
    ("kept square", "B2, the square is kept: the key", P(open_square)),
    ("mask for each square", "B2, a mask for each square: the key", P(one_square_mask)),
    ("ties", "B5, a tie for each line: copies that differ", P(false_copy, "add")),
    ("coin after the lists", "B5, the coin of the link follows the lists: copies that differ", P(false_copy, "kernel")),
    ("all carries", "B6, all carries: copies that differ", P(false_copy, "carry")),
    ("64 digits", "B7, B10, 64 digits and not 62: a false verdict, with no cheater", P(short_ring)),
    ("lines for s2", "B8, the bits of s2: copies that differ, with no cheater", P(false_copy, corrupt=())),
    ("equal slots", "B8, equal slots: the same", P(false_copy, corrupt=())),
    ("mask for each coefficient", "B8, a mask for each coefficient: the key", P(one_ring_mask)),
    ("weights", "B9, the weight 12: a key outside the test", P(outside)),
    ("own R", "B10, sources for each R_i: Y_1 - Y_2", P(one_mask)),
    ("cap on Y1", "B10, the cap on Y_1: a key outside the test", P(outside, 0)),
    ("cap on Y2", "B10, the cap on Y_2: the same", P(outside, 1)),
    ("product, rho waits", "B10, the product is 1, with the wait in B11: the same", P(outside)),
    ("mask for each turn", "B12, a mask for each value: s1", P(turn_gaps)),
    ("zero slots", "B12, no value in the other slots: s1 from two responses", P(third_slot)),
    ("sign", "B12, the sign at the wrap: a stored key never signs", P(no_signature)))
IDLE = (
    ("distinct in the profile", "distinct dealers in the profile alone", TWICE),
    ("distinct at the request", "distinct dealers at the request alone", TWICE + TOLD),
    ("formed dealers", "formed dealers alone", TOLD + P(known_lines, (1, 2, 3))),
    ("cube", "the test on cubes", P(harm, dict(cube=lambda c, v: c * 2 % q))),
    ("64 sources", "64 sources for R_i, against 62 in the ring of 64", P(short_mask)),
    ("product", "the stop at the product alone", P(outside)),
    ("rho waits", "the wait of rho for the product alone", P(outside) + P(outside, order=("seed", "product"))),
    ("zero mask", "zeros in the other slots of the mask, against uniform values", P(third_slot)))


def values():
    rng = np.random.default_rng(3)
    Y = (rng.integers(0, 9, (100000, 5)) * 16 ** np.arange(5)).sum(1)
    false = lambda f, at=2 ** 20, V=2 ** 23 - 1: int((fold((Y + at - 8191 - f * V) % q + f * V, 8) != Y).sum())      # the honest dealer absorbs the difference
    check("A3, at most 127 dealers: 130 cheaters beside one honest dealer make %d of 100,000 lines false under true ties, and 126 make %d" % (false(130), false(126)), false(130) > 1000 and false(126) == 0)
    V = rng.integers(0, q, (2, len(Y))).sum(0)
    x = [int((fold((Y + at - 8191 - V) % q + V) != Y).sum()) for at in (0, 2 ** 20)]
    check("B4, the constant 2^20: without it %d of 100,000 lines are false among three honest dealers, and with it %d" % tuple(x), x[0] > 1000 and x[1] == 0)


if __name__ == "__main__":
    print("1. Keys that sign, and 2. moves: plays that work with the rule dropped, and under all rules")
    controls(check, TABLE, IDLE, HONEST)
    print("   %d plays in %d rows that work, on %d rules, and %d idle rows with %d plays" % (sum(len(r[2]) for r in TABLE), len(TABLE), len({x for r in TABLE for x in r[0].split(", ")}), len(IDLE), sum(len(r[2]) for r in IDLE)))
    print("3. On values")
    values()
    sys.exit(1 if bad else 0)
