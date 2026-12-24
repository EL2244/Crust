"""Three options of majority Moulin, on messages.

Run:  python3 moulin_options_faults_inputs.py   (about two minutes)

Parties sign under an ML-DSA-65 key at the moduli, fields, widths, noise, window and Pick of majority Moulin. Real: the deal of the new values, of the key's mask and of the mask modulo q of the first rounding pair,
their tests of fit, echoes with tags, the commit point, OpenLong, the six rounds, view tags and encryption, the complaint on the reply to round 5, and the verifier of the package cryptography.
Ideal: the key with its shares, pair keys, the coins of the check and the rest of the batch. The phase of three rounds is cut to its sums and its cover.
The coordinator's list holds c and all factors by coefficient, and other slots of c are those of c + 1 unless a play says otherwise.
Plays run at 3 of 3 and 5 of 5 unless they say otherwise. Party 1 has the fault or the other build. The last lines play limits that the texts state, which work under all rules.
"""
import os
import sys

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")

from _moulin_options_world import *

bad, count, tries = [], dict(tested=0, accepted=0, signed=0), {1: {}, 32: {}}
FULL, SPARE = ((3, 1, (3,)), (5, 2, (4, 5))), ((3, 1, ()), (5, 2, (5,)))          # f cheaters, or one fewer
bump = lambda k, by=1: lambda x, *a: x + by * (np.arange(len(x)) == k % len(x))
wrong = lambda x, *a: bump(7, 7**15)(x) % P
S1, ERR = KEY.s[:1280] % Q, np.arange(1536) * 7919 % Q
NEW = lambda **maps: dict(name="b" * 64, **maps)
SAME = lambda **maps: dict(OLD, **maps)
wider = lambda y: y | (1 - y) * (np.cumsum(1 - y) % 2)
odd = lambda x, ct: bump(1)(x) if ct[0] & 1 else x


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def state(W, R, name): return {c: W.p[c].B[R["bid"]][name] for c in W.bad if c in R["S"]}
def mine(W, R, a, c): return {j: (W.p[j].B[R["bid"]]["hat"][a, :1280] + times(c, W.p[j].B[R["bid"]]["s1"])) % Q for j in W.bad if j in R["S"]}


def response(W, R, k=0): return at(some({j: x[k] for j, x in R["z"].items() if j not in W.bad}, W.f), 0, Q)
def answered(W, R): return [a for a, b in zip(R["c"], at(some(R["b"], W.f), 0, P)) if b == 1] if R["z"] else []
def missing(pts, j, f, m): return (pts[j] - at(some({l: x for l, x in pts.items() if l != j}, f), j, m)) % m


def shown(W, R, off=0):
    """The response of the one attempt of a phase opens from the shares of honest parties."""
    (a, c), pts = list(R["c"].items())[0], {j: x[0] for j, x in R["z"].items() if j not in W.bad}
    return len(pts) > W.f and np.array_equal((at(some(pts, W.f), 0, Q) - times(c[3], off + 0 * S1)) % Q, R["e"].z(a, c[3]))


def rejected(W, bid, off=0, K=16, **how):
    return bool(bid) and any(R["z"] and R["e"].true(a, R["m"])[1] == 0 and np.array_equal(R["c"][a][3], R["e"].true(a, R["m"])[0][3]) and shown(W, R, off) for a in range(K) for R in [W.phase(bid, (a,), **how)])


def steered(W, bid, before=lambda: 0, K=8, **how):
    for a in range(K):
        before()
        R = W.phase(bid, (a,), **how)
        true = R["e"].true(a, R["m"])[0]
        if R["z"] and (not true or true[2] != R["c"][a][2]) and shown(W, R):
            return True


def share(W, bid, j, fault=True, K=8):
    """The share of s1 that party j reads in round 6, from a challenge that is one too high in its first place."""
    for a in sorted(W.C[bid]["free"])[:K]:
        W.p[j].faults.update(dict(slots=bump(0)) if fault else {})
        R = W.phase(bid, (a,))
        W.p[j].faults.clear()
        rest = {l: x[0] for l, x in R["z"].items() if l != j}
        if j in R["z"] and len(rest) > W.f:
            return (R["z"][j][0] - at(some(rest, W.f), j, Q)) % Q, R
    return None, None


def honest(N, f, options, size, S=None):
    def run(W):
        bid, good = W.start(N, f, (), options).prepare(8, S), True
        for a in range(0, 8, size):
            R = W.phase(bid, tuple(range(a, min(8, a + size))))
            b, sig = [R["e"].true(x, R["m"])[1] for x in R["c"]], W.assemble(R)
            good &= list(at(some(R["b"], f), 0, P)) == b and all(len(x) == sum(b) for x in R["z"].values()) and all(KEY.verifies(R["m"], x) for x in sig if x)
            count.update(tested=count["tested"] + len(b), accepted=count["accepted"] + sum(b), signed=count["signed"] + sum(map(bool, sig)))
        return good and not W.refused
    return run


def short(W, size):
    W.start(*size, (10,), True).p[1].faults["symbol s"] = wrong
    bid = W.prepare(16)
    return bool(bid) and any(R["sum"] is not None and R["e"].true(a, R["m"])[1] == 0 and np.array_equal(R["sum"], R["e"].z(a, R["c"][a][3])) for a in range(16) for R in [W.phase(bid, (a,), 3)])


def one_name(W):
    """Both deals under one name: two messages under one pad show the top coefficient of each dealer's polynomial, and so the first values of the output deal.
    Modulo q these are the mask of the first rounding pair, which the coordinator's salt keeps out of the audit. The response on this pair gives s1."""
    W.start(*FULL[1], (10,))
    for _ in range(8):
        bid = W.prepare()
        C, top = W.C[bid], {}
        for i in C["S"]:
            one, two, _, j = seeded(i, C["S"], 2, 3)
            top[i] = mul(C["pieces"][j]["outQ"][i][:432] - C["pieces"][j]["rQ"][i], pow((j - one) * (j - two), -1, Q), Q)
        A = np.stack([sum(mul(x, i**h, Q) for i, x in top.items()) % Q for h in range(3)], 1).ravel()[:1280]
        hat = at({c: (W.p[c].B[bid]["dealt"]["outQ"][:1280] - c * c * A) % Q for c in W.bad}, 0, Q)
        R = W.phase(bid, (0,))
        if R["z"]:
            return np.array_equal(divide(response(W, R) - hat, R["c"][0][3]), KEY.s[:1280])


def moved(pieces, W, e):
    i = next(i for i in pieces[1]["rP"])
    pieces[1]["rP"][i][:len(e)] = (pieces[1]["rP"][i][:len(e)] + e) % P
    return i


def high(W, size):
    W.start(*size, (10,))
    return rejected(W, W.prepare(16, shift=lambda x: moved(x, W, np.array([7**15]))))


def high_q(W):
    """At 3 of 4 a cheater deals a line, and an honest coordinator, which drops the test with the parties, decodes round 6."""
    W.start(4, 1, (3,), (10,))

    def line(x):
        for j in (2, 4):
            x[j]["rQ"][3][0] = (x[j]["rQ"][3][0] + 12345 * (j - 1)) % Q
    bid = W.prepare(8, W.who, shift=line)
    for a in range(8) if bid else ():
        R = W.phase(bid, (a,))
        if R["z"]:
            pts = {j: x[0] for j, x in R["z"].items()}
            return 4 in W.decode(pts | {3: at({1: pts[1], 2: pts[2]}, 3, Q)})


def after_coin(W, size):
    W.start(*size, (10,))

    def late(coin, x):
        i, pw = next(i for i in x[1]["rP"]), powers(coin, 128, P)
        moved(x, W, unknowns([sum(mul(pw[(W.f + 1) * n + h], i**h, P) for h in range(W.f + 1)) % P for n in range(9)], P))
    return rejected(W, W.prepare(16, late=late))


def bare(W, size):
    bid = W.start(*size, (10,)).prepare(8)
    x, _ = share(W, bid, 1)
    C = W.C[bid]
    return np.array_equal((comb(x, C["e"].coin, Q) - C["gate"][1]["rQ"])[1:] % Q, comb(W.p[1].store["s1"], C["e"].coin, Q)[1:])


def place(W, size):
    N, f, bad, S = size
    bid = W.start(N, f, bad, (10,)).prepare(16, S)
    r = {c: W.p[c].B[bid]["dealt"]["rQ"] for c in bad}
    point = lambda j: S.index(j) + 1 if "own index" in W.drop else j
    return rejected(W, bid, at({j: point(j) * at(r, j, Q) % Q for j in S if j not in bad}, 0, Q))


def over_time(W, size, how):
    """One fault at party 1 and a later one at party 2, beside f - 1 cheaters."""
    bid = W.start(*size, (10,)).prepare(12)
    one, _ = share(W, bid, 1, K=6)
    W.now += 2 * LIFE
    two, R = share(W, bid if how == "batch" else W.prepare(8), 2)
    if two is None:
        return False
    pts = {1: one, 2: two} | (state(W, R, "s1") if how != "one value" else {c: W.p[c].store["s1"] for c in W.bad})
    if how == "one value":
        d = centre(at({j: (x - x[0]) % Q for j, x in pts.items()}, 0, Q), Q)
        return np.array_equal((d - d.min() - 4) % Q, S1)
    return np.array_equal(at(pts, 0, Q), S1)


def gamma(W, size):
    W.start(*size, (10,))
    W.rush, pts = (), {}
    for j in (1, 2):
        W.p[j].faults["v"] = bump(-1)
        bid = W.prepare()
        own = {c: W.p[c].B[bid]["gam"][127:] for c in W.bad}
        R = W.phase(bid, (0,))
        pts[j] = (R["sent"][j] - at(some({l: x for l, x in R["sent"].items() if l != j}, W.f), j, P)) % P
    return at(pts | own, 0, P)[0] == GAMMA[127]


def symbol_s(W, size, rush=(), lie=None):
    W.start(*size, (10,)).p[1].faults["symbol s"] = wrong
    W.rush += rush
    return rejected(W, W.prepare(16), lie=lie)


def symbol_w(W, size, rush=(), chosen=False):
    bid = W.start(*size, (10,)).prepare(8)
    W.rush += rush
    basis = coefficients({j: np.array([int(j == 1)]) for j in range(1, W.f + 2)}, W.f, Q, W.f + 1)

    def cancel(x, B):
        pw = powers(B["start"], 1536, Q)
        e = unknowns([sum(mul(pw[(W.f + 1) * g + k], basis[k], Q) for k in range(W.f + 1)) % Q for g in range(17)], Q)
        return (x + np.r_[e, np.zeros(len(x) - 17, np.int64)]) % Q
    return steered(W, bid, lambda: W.p[1].faults.update({"symbol w": cancel if chosen else lambda x, B: (x + Q // 3) % Q}))


def searched(W, size, n):
    """Two chosen symbols of w in a phase of n attempts, whose errors cancel in the combination if the power 1,488 n of a weight from the base field is 1.
    This number divides q - 1. The coordinator knows all true symbols, and tries errors on the hash until such a weight comes."""
    bid = W.start(*size, (10,)).prepare(32)
    gap, near = 1488 * n // (W.f + 1), list(range(1, W.f + 2))

    def search(x, B):
        true = {j: symbols(W.seen, j, W.f, Q) for j in W.who}
        for t in range(1, 10**5):
            y = {j: dict(y=v.copy()) for j, v in true.items()}
            for j in (1, *W.bad):
                y[j]["y"][[0, gap]] = (true[j][[0, gap]] + np.array([t, -t]) * 1000003 % Q * lagrange(1, near, Q, j)) % Q
            if pow(int(powers(H(B["th"], y), 1, Q)[0, 0]), 1488 * n, Q) == 1:
                tries[n][B["th"]] = t
                return y[1]["y"]
    for a in range(0, 32, n):
        W.p[1].faults["symbol w"] = search
        R = W.phase(bid, tuple(range(a, a + n)))
        false = lambda x, true: not true or true[2] != R["c"][x][2]
        if any(false(x, R["e"].true(x, R["m"])[0]) and np.array_equal(response(W, R, k), R["e"].z(x, R["c"][x][3])) for k, x in enumerate(answered(W, R))):
            return True


def unfit(W, size):
    """A cheater's share moves the value at 0 to the combination of the false vector."""
    def lie(what, x, j):
        c, want = W.bad[0], W.p[W.bad[0]].B[b"batch 0"]["read"]["cs"]
        pts = {l: y["cs"] for l, y in x.items()}
        x[c]["cs"] = (pts[c] + mul(want - at(pts, 0, P), pow(lagrange(c, list(pts), P), -1, P), P)) % P
        return x
    return symbol_s(W, size, lie=lie)


def untagged(W, size):
    """The coordinator hands each party a list of its own, on a polynomial through the own share and the false value."""
    W.start(*size, (10,)).p[1].faults["symbol s"] = wrong
    bid = W.prepare(4)

    def lie(what, x, j):
        want = W.p[W.bad[0]].B[bid]["read"]["cs"]
        pts = {0: want, j: x[j]["cs"]} | {c: x[c]["cs"] for c in W.bad[1:]}
        return {l: y | dict(cs=at(pts, l, P)) for l, y in x.items()}
    R = W.phase(bid, (0,), lie=lie, stop=5)
    good = {j: x for j, x in R["b"].items() if j not in W.bad}
    return len(good) > W.f and R["v"][0] != R["e"].true(0, R["m"])[2] and at(some(good, W.f), 0, P)[0] == R["e"].cells[0] @ admitted(int(R["v"][0]))


def false_w(W, size):
    bid = W.start(*size, (11,)).prepare(8)
    return steered(W, bid, early=lambda w, j, pick: (w + ERR) % Q)


def split_w(W, size):
    """Only party 1 gets a false early vector. Shares of round 4 leave on two challenges."""
    bid = W.start(*size, (11,)).prepare(8)
    for a in range(8):
        R = W.phase(bid, (a,), early=lambda w, j, pick: (w + ERR * (j == 1)) % Q)
        true = R["e"].true(a, R["m"])[0]
        if "sent" in R and true and true[2] != R["c"][a][2]:
            return True


def other_auto(W, size, again=False):
    """A build whose correlation differs on half of all challenges shows a value of Gamma in round 4. Without the rule of one pick, a second pick takes the place of the refusal."""
    bid = W.start(*size, (11,), builds={1: SAME(auto=odd)}).prepare(12)
    W.rush = ("y",)
    calm = lambda w, j, pick: next(y for k in range(1, 99) for y in [(w + k * ERR) % Q] if all(not c[2][0] & 1 for c in pick(y).values()) and pick(y))
    for a in range(12):
        own = {c: W.p[c].B[bid]["gam"][1:2] for c in W.bad}
        R = W.phase(bid, (a,), early=calm if again else None)
        if "sent" in R and R["c"][a][2][0] & 1:
            d = (R["sent"][1] - at(some({l: x for l, x in R["sent"].items() if l != 1}, W.f), 1, P)) % P
            return d.any() and at({1: mul(d, pow(-24, -1, P), P)} | own, 0, P)[0] == GAMMA[1]


def other_s(W, size, **maps): return rejected(W, W.start(*size, (11,), builds={1: SAME(**maps)}).prepare(16))


def last_product(W, size, options, build, fault=False, names={}, change=None):
    W.start(*size, options, builds={} if change else {1: build})
    W.releases = {build["name"]: build}
    if change == "before":
        W.p[1].upgrade(build=build["name"])
    bid = W.prepare(8, names=names)
    if change == "after":
        W.p[1].upgrade(build=build["name"])
    x, R = share(W, bid, 1, fault) if bid else (None, None)
    return x is not None and np.array_equal(at({1: x} | state(W, R, "s1"), 0, Q), S1)


def other_cells(W, size, how=None):
    """A build that admits more cells. Its share of round 5 is read, and gives the sum over these cells, on an attempt that the true cells reject."""
    bid = W.start(*size, (3, 11) if how == "answer" else (11,), builds={1: SAME(cells=wider)}).prepare(32)
    for a in range(32):
        R = W.phase(bid, (a,), who=W.bad if how == "who" else None, stop=5)
        if "five" not in R:
            continue
        cells, got, x = wider(admitted(int(R["v"][0]))), R["five"], R["b"].get(1)
        own = {c: np.array([W.p[c].B[bid]["cells"][a] @ cells % P]) for c in W.bad}
        if not (R["e"].true(a, R["m"])[1] == 0 and R["e"].cells[a] @ cells == 1):
            continue
        tags, th, h = W.tags_for(1, got, 5) if "view" in got[1] else {}, W.public[1]["th"], W.public[1].get("h")
        good = [l for l in tags if l not in W.bad]
        if how == "tags" and "tags" in got[1]:
            c = W.bad[0]
            fit = [y for b in (0, 1) for y in [at({0: np.array([b])} | own, 1, P)] if got[1]["tags"][c] == tag(W.p[c].store["pair"][1], "acc", 1, c, th, dict(b=y))]
            x = fit[0] if len(fit) == 1 else None
        if how == "answer":
            sig = W.p[1].answer(bid=bid, to=W.bad[0]).get("clear")
            fit = [y for b in (0, 1) for y in [at({0: np.array([b])} | own, 1, P)] if W.valid(W.vk[1], sig, "tuple", "acc", 1, W.bad[0], th, dict(b=y))]
            x = fit[0] if len(fit) == 1 else None
        if how == "mirror":
            x = W.open(1, got[1], tags | {l: got[1]["view"][l] for l in good})
        if how == "search":
            tries = (W.open(1, got[1], tags | {l: t.to_bytes(2, "little").ljust(width(W), b"\0") if l == good[0] else bytes(width(W)) for l in good}) for t in range(2**16))
            x = next((y for y in tries if y), None)
        if how == "complaint":
            said = W.p[1].back(bid=bid, handed=tags)
            x = said and said["key"] and W.open(1, got[1], tags | {said["complaint"]: view(W, said["key"], said["complaint"], 1, th, 5, h)})
        x = np.frombuffer(x[:8], np.int64) if isinstance(x, bytes) else x
        return x is not None and at({1: x} | own, 0, P)[0] == 1


def guessed(W, size):
    """The same build. No body of round 5 opens, and the coordinator lists the shares that fit the sum 1, with the tags that it holds. A complaint shows that Own passed.
    The play works if party 1 complains where the sum over its cells is 1 and is silent where it is 0, on attempts that the true cells reject."""
    W.start(*size, (11,), builds={1: SAME(cells=wider)})
    said = {}
    for want in (1, 0):
        bid = W.prepare(32)
        for a in range(32):
            R = W.phase(bid, (a,), stop=5)
            cells = wider(admitted(int(R["v"][0]))) if "five" in R else None
            if cells is None or R["b"] or R["e"].true(a, R["m"])[1] or R["e"].cells[a] @ cells != want:
                continue
            own = {c: np.array([W.p[c].B[bid]["cells"][a] @ cells % P]) for c in W.bad}
            b = {l: at({0: np.array([1])} | own, l, P) for l in R["S"]}
            tags = {l: {1: tag(W.p[l].store["pair"][1], "acc", l, 1, W.public[1]["th"], dict(b=b[l])) if l in W.bad else bytes(32)} for l in R["S"]}
            said[want] = W.relay_one(bid, b, tags, 1, dict(total=functools.reduce(xor, R["handed"][1].values())))
            break
    return len(said) == 2 and bool(said[1]) and not said[0]


def lax(W, size):
    """A build that skips Own on the reply to round 5. The coordinator replaces its share of b, and the cheaters fit the list to the value 1."""
    bid = W.start(*size, (11,), builds={1: SAME(own=lambda ok, label: ok or label == "acc")}).prepare(16)
    one = lambda b: {l: at({0: np.array([1])} | {j: b[j] for j in range(2, W.f + 2)}, l, P) for l in b}
    return rejected(W, bid, bits=one)


def other_accept(W, size):
    bid = W.start(*size, (11,), builds={1: SAME(accept=lambda x: True)}).prepare(16)
    for a in range(0, 16, 2):
        R = W.phase(bid, (a, a + 1))
        b = [R["e"].true(x, R["m"])[1] for x in R["c"]]
        if sorted(b) == [0, 1] and 1 in R["z"]:
            x, c = list(R["c"].items())[b.index(0)]
            return np.array_equal(at({1: R["z"][1][b.index(0)]} | mine(W, R, x, c[3]), 0, Q), R["e"].z(x, c[3]))


def false_tag(W, size, round_):
    """One cheater sends party 1 a false view tag, and an honest coordinator judges the round."""
    bid = W.start(*size, (11,)).prepare(8)
    for a in range(8):
        R = W.phase(bid, (a,), stop=round_)
        got = R["five"] if round_ == 5 else R["six"]
        if got:
            got[W.bad[0]]["view"][1] = bytes(width(W))
            return 1 in W.judge(R, got, round_)


def late_answer(W):
    """An answer of option 3 on round 5, asked after round 6, opens to the coordinator and verifies."""
    bid = W.start(3, 1, (), (3, 11)).prepare()
    R = W.phase(bid, (0, 1))
    x = lock(W, W.p[1].answer(bid=bid, to=2)["body"], ("answer", 2, R["th"]), 1, R["handed"][1])
    return not any(x[:48]) and W.valid(W.vk[1], x[48:], "tuple", "acc", 1, 2, R["th"], dict(b=R["b"][1]))


def opened(W, size, options, fault=True):
    """One wrong symbol at the key's entry in each of two batches. Among the attempts that reach round 5 it counts those that the true values reject and whose response opens,
    and all that the true values reject. Last it counts the phases that reach round 4 and those that reach round 5."""
    W.start(*size, options)
    out = np.zeros(4, int)
    for _ in range(2):
        W.p[1].faults.update({"symbol s": wrong} if fault else {})
        bid = W.prepare(32, W.who)
        for a in range(32) if bid else ():
            R = W.phase(bid, (a,))
            no = "five" in R and R["e"].true(a, R["m"])[1] == 0
            out += [no and bool(R["z"]) and shown(W, R), no, "sent" in R, "five" in R]
    return out


def first_s(W, size, hit):
    W.start(*size, (10, 11)).p[1].faults.update({"first s": wrong} if hit else {})
    W.rush += ("vec", "cs")
    return rejected(W, W.prepare(16))


def element(W, size, hit):
    """A wrong symbol at the key's entry, and a chosen error in the element of the one phase that takes all attempts."""
    W.start(*size, (10, 11)).p[1].faults["symbol s"] = wrong
    W.rush += ("cs",)
    bid = W.prepare(16)
    C = W.C[bid]
    off = (C["st"] - at(some({j: x["vec"] for j, x in C["entry"].items()}, W.f), 0, P)) % P
    W.p[1].faults.update(dict(cs=lambda x, th: (x + mul(comb(off, th, P), pow(lagrange(1, range(1, W.f + 2), P), -1, P), P)) % P) if hit else {})
    R = W.phase(bid, tuple(range(16)))
    return any(R["e"].true(a, R["m"])[1] == 0 and np.array_equal(response(W, R, k), R["e"].z(a, R["c"][a][3])) for k, a in enumerate(answered(W, R)))


def after_tags(W, size, hit):
    bid = W.start(*size, (10, 11)).prepare()
    W.rush, own = ("y",), state(W, dict(bid=bid, S=W.who), "gam")
    W.p[1].faults.update(dict(v=bump(-1)) if hit else {})
    R = W.phase(bid, (0,))
    return at({1: missing(R["sent"], 1, W.f, P)} | {c: x[127:] for c, x in own.items()}, 0, P)[0] == GAMMA[127]


def product(W, size, hit):
    """A build whose product in round 2 adds the first polynomial of the mask to the first row. The release then gives the first polynomial of s1."""
    more = lambda w, y: (w + y[:, :1536] * (np.arange(1536) < 256)) % Q
    bid = W.start(*size, (10, 11), builds={1: SAME(image=more)} if hit else {}).prepare(8)
    W.rush += ("vec", "cw")
    for a in range(8):
        own = state(W, dict(bid=bid, S=W.who), "hat")
        R = W.phase(bid, (a,))
        if R["z"]:
            hat = at({1: missing(R["vec"], 1, W.f, Q)[:256]} | {c: x[a, :256] for c, x in own.items()}, 0, Q)
            return np.array_equal(divide(response(W, R)[:256] - hat, R["c"][a][3]), KEY.s[:256])


def one_pair(W, size, hit):
    """A build that keeps the mask modulo q of one rounding pair for two attempts, at the commit point."""
    bid = W.start(*size, (10, 11), builds={1: SAME(pairs=lambda y: y[np.arange(len(y)) | 1])} if hit else {}).prepare(24)
    W.rush += ("vec", "cw")
    for a in range(0, 24, 2):
        R, T = W.phase(bid, (a,)), W.phase(bid, (a + 1,))
        if R["z"] and T["z"]:
            c = R["c"][a][3] - T["c"][a + 1][3]
            d = at({1: R["z"][1][0] - T["z"][1][0]} | {j: times(c, x) for j, x in state(W, R, "s1").items()}, 0, Q)
            return np.array_equal(divide(d, c), KEY.s[:1280])


def one_slot(W, size, hit):
    """Beside option 11 the coordinator names three rounds, or six in the control, for a build that differs in one slot of c. The response is short, which fixes the error of the last sum.
    In six rounds the error would show in the share of the response."""
    turn = np.array([pow(1753, i, Q) for i in range(256)])
    unit = np.array([pow(256 * int(x), -1, Q) for x in turn])
    slot = lambda x: (x.reshape(-1, 256) % Q * turn % Q).sum(1) % Q
    bid = W.start(*size, (11,), True, builds={1: SAME(slots=lambda c: (c + unit) % Q)}).prepare(8)
    own = {c: slot(x) for c, x in state(W, dict(bid=bid, S=W.who), "s1").items()}
    for a in range(8):
        R = W.phase(bid, (a,), 3 if hit else 6)
        if 1 in R["z"]:
            return np.array_equal(at({1: missing({j: x[0] for j, x in R["z"].items()}, 1, W.f, Q)[::256] * 256 % Q} | own, 0, Q), slot(KEY.s[:1280]))
        if R.get("sum") is None:
            continue
        found = []
        for d in ((R["sum"] + R["e"].pub[a, :1280] + Offsets.vector(R["c"][a][0])) % Q).reshape(5, 256):
            t = (d[0] - np.arange(-2**19, 2**19)) * 256 % Q
            for i in range(1, 32):
                t = t[np.abs(centre(d[i] - t * unit[i], Q)) < 2**19]
            found += list(t)
        if len(found) == 5:
            return np.array_equal(at({1: mul(found, pow(lagrange(1, W.who, Q), -1, Q), Q)} | own, 0, Q), slot(KEY.s[:1280]))


def pairs(W, size, hit):
    """An honest coordinator judges round 5. Each cheater spoils its body and complains of party 2, and so does a build that admits more cells."""
    bid = W.start(*size, (11,), builds={1: SAME(cells=wider)} if hit else {}).prepare()
    R = W.phase(bid, (0,), stop=5)
    got = {j: x | dict(body=bytes(len(x["body"]))) if j in W.bad else x for j, x in R["five"].items()}
    return 2 in W.judge(R, got, 5, 2)


def one_release(W, size, hit): return last_product(W, size, (12,), SAME(slots=slots) if hit else OLD)


on = lambda f, sizes, *a, **k: [lambda W, s=s: f(W, s, *a, **k) for s in sizes]
slots = bump(0)
TABLE = (("six rounds only", "six rounds only: a rejected response, after one wrong symbol at the key's entry", on(short, FULL)),
         ("deals of their own", "deals of their own: s1, with no fault, at 5 of 5", [one_name]),
         ("dealt before the coin", "dealt before the coin: a rejected response, with no fault", on(after_coin, FULL)),
         ("degree modulo P", "the degree modulo P: the same", on(high, FULL)),
         ("own index", "the own index: the same, at 3 of 4 and 5 of 6", on(place, ((4, 1, (2,), (1, 2, 4)), (6, 2, (2, 3), (1, 2, 3, 4, 6))))),
         ("degree modulo q", "the degree modulo q: an honest party named, at 3 of 4", [high_q]),
         ("blind in the field", "a blind in the field: 15 equations in a stored share, after one fault", on(bare, SPARE)),
         ("a value for each coefficient", "a value for each coefficient: s1, after faults in two batches", on(over_time, SPARE, "one value")),
         ("round 6 reads the new share", "round 6 reads the new share: the same", on(over_time, SPARE, "two")),
         ("new for each batch", "new for each batch: the same", on(over_time, SPARE, "two")),
         ("expiry", "expiry: s1, after two faults at two times", on(over_time, SPARE, "batch")),
         ("round 4 reads the new share", "round 4 reads the new share: a value of Gamma, after faults in two batches", on(gamma, SPARE)),
         ("check on the difference", "the check covers the opened difference: a rejected response, after one wrong symbol", on(symbol_s, FULL)),
         ("check on w", "it covers w: a response on a steered challenge", on(symbol_w, FULL)),
         ("first message", "on the first message: both", on(symbol_s, FULL, ("cs",)) + on(symbol_w, FULL, ("cw",))),
         ("weights after round 3", "weights after round 3: a response on a steered challenge, after 17 chosen symbols", on(symbol_w, FULL, chosen=True)),
         ("weight in the whole field", "the weight modulo q in the whole field: the same, after two chosen symbols and a search on the hash, in phases of 1 and of 32 attempts", on(searched, FULL, 1) + on(searched, FULL, 32)),
         ("fit of the check", "its fit: a rejected response", on(unfit, FULL)),
         ("equal to the vector", "its equality: the same", on(symbol_s, FULL)),
         ("under the tags", "under the tags: the bit on a false v", on(untagged, FULL)),
         ("early vector tested", "the early vector tested: a response on a steered challenge, with no fault", on(false_w, FULL)),
         ("one pick", "one pick: a value of Gamma", on(other_auto, FULL, True)),
         ("label of round 3", "the label of round 3: the same", on(other_auto, FULL)),
         ("factors of v, c and its correlation", "the factors on u' and Gamma and the correlation in the list: the same", on(other_auto, FULL)),
         ("factors on x", "the factors on x in the list: a rejected response", on(other_s, FULL, factors=lambda F: bump(300, 7**15)(F) % P)),
         ("factors of v", "the factors on u' and Gamma in the list: the same", on(other_s, FULL, factors=lambda F: bump(5, 7**15)(F) % P) + on(other_s, FULL, factors=lambda F: bump(-3, 7**15)(F) % P)),
         ("the opened difference, factors on x", "the opened difference and these factors: the same", on(other_s, FULL, s=wrong)),
         ("slots of c", "the slots of c in the list: s1", on(last_product, FULL, (11,), SAME(slots=slots))),
         ("one route", "one route in round 6, which no step tests: the same, from a build that multiplies by a second array", on(last_product, FULL, (11,), SAME(route=slots))),
         ("list read anew", "the list read anew: the same, after one fault", on(last_product, FULL, (11,), OLD, True)),
         ("round 6 sealed", "round 6 encrypted: the same", on(last_product, FULL, (11,), OLD, True)),
         ("attempts answered", "the attempts that round 6 answers: a rejected response", on(other_accept, FULL)),
         ("echo tags tested in round 5", "echo tags tested beside the view tags of round 5: the same, from a build that skips Own on this reply", on(lax, FULL)),
         ("round 5 sealed", "round 5 encrypted: the sum over other cells", on(other_cells, FULL)),
         ("cells", "the cells in the view tags: the same", on(other_cells, FULL)),
         ("taggers from the batch", "taggers from the batch: the same", on(other_cells, FULL, "who")),
         ("keys that never open", "keys that never open: the same, at 3 of 3", on(other_cells, FULL[:1], "complaint")),
         ("echo tags inside", "echo tags inside: the same", on(other_cells, FULL, "tags")),
         ("answers under the view tags", "answers of option 3 under the view tags: the same", on(other_cells, FULL, "answer")),
         ("tags of 48 bytes", "tags of 48 bytes: the same, by a search on 2 bytes", on(other_cells, FULL, "search")),
         ("both ends in order", "both ends in order: the same", on(other_cells, FULL, "mirror")),
         ("sum of tags", "the test of the sum of view tags: the same, from a complaint after Own", on(guessed, FULL)),
         ("zero bytes", "zero bytes: an honest party named", on(false_tag, FULL, 5)),
         ("hashes in the last message", "hashes in the last message: the same", on(false_tag, FULL, 6)),
         ("release tested", "the release tested: s1", on(last_product, FULL, (12,), NEW(slots=slots))),
         ("release from the build", "the release from the running build: the same", on(last_product, FULL, (12,), NEW(slots=slots), change="before")),
         ("release in rid", "the release in rid: the same", on(last_product, FULL, (12,), NEW(slots=slots), names={1: first({12}, False, "b" * 64)})),
         ("no batch crosses an upgrade", "no batch crosses an upgrade: the same", on(last_product, FULL, (12,), NEW(slots=slots), change="after")))
IDLE = (("c and its correlation", "c and its correlation in the list", on(other_auto, FULL)),
        ("the opened difference", "the opened difference in the list", on(other_s, FULL, s=wrong)),
        ("v and b", "v and b in the view tags", on(other_cells, FULL) + on(other_accept, FULL)),
        ("early vector in th", "the early vector in the transcript hash", on(split_w, FULL)))
HONEST = [honest(3, 1, (10,), 1), honest(5, 2, (10,), 3), honest(4, 1, (10, 12), 2, (1, 2, 3, 4)), honest(3, 1, (11,), 2), honest(7, 3, (11,), 8), honest(6, 2, (10, 11, 12), 4, (1, 3, 4, 5, 6)), honest(7, 2, (10, 11), 3, (1, 2, 3, 4, 5, 6, 7))]

controls(check, TABLE, IDLE, HONEST, World)
apart = lambda *drop: sum(bool(p(World(i, ("label of round 3", "early vector tested", *drop)))) for i, p in enumerate(on(split_w, FULL)))
check("control of the last idle row: without the label of round 3 and the test of the early vector, shares of round 4 leave on two challenges in %d of 2, and in %d of 2 without this rule too" % (apart(), apart("early vector in th")),
      apart() == 0 and apart("early vector in th") == 2)
check("in honest runs %(tested)d attempts were tested, %(accepted)d were accepted, and the stock verifier took %(signed)d signatures" % count, count["signed"] > 0)
check("an answer of option 3 on round 5, asked after round 6, opens and verifies", late_answer(World(5)))
for n, x in tries.items():
    check("in phases of %d, %d of the q weights pass both errors, so a search takes %d calls of the hash on average; %d searches took %d to %d"
          % (n, np.gcd(1488 * n, Q - 1), Q // (1488 * n), len(x), min(x.values()), max(x.values())), (Q - 1) % (1488 * n) == 0 and max(x.values()) < 10 * Q // (1488 * n))
total = lambda sizes, *a: sum(opened(World(i), s, *a) for i, s in enumerate(sizes))
base, sealed, second, sound, wide = total(FULL, ()), total(FULL, (11,)), total(FULL, (10,)), total(FULL, (), False), total(((4, 1, (4,)), (6, 2, (5, 6))), ())
check("one wrong symbol at the key's entry: %d of %d rejected responses open with no option, and %d of %d under option 11" % (*base[:2], *sealed[:2]), base[0] > 0 and sealed[0] > 0)
check("controls: %d of %d with no fault, under option 10 each of %d batches drops on its first reply to round 4, and among 2f + 2 signers no batch gets ready" % (*sound[:2], second[2]),
      sound[0] == second[3] == wide[2] == 0 and second[2] == 4)
LIMITS = (("options 10 and 11, a wrong value in the first message of the key's entry: a rejected response", first_s),
          ("options 10 and 11, a wrong symbol and a second, chosen fault in the element of round 4: the same", element),
          ("options 10 and 11, a factor that changes after the tags of round 3: a value of Gamma", after_tags),
          ("options 10 and 11, another product in round 2: the first polynomial of s1", product),
          ("options 10 and 11, the mask modulo q of one rounding pair for two attempts: s1", one_pair),
          ("option 11 beside three rounds, one other slot of c: this slot of s1", one_slot),
          ("option 11, a build that admits more cells: a sound party stands in more than f pairs", pairs),
          ("option 12, one release that takes other slots of c on one machine: s1", one_release))
for text, play in LIMITS:
    hit, miss = (sum(bool(play(World(i), s, x)) for i, s in enumerate(FULL)) for x in (True, False))
    check("limit, under all rules of %s: %d of 2, and %d in the control" % (text, hit, miss), hit > 0 and miss == 0)
sys.exit(bool(bad))
