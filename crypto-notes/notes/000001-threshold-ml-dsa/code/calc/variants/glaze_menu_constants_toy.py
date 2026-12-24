#!/usr/bin/env python3
"""Plays on the finer relation (proofs/glaze-menu.md, Table C1 and Lemma C3), and honest runs for a stock verifier. glaze_menu_constants_releases.py has the plays on omega^2 and the comb.
Run: python3 glaze_menu_constants_toy.py   (from code/calc/variants; needs numpy, scipy, mpmath, numba and cryptography; about five minutes)

All runs take row 451. A verifier takes a leaf, then a toss, and then a proof at full size on dealt tags. It forms challenge, shifts, rotation and coins from the seed of the toss.
The toss, the hash for challenges, the matrix G of the test of shortness and the tags are ideal. A play that is granted rows of G draws each row until it is short on its vector, and a line prices this.
The judge reads Lemma C3 (a) on leaf, challenge and rounded rotation: it gives the nats by which a score lies outside all scores of its shell, margin included.
The 22 false witnesses are those of lasting_samples_relation.py, which move leaf and shifts in place of the searches that their lines name as granted.
Five of them pass on a wider range, and the others with a test or a column dropped.
Honest runs are those of glaze_sized_inputs.py, with the steering of J, the dealt stand-in for rests of _sized_real.py and no end of the chain, at the reserve of the row and on the new comb.
"""
import _lasting_samples_relation as sa
import glaze_sized_inputs as base
from _glaze_menu_bound import ROOTS
from _glaze_menu_join import *
from _inputs_kit import H, Party, Refused, controls, step
from _menu_finer_relation import core, plays

ROW = made(*LISTED[0])
KINDS_ = {"finer": (core, 15, 64), "base": (sa, 13, 16)}
LEAF, FIRST, (M0, _, B), C_T = ("a", "kappa", "bits", "E", "mu"), ("y", "e", "g"), ROW.derived, round(constant(ROW.big_b, ROW.wide) / UNIT)
stream = lambda *x: np.random.default_rng(int.from_bytes(H(*x)[:8], "little"))
exact = lambda x: np.array([int(t) for t in x], object)


@functools.lru_cache(4)
def rotation(toss):
    q, t = np.linalg.qr(stream(toss, "rotation").standard_normal((257, 257)))
    return q * np.sign(np.diag(t))


def rounded(toss, kind):
    """One matrix for both kinds. The coins that round and split it name the kind."""
    _, bits, split = KINDS_[kind]
    return np.floor(rotation(toss) * 2 ** bits + stream(toss, "round", kind).random((257, 257))).astype(np.int64), stream(toss, "split", kind).integers(0, split, (257, 257))


def formed(toss, k, kind="finer", coins=None):
    """The public values of attempt k of the block on this toss."""
    (rel, _, split), (o, u), g = KINDS_[kind], rounded(toss, kind), stream(toss, k, "attempt")
    o1 = (o + (u if coins is None else coins)) // split
    return dict(row=ROW, spec=rel.ranges(ROW), c_t=C_T, o1=o1, o2=o - split * o1, shift=[int(x) for x in g.integers(0, 32, 2)], lam=[int(x) for x in g.integers(0, P, 4)], turn=rel.turn(challenge(toss, k)))


def challenge(toss, k):
    g = stream(toss, k, "challenge")
    while True:
        c = np.zeros(256, np.int64)
        c[g.choice(256, 49, replace=False)] = g.choice([-1, 1], 49)
        if ((abs(c @ ROOTS) ** 2 - 49) ** 2).mean() <= 44.76 ** 2:
            return c


class Verifier(Party):
    @step("leaf")
    def list(s, leaf): s.leaf = leaf; return True

    @step("toss")
    def toss(s, toss): s.seed = toss; return True

    @step("k", "o", "l", "z", "w", "kind?", "coins?")
    def accept(s, k, o, l, z, w, kind=None, coins=None):
        """Leaf and w stand for the committed values, from which the check deals tags and keys."""
        kind = "finer" if s.keeps("relation from the record") or kind is None else kind
        coins, (rel, _, split), w = None if s.keeps("coins from the toss") else coins, KINDS_[kind], dict(w, **s.leaf)
        if coins is not None and not ((0 <= coins) & (coins < split)).all():
            raise Refused("range")
        st = formed(s.seed, k, kind, coins)
        if any(len(w[n]) != len(st["spec"][n][0]) for n in st["spec"]) or len(z) != rel.ROWS_G:
            raise Refused("counts")
        return rel.accepted(w, dict(st, o=o, l=l, z=z, G=s.net.test[H([w[n] for n in LEAF + FIRST])]), s.net.rng)


def off(st, w):
    """The judge. It gives infinity where Lemma X12 admits no score."""
    for d in range(1, 8):
        a, kappa = (exact(core.centred([d * t for t in w[n]])) for n in ("a", "kappa"))
        if a @ a + kappa @ kappa < 0.49 * P:
            break
    else:
        return math.inf
    u = st["turn"].astype(object) @ kappa
    room, odd = divmod(d * d * B * B - u @ u, d * d)
    if a @ a > (d * core.NORM) ** 2 or 2 * kappa @ kappa - kappa[0] ** 2 > d * d * (B * B // 49) or room < 0 or odd or set(w["bits"]) - {0, 1}:
        return math.inf
    inner = np.append(u, d * math.isqrt(room)) @ ((64 * st["o1"] + st["o2"]).astype(object) @ a) / (d * d * 2 ** 23)
    s = core.shell(dict(st, j=[sum(x << i for i, x in enumerate(w["bits"][p:p + 5])) for p in (0, 5)]))
    r = np.arange(core.LO[s], core.HI[s] + 1.0)
    return max(0.0, (abs(core.centred([st["o"] - w["E"][0]])[0] - (C_T - M0 * r * inner - ROW.m1 * r * r)) - (ROW.slack + M0 * r + 1)).min() * UNIT)


def proof(toss, k, leaf, rng, kind="finer", coins=None, **how):
    """A proof on a leaf that stood before the toss. It gives the leaf, the message, the matrix G and the verdict of the judge."""
    st = dict(formed(toss, k, kind, coins), **leaf)
    w = {n: [int(x) for x in v] for n, v in KINDS_[kind][0].witness(st, rng, E=leaf["E"], mu=leaf["mu"], **how)[0].items()}
    m = dict(k=k, o=st["o"], l=st["l"], z=[int(x) for x in st["z"]], w={n: v for n, v in w.items() if n not in LEAF}, kind=kind, coins=coins)
    return toss, {n: w[n] for n in LEAF}, m, st["G"], off(dict(formed(toss, k), o=st["o"]), w)


def taken(n, x, toss=None):
    v, n.test = Verifier(n, "v"), {H([x[1][k] for k in LEAF] + [x[2]["w"][k] for k in FIRST]): x[3]}
    return bool(v.list(leaf=x[1]) and v.toss(toss=x[0] if toss is None else toss) and v.accept(**x[2]))


def drawn(rel, seed):
    rng = np.random.default_rng(seed)
    st = rel.scene(ROW, rng)
    return dict(a=st["a"], kappa=st["kappa"], j=st["j"], E=[int(rng.integers(0, P))], mu=[int(x) for x in rng.integers(0, P, 4)]), rng


@functools.cache
def honest_proof(toss): return proof(toss, 0, *drawn(core, toss))


@functools.cache
def two_kinds(toss):
    """One leaf with a direction of 12 bits, proved under each kind at one radius, and the score of the other kind spelled in the finer relation."""
    leaf, rng = drawn(sa, toss)
    r = sa.LO[sa.shell(dict(formed(toss, 0), **leaf))]
    how = lambda rel: dict(r=r, gap=plays.two_squares(rel.NORM ** 2 - int(leaf["a"] @ leaf["a"]), 63, 1))
    one, two = proof(toss, 0, leaf, rng, slack=0, **how(core)), proof(toss, 0, leaf, rng, "base", slack=0, **how(sa))
    return one, two, proof(toss, 0, leaf, rng, o=two[2]["o"], **how(core)), abs(core.centred([one[2]["o"] - two[2]["o"]])[0]) * UNIT


@functools.cache
def parted(d):
    """A leaf over the denominator d, with a flat direction and a kappa that is spread over its coefficients, and the roots for its two norms."""
    leaf, rng = drawn(core, d)
    while True:
        a, kappa = d * 510 * rng.choice([-1, 1], 257) + rng.integers(-d, d + 1, 257), rng.standard_normal(128)
        kappa = np.rint(kappa * d * B / 7 * sqrt(0.9 / (2 * kappa @ kappa - kappa[0] ** 2))).astype(np.int64)
        rest = d * d * (B * B // 49) - 2 * int(kappa @ kappa) + int(kappa[0]) ** 2
        if int(a @ a) % d:
            third = next(t for t in range(math.isqrt(rest) - 300, 0, -1) if (rest - t * t) % d)
            gap, kgap = plays.two_squares((d * core.NORM) ** 2 - int(a @ a), 63, d), plays.two_squares(rest - third * third, 31, d)
            if gap and kgap:
                return dict(leaf, a=a, kappa=kappa), dict(d=d, granted=True, gap=gap, kgap=([third] + kgap[0], kgap[1]))


def attempts(d):
    """Attempts on this leaf, twelve for each toss, at which the equation on the pad has an integer root."""
    leaf, _ = parted(d)
    for i in itertools.count():
        toss, k = 1000 * d + i // 12, i % 12
        u = core.turn(challenge(toss, k)) @ leaf["kappa"]
        if int(u @ u) % (d * d) == 0 and u @ u <= (d * B) ** 2:
            yield i + 1, toss, k, np.append(u, d * math.isqrt(B * B - int(u @ u) // (d * d))), *rounded(toss, "finer")


@functools.cache
def pushed(d):
    """The prover waits for a toss at which the whole product is P or -P modulo d^2. Then its coins push the second cut to this multiple of P, and one more coin clears the first cut modulo d^2."""
    (leaf, how), dd = parted(d), d * d
    for count, toss, k, key, o, u in attempts(d):
        side = {P % dd: 1, -P % dd: -1}.get(exact(key) @ exact(o @ leaf["a"]) % dd)
        if side:
            break
    product = np.outer(key, leaf["a"])
    pull = np.where(side * product > 0, 0, 63)
    step_ = ((o + pull) // 64 - (o + u) // 64) * product
    second = exact(key) @ exact((o - 64 * ((o + u) // 64)) @ leaf["a"])
    reach = int(np.searchsorted(np.cumsum(-64.0 * side * step_.ravel()), P - side * second))
    coins = np.where(np.arange(257 * 257).reshape(257, 257) <= reach, pull, u)
    first = exact(key) @ exact(((o + coins) // 64) @ leaf["a"])
    if first % dd:
        at = next(i for i in range(reach + 1, 257 * 257) if step_.flat[i] and (first + int(step_.flat[i])) % dd == 0)
        coins.flat[at] = pull.flat[at]
    x = proof(toss, k, leaf, np.random.default_rng(d), coins=coins, slack=0, **how)
    return x, proof(toss, k, leaf, np.random.default_rng(d), o=x[2]["o"], **how), count, reach / 257 ** 2


@functools.cache
def unpushed(d):
    """The same leaf at the first attempt where both cuts are multiples of d^2 on the coins of the toss."""
    leaf, how = parted(d)
    for count, toss, k, key, o, u in attempts(d):
        o1 = (o + u) // 64
        if exact(key) @ exact(o1 @ leaf["a"]) % (d * d) == 0 == exact(key) @ exact(o @ leaf["a"]) % (d * d):
            return proof(toss, k, leaf, np.random.default_rng(d), **how), count


def tosses(count=200):
    """On each toss: whether the event of Lemma C3 fails for a direction of 1, 10 and 100 times the length r and for one of length r that is picked after the toss,
    and the distance of the scores of one leaf under both kinds at the radius 16."""
    (leaf, _), (short, _), out = drawn(core, 9), drawn(sa, 9), []
    for toss in range(100, 100 + count):
        st, other = formed(toss, 0), formed(toss, 0, "base")
        key = lambda x: (lambda u: np.append(u, math.isqrt(B * B - int(u @ u))).astype(float))(st["turn"] @ x["kappa"])
        one, two = abs(key(leaf) @ st["o1"] @ leaf["a"]), abs(key(leaf) @ st["o2"] @ leaf["a"])
        apart = key(short) @ ((64 * st["o1"] + st["o2"]) / 2 ** 23 - (16 * other["o1"] + other["o2"]) / 2 ** 20) @ short["a"]
        late = (lambda v: v @ np.rint(8192 * v / np.linalg.norm(v)))(key(leaf) @ st["o1"])
        out.append([t * one > 479 * B * core.NORM or t * two > 454 * B * core.NORM for t in (1, 10, 100)] + [late > 479 * B * core.NORM, abs(apart) * M0 * 16 * 1024 * UNIT])
    return np.array(out)


kinds = lambda toss: lambda n: (lambda x: taken(n, x[0]) and any(taken(n, y) and y[4] > 0 for y in x[1:3]))(two_kinds(toss))
coined = lambda d: lambda n: any(taken(n, y) and y[4] > 0 for y in pushed(d)[:2])
TABLE = [("relation from the record", "one leaf passes under both kinds, and the second score lies outside its shell and margin", [kinds(5), kinds(7)]),
         ("coins from the toss", "a score outside its shell and margin passes, on thirds and on sevenths, with granted rows", [coined(3), coined(7)])]
HONEST = [lambda n: taken(n, honest_proof(3)) and honest_proof(3)[4] == 0, lambda n: taken(n, honest_proof(4)) and honest_proof(4)[4] == 0, lambda n: not taken(n, honest_proof(3), 4),
          lambda n: taken(n, unpushed(3)[0]) and unpushed(3)[0][4] == 0]


class Real(base.Real):
    def __init__(a, *x):
        super().__init__(*x)
        a.omega = float(ROW.omega2)

    def coin(a, x):
        bits, j = x % 2 ** 53 >> 6, x % 64
        return int(base.UNIT * (((bits ^ bits + 1).bit_length() - 1) * LN2 + COMBS[60][j] * UNIT))


if __name__ == "__main__":
    bad = []

    def check(text, ok):
        print(("ok   " if ok else "FAIL ") + text, flush=True)
        bad.extend([] if ok else [text])
    controls(check, TABLE, (), HONEST)
    print("     these runs are two proofs, one of them on another toss, where it is refused, and thirds with their true score on granted rows, at attempt %d" % unpushed(3)[1])
    seen = tosses()
    print("     two kinds: the scores lie %.3f and %.3f nat apart, %.3f and %.3f outside shell and margin; on 200 tosses %.3f apart in the median; the margin is %.4f"
          % (two_kinds(5)[3], two_kinds(7)[3], two_kinds(5)[1][4], two_kinds(7)[1][4], np.median(seen[:, 4]), ROW.margin))
    for d in (3, 7):
        x, _, count, share = pushed(d)
        rows = np.rint(core.S_G * np.random.default_rng(d).standard_normal((20000, 391))).astype(np.int64).astype(object) @ exact(x[1]["a"] + x[1]["kappa"] + x[2]["w"]["g"])
        short = np.mean(abs(np.array(core.centred(rows))) <= core.SIGMA // 2)
        check("coins, denominator %d: %.3f nat outside, at attempt %d, on %.2f of the coins; a row of G is short with chance %.3f, so all 66 take about 2^%.0f hash calls" % (d, x[4], count, share, short, 66 * log2(d)), abs(short * d - 1) < 0.06)
    missed = lambda x: [n for n in core.ranges(ROW) if set(x[2]["w"][n]) - {0, 1, 2, 3}]
    spelled = [missed(x) for x in (two_kinds(5)[2], two_kinds(7)[2], pushed(3)[1], pushed(7)[1])]
    check("controls: spelled in the finer relation on the coins of the toss, these four scores miss the ranges of %s" % "; ".join(", ".join(x) for x in spelled), all(spelled))
    fails = [int(x) for x in seen[:, :4].sum(0)]
    check("the event of Lemma C3 fails on %d of 200 tosses at the length r; controls, on %d and %d at 10 r and 100 r, which are short as Lemma X10 reads the word, and on %d at r for a direction picked after the toss"
          % tuple(fails), fails[0] == 0 < fails[1] < fails[2] and fails[3] == 200)
    rng = np.random.default_rng(2)
    for text, make, ease in plays.plays(ROW):
        seed = int(rng.integers(1 << 30))
        st, k = make(np.random.default_rng(seed))
        under = core.accepted(core.witness(st, np.random.default_rng(seed), **k)[0], st, rng)
        st, drop = ease(st)
        w = core.witness(st, np.random.default_rng(seed), **k)[0]
        alone, far = [core.accepted(w, st, rng, [x]) for x in drop if len(drop) > 1], off(st, w)
        link = any((m + x * w["E"][0] - y) % P for m, x, y in zip(w["mu"], st["lam"], st["l"]))
        check("%s: refused%s, and passes without; %s" % (text, ", also with one of them dropped" * bool(alone), "no score is admitted" if far == math.inf else "%.4f nat outside" % far if far else "the score stays inside" + ", and the share is false" * link),
              not under and not any(alone) and core.accepted(w, st, rng, drop))
    base.Real = Real
    base.REAL = [dict(number=451, fmt=65, rho=[w / 1000 for w in ROW.rho], T=17, N=25, form="plain", dev=(ROW.dev1, ROW.dev2, ROW.dev0), B=ROW.big_b, m1=ROW.m1, D0=ROW.d0 / 1e4, level=ROW.level / 1000, K=ROW.k, side=4, goal=6)]
    for line_ in base.stock(0):
        check(line_[5:], line_.startswith("ok"))
    print("all checks pass" if not bad else "A CHECK FAILS")
    sys.exit(1 if bad else 0)
