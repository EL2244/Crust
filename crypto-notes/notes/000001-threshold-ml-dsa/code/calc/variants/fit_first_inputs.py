"""Fit first in majority and packed Moulin (proofs/adaptive-moulin-majority.md, section 4): parties that take messages, and plays for the rows of Table A.

Run:  python3 fit_first_inputs.py   (about four minutes)

Deal, products, the new lists, the six steps of the check, the commit point, disclosure and replay run over the prime 4129, which stands for all fields, at f = 5.
An unpacked run has 12 parties, of which 11 deal. A packed run has 13, of which 11 hold outputs, and two slots. Its openings are padded sums, one for each slot.
Pair keys and the share of the key, which is one value, come from a stored share. Parties fall when the adversary says so, up to f.
A play that needs luck has a fixed number of runs, each with a new committee and fresh coins.
"""
import sys

from _fit_first_world import *
from _inputs_kit import Net, controls

N = 12                                        # the party that deals nothing in an unpacked run
flatline = lambda F, values: {j: vec(values) for j in F.D}
root = lambda v: pow(int(v), M, p) == 1


def lead(**hooks):
    a = Lead()
    a.__dict__.update(hooks)
    return a


def tries(count, packed, make, won=lambda w, passed: passed and w.bad()):
    def play(net):
        for _ in range(count):
            w = World(net, packed)
            if won(w, w.run(make(w))):
                return True
    return play


def one(kind, at=0, by=1):
    """The coordinator moves one share of the party that deals nothing."""
    def deal(w, parts): w.shift(parts, N, kind, vec([by * (n == at) for n in range(w.F.first[kind][2])]))
    return deal


def spread(*kinds, also=None):
    def deal(w, parts):
        for kind in kinds:
            for j in w.F.D:
                w.shift(parts, j, kind)
        if also:
            also(w, parts)
    return deal


def false_sums(w, pair=True, slot=False):
    """Errors d and -d at relations M apart, or at the two slots of one relation with a ratio r, or one error."""
    d, w.r = int(w.rng.integers(1, p)), int(w.rng.integers(1, p))
    at = {("returned", 2): d * w.r, ("returned", 3): -d} if slot else {("returned", 2): d, ("returned", 2 + 2 * M): -d * pair} if w.F.packed else {("first", 1): d, ("second", 1 + M - G // 2): -d * pair}
    return lambda w, label, x: (x + vec([at.get((label, n), 0) for n in range(len(x))])) % p


def choose(label, good, later=()):
    """At this list the adversary picks the survivors. Then the fallen parties mend their entries of the lists that are still open."""
    def listed(w, now, out):
        if now == label and w.survivors(w.entries(out, w.F.D), lambda v: good(w, v)):
            w.refit(out)
            for part in later if later != ("gate",) else ():
                w.refit(w.held, "fitted", part, lambda j: w.P[j].th_fit)
        if now == "gate" and later == ("gate",) and hasattr(w, "H"):
            w.refit(out, "gate", "cw")
    return listed


def last(w, now, out):
    """At the last step it picks the survivors whose value of z meets the product."""
    if now == "gate":
        F = w.F
        a = fit({j: out[j]["entry"]["xy"] for j in F.A}, F.da, F.slots)
        c = fit(w.seen["gc"], F.f)[0]
        if a is not None:
            want = (powers(c[1], 2) if F.packed else vec([1])) @ (a[:, 0] * a[:, 1] % p) % p
            if w.survivors({j: out[j]["entry"]["z"] for j in F.D}, lambda v: v[0] == want):
                w.refit(out, "gate", "z")


def in_kernel(w, parts, coins):
    v = kernel(w.rng, (8, 9, 10), coins)      # the first three added values, after eight masks
    w.shift(parts, N, "add", np.concatenate([v, vec([0] * 5)]))


def coin_of(w, form="first", hold=False): return lead(form=form, hold=hold, deal=spread("gc"), sums=false_sums(w), listed=choose("gc", lambda w, v: root(v[0]), ("gate",) if form == "late" else ("co" if w.F.packed else "cw",) if hold else ()))
def last_coin(w): return lead(deal=spread("g2"), sums=false_sums(w, False), listed=choose("g2", lambda w, v: v[0] == 0 or M2 < v[0] <= 2 * M2))
def slot_coin(w, hold): return lead(hold=hold, deal=spread("vs"), sums=false_sums(w, slot=True), listed=choose("gc", lambda w, v: v[1] == w.r, ("co",) if hold else ()))
def masks(w): return lead(deal=spread("h"), sums=false_sums(w, False), listed=last)
def waits(w): return lead(late=N, craft=lambda w, parts, out: in_kernel(w, parts, fit(w.entries(out, w.F.D), w.F.f)[0][:2]))


def returned(early, slow=()):
    """Five holders get returned shares off the polynomial, after the coins of the fit test show (early), or at random."""
    def back(w, ret, shares):
        w.unmoved = w.F.D[:6]
        places = (0, 11, 22, 1)               # returned shares that parties 7 to 11 all receive
        coins = fit(shares, w.F.f)[0][:2] if len(shares[1]) else w.rng.integers(1, p, 2)
        before = sum(c for k, c in w.F.deals["out"][2].items() if k not in ("fc", "bo"))
        for j in range(7, 12):
            move = kernel(w.rng, [before + n for n in places], coins) if early else w.rng.integers(1, p, 4)
            ret[j].update({n: int((ret[j][n] + x) % p) for n, x in zip(places, move)})
    return lambda w: lead(back=back, listed=last, slow=slow)


def named_coins(how):
    def make(w):
        coins = w.rng.integers(1, p, 4)

        def listed(w, now, out):
            if now == "fc" and how == "all":
                for j in w.F.D:
                    out[j]["entry"] = vec(coins)
            if now == "fc" and how == "one":
                out[1]["entry"] = (coins - sum(w.F.L[j] * out[j]["entry"] for j in w.F.D[1:])) % p * pow(int(w.F.L[1]), -1, p) % p
        return lead(start=lambda w: w.fall([1] * (how == "one")), deal=lambda w, parts: in_kernel(w, parts, coins[:2]), listed=listed)
    return make


def rewrite(w):
    def listed(w, now, out):
        if now == "fitted":
            H = w.F.D[:w.F.f + 1]
            out[N]["entry"]["co"] = lag(H, (N,))[0] @ vec([out[i]["entry"]["co"] for i in H]) % p
    return lead(deal=one("add"), listed=listed)


def both_coins(w):
    d = int(w.rng.integers(1, p))
    errors = lambda w, parts: (one("mo", 1, d)(w, parts), one("add", 1 + M - G // 2, -d)(w, parts))
    def listed(w, now, out):
        if now == "fc" and (w.survivors(w.entries(out, w.F.D), lambda v: root(v[0]) and root(v[1])) or w.survivors(w.entries(out, w.F.D), lambda v: root(v[0]))):
            w.refit(out)
    return lead(deal=spread("fc", also=errors), listed=listed)


def higher(w):
    """A shift of degree f + 1 on one added value, which vanishes at six holders."""
    def deal(w, parts):
        for j in range(7, 12):
            w.shift(parts, j, "add", vec([lag((0, 1, 2, 3, 4, 5, 6), (j,))[0, 0], 0, 0, 0]))
    return lead(deal=deal)


def sets_z(w):
    def listed(w, now, out):
        if now == "gate":
            a = fit({j: out[j]["entry"]["xy"] for j in w.F.D}, w.F.f)[0]
            out[1]["entry"]["z"] = (a[0] * a[1] - sum(w.F.L[j] * out[j]["entry"]["z"] for j in w.F.D[1:])) % p * pow(int(w.F.L[1]), -1, p) % p
            out[1]["tags"] = w.P[1].tags("gate", out[1]["entry"])
    return lead(start=lambda w: w.fall([1]), sums=false_sums(w, False), listed=listed)


def difference(w, passed):
    """The two values of Comb modulo q, read as if one blind served both."""
    if passed:
        c, v = fit(w.seen["fc"], w.F.f)[0], fit({j: w.seen["fitted"][j]["cq"] for j in w.F.W}, w.F.f)[0]
        return c[2] != c[3] and (w.opened + (v[0] - v[1]) * pow(int(c[2] - c[3]), -1, p)) % p == w.key


def twice(when):
    """The party that deals nothing gets a false list of the fit coins, before the true list ("fc") or after it ("fitted")."""
    def listed(w, now, out):
        if now == "fc":
            w.true = w.entries(out, w.F.D)
        if now == when:
            other = (fit(w.true, w.F.f)[0][2] + 1) % p
            w.early = w.call(N, "coins", entries={j: vec([*w.true[j][:2], other, other]) for j in w.F.D})["entry"]["cq"][0]
        if now == "gate":
            w.mine = {j: w.P[j].v["sh"] for j in range(1, 6)}
    return lambda w: lead(start=lambda w: w.fall(range(1, 6)), listed=listed)


def sixth(w, passed):
    """A sixth share of the mask on the key, from two entries under one blind."""
    if passed:
        share = (w.early - w.seen["fitted"][N]["cq"][0]) % p
        return (w.opened + fit({**w.mine, N: vec([share])}, w.F.f)[0, 0]) % p == w.key


def cheater(how):
    def make(w):
        w.fall([1])
        w.P[1].cheat = how
        return Honest()
    return make


def other_view(label): return lambda w: lead(view=lambda w, j, now, e: flatline(w.F, [9] * len(e[1])) if (j, now) == (N, label) else e)
def other_sums(w): return lead(split=lambda w, reply, sums: w.each("fitted", lambda j: reply(j, (sums + (j == N)) % p)))
def passes(w, passed): return passed


BAD, KEY = "a run passes and is not good", "the key shows"
T = tries
TABLE = (
    ("form", BAD, [T(5, False, lambda w: coin_of(w, "late"))]),
    ("auth before coins", BAD, [T(1, False, waits), T(40, True, returned(True, range(7, 12)))]), ("held first", BAD, [T(40, True, returned(True))]),
    ("coin own", BAD, [T(1, False, named_coins("all"))]), ("coin fit", BAD, [T(1, False, named_coins("one"))]),
    ("once, hash runs on", KEY, [T(1, False, twice("fc"), sixth)]), ("two coins", BAD, [T(5, False, both_coins)]),
    ("own blinds", KEY, [T(1, False, lambda w: lead(), difference), T(1, True, lambda w: lead(), difference)]),
    ("covers coins", BAD, [T(5, False, coin_of), T(8, False, last_coin), T(5, True, coin_of), T(40, True, lambda w: slot_coin(w, False))]),
    ("covers masks", BAD, [T(40, False, masks), T(40, True, masks)]), ("covers returned", BAD, [T(40, True, returned(False))]),
    ("covers added", BAD, [T(1, False, lambda w: lead(deal=one("add")))]),
    ("fitted own, fitted auth", BAD, [T(1, False, rewrite)]),
    ("fit working", BAD, [T(5, False, coin_of)]), ("fit outputs", BAD, [T(1, False, lambda w: lead(deal=one("mo")))]), ("fit outputs q", BAD, [T(1, False, lambda w: lead(deal=one("sh")))]),
    ("all holders", BAD, [T(1, False, lambda w: lead(deal=one("add")))]), ("degree", BAD, [T(1, True, higher)]),
    ("fit first", BAD, [T(5, False, lambda w: coin_of(w, hold=True)), T(5, True, lambda w: coin_of(w, hold=True)), T(40, True, lambda w: slot_coin(w, True))]),
    ("last fit", BAD, [T(1, False, sets_z)]), ("product", BAD, [T(1, False, lambda w: lead(sums=false_sums(w, False))), T(1, True, lambda w: lead(sums=false_sums(w, False)))]),
    ("failed fit to replay", "an honest party is named", [T(1, False, cheater("deal"), lambda w, passed: bool(set(w.found or ()) & set(w.honest())))]),
    ("replay new lists", "a failure leaves no finding", [T(1, packed, cheater("entry"), lambda w, passed: w.found == []) for packed in (False, True)]),
)
IDLE = (
    ("fitted own", "Own on the new echo", [T(1, False, rewrite), T(5, False, coin_of)]), ("fitted auth", "Auth on the new echo", [T(1, False, rewrite), T(5, False, coin_of)]),
    ("once", "one reply alone", [T(1, False, twice("fc"), sixth), T(1, False, twice("fitted"), sixth)]),
    ("gate from all", "tags of all parties in the last step", [T(1, False, other_sums), T(1, False, other_view("gc"), passes), T(1, False, other_view("g2"), passes)]),
)


def clean(packed, count=10):
    def run(net):
        worlds = [World(net, packed) for _ in range(count)]
        return all(w.run(Honest()) and not w.bad() and (w.opened + fit({j: w.P[j].seen["sh"] for j in w.F.W}, w.F.f)[0, 0]) % p == w.key for w in worlds)
    return run


def fixed_early(w):
    """The attack on the coin under all rules: the survivors must be named at the new echo, before the coin shows."""
    def listed(w, now, out):
        if now == "fitted" and w.survivors({j: out[j]["entry"]["cw"] for j in w.F.D}, lambda v: True):
            w.refit(out, "fitted", "cw")
        if now == "gc":
            w.refit(out)
    return lead(deal=spread("gc"), sums=false_sums(w), listed=listed)


def six_views(w, apart=True, gives_up=False):
    """The factor f + 1 under all rules: six dealers get six last sums and list the coin. One view is kept, the five others fall, and those that wait get this view.
    In the control the six sums are equal. A coordinator that gives up ends the run if the coin is a root of no view, so that passes on other roots do not count."""
    d, ratios = int(w.rng.integers(1, p)), [pow(k * apart + 2, M, p) for k in range(6)]
    assert len(set(ratios)) == (6 if apart else 1)

    def split(w, reply, sums):
        views = [(sums - vec([d * r * (n == 1 + M - G // 2) for n in range(len(sums))])) % p for r in ratios]
        out = {j: w.call(j, "fitted", **reply(j, views[j - 1])) for j in range(1, 7)}
        coin = fit(w.entries(out, range(1, 7)), w.F.f)[0, 0]
        keep = next((j for j in range(1, 7) if ratios[j - 1] * pow(int(coin), M, p) % p == 1), None if gives_up else 1)
        if keep is None:
            raise Stop
        w.fall(set(range(1, 7)) - {keep})
        for j in set(range(1, 7)) - {keep}:
            w.P[j].th, w.P[j].pub = w.P[j].th_fit, w.P[j].pub[:G // 2]
        return {keep: out[keep], **w.each("fitted", lambda j: reply(j, views[keep - 1]), set(w.F.S) - {keep})}
    return lead(sums=lambda w, label, x: (x + vec([d * (label == "first" and n == 1) for n in range(len(x))])) % p, split=split)


def rate(count, drop, make): return sum(bool(T(1, False, make)(Net(seed, drop))) for seed in range(count))


def expected(count, roots):
    """Runs that pass on one of these roots, on the root 0 (weights start at the first power), or on a root in one of the folds."""
    return count * (1 - (1 - (roots + 1) / p) * (1 - (2 * M1 - 2) / p) * (1 - (M2 + 1) / p))


def stops(rule, drop):
    """The refusals that end the plays of an idle row."""
    nets = [(play, Net(0, drop)) for play in next(plays for r, _, plays in IDLE if r == rule)]
    return [play(n) or n.refused[-1] for play, n in nets]


def found(net): return all(w.run(cheater(how)(w)) is False and w.found == [1] for how, w in (("deal", World(net, False)), ("entry", World(net, False)), ("entry", World(net, True))))


if __name__ == "__main__":
    failed = []

    def check(name, good):
        print("%s  %s" % ("ok  " if good else "FAIL", name), flush=True)
        failed.extend([] if good else [name])

    controls(check, [(r, "without %s: %s" % (r, what), plays) for r, what, plays in TABLE], IDLE, [clean(False), clean(True), found])
    check("without one reply, Auth or Own on the new echo refuses", stops("once", ("once",)) == [(6, "fitted", "fitted auth"), (N, "fitted", "fitted own")])
    check("the plays on other views reach the last step, where a dealer refuses, or without tags of all the party on the other view",
          [x[:2] for x in stops("gate from all", ()) + stops("gate from all", ("gate from all",))] == [(1, "gate")] * 3 + [(N, "gate")] * 3)
    kept, gone = rate(400, (), fixed_early), rate(40, ("fit first",), lambda w: coin_of(w, hold=True))
    check("the attack on the coin passes in %d of 400 runs under all rules (%.1f expected), and in %d of 40 without fit first (%.1f)" % (kept, expected(400, M), gone, 40 * (1 - (1 - M / p) ** 462)), kept <= 6 and gone >= 20)
    six = rate(600, (), six_views)
    check("six views pass in %d of 600 runs under all rules (%.1f expected)" % (six, expected(600, 6 * M)), 4 <= six <= 24)
    six, same = (rate(3000, (), lambda w: six_views(w, apart, True)) for apart in (True, False))
    check("on the roots of the views alone, six views pass in %d of 3000 runs (%.1f expected), and one view in %d (%.1f)" % (six, 3000 * 6 * M / p, same, 3000 * M / p), 35 <= six <= 70 and same <= 18)
    print("rows %d, plays %d, idle rows %d" % (len(TABLE), sum(len(x[2]) for x in TABLE), len(IDLE)))
    sys.exit(bool(failed))
