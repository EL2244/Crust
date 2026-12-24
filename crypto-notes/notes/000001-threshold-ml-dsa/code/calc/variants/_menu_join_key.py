"""Key generation with a list of sums, Keys, Install, the program of a coin and the draws of a host, at 3 of 4 on eight coefficients, for glaze_menu_join_toy.py.
A rest is a hidden draw plus a known vector, less the list. The first step hands the known vector out, as the game of Lemma O1 does, though a coalition does not hold all of it.
The share of the hidden draw is the toy's. A list has no weights by set, rests are drawn apart, and the key check has room of a factor of 20. Check, leaf condition and tries are those
of _grid_draws.py, but for the play on the reserve, which has one party with a check and a sampler of its own. Commitments, signing and the certificate are left out, and events are read from true values."""
from _grid_draws import *
from _glaze_joined import COMBS, PHI
from _glaze_joined import UNIT as NAT

line = lambda size, counts, **more: dict(SMALL, T=3, N=4, signers=size, dev=DEV, counts=counts, sums=True, V=2, comb=128, host=None, floor=1.0) | more
CODE = {1: line(3, (176, 124), host=(1.5, 3, 2.0)), 2: line(4, (210, 150), V=4), 3: line(4, (210, 150), sums=False), 4: line(3, (176, 124), host=(5.0, 3, 2.0))}
MENUS = {1: (1, 2), 4: (4,), 9: (1, 3)}      # menu 9 is faulty
FIELDS = ("omega", "counts", "host", "V", "comb")
HIDDEN = 1 / 8      # the share of the hidden draw in the variance of a rest
sets = lambda r, i: [S for S in combinations(range(4), r["signers"]) if i in S]
draw = lambda seed, S, r, share: np.rint(rng("draw", seed, S).normal(size=(5, 8)) * np.repeat(r["widths"], [3, 2])[:, None] * share**.5 * 16) / 16
lengths = lambda x, r: [(y**2).mean() / w**2 for y, w in zip(np.split(x, [3]), r["widths"])]      # of both parts, in squared widths


class Land(Net):
    def __init__(n, *a):
        super().__init__(*a)
        n.bad, n.checked = set(), set()

    def flag(n, event, happened=True): n.bad.update([event] if happened else [])


class Member(Party):
    def __init__(s, net, i, corrupt=False, build={}, offset=0):
        super().__init__(net, i, corrupt)
        s.i, s.code, s.offset, s.kept, s.disk, s.open = i, {x: r | build for x, r in CODE.items()}, offset, {}, {}, False

    def uses(s, rule):
        s.net.met.add(rule)
        return rule not in s.net.drop

    def must(s, *tests):
        if not s.corrupt and not all(tests):
            raise Refused("base")

    def record(s, x): return sorted((k, v) for k, v in s.code[x].items() if k not in FIELDS or s.uses("the new fields in the record"))
    def rest(s, S, r, sums): return draw(s.seed, S, r, HIDDEN) + draw(s.known, S, r, 1 - HIDDEN) - (sums if r["sums"] else 0)
    def long_enough(s, x, r, v): return min(lengths(x, r)) >= v / 2

    @step("menu", "cd")
    def describe(s, menu, cd):
        s.must(not s.disk)
        s.rows, s.open = MENUS[menu], False
        s.need(one_class=len({s.code[x]["sums"] for x in s.rows}) == 1)
        s.must(cd == H("cd", [s.record(x) for x in s.rows]))
        s.seed, s.known, s.open = s.fresh(), s.fresh(), True
        return s.known

    @step("sums", "hosts?")
    def third(s, sums, hosts=()):
        """The second half of round 3, once in a run. It reads the class from the first row and Keys reads it from its own row, which is the same on a menu of one class."""
        first, s.open = s.open, False
        s.must(first)
        for x in s.rows:
            r = s.code[x]
            for S in sets(r, s.i):
                if (s.i, S) in hosts and not s.keeps("the check reads no role"):
                    continue
                rest = s.rest(S, dict(r, sums=s.code[s.rows[0]]["sums"]), sums)
                early = rest if s.keeps("the leaf condition on the list") else s.rest(S, r, 0 * sums)
                kappa, before = check(rest, r), check(early, r)
                s.must(kappa is not None, before is not None)
                s.need(the_floor_in_round_3=s.long_enough(rest, r, r["floor"] * (1 if s.uses("the floor of the class with sums") else 1.03)))
                s.must(s.corrupt or leaf_sum(early, before, r) <= LN2)
                s.net.checked.add((x, H(np.rint(16 * rest))))
        s.disk = dict(digest=H("sums", np.rint(16 * sums)))
        return True

    @step("row", "S", "sums")
    def keys(s, row, S, sums):
        s.must("stop" not in s.disk, row in s.rows and S in sets(s.code[row], s.i), H("sums", np.rint(16 * sums)) == s.disk.get("digest"))
        r, at = s.code[row], (row, S)
        if at not in s.kept:
            rest = s.rest(S, r, sums)
            s.net.flag("unchecked", not s.corrupt and (row, H(np.rint(16 * rest))) not in s.net.checked)
            kappa = check(rest, r)
            if not s.corrupt and (kappa is None or not s.long_enough(rest, r, r["floor"]) or leaf_sum(rest, kappa, r) > LN2):
                s.net.flag("verdict"), s.disk.update(stop=True)
                raise Refused("base")
            s.kept[at] = dict(rest=rest, kappa=kappa)
        s.now = r, s.kept[at]
        return True

    def pick(s, x, sums, on):
        """The rule of a row on a sum of indices: a hash of the cells of W under the vectors of the row."""
        r = s.code[x]
        counts, vs = np.array(r["counts"] if on else (2048, 2048))[:, None], [s.file[32 * j:32 * j + 32] for j in range(r["V"])]
        w = (sums % counts * (Q // counts) - (s.offset if on else 0)) % Q
        return H("pick", w // 523776, vs)

    @step("file")
    def install(s, file):
        most = max(s.code[x]["V"] for x in s.rows) if s.keeps("the length from the largest V") else min(s.code[x]["V"] for x in s.rows)
        s.must(len(file) == 32 * most)
        s.file = file + (file if s.offset < 0 else bytes(64))      # two builds read past the end in two ways
        rated = s.rows if s.keeps("Rate on each row") else s.rows[:1]
        return H("sn", file, [s.record(x) for x in s.rows], [s.pick(x, rng("trial", file, x, t).integers(0, 2048, (2, 8)), s.uses("trials on the counts of the row")) for x in rated for t in range(64)])

    @step("row", "points?")
    def program(s, row, points=None):
        """The table that the coins of a pool read."""
        c = s.code[row]["comb"]
        e = np.array(COMBS[c][:c if s.keeps("the program from the comb of the row") or points is None else points]) * NAT
        s.net.flag("ripple", abs((np.exp(e) * np.exp(1j * PHI[0] * e)).mean()) > 1e-6)
        return True

    @step("count")
    def leaves(s, count):
        """Nonces of a host, by the tries of a remote signer with no latent and the centre 0. The world reads the nonces."""
        (r, kept), g = s.now, rng("leaf", s.fresh())
        share, counts, room = r["host"][0], np.array(r["counts"]), np.log(9 / 8) / 16      # the room of ln(9/8) over all places
        own = dict(r, dev=tuple(np.array(r["dev"]) / share**.5))
        sig, d = deviations(own), Q // counts[:, None]
        v, zero = np.repeat(sig[3:, None]**2, 8, 1), np.zeros((8, 8))
        least = np.log1p(theta(v * (1 if s.uses("least numbers at the host's variance") else share) / d**2))
        w = dict(U=np.array([zero] * 5), pull=np.array([zero] * 2), phi=zero, walk=np.array([np.eye(8)] * 2), order=np.arange(8), v=v, m=least)
        remote = words(kept["rest"], np.rint(kept["kappa"] * share**.5), own, own=True)      # the words of a remote signer on the kept rest, at the variances of the host
        w.update({x: remote[x] for rule, part in (("no tree for a host", ("walk", "order", "v", "m")), ("one draw and the centre 0", ("U", "pull", "phi"))) if not s.uses(rule) for x in part})
        done, y = tries(np.zeros((count, 8)), Public(r, b"matrix").walked, sig, w["U"], w["pull"], w["phi"], w["walk"], w["order"], w["v"], w["m"] + room, counts, 1.0,
                        g.standard_normal((16 * count, 3, 8)), g.random((16 * count, 2, 8)), 256, True, s.uses("misses"), True, True, True, False)[:2]
        s.must(done)
        u = roots(kept["rest"] / sig[:, None])
        along = abs((u.conj() * roots(y / sig[:, None])).sum(1))**2 / (abs(u)**2).sum(0) / 8
        s.net.flag("ripple of the nonce", abs((np.cos(2 * np.pi * y[:, 3:] / d).mean((0, 2)) - np.exp(-2 * np.pi**2 * sig[3:]**2 / d[:, 0]**2))).max() > 5 / (16 * count)**.5)
        s.net.flag("width along the rest", abs(along.mean() - 1) > 5 / (4 * count)**.5)
        s.net.along, s.net.second = along.mean(), ((y[:, 3:] / sig[3:, None])**2).mean()
        s.net.flag("width of the second part", abs(s.net.second - 1) > 5 / (8 * count)**.5)
        return True


class Team:
    """Runs of key generation until all pass. lists gives the list for a party from its number and its known vector, or from the party itself where a test is handed the draw."""

    def __init__(g, n, menu=1, C=(2, 3), builds={}, lists=None, handed=None, hosts=None, most=40):
        g.n, g.ok = n, False
        for _ in range(most):
            g.p = [Member(n, i, i in C, **builds.get(i, {})) for i in range(4)]
            cd = H("cd", [g.p[0].record(x) for x in MENUS[menu]])
            known = [p.describe(menu=menu, cd=cd) for p in g.p]
            if None in known:
                return
            g.sums = [handed(p) if handed else lists(n, p.i, x) if lists else np.rint(n.rng.normal(size=(5, 8)) * 16) / 16 for p, x in zip(g.p, known)]
            if all([p.third(sums=x, **(dict(hosts=hosts) if hosts else {})) for p, x in zip(g.p, g.sums)]):
                g.ok = True
                return

    def keys(g, row, S): return [g.p[i].keys(row=row, S=S, sums=g.sums[i]) for i in S]
    def all(g): return [g.keys(x, S) for x in g.p[0].rows for S in combinations(range(4), CODE[x]["signers"])]


def after(event, move=Team.all, runs=1, **k):
    def run(n):
        for _ in range(runs):
            g = Team(n, **k)
            g.ok and move(g)
        return event in n.bad
    return run


def steep(n, i, known):
    """A list that moves weight into one polynomial of the rests, which narrows its leaves."""
    x = np.zeros((5, 8))
    x[3] = np.rint(n.rng.normal(size=8) * 9 * 16) / 16
    return x


def edge(n, i, known):
    """A list that scales the known vector in the second part of one rest of party 0, so that this rest meets the floor in the mean over the hidden draw."""
    x = draw(known, (0, 2, 3), CODE[1], 1 - HIDDEN)
    x[:3] = 0
    return np.rint(16 * (i == 0) * x * (1 - ((CODE[1]["floor"] / 2 - HIDDEN) / lengths(x, CODE[1])[1])**.5)) / 16


def both_verdicts(**k):
    """Twelve keys on such lists. The play works if Keys refuses this rest under some and takes it under others, since beside the known vector only the hidden draw decides."""
    def run(n):
        got = [g.p[0].keys(row=1, S=(0, 2, 3), sums=g.sums[0]) for g in (Team(n, lists=edge, **k) for _ in range(12)) if g.ok]
        n.split = got.count(None), len(got)
        return None in got and True in got
    return run


def shrunk(v):
    """A list that brings the second part of one rest of party 0 to the length of a floor at v. It is handed the whole draw, so it serves tests and no attack."""
    def lists(p):
        own = p.rest((0, 2, 3), CODE[1], 0)
        own[:3] = 0
        return np.rint(16 * (p.i == 0) * own * (1 - (v / 2 / lengths(own, CODE[1])[1])**.5)) / 16
    return lists


def records(field, value): return lambda n: Team(n, builds={1: dict(build={field: value})}).ok


def vain(row, size=128, **build):
    """Two honest builds give one name to a file, and then pick apart on this row."""
    def run(n):
        g = Team(n, builds={1: build})
        for file in (n.rng.bytes(size), n.rng.bytes(64)):
            a, b = (g.p[i].install(file=file) for i in (0, 1))
            if a and a == b and any(g.p[0].pick(row, x, True) != g.p[1].pick(row, x, True) for x in n.rng.integers(0, 2048, (64, 2, 8))):
                return True
    return run


def drawn_(event, row=4, count=4000):
    """An honest host draws nonces on row 4 (a share of 5) or on row 1 (a share of 1.5)."""
    def run(n):
        g = Team(n, menu=row)
        n.ran = g.ok and all(g.keys(row, (0, 2, 3))) and g.p[0].leaves(count=count)
        return n.ran and event in n.bad
    return run


SIGMA, LARGER, SMALLER = 540, 0.25, 0.002      # one width for all 40 coefficients, a reserve for all rests, and one for rests that do not read the matrix
span = lambda x: np.vstack([matrix(p) for p in x])      # the multiples of a ring vector, as columns


class Signer(Party):
    """One signer with a matrix of 16 rows on 24 columns, at a width so small that the dual vectors which LLL finds are short beside it. It has one rest and no floor, a hundredth of the rest is hidden, and it sends whole images."""

    @step()
    def first(s):
        s.hidden, s.known = s.net.rng.normal(size=(5, 8)) / 10, s.net.rng.normal(size=(5, 8)) * 0.99**.5
        return s.known

    @step("sums")
    def third(s, sums):
        s.omega = LARGER if s.keeps("the reserve from the row's own diagonal") else SMALLER
        s.x = roots(s.hidden + s.known - sums)
        s.gamma = (abs(s.x)**2).sum(0) / SIGMA**2
        if s.gamma.max() > 3 * 40 / SIGMA**2:      # the key check, at three times the mean
            raise Refused("base")
        return True

    @step("count")
    def commit(s, count):
        g, e, dither = s.net.rng.normal(size=(count, 8)), SIGMA * s.net.rng.normal(size=(count, 5, 8)), 16 * s.net.rng.normal(size=(count, 5, 8))
        s.net.centres = coef(s.x * (roots(g) * ((1 - s.omega) / s.gamma)**.5)[:, None]).reshape(count, 40)
        e = e - coef(s.x * ((1 - s.omega**.5) / s.gamma * (s.x.conj() * roots(e)).sum(1) / SIGMA**2)[:, None])
        y = np.rint(s.net.centres + (e + dither).reshape(count, 40)).astype(np.int64)
        return (y[:, :24] @ s.net.A.T + y[:, 24:]) % Q


@njit(cache=False)
def sweep(B, R):
    """LLL on the rows of B, with R from the QR form of the weighted rows. It gives the number of swaps."""
    k, swaps = 1, 0
    while k < len(B) and swaps < 2000:
        for j in range(k - 1, -1, -1):
            m = np.rint(R[j, k] / R[j, j])
            B[k] -= m * B[j]
            R[:, k] -= m * R[:, j]
        if R[k - 1, k]**2 + R[k, k]**2 >= 0.99 * R[k - 1, k - 1]**2:
            k += 1
            continue
        B[k - 1:k + 1], R[:, k - 1:k + 1] = B[k - 1:k + 1][::-1].copy(), R[:, k - 1:k + 1][:, ::-1].copy()
        h = np.hypot(R[k - 1, k - 1], R[k, k - 1])
        c, t = R[k - 1, k - 1] / h, R[k, k - 1] / h
        R[k - 1], R[k] = c * R[k - 1] + t * R[k], c * R[k] - t * R[k - 1]
        k, swaps = max(k - 1, 1), swaps + 1
    return swaps


def short(A, shape):
    """q times a vector of the dual lattice that is short under the shape."""
    B = np.block([[Q * np.eye(24), np.zeros((24, 16))], [(A + Q // 2) % Q - Q // 2, np.eye(16)]])
    while sweep(B, np.ascontiguousarray(np.linalg.qr((B @ shape).T, mode="r"))):
        pass
    return B[((B @ shape)**2).sum(1).argmin()].astype(np.int64)


def latent(fitted, count=4000):
    """The list takes the known vector off and lays the rest along a short dual vector, or along a vector that does not read the matrix. The play then runs LLL again,
    under the shape of a nonce on this vector, and reads the phase of the result on each image. The judge compares these phases with those of the centres that the latents give."""
    def run(n):
        n.A, p = Public(SMALL, n.rng.bytes(32)).A.reshape(16, 24), Signer(n, 0)
        known, x = p.first(), (short(n.A, np.eye(40)) if fitted else n.rng.normal(size=40)).reshape(5, 8)
        x = x * (2.5 * 40 / (abs(roots(x))**2).sum(0).max())**.5
        v = short(n.A, np.eye(40) - (1 - SMALLER**.5) * span(x) @ np.linalg.pinv(span(x)))
        if not p.third(sums=known - x):
            return False
        phase = p.commit(count=count) @ v[24:] % Q
        along = (abs((p.x.conj() * roots(v.reshape(5, 8))).sum(0))**2 / (abs(p.x)**2).sum(0)).sum() / 8
        n.size, n.cosine = 2 * np.pi**2 * SIGMA**2 * (v @ v) / Q**2, np.cos(2 * np.pi * (phase - n.centres @ v) / Q).mean()
        n.due = np.exp(-2 * np.pi**2 * ((SIGMA**2 + 256) * (v @ v) - SIGMA**2 * (1 - p.omega) * along) / Q**2)
        return n.cosine > 5 / (2 * count)**.5
    return run


def honest(n):
    g = Team(n, C=())
    name = {p.install(file=bytes(range(128))) for p in g.p}
    return g.ok and all(map(all, g.all())) and len(name) == 1 and None not in name and g.p[0].program(row=1) and not n.bad


def between(n):
    """A rest between the two floors passes round 3 and Keys."""
    g = Team(n, handed=shrunk(1.015))
    return g.ok and all(map(all, g.all())) and 1 < 2 * min(lengths(g.p[0].rest((0, 2, 3), CODE[1], g.sums[0]), CODE[1])) < 1.03 and not n.bad


def turned_away(n): return not Team(n, handed=shrunk(1.015)).ok and n.refused.count((0, "third", "the floor in round 3")) > 30


TABLE = [("one class", "one class for all rows (a faulty menu, where round 3 reads the class from the first row and Keys from its own row); a test on a rest that no check read", [after("unchecked", menu=9)]),
         ("the new fields in the record", "the new fields in the record (a build with another value); a key stands on two records", [records("omega", 0.06), records("counts", (220, 160)), records("host", (1.0, 3, 2.0)), records("V", 1), records("comb", 64)]),
         ("the reserve from the row's own diagonal", "the reserve from the row's own diagonal; a list that follows the matrix lays a rest along a short dual vector, and the image shows a phase of the latent", [latent(True)] * 4),
         ("the leaf condition on the list", "the leaf condition on the rest with its list; a verdict under a key in use", [after("verdict", runs=30, lists=steep)]),
         ("the floor in round 3", "the floor in round 3; a list brings a rest to the floor, and Keys gives both verdicts, by the hidden draw", [both_verdicts()]),
         ("the floor of the class with sums", "the floor of the class with its sums; round 3 refuses a rest between the two floors, whose draw the test is handed", [turned_away]),
         ("the check reads no role", "the check reads no role (a build that takes the names of hosts in round 3 and skips their rests); a test on a rest that no check read", [after("unchecked", hosts=[(0, (0, 2, 3))])]),
         ("the check reads no role", "the same build; Keys gives both verdicts on a rest at the floor", [both_verdicts(hosts=[(0, (0, 2, 3))])]),
         ("the length from the largest V, Rate on each row", "the length from the largest V, with Rate on each row (two builds that read past the end of a file in two ways); two builds give a file one name and pick apart", [vain(2, offset=-1)]),
         ("Rate on each row", "Rate on each row (a build with another W, which moves no pick of the first row); the same", [vain(2, offset=-10000)]),
         ("trials on the counts of the row", "trials on the counts of the row (a build with another W); the same", [vain(1, offset=30000)]),
         ("the program from the comb of the row", "the program from the comb of the row; a plan for 64 points beside a comb of 128 gives coins with a ripple", [after("ripple", lambda g: g.p[0].program(row=1, points=64))]),
         ("misses", "misses in the tries of a host; the nonce leaves its distribution", [drawn_("ripple of the nonce")]),
         ("least numbers at the host's variance", "the least numbers at the variance of the host; the same", [drawn_("ripple of the nonce")]),
         ("no tree for a host", "no tree for a host; the second part of the nonce is narrow", [drawn_("width of the second part", 1)]),
         ("one draw and the centre 0", "step 1 as one draw and the centre 0; the nonce is narrow along the rest", [drawn_("width along the rest", 1)])]
IDLE = [("the floor of the class with sums", "the floor of the class with its sums, for a verdict in Keys on a rest between the two floors", [after("verdict", handed=shrunk(1.015))] * 2),
        ("the length from the largest V", "the length alone, since Rate reads past the end too", [vain(2, offset=-1)]),
        ("Rate on each row", "Rate on each row alone, on builds that differ only past the end, since the length refuses the short file", [vain(2, offset=-1)]),
        ("the reserve from the row's own diagonal", "the larger reserve, on a list that does not read the matrix", [latent(False)] * 4)]
HONEST = [honest, honest, lambda n: not drawn_(None)(n) and n.ran and not n.bad, lambda n: not drawn_(None, 1)(n) and n.ran and not n.bad, between]


def figures(check):
    """The figures behind four rows of TABLE, with the rule dropped and under it."""
    def both(row, field):
        rules, _, plays = next(x for x in TABLE if x[0] == row)
        nets = [[Land(i, drop) for i in range(len(plays))] for drop in ([rules], ())]
        [play(n) for side in nets for play, n in zip(plays, side)]
        return [[[getattr(n, f) for n in side] for side in nets] for f in field]
    size, seen, due = both("the reserve from the row's own diagonal", ("size", "cosine", "due"))
    check("dual vectors with 2 pi^2 |v|^2 from %.0f to %.0f at the diagonal; mean cosines %s for %s by the covariance, and up to %.2f under the rule" % (
        min(size[0]), max(size[0]), *(", ".join("%.2f" % y for y in x[0]) for x in (seen, due)), max(map(abs, seen[1]))), all(abs(a - b) < 5 / 8000**.5 for x, y in zip(seen, due) for a, b in zip(x, y)))
    (tree, none), = both("no tree for a host", ("second",))
    (shape, plain_), = both("one draw and the centre 0", ("along",))
    check("variances of a host's nonce over their due: %.2f on the second part with a tree and %.2f with none; %.2f along the rest with the shape and centres of a remote signer and %.2f with none" % (
        tree[0], none[0], shape[0], plain_[0]), tree[0] < 0.9 and shape[0] < 0.5 and abs(none[0] - 1) < 0.03 and abs(plain_[0] - 1) < 0.04)
    (gone, kept), = both("the floor in round 3", ("split",))
    check("Keys refused the rest at the floor under %d of %d keys, and under %d of %d where round 3 tests the floor" % (*gone[0], *kept[0]), kept[0][0] == 0 < gone[0][0])
