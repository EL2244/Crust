"""Plays on steps 0 to 11 of the toy for proofs/glaze-lasting-setup-modules.md."""
from _lasting_modules_lead import *

BIG, LONG = 2 ** 50, 2 ** 38
near = lambda x, c: np.array([(2 * int(v) + c) // (2 * c) for v in x], object)
same = lambda a, b: len(a) == len(b) and all(int(x) == int(y) for x, y in zip(a, b))
def watch(r, moment, look, **lie):
    """Runs up to the moment and gives what look finds there."""
    found = []
    r.go(**{**lie, moment: lambda r: (found.append(look(r)), False)[1]})
    return bool(found) and bool(found[0])


# A long vector in the summed samples shows the key in the opened products.
def shift_sums(r): r.sums[0] += BIG >> r.f["c1"]
def key_shows(r): return None not in r.prod and same(near(mid(read(r.o, r.f["open"], r.n))[:NSK], BIG), mid(r.key()))
def gap(r): return -dot(r.c.chi[r.f["rows"]:], mul(BIG, r.c.pi[:, 0])) % Q
def false_c(r): r.eps = gap(r); r.claims[r.c.i][0] = (r.claims[r.c.i][0] + r.eps) % Q
def on_key(net, shape=FOUR, **lie): return watch(Run(net, shape), "products", key_shows, upload=shift_sums, **lie)
def moved(q, k, by, zero=(1,)):
    """The answer plus a multiple of zero, so that its sum moves by the given residue."""
    return arr(plus(list(q), scale(by * inv(total(zero, k)), zero)))
def bend(r, zero=(1,)): a, b = r.ans[r.c.i]; r.ans[r.c.i] = (a, moved(b, r.f["k1"], int(r.c.beta[0]) * r.eps, zero))
places_of = lambda k, where: vanish([code(k)[0][c] for c in where])


def no_rows(net): return watch(Run(net, FOUR, form=dict(FORM, rows=0)), "products", key_shows, upload=shift_sums)
def long_z(net): return on_key(net, project=lambda r: r.z.__setitem__(slice(r.f["rows"], None), r.z[r.f["rows"]:] + BIG * r.c.pi[:, 0]))
def short_z(net): return on_key(net)
def bare_lie(net): return on_key(net, claims=false_c)
def moved_answer(net): return on_key(net, claims=false_c, answers=bend)
def after_refusal(net): return on_key(net, claims=false_c, answers=bend, **{"pass": lambda r: r.passes.__setitem__(0, r.passes[0] or {j: b"" for j in r.bad})})
def longer_answer(net): return on_key(net, claims=false_c, answers=lambda r: bend(r, places_of(r.f["k1"], range(8 * r.f["k1"]))))
def no_answer(net): return on_key(net, claims=lambda r: (false_c(r), setattr(r, "omit", (r.c.i,))))
def one_checker(net): return on_key(net, NEXT, claims=false_c)


def fit_leaves(r):
    for salt, v, path in r.leaves[r.c.i]:
        v[-1] = (int(v[-1]) + int(r.c.beta[0]) * r.eps * inv(r.f["k1"])) % Q
def forged_leaves(net): return on_key(net, claims=false_c, answers=bend, leaves=fit_leaves)


def flat_paths(net):
    """Fitted leaves with empty paths."""
    def leaves(r):
        fit_leaves(r)
        r.leaves[r.c.i] = [(s, v, []) for s, v, _ in r.leaves[r.c.i]]
    return on_key(net, claims=false_c, answers=bend, leaves=leaves)


def early_places(net):
    def answers(r):
        r.early[3] = r.peek(3)
        if r.early[3]:
            bend(r, places_of(r.f["k1"], pick(seed(r.c.dg, 3, [x[0] for x in r.early[3]]), r.f["k1"], r.f["t"])))
    return on_key(net, claims=false_c, answers=answers)


def short_toss(net):
    """The honest party is last, and the list of secrets leaves it out."""
    def answers(r):
        r.early[3] = [r.ps[j].open(which=3) for j in r.bad]
        bend(r, places_of(r.f["k1"], pick(seed(r.c.dg, 3, [x[0] for x in r.early[3]]), r.f["k1"], r.f["t"])))
    return on_key(net, (4, 4, (0, 1, 2)), claims=false_c, answers=answers)


def ground_places(net):
    """A false answer fits 62 places of 256, and a secret that need not open its commitment is chosen until all eight lie there."""
    def toss(r):
        xs = [x[0] for x in r.t4]
        for n in range(2000000):
            xs[r.c.i] = n.to_bytes(32, "little")
            if max(hashlib.shake_256(seed(r.c.dg, 3, xs) + bytes(1)).digest(8)) < 62 and max(pick(seed(r.c.dg, 3, xs), r.f["k1"], r.f["t"])) < 62:
                r.t4[r.c.i] = (xs[r.c.i], r.t4[r.c.i][1])
                return
    return on_key(net, claims=false_c, answers=lambda r: bend(r, places_of(r.f["k1"], range(62))), **{"toss 4": toss})


def early_weights(net):
    """The error moves to the value toward a corrupt partner, under weights that are known early."""
    def claims(r):
        false_c(r)
        x = r.peek(2)
        if x:
            beta = res(r.n + 2, Q, seed(b"" if "digest in toss" in net.drop else r.c.dg, 2, [y[0] for y in x]), "beta")
            r.claims[r.c.i][2] = (r.claims[r.c.i][2] - int(beta[0]) * r.eps * inv(beta[2])) % Q
    return on_key(net, claims=claims)


def early_products(net):
    r, out = Run(net, FOUR), []
    def project(r):
        r.prod = [p.products(tags={j: r.ps[j].echo("pass")[p.i] for j in p.others}) for p in r.ps]
        if None not in r.prod:
            r.o = sum(m["sum"] for m in r.prod)
        out.append(key_shows(r))
        return False
    r.go(upload=shift_sums, project=project)
    return out[0]


def long_secret(net):
    """A cheater's piece has one entry of 2^20, far over the mask w. The opened products show the honest piece."""
    r = Run(net, FOUR)
    r.c.bend["s"] = lambda x: x + 2 ** 20 * (np.arange(NSK) == 0)
    def look(r):
        k = add(*[red(r.ps[j].s) for j in r.bad])
        mine = np.concatenate([ringmul(k[a * DEG:(a + 1) * DEG], k[b * DEG:(b + 1) * DEG]) for a, b in PAIRS])
        x = mid(add(red(read(r.o, r.f["open"], r.n)), -mul(UP1, add(mine, red(sum(r.ps[j].w for j in r.bad))))))
        return same([*near(x[:DEG], UP1 << 21), *near(x[DEG:NSK], UP1 << 20)], r.ps[0].s)
    return watch(r, "products", look)


def projects_again(net):
    """One mask under fifteen tosses: each further projection gives twelve exact equations on list 1."""
    def look(r):
        m, rows, values = r.f["rows"], [], []
        for n in range(15):
            out = [p.project(opened=opened) for opened in [[r.t1[0]] + [(r.ps[j].secret[0], r.ps[j].echo(0)) for j in r.bad]] for p in r.ps] if n else r.pr
            if None in out:
                return False
            rows, values = rows + list(np.hstack([r.c.pi[:, :SIZE[0]], np.eye(m, dtype=np.int64)])), values + list(out[0]["sum"][:m])
        return same(mid(solve(rows, values)[:NSK]), r.ps[0].s)
    return watch(Run(net, FOUR), "project", look)


# A long noise of a holder shows the key D of its grower.
def low(r, c, g):
    """What a holder reads below the step, at each digit and coefficient."""
    made = r.prod[g]["hand"][c.i][0][0]
    v = [add(red(read(made[u * DEG:(u + 1) * DEG], r.f["hand"])), -inner(c.inR[g][u * W:(u + 1) * W], red(c.hx[g]))) for u in range(TAU)]
    return [[int(x) - UP2 * int(y) for x, y in zip(w, near(w, UP2))] for w in v]
def d_shows(by, slack=0): return lambda r: r.prod[0] is not None and all(abs(int(near([x[0]], by)[0]) - int(d)) <= slack for x, d in zip(low(r, r.c, 0), r.ps[0].D))
def long_left(r): r.c.bend["hsent"] = lambda h: {j: x + (LONG >> r.f["c2"]) * (np.arange(W) == 0) * (j == 0) for j, x in h.items()}
def calm(r, *keys): r.c.bend["z"] = lambda z: {x: r.c.y[x] if x in keys else v for x, v in z.items()}
def slot(r, j): return 1 + r.c.others.index(j)
def on_d(net, shape=FIVE, **lie):
    r = Run(net, shape)
    long_left(r)
    lie.pop("first", lambda r: None)(r)
    return watch(r, "products", d_shows(LONG), **lie)
def false_tau(r):
    m, p = r.f["rows"], r.ps[0]
    r.eps = (p.form(p.inz[r.c.i][:2 * m], p.inL[r.c.i]) - r.claims[r.c.i][slot(r, 0)]) % Q
    r.claims[r.c.i][slot(r, 0)] = (r.claims[r.c.i][slot(r, 0)] + r.eps) % Q


def holder_long(net): return on_d(net)
def holder_calm(net): return on_d(net, first=lambda r: calm(r, (3, 0)))


def others_go_on(net):
    """Party 3 alone checks the cheater and refuses at the places. Party 0 grows toward the cheater."""
    def answers(r):
        a, b = r.ans[r.c.i]
        r.ans[r.c.i], r.lenient = (a, moved(b, r.f["k1"], int(r.c.beta[slot(r, 0)]) * r.eps)), (3,)
    return on_d(net, first=lambda r: calm(r, (3, 0)), claims=false_tau, answers=answers)


def two_lists(net):
    """Party 0 gets a list with the value that it expects, and the others get the true one."""
    def claims(r):
        true, p = [list(c) for c in r.claims], r.ps[0]
        false_tau(r)
        mine, r.claims, plain_ = r.claims, true, p.claimed
        p.claimed = lambda claims: plain_(claims=mine)
    return on_d(net, first=lambda r: calm(r, (3, 0)), claims=claims)


def kernel_noise(net):
    """The sample is handed after toss 1, with a long noise in the kernel of the projection."""
    r, box = Run(net), {}
    def listed(r):
        x = r.early[0] = r.peek(0)
        if x:
            pi = toss1(r.f, seed(r.c.dg, 0, [y[0] for y in x]))[0][:, :DEG]
            box["d"] = np.array(solve(pi[:, 1:], -LONG * pi[:, 0].astype(object)), object)
            delta = arr([LONG, *box["d"]])
            c = r.c
            c.hsent[0] = np.concatenate([cut(add(red(read(c.hsent[0][:DEG], r.f["c2"])), delta), r.f["c2"]), c.hsent[0][DEG:]])
            r.up[c.i]["hand"][0] = r.retag(c.i, 0, (c.hsent[0], c.gsent), r.dg0)
            box["d"] = [int(v) for v in delta]
    def look(r):
        if "d" not in box:
            return False
        fit = lambda x, d: all(abs(int(mid([(a - b * d) % Q % UP2], UP2)[0])) < 2 ** 30 for a, b in zip(x, box["d"]))
        x = low(r, r.c, 0)[0]
        return [d for d in range(-5000, 5000) if fit(x[:1], d) and fit(x, d)] == [int(r.ps[0].D[0])]
    return watch(r, "products", look, listed=listed)


def fitted_z(net):
    """The projection is handed after toss 2, as a short vector with the same weighted sum."""
    def summed(r):
        x, c, m = r.peek(1), r.c, r.f["rows"]
        r.early[1] = x
        if x:
            chi = [int(v) for v in res(2 * m, Q, seed(c.dg, 1, [y[0] for y in x]), "chi")[m:]]
            goal = sum(a * int(b) for a, b in zip(chi, c.z[3, 0])) % Q
            rows = [[int(i == j) for j in range(m)] + [chi[i] << 20, 0] for i in range(m)] + [[0] * m + [Q << 20, 0], [0] * m + [-goal << 20, 64]]
            v = next(v for v in lll(rows) if abs(v[-1]) == 64 and v[-2] == 0)
            c.z[3, 0] = np.array(v[:m], np.int64) * (v[-1] // 64)
            r.pr[c.i]["hand"][0] = r.retag(c.i, 0, np.concatenate([c.z[2, 0], c.z[3, 0], c.z[4], c.z[5]]), r.dg1)
    return on_d(net, summed=summed)


def grower_long(net, quiet=False):
    """A noise of one step on the first digit moves D by one. The transfers fit, and a long noise is stored."""
    r = Run(net)
    r.c.bend["gsent"] = lambda x: np.concatenate([cut(add(red(read(x[:1], r.f["c2"])), [-UP2]), r.f["c2"]), x[1:]])
    if quiet:
        calm(r, 5)
    return r.go(products=lambda r: setattr(r.c, "D", r.c.D + np.array([1, 0, 0])))
def grower_calm(net): return grower_long(net, True)


def no_word(net):
    """A line plus a quotient by the factor of a spare point gives true sums under all weights."""
    r, k, t = Run(net, FOUR), FORM["k1"], FORM["t"]
    places, ext, coef = code(k)[:3]
    slope = lambda c: at([e * int(a) for e, a in enumerate(c)][1:], k)
    def table(x):
        fix = arr([-(inv(u + 1 - k) + slope(coef[u])) for u in range(k - t)] + [0] * t)
        x[0] = add(x[0], mm(fix[None, :], ext)[0], arr([inv(p - k) for p in places]))
        return x
    r.c.bend["table"] = table
    return watch(r, "products", lambda r: True)


def copied(net):
    """A rushing cheater copies samples, roots, projections, claims, answer and leaves of the honest party."""
    r = Run(net, FOUR)
    c, h = r.c, r.ps[0]
    def upload(r):
        r.sums += r.up[0]["sum"] - r.up[c.i]["sum"]
        r.lists[c.i] = (r.lists[0][0], r.lists[c.i][1])
        r.up[c.i]["hand"][0] = r.retag(c.i, 0, r.up[0]["hand"][c.i][0], r.dg0)
    def project(r):
        r.z += r.pr[0]["sum"] - r.pr[c.i]["sum"]
        r.pr[c.i]["hand"][0] = r.retag(c.i, 0, r.pr[0]["hand"][c.i][0], r.dg1)
    copy = lambda name: lambda r: getattr(r, name).__setitem__(c.i, getattr(r, name)[0])
    return watch(r, "pass", lambda r: r.passes[0] is not None, upload=upload, project=project, claims=copy("claims"), answers=copy("ans"), leaves=copy("leaves"))


# Draws and formed values.
def weak_matrix(net): return watch(Run(net), "upload", lambda r: same(near(mid(read(r.up[0]["sum"][:DEG], r.f["c1"])), 2 ** 40), r.ps[0].s[:DEG]), matrix=dict(matrix="weak"))
def one_a(net):
    def look(r):
        d = mid(r.prod[0]["hand"][2][0][1] - r.prod[0]["hand"][4][0][1], PR)
        return same(d, r.ps[0].b[2] - r.ps[0].b[4]) and any(d)
    return watch(Run(net), "products", look)
def bare_z(net):
    def look(r):
        m = r.f["rows"]
        est = np.linalg.lstsq(r.c.pi[:, :TAU].astype(float), r.pr[0]["hand"][r.c.i][0][2 * m:3 * m].astype(float), rcond=None)[0]
        return max(abs(est - r.ps[0].D)) < 16
    return watch(Run(net), "project", look)
def bare_rho1(net): return watch(Run(net), "claims", lambda r: r.claims[0][-1] == dot(r.c.om1, red(r.ps[0].s)))


def square(r):
    k = r.key()
    return mid(np.concatenate([ringmul(k[a * DEG:(a + 1) * DEG], k[b * DEG:(b + 1) * DEG]) for a, b in PAIRS]))
def tr_shows(r): return same(near(mid(read(r.o, r.f["open"], r.n)), UP1) - sum(r.ps[j].w for j in r.bad), square(r))
def no_w(net): return watch(Run(net), "products", tr_shows)
def named_dealers(net): return watch(Run(net), "products", tr_shows, dealers=dict(dealers=[[2, 4]] * (NV - NSK)))


def silent(r, c, fill):
    """A cheater with no secret and no mask, whose samples are one small constant."""
    zero = lambda x: x * 0
    c.bend.update(s=zero, u=lambda u: [x * 0 for x in u], v=lambda v: [x * 0 for x in v], y=lambda y: {k: x * 0 for k, x in y.items()}, sent=lambda x: x * 0 + fill,
                  hx=lambda h: {j: x * 0 for j, x in h.items()}, hsent=lambda h: {j: x * 0 for j, x in h.items()})


def no_g(net):
    """A noise inside the bound, and the opened sum shows the piece below the step."""
    r, by = Run(net, FOUR), 4096
    for j, fill in zip(r.bad, (0, 2 ** 55 - 1, 0)):
        silent(r, r.ps[j], fill)
    r.c.bend["sent"] = lambda x: x * 0 + (by >> 6) * (np.arange(len(x)) == 0)
    def look(r):
        x = mid(add(red(read(r.prod[0]["sum"], r.f["open"])), *[r.ps[j].stream("product pad", 0, NV - NSK, r.c.dg, "product") * -1 for j in r.bad]))[:NSK]
        return same(near(x - UP1 * near(x, UP1), by), r.ps[0].s)
    return watch(r, "products", look)


def no_grower_mask(net):
    r, by = Run(net), 2560
    silent(r, r.c, 0)
    r.c.bend["hsent"] = lambda h: {j: x * 0 + (by >> 6) * (np.arange(W) == 0) for j, x in h.items()}
    return watch(r, "products", d_shows(by + 32, 1))


def known_pad(r, i, rule, count, label): return add(*[(1 if i < j else -1) * r.ps[j].stream(rule, i, count, r.ps[j].dg, label) for j in r.bad])
def bare_term(net):
    def look(r):
        x = mid(add(red(read(r.prod[0]["sum"], r.f["open"])), -known_pad(r, 0, "product pad", NV - NSK, "product"), -r.ps[0].term))
        return max(abs(x)) <= 128
    return watch(Run(net), "products", look)


def z_of(r, g): return np.array([near(add(red(read(r.prod[g]["hand"][r.c.i][0][0][u * DEG:(u + 1) * DEG], r.f["hand"])), -inner(r.c.inR[g][u * W:(u + 1) * W], red(r.c.hx[g]))), UP2) % PR for u in range(TAU)])
def no_k(net):
    def look(r):
        a = r.c.hx[0][:DEG] % PR
        t = int(np.argmax(a))
        return same(z_of(r, 0)[:, t] * inv(a[t], PR) % PR, r.ps[0].D % PR)
    return watch(Run(net), "products", look)
def one_k(net):
    def look(r):
        a, z = r.c.hx[0][:DEG] % PR, z_of(r, 0)
        t, u = int(np.argmax(a)), int(np.argmin(a))
        return same((z[:, t] - z[:, u]) * inv(a[t] - a[u], PR) % PR, r.ps[0].D % PR)
    return watch(Run(net), "products", look)


def edge(net, starts=20):
    """A grower adds no mask and moves one product to the edge of its cell. In each start the verdict on the trees must give the sign of what the holder's rounding drops, and both verdicts must occur."""
    r, verdicts = None, set()
    for _ in range(starts):
        r, sent, before = Run(net, FOUR, after=r), [], len(net.refused)
        c, h = r.c, r.ps[0]
        def made(box):
            x = np.concatenate([add(inner(c.inL[0], red(y)), mul(UP2, c.K[0][d])) for d, y in enumerate(c.gy)])
            x[0] = (int(x[0]) + UP2 // 2) % Q
            sent.append(cut(x, r.f["hand"]))
            return {**box, 0: (sent[0], box[0][1])}
        c.bend["made"] = made
        passed = watch(r, "held", lambda r: True)
        if not passed and [x[2] for x in net.refused[before:]] != ["tree check"]:
            return False
        z = (int(c.K[0][0, 0]) + int(c.D[0]) * int(h.hx[c.i][0])) % PR
        dropped = mid([int(read(sent[0][:1], r.f["hand"])[0]) - int(inner(h.inR[c.i][:W], red(h.hx[c.i]))[0]) - UP2 * z - UP2 // 2])[0]
        if passed != (dropped < 0):
            return False
        verdicts.add(passed)
    return len(verdicts) == 2


def alter(net):
    def upload(r):
        (a, b), t = r.up[0]["hand"][1]
        r.up[0]["hand"][1] = ((a + 2 ** 30, b), t)
    return watch(Run(net), "products", lambda r: True, upload=upload)
def wide_sums(net): return watch(Run(net, FOUR), "products", key_shows, upload=lambda r: r.sums.__setitem__(0, r.sums[0] + Q + (BIG >> r.f["c1"])))      # the shifted sum, written outside its range
