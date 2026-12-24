"""Plays of plain_forms_inputs.py against wide masks. Each gives True if the move worked."""
from _plain_forms_lead import *
from _plain_forms_parts import _F, _I, _by


def divide(x, c):
    """x / c in the ring, polynomial by polynomial."""
    return _by(_by(x, _F) * inverse(_by(c % Q, _F)) % Q, _I).reshape(-1)


def null(rows):
    """A basis of the combinations of these rows that vanish modulo q."""
    pivots, out = {}, []
    for i, row in enumerate(rows):
        r, t = {k: v % Q for k, v in row.items() if v % Q}, {i: 1}
        while r:
            lead = min(r, key=repr)
            if lead not in pivots:
                pivots[lead] = r, t
                break
            p, u = pivots[lead]
            m = r[lead] * inv(p[lead]) % Q
            r, t = ({k: v for k in a.keys() | b.keys() for v in [(a.get(k, 0) - m * b.get(k, 0)) % Q] if v} for a, b in ((r, p), (t, u)))
        if not r:
            out.append(t)
    return out


def split(net, same=None, runs=None, f=1, bad=None, **kw):
    """Each honest signer is told another top. The coordinator strips what the cheaters know, takes the pads that differ in the field same as equal, and looks for sums with no pad and no mask."""
    g = Group(net, "band", f, bad, **kw)
    for att in g.batch() or ():
        W, C, honest = g.start(att, g.approve()), tuple(sorted(net.bad)), [j for j in g.S if j not in net.bad]
        at, m, rows, told, truth = g.seen[att], min(b - a for x in g.prof["parts"] for a, b in x if b > a) // 2, [], [], []
        first = H("view", at["last"], att[1], at["msg"])
        for j in honest:
            Wj = (W + (np.arange(NW) == j)) % 16
            c, d, mine = g.told(att, Wj)["c"], H("reply", first, Wj), runs(j) if runs else at["runs"]
            out = g.p[j].open(att=att, W=Wj, **(dict(runs=mine) if runs else {})) or {}
            point = lambda l, pt: [(pt["xi"] + 8 * times_c(c, g.p[l].s1) + pt["eta"]) % Q, (pt["xi2"] - 16 * times_c(c, g.p[l].s2) + pt["eta2"]) % Q]
            known, key = {l: point(l, g.p[l].atts[att]["points"]) for l in C}, [8 * times_c(c, g.key.s1) % Q, -16 * times_c(c, g.key.s2) % Q]
            for (r, vec), x in out.items():
                (a, b), run = g.prof["parts"][vec][at["opens"][r]], tuple(mine[r])
                if j not in run:
                    continue
                w = weight(j, run)
                x = (x + sum(g.p[l].open_pad((l, j), att, d, r, vec, b - a) for l in C if l in run) - w * sum(weight(l, (0,) + C, j) * known[l][vec][a:b] % Q for l in C)) % Q
                for h in (0, 1):
                    factor = w * weight(0, (0,) + C, j) % Q
                    pads = {("pad", *(sorted((j, l)) if same == "digest" else (j, l)), same != "run" and r, same != "vector" and vec, same != "place" and h): 1 if j < l else -1 for l in run if l != j and l not in C}
                    rows.append({("value", a + h * m, vec): factor, **pads})
                    told.append(x[h * m:(h + 1) * m])
                    truth.append(factor * key[vec][a + h * m:a + (h + 1) * m] % Q)
        for t in null(rows):
            want = sum(v * truth[i] % Q for i, v in t.items()) % Q
            if want.any() and np.array_equal(sum(v * told[i] % Q for i, v in t.items()) % Q, want):
                return True
    return False


def lies(tries=40, size=4, on=None, before=None, more=None, kind="band", opts=None, skip=(), tops=None, judge=Group.foreign, **kw):
    """Attempts under a lie in the batch (before, more) or after the message (on), until a response shows that the stock signer does not give."""
    def play(net):
        g = Group(net, kind, **kw)
        if opts:
            opts(g)
        left = tries
        while left > 0 and g.ok:
            left -= size
            for att in g.batch(({},) * size, **({"on": before(g)} if before else {}), more=more) or ():
                extra = dict(skip=skip, **({"tops": tops(g.seen[att])} if tops else {})) if kind == "band" else {}
                if judge(g, att, g.attempt(att, g.approve(), on(g, att) if on else lambda stage, x: x, **extra)):
                    return True
        return False
    return play


def at_stage(stage, change): return lambda *ctx: lambda s, x: change(x, *ctx) if s == stage else x
def middle(g, at, vec): return (at["tops"]["eta2" if vec else "eta"] * Q // 2 ** g.prof["a"][vec] + Q // 2 - (16 * at["D"] if vec else 0)) % Q


def empty(*vecs):
    """False sums that put each window far from all bounds."""
    return at_stage("sums", lambda x, g, att: [[middle(g, g.seen[att], v) if v in vecs else x[0][v] for v in (0, 1)]])


def two_points(g, att):
    """Among f + 1 signers the cheater fits its points of step 3 to the value 0."""
    def on(stage, x):
        if stage == "points" and x:
            bits, rest = x[2]["points"][0]
            pts = [(fit({0: bits * 0, 2: bits}, 1, True, 3)[0], fit({0: rest * 0, 2: rest}, 1, at=3)[0])]
            x[3] = dict(points=pts, macs=g.p[3].macs("points", [att], {3: pts}, True))
        return empty(0, 1)(g, att)(stage, x)
    return on


def dithers(g, att, psi):
    """The response, from psi on all places. The cheater holds one dither, and the other follows modulo 8."""
    at, mine = g.seen[att], g.p[3].atts[att]["u"]
    return centre(((psi + at["g"] - mine - (psi + at["g"] - mine) % 8) * I8 - G) % Q)


def all_masks(how):
    """All of psi shows after step 2, from masks that are known or that open apart."""
    def play(net):
        g, got = Group(net, "band", **(dict(a=(23, 23), bm=23, bm2=23) if how == "digits" else {})), {}
        g.p[3].numbers = lambda x: got.update(x) or x
        for _ in range(4):
            for att in (g.batch(({},) * 3) or [])[1:]:
                at = g.seen[att]
                g.opened(att, g.start(att, g.approve()))
                if how == "digits":
                    mine = got[(*att, "eta", 0), "set"]
                    psi = (at["delta"][0] - gamma((at["tops"]["eta"] - mine) % 2 ** 23) - gamma(mine)) % Q
                else:
                    psi = np.concatenate([x[0] if np.ndim(x) > 1 else x for x in (at["apart"][r, 0] for r in range(3))])
                if g.foreign(att, dithers(g, att, psi)):
                    return True
        return False
    return play


def many(**kw):
    """More than 150 masks open in one attempt."""
    def play(net):
        g = Group(net, "band", **(dict(bm=5, bm2=6) | kw))
        for att in g.batch(({},) * 4) or ():
            seen = []
            g.attempt(att, g.approve(), lambda s, x: seen.append(x[3]) or x if s == "band" else x)
            run = net.runs[att[0]]
            for band in seen:
                eta, mark = fit({j: x["points"][0] for j, x in band.items()}, 1)[0], g.rule.marked(g.seen[att], *g.rule.windows(g.seen[att], g.seen[att]["tops"]))
                true = np.concatenate([net.value(run, ((*att, k, 0), "x"))[0][m] for k, m in zip(("eta", "eta2"), mark)])
                if len(eta) > 150 and np.array_equal(eta, true):
                    return True
        return False
    return play


def two_challenges(how):
    """Two openings of one value and mask give a vector of the key."""
    def play(net):
        g = Group(net, "band")
        atts = g.batch(({}, {("xi2", 0): 0, ("eta2", 0): 0} if how == "named" else {})) or ()
        got = []
        for att in atts[:1] * 2 if how == "again" else atts:
            W = (g.seen[att]["W"] + 1) % 16 if got and how == "again" else g.start(att, g.approve())
            got.append((g.opened(att, W), g.seen[att]["c"]))
        if len(got) < 2 or got[1][0] is None:
            return False
        (x, c), (y, e), vec = *got, int(how == "named")
        return np.array_equal(centre(divide((x[vec] - y[vec]) * inv(-16 % Q if vec else 8) % Q, c - e)), g.key.s2 if vec else g.key.s1)
    return play


def far(z): return (np.abs(z) >= G1 - BETA).sum() > NZ // 2


def named_nonce(net):
    """The second attempt of a batch names the nonce of the first and opens alone. Its dithers are its own and g is that of the first, so the response is long on most places."""
    g = Group(net, "band")
    for _ in range(12):
        for att in (g.batch(({}, {("xi", 0): 0})) or [])[1:]:
            z = g.attempt(att, g.approve())
            if g.foreign(att, z) and far(z):
                return True
    return False


def same_stream(net):
    """The mask is the nonce, so the band shows values of c s1."""
    g = Group(net, "band")
    for att in g.batch(({},) * 2) or ():
        seen = []
        g.attempt(att, g.approve(), lambda s, x: seen.append(x[3]) or x if s == "band" else x)
        at = g.seen[att]
        mark = g.rule.marked(at, *g.rule.windows(at, at["tops"]))[0]
        for band in seen:
            eta = fit({j: x["points"][0] for j, x in band.items()}, 1)[0][:mark.sum()]
            if mark.sum() > 9 and np.array_equal((at["delta"][0][mark] - 2 * eta) * I8 % Q, times_c(at["c"], g.key.s1)[mark]):
                return True
    return False


def forged(how):
    """A signature on a message that nobody approved. Two moves take the other fixed hash, and shift the top by the difference of two values of mu."""
    def play(net):
        g, other = Group(net, "band", hash="stock" if how == "unapproved" else "other"), b"never approved"
        halves = lambda m: np.stack([m & 15, m >> 4], 1).reshape(-1)
        for _ in range(15):
            msg = other if how == "unapproved" else g.approve()
            a, b = (halves(np.frombuffer(fips.message_rep(g.key.pk, x), np.uint8).astype(np.int64)) for x in (other, msg))
            shift = np.concatenate([(a - b) % 16, np.zeros(NW - 128, np.int64)])
            for att in g.batch(({},) * 4, lambda s, x: {k: (v + G * shift) % Q for k, v in x.items()} if s == "difference" and how == "term" else x) or ():
                z = g.attempt(att, msg, lambda s, x: (x + shift) % 16 if s == "top" and how == "top" else x)
                if z is not None and g.key.finish(g.prof, other, g.seen[att]["ct"], z, (g.seen[att]["w1"] - shift) % 16):
                    return True
        return False
    return play


def early_top(net):
    """Signer 2 has not approved, and a part of the top shows."""
    g = Group(net, "band")
    for att in g.batch() or ():
        W, (a, b) = g.start(att, g.approve([1]), [1, 3]), g.prof["parts"][1][2]
        parts = g.seen[att].get("top parts")
        return np.array_equal(number(parts[2]) if parts else W[a:b], net.atts[att]["top"][a:b])


def stripped_top(net):
    """Signer 2 has not approved. On the part of the run (1, 3) the cheater takes its pad from the term of signer 1, and its own point then decides each bit of the top."""
    g = Group(net, "band")
    (att,) = g.batch()
    g.start(att, g.approve([1]), [1, 3])
    me, (a, b) = g.p[3], g.prof["parts"][1][2]
    at = me.atts[att]
    term = g.seen[att]["sent"][1] ^ me.pad((1, 3), at["W"].shape, 2, me.layer, me.kid, at["d"], "top").astype(np.uint8)
    one = MUL[weight(1, tuple(g.S), 0, True), fit({0: np.ones_like(at["W"]), 3: at["W"]}, 1, True, 1)[0]] & 1
    return np.array_equal(number(term == one)[a:b], net.atts[att]["top"][a:b])


def more_dithers(net):
    """All three signers hold dithers, and nobody lies. To save tries, this play picks attempt and message by the truth: one low part at -(gamma2 - beta), and all else inside."""
    g = Group(net, "band", rule="more dithers", bp=20, b2=20)
    for _ in range(200):
        for att in g.batch(({},) * 4) or ():
            at, y = g.seen[att], net.atts[att]["y"]
            w, U = times_a(g.key.A, y % Q), net.dither(net.runs[att[0]], att[1], "u2", at["owners"])
            w1 = high_bits(w)
            near = (np.abs(centre(w - G * w1) + G2 - BETA) < 40) & (16 * BETA + U - w1 >= low_window(g.prof, at["rest"], w1)[0])
            for i in range(600 * near.any()):
                msg = b"picked %d" % i
                c = fips.sample_in_ball(challenge("stock", fips.message_rep(g.key.pk, msg), w1))
                r = centre((w - times_c(c, g.key.s2) - G * w1) % Q)
                if ((r == BETA - G2) & near).any() and (np.abs(r[~near]) < G2 - BETA - 4).all() and np.abs(y + centre(times_c(c, g.key.s1))).max() < G - BETA - 12:
                    for x in g.p.values():
                        x.approve(g.kid, msg)
                    if g.foreign(att, g.attempt(att, msg)):
                        return True
                    break
    return False


def bare_point(net):
    """The run of the two honest signers has an empty part. Each opens its other part on a top of its own, and signer 1 sends its points of step 3 with no MAC from signer 2."""
    g = Group(net, "band", parts=[[(0, 0), (0, 640), (640, NZ)], [(0, 0), (0, 768), (768, NW)]])
    (att,) = g.batch()
    W, at, c, mine, sums = g.start(att, g.approve()), g.seen[att], {}, {}, [np.zeros(NZ, np.int64), np.zeros(NW, np.int64)]
    first, pt = H("view", at["last"], att[1], at["msg"]), g.p[3].atts[att]["points"]
    for j in (1, 2):
        Wj = (W + (np.arange(NW) == j)) % 16
        c[j], d = g.told(att, Wj)["c"], H("reply", first, Wj)
        mine[j] = [(pt["xi"] + 8 * times_c(c[j], g.p[3].s1) + pt["eta"]) % Q, (pt["xi2"] - 16 * times_c(c[j], g.p[3].s2) + pt["eta2"]) % Q]
        for (r, vec), x in g.p[j].open(att=att, W=Wj).items():
            (a, b), run = g.prof["parts"][vec][r], at["runs"][r]
            if 3 in run:
                sums[vec][a:b] = (x + g.p[3].open_pad(run, att, d, r, vec, b - a) + weight(3, run) * mine[j][vec][a:b]) % Q
    g.p[1].seal(atts=[att], sums=[sums])
    g.p[3].atts[att]["d"] = last = H("reply", H("reply", first, (W + (np.arange(NW) == 1)) % 16), *sums)
    out, on = g.p[1].points(atts=[att], macs={2: bytes(32), 3: g.p[3].macs("seal", [att], to=True)[1]}), np.concatenate([np.arange(NZ) < 640, np.arange(NW) < 768])
    if out is None:
        return False
    chi = draw(last, "chi'", (DEG, NZ + NW))
    value = fit({1: out["points"][0][1], 3: (chi * (np.concatenate(mine[1]) - np.concatenate(sums)) % Q).sum(1) % Q}, 1)[0]
    want = (chi * (on * np.concatenate([8 * times_c(c[1] - c[2], g.key.s1), -16 * times_c(c[1] - c[2], g.key.s2)]) % Q) % Q).sum(1) % Q
    return bool(want.any() and np.array_equal(value, want))


def old_pad(net):
    """One pad serves two attempts. The first opens on split tops and the second on one, and the run of the two honest signers gives sums on s1."""
    g, value, c, run = Group(net, "band"), {}, {}, (1, 2)
    one, two = g.batch(({}, {}))
    W, W2, (a, b) = g.start(one, g.approve()), g.start(two, g.approve()), g.prof["parts"][0][0]
    own = lambda att, e: (g.p[3].atts[att]["points"]["xi"] + 8 * times_c(e, g.p[3].s1) + g.p[3].atts[att]["points"]["eta"])[a:b] % Q
    for j in run:
        Wj = (W + (np.arange(NW) == j)) % 16
        c[j], x, y = g.told(one, Wj)["c"], g.p[j].open(att=one, W=Wj)[0, 0], g.p[j].open(att=two, W=W2)[0, 0]
        value[j] = fit({j: (x - y) * inv(weight(j, run)) % Q, 3: (own(one, c[j]) - own(two, g.told(two, W2)["c"])) % Q}, 1)[0]
    return np.array_equal((value[1] - value[2]) % Q, 8 * times_c(c[1] - c[2], g.key.s1)[a:b] % Q)


def false_lists(how):
    """Signer 1 cheats, signer 2 releases beside it, and signer 3 is honest. The lists of step 5 give signer 2 false masks."""
    def play(net):
        g, old = Group(net, "band", bad=(1,)), {}
        line = lambda known, at: fit(known, 1, at=at)[0]
        for _ in range(60):
            att = g.batch()[0]
            at = g.seen[att]
            g.opened(att, g.start(att, g.approve()))
            mark = g.rule.marked(at, *g.rule.windows(at, at["tops"]))
            n, goal = mark[0].sum() + mark[1].sum(), (np.concatenate([at["delta"][0][mark[0]], at["delta"][1][mark[1]]]) - Q // 2) % Q
            atts = sorted([att, old.pop(n)]) if how == "order" and n in old else [att]
            if how == "order" and len(atts) < 2:
                old[n] = att
                continue

            def on(stage, x):
                if stage != "band":
                    return x
                own, other, mac = x[3][2]["points"], x[3][3]["points"], x[3][3]["macs"][2]
                if how == "order":
                    names, lists = atts[::-1], {3: other, 1: [line({2: a, 3: b}, 1) for a, b in zip(own[::-1], other)]}
                else:
                    names, (a, b), was = atts, (own[0], other[0]), old.get(n)
                    old[n] = (b, mac)
                    if how == "digest":
                        b, mac = was or (b, mac)
                    lists = dict(few={1: line({0: goal, 2: a}, 1)}, macs={1: line({0: goal, 2: a}, 1), 3: line({0: goal, 2: a}, 3)}, own={1: line({0: goal, 3: b}, 1), 2: line({0: goal, 3: b}, 2), 3: b},
                                 degree={1: line({0: goal, 2: a}, 1), 3: b}, ends={1: a, 3: a}, digest={1: line({2: a, 3: b}, 1), 3: b})[how]
                    lists, mac = {j: [v] for j, v in lists.items()}, x[3][2]["macs"][3] if how == "ends" else mac
                macs = {3: mac, 1: g.p[1].macs("band", names, {1: lists[1]}, True)[2]}
                return lambda j: names if j == 2 else atts, lambda j: dict(sorted(lists.items())) if j == 2 else x[1](j), lambda j: macs if j == 2 else x[2](j)
            z = g.rest(atts, on)
            if any(g.foreign(k, v) for k, v in z.items()):
                return True
        return False
    return play
