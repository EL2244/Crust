"""More plays on proofs/pingo-two-rounds.md: errors that cancel between provers, hidden flags, and a signer that is asked in another pool, block or order."""
from itertools import permutations

from _two_round_plays_check import *
from _two_round_plays_lists import MOD, closes, linear, scene, theirs


def two_cancel(n, guess=False):
    """Cheater 3 enters a false latent. Cheater 4 has true entries, shifts y*, and halves the error at each level, so that its check value is minus that of 3.
    It runs step 5 again once the others have sent, and with guess it forms the weights from tr and the late entries."""
    n.start("four", (3, 4))
    keep = {}
    fm_of = lambda c, o: sum(c.field(o, 6 * c.levels(o, c.i) + 7, "late", o["tr"], c.i, "field", known=c.i).values()) % P
    n.K[3].lie.update(u=LONG, mend=lambda _, m, x, lay, mask: keep.update(lay3=lay))

    def p3(m, o):
        h0, claim = keep["lay3"]()
        X, Z, _, _ = fold(*claim, h0, fm_of(n.K[3], o), m["fold"])
        keep["d3"] = int(gate(obj(X).reshape(6, 1)) - Z) % P
        return m
    n.K[3].lie["proof"] = p3

    def m4(_, m, x, lay, mask):
        keep.update(lay4=lay, m4=m)
        o = next(iter(n.K[4].pools.values()))
        pd = Hs("view", o["tr"], {i: dict(tries=x["tries"], halves=x["halves"]) for i, x in {**keep["sent"], 4: m}.items()})
        g = lambda i: int(draw(P, 1, "view", pd, i)[0]) if guess else 1
        keep["e"] = keep["d3"] * 2**n.K[4].levels(o, 4) * g(3) * pow(g(4), -1, P) % P
        m["y"] = (m["y"] + keep["e"]) % P

    def p4(m, o):
        (h, (X, Z)), mask, E, out, half = keep["lay4"](), fm_of(n.K[4], o), keep["e"], [], pow(2, -1, P)
        for level in range(len(X[0]).bit_length() - 1):
            k = len(X[0]) // 2
            d = [v[k:] - v[:k] for v in X]
            line = lambda t: [(v[:k] + t * e) % P for v, e in zip(X, d)]
            E = E * half % P
            part = [int(gate(line(t)) + E - mask[6 * level + j]) % P for j, t in enumerate(NODES)]
            out += part
            h = Hs("fold", level, h, part)
            X = line(int(draw(P, 1, "coin", h)[0]))
        return dict(m, fold=out, ends=[int(v[0]) for v in X])

    def again(sent, r):
        keep["sent"] = sent
        n.K[4].lie.update(mend=m4, proof=p4)
        return {**sent, 4: n.K[4].late(h=r.h[4], line=r.line)["proof"]}
    r = Pool(n, (2,), edit=dict(AIM, proofs=again))
    return passed(r) and keep["d3"] != 0


def split_late(n):
    """Each signer is shown a latent of cheater 3 that is moved by its own place, so the moves lie on a line through zero. True if all turn ready on unequal entries."""
    def edit(m, i, r):
        own = dict(m["late"][3])
        own["tries"] = {a: v + i * np.eye(len(v), dtype=object)[n.R.at["late"]["u"].start] for a, v in own["tries"].items()}
        return dict(late={**m["late"], 3: own})
    r = Pool(n.start("four", (3, 4)), (2,), edit=dict(AIM, verdict=edit))
    return passed(r) and not same(r.state(1)["late"][3], r.state(2)["late"][3])


def hidden_flag(n, order=(True, False)):
    """All T active. An honest signer that is no speaker flags an attempt. All others are shown its flags cleared."""
    n.start("all", (1, 2))
    while True:
        r = Pool(n, (6,), edit=dict(idx=lambda x, r: x if {1, 2} <= set(r.o["Sp"][0]) else {}[0]))
        if not (r.ready and r.commit(0)):
            continue
        t, inside = r.blocks[0], r.eye.inside(r.o, 0)
        hit = [(j, a) for j in set(n.honest(r.S)) - set(r.o["Sp"][0]) for e, a in enumerate(inside) if [i for i, x in t["flags"].items() if x[e]] == [j]]
        if hit:
            break
    j, a = hit[0]
    true, t["flags"] = t["flags"], {**t["flags"], j: [0] * len(inside)}
    r.edit["opens"] = lambda m, i, r: dict(m, flags=true) if i == j else m
    r.opens(0)
    own = r.state(j)["blocks"][0]["ct"]
    for use_own in order:
        q = Ask(r, 0, (a[1],), b"m%d" % use_own, more=lambda i: dict(ct=own) if i == j and use_own else {})
        if q.line and q.two():
            return closes(q) if q.chain else hidden_flag(n, order)
    return False


def other_pool(n):
    """Honest speaker 4 sends round 1 in a second pool, where it is idle in block 0. The coin opens before it marks."""
    r = scene(n, 6)
    while True:
        B = Pool(n, (6,), edit=dict(idx=lambda x, r: x if 4 not in r.o["A"][0] else {}[0]))
        ks = tuple(k for k in r.blocks[0]["free"] if B.ready and (0, k) in B.o["live"])[:2]
        if len(ks) == 2:
            break
    q = Ask(r, 0, ks, who=[1, 2, 3, 5])
    early = n.K[4].ask(h=B.h[4], b=0, ct=r.blocks[0]["ct"], text=q.text, ks=ks)
    unmarked = not r.state(4)["lists"] and not r.state(4)["seen"]
    line = [sum(x) % P for x in zip(early, *q.sent.values())]
    told = [x and x["ct"] for x in q.picked(line)]
    late = n.K[4].ask(h=r.h[4], b=0, ct=r.blocks[0]["ct"], text=q.text, ks=ks, sds=r.blocks[0]["sds"])
    return bool(unmarked and late and q.two(line) and closes(q) and told == [x and x["ct"] for x in q.picks])


def sums_of(n, r, bodies, d2, k, e, cut):
    """The honest terms for prime number e, with the pads toward corrupt parties removed."""
    p, tot = n.R.pr[e], 0
    for j, raw in bodies.items():
        x = cut(raw)[0][e]
        tot = tot + x - sum((1 if j < l else -1) * draw(p, len(x), "body", n.seed(r.o, tuple(sorted((j, l)))), d2, k, p) for l in n.C)
    return tot % p


def solve_two(n, r, e, tot, one, two):
    """one = (signers, attempt, challenge), two likewise. Gives both values at 0 from the lanes of corrupt speaker 1."""
    p, nl = n.R.pr[e], n.R.lanes[e]
    lane = n.theirs(r.o, lambda s, U: draw(p, nl, "lane", s, U, r.o["pid"], 1, p), 1)
    at = lambda j: np.append(1, sum(weight(U, 0, j, p) * x for U, x in lane.items() if j not in U) % p)
    cols, rhs = [], tot[:1 + nl].copy()
    for who, a, c in (one, two):
        known, col = theirs(n, r, a, c, e), 0
        for j in who:
            L = weight(others(r.S, (j,)), j, 0, p)
            col = col + L * value(p, through({0: 1, **{x: 0 for x in known}}, p), j) * at(j)
            rhs = rhs - L * value(p, through({0: 0, **known}, p), j) * at(j)
        cols.append(col % p)
    return linear(np.stack(cols, 1), rhs % p, p)


def other_block(n):
    """Each honest signer is told a block in which it is idle. Nobody marks, and the coordinator picks all challenges."""
    n.start("four", (1, 3))
    while True:
        r, b0, b1 = Pool(n, (7, 7), edit=AIM), 0, 1
        good = [k for k in range(7) if (b0, k) in r.o["live"] and (b1, k) in r.o["live"]]
        if len(good) > 4:
            break
    R, text, told, k = n.R, (b"", b"m"), {2: b0, 5: b0, 4: b1}, good[0]
    n.approve(r.S, r.S, text)
    mu, ct, rows, vals = R.mu(n.rec["pk"], *text), bytes(64), [], []
    cut = Ask.cut.__get__(type("Q", (), dict(o=r.o, R=R)))
    lists = [(k,) + x for m in range(5) for x in permutations(good[1:5], m)][:40]
    for t, ks in enumerate(lists):
        dg = r.eye.first(r.o, b0, ct, ks, mu, None)
        sent = {j: n.K[j].ask(h=r.h[j], b=b, ct=ct, text=text, ks=ks) for j, b in told.items()}
        if None in sent.values():
            return False
        mine = [((obj(basis(r.S, i, P)[:3]) * n.K[i].coin(r.state(i), dg) + n.K[i].pad(r.state(i), r.S, P, 3, "coinpad", dg)) % P).tolist() for i in n.C]
        line = [sum(x) % P for x in zip(*sent.values(), *mine)]
        picks = [Hs("chosen", t, size=48)] + [None] * (len(ks) - 1)
        out = {j: n.K[j].answer(h=r.h[j], dg=dg, line=line, picks=picks) for j in told}
        if None in out.values():
            return False
        c, d2 = R.ball(picks[0]), r.eye.second(dg, line, picks)
        got = [solve_two(n, r, e, sums_of(n, r, {j: x[0] for j, x in out.items()}, d2, k, e, cut), ((2, 5), (b0, k), c), ((4,), (b1, k), c)) for e in range(2, len(R.pr))]
        if any(x is None for x in got):
            return False
        rows.append(np.concatenate([[1], -c, -R.form(c)[1:]])), vals.append([int(x[0]) for x in got])
    sol = [linear(np.array(rows), np.array(vals)[:, e], p) for e, p in enumerate(R.pr[2:])]
    if any(x is None for x in sol):
        return False
    m = prod(R.pr[2:])
    x = (R.crt(sol, R.pr[2:]) + m // 2) % m - m // 2
    A = (1, 3, 4)
    u4, g4 = x[1:1 + R.D] - sum(r.state(i)["u"][b0, k] for i in n.C), x[1 + R.D:] - sum(r.state(i)["aux"][A]["g"][1:] for i in n.C)
    return bool((u4 == r.state(4)["u"][b0, k]).all() and (g4 == r.state(4)["aux"][A]["g"][1:]).all() and r.state(4)["blocks"][b0]["at"] == 8)


def turned_list(n):
    """Speaker 4 gets the list (k1, k2), and the idle signers get (k2, k1) with the picks of 4."""
    r = scene(n, 10)
    free = r.blocks[0]["free"]
    for t in range(0, len(free) - 1, 2):
        ks = tuple(free[t:t + 2])
        q = Ask(r, 0, ks, b"%d" % t, more=lambda i: dict(ks=ks[::-1]) if i in (2, 5) else {})
        if not (q.line and q.two()):
            return False
        if len(q.chain) == 2:
            a, (c1, c2) = (0, ks[0]), (n.R.ball(x["ct"]) for x in q.picks)
            bodies = {4: q.bodies[4][0], 2: q.bodies[2][1], 5: q.bodies[5][1]}
            got = [solve_two(n, r, e, sums_of(n, r, bodies, q.d2, ks[0], e, q.cut), ((4,), a, c1), ((2, 5), a, c2)) for e in range(2, len(n.R.pr))]
            return all(x is not None and (int(x[0]), int(x[1])) == (truth(n, r, a, c1) % p, truth(n, r, a, c2) % p) for x, p in zip(got, n.R.pr[2:]))
    return False


def keys_sent(n):
    """With the keys of the top digit all covers come off."""
    r = Pool(n.start("four", (3, 4)), (2,), edit=AIM)
    a, o, sent = r.o["live"][0], r.state(3), r.log["ready"][1]["keys"]
    keys = {j: n.R.garble((o["pid"], a, j), n.K[j].delta_lanes(r.state(j)), r.state(j)["zero"][a])[1] for j in (3, 4)} | ({1: sent[a]} if sent else {})
    seeds = {int(r.rows[a][d, 0] - sum(r.eye.over(o, a, j, d, 1, keys[j][d]) for j in keys)) % P for d in range(n.R.G)}
    return seeds == {r.state(1)["s0"][a], n.K[1].accept(r.state(1), a)}


one = lambda play, *a: [lambda n: play(n, *a)]
READY, FLAG = "a pool turns ready on a false latent", "a flagged attempt is listed and closes"
more_table = [("keys in covers only", "the keys of the top digit stay: both seeds of an honest speaker", one(keys_sent)), ("weights of the view", "a weight for each prover: " + READY, one(two_cancel)),
              ("foldings in the view", "the foldings, with y*, in pd: " + READY, one(two_cancel, True)), ("flags in the content", "flags in ct: " + FLAG, one(hidden_flag)), ("bound content", "the bound ct: " + FLAG, one(hidden_flag, (False,))),
              ("content in the first digest", "ct in the first digest: " + FLAG, one(hidden_flag)), ("pd in the first digest", "pd in it: a challenge known before its attempt is marked", one(other_pool)),
              ("block in the first digest", "the block in it: an honest latent, and its spectrum but for the constant coefficient, before any commit", one(other_block)),
              ("list in the first digest", "the list in it: v under two challenges" + MOD, one(turned_list))]
more_idle = [("entries in the view", "late entries in pd", one(split_late))]
