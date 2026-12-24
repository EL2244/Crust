"""Plays on Table A and on steps 1 to 5 of proofs/pingo-two-rounds.md. A move reads public messages and corrupt stores, and the truth serves only to judge it."""
from _two_round_lead import *


def aim(want):
    """A cheater grinds its string of step 1 until block 0 has this turn."""
    def grind(names, r):
        at, n = r.S.index(min(r.n.C & set(r.S))), r.n
        while True:
            names[at] = n.rng.bytes(32)
            o = dict(d=n.desc, S=r.S, f=n.g["f"], sizes=r.sizes, pid=Hs("pool", n.kid, r.S, r.sizes, names, r.run))
            r.eye.roles(o)
            if o["turn"][0] == want:
                return names
    return grind


def sigma(n, r, keys=None): return n.theirs(r.o, lambda k, U: draw(PP, n.R.n1, "keymask", k, U, r.o["pid"]), keys=keys)
def unmask(n, r, keys=None): return hasattr(r, "shat") and n.s1(r.shat + sum(sigma(n, r, keys).values()))
def bits_of(n, r, a): return run_of(n, r)["b"][a]
def whole_z(n, r, a, c): return (sum(r.state(i)["blocks"][a[0]]["y"][a][:n.R.n1] for i in r.o["A"][a[0]]) + n.R.times(c, n.key[:n.R.n1]) + PP // 2) % PP - PP // 2


def places(r, b=0, count=2):
    """Honest requests on all attempts of a block, and what each place showed."""
    r.block(b)
    while r.ready and r.blocks.get(b, {}).get("free"):
        q = request(r, b, count, b"%d" % len(r.blocks[b]["free"]))
        if not q.two():
            return
        for x in q.walk().seen:
            yield q, x


def shifted(n, r, by): return any((x["v"] - truth(n, r, x["a"], x["c"])) % n.R.M == by(x["a"]) % n.R.M != 0 for _, x in places(r))


def low_end(n):
    """One digit below zero: a total under the range wraps to the top and passes, where the test on the true total refuses."""
    if not n.start("four", L=1):
        return False
    for _ in range(3):
        r = Pool(n, (8,))
        for q, x in places(r):
            R, E = n.R, run_of(n, r)["E"][x["a"]]
            total = (x["v"] - run_of(n, r)["R"][x["a"]] + R.M // 2) % R.M - R.M // 2 - x["v"] % R.w
            if q.won is not None and x is q.seen[-1] and E is not None and total + R.n * E < R.n * R.v0 and (q.z == whole_z(n, r, x["a"], x["c"])).all():
                return True
    return False


def wider_set(n, how):
    six = (1, 2, 3, 4, 5, 6)
    if how == "row":
        return n.start("all", T=6) and unmask(n, Pool(n, (1,), six, stop=3))
    n.start("all")
    return unmask(n, Pool(n, (1,), six, stop=3, **(dict(row=dict(n.g, T=6)) if how == "request" else {})))


def small_f(n, g): return n.start(g, f=1) and unmask(n, Pool(n, (1,), stop=3))
def few_active(n): return n.start("turns", (1, 2), act=2) and n.s1(sum({**n.K[1].store["piece"], **n.K[2].store["piece"]}.values())[:n.R.n1])
def no_list(n): return n.start("four", most=0) and not any(places(Pool(n, (3,))))


def planted_run(n):
    n.start("helped")
    keys = {G: n.rng.bytes(32) for G in combinations(n.K, 3)}
    return unmask(n, Pool(n, (1,), stop=3, run=b"planted", keys=keys), keys)


def apart(one, two, x, y): return bool((one - two == x - y).all() and (x != y).any())


def replayed(n):
    r = Pool(n.start("four"), (2,), stop=3)
    again, i = Pool(n, (2,), edit=dict(names=lambda x, _: r.names), stop=3), r.o["A"][0][0]
    return hasattr(again, "early") and apart(r.early[i]["tries"][0, 0], again.early[i]["tries"][0, 0], r.state(i)["x"][0, 0], again.state(i)["x"][0, 0])


def two_builds(n, what):
    if what == "roles":
        n.start("four")
        n.K[1].alt = n.K[3].alt = True
        pools = [r for r in (Pool(n, (1,)) for _ in range(3)) if r.o["pid"][0] % 6 != r.o["pid"][1] % 6]  # the two bytes give other active sets
        return bool(pools) and not any(r.ready for r in pools)
    n.start("turns", (2, 3))
    n.K[1].alt = True
    r = Pool(n, (1,), edit=dict(names=aim((4, 5, 1))), stop=3)
    count = lambda U: (others((4, 5, 1), U)[0] == 1) + (others((1, 4, 5), U)[0] != 1)
    return n.s1(r.shat + sum(count(U) * x for U, x in sigma(n, r).items()))


def honest_line(line, r):
    """On split lists the coordinator sends the polynomial through the points of the f + 1 honest signers, which passes the test of each own point."""
    return through({r.S.index(j) + 1: r.log["toss"][j] for j in r.n.honest(r.S)})


def second_candidate(n, where, odd=None):
    """Speaker 3 has one index for the engine and another for the check, or one for signer 'odd' and another for the rest."""
    n.start("four", (3, 4))
    R, c, by = n.R, n.K[3], {}

    def two(idx, r):
        o, other = r.state(3), {a: dict(x) for a, x in idx.items()}
        for a in idx:
            hi = [c.number(c.sums(o, a, 3, 0, t)) for t in range(64)]
            t = next(t for t in range(64) if hi[t] < R.G and hi[t] != hi[idx[a][3][0]])
            other[a][3], by[a] = (t, idx[a][3][1]), R.w * (hi[t] - hi[idx[a][3][0]])
        r.other = other
        return idx
    edit = dict(names=aim((1, 3, 4)), idx=two)
    if where == "toss":
        edit["toss"] = lambda m, i, r: dict(m, idx=r.other)
    if where == "split":
        edit.update(indices=lambda m, i, r: dict(idx=r.other) if i == odd else m, line=honest_line)
        return Pool(n, (3,), edit=edit).ready
    return shifted(n, Pool(n, (3,), edit=edit), by.get)


def tied_candidates(n, odd):
    """Speaker 3 names two candidates whose bits agree on each piece that signer 'odd' shares with another honest signer, and differ on the piece that it shares with cheaters alone."""
    n.start("four", (3, 4))
    R, c, by, swap, lone = n.R, n.K[3], {}, {}, others((1, 2, 5), (odd,))

    def two(idx, r):
        o, first, r.other = r.state(3), {a: dict(x) for a, x in idx.items()}, {a: dict(x) for a, x in idx.items()}
        for a in idx:
            bits = [c.bits(o, a, 3, 0, t) for t in range(256)]
            mixed = lambda s, t: c.number(sum({**bits[s], lone: bits[t][lone]}.values())) - c.number(sum(bits[s].values()))
            s, t = next((s, t) for s, t in combinations(range(256), 2) if all((bits[s][U] == bits[t][U]).all() for U in bits[s] if odd not in U and U != lone) and mixed(s, t) % R.G)
            swap[a], by[a], first[a][3], r.other[a][3] = bits[t][lone], R.w * mixed(s, t), (s, idx[a][3][1]), (t, idx[a][3][1])
        return first
    for x in (n.K[3], n.K[4]):      # the cheaters take the piece that 'odd' takes
        x.both = lambda o, a, g, old=x.both: {U: np.concatenate([swap[a], v[R.wid[0]:]]) if (g, U) == (3, lone) else v for U, v in old(o, a, g).items()}
    edit = dict(names=aim((1, 3, 4)), idx=two, indices=lambda m, i, r: dict(idx=r.other) if i == odd else m, line=honest_line)
    return shifted(n, Pool(n, (3,), edit=edit), by.get)


def out_of_range(n):
    """An honest index above 0 shows that candidate 0 is out of range, and the coordinator names it."""
    n.start("four", (3, 4))
    hit = []

    def zero(idx, r):
        hit.extend(a for a in idx if idx[a][1][0])
        return {a: {**x, 1: (0, x[1][1])} for a, x in idx.items()}
    for _ in range(4):
        r = Pool(n, (4,), edit=dict(names=aim((1, 3, 4)), idx=zero))
        if hit:
            return r.ready and all(n.K[1].number(n.K[1].sums(r.state(1), a, 1, 0, r.state(1)["idx"][a][1][0])) >= n.R.G for a in hit)
    return False


def false_bits(n):
    n.start("four")
    r = Pool(n, (6,), edit=dict(early=lambda m, i, r: dict(told=(b"dig", {a: [1] * n.R.G for a in r.o["all"]}))))
    return any(not any(x["miss"].values()) and not bits_of(n, r, x["a"])[x["d"]] and (q.z == whole_z(n, r, x["a"], x["c"])).all() for q, x in places(r))


def early_twice(n):
    r = Pool(n.start("four"), (2,), stop=3)
    i = r.o["A"][0][0]
    old, again = r.state(i)["x"][0, 0], n.K[i].early(h=r.h[i])
    return again and apart(r.early[i]["tries"][0, 0], again["entries"]["tries"][0, 0], old, r.state(i)["x"][0, 0])


def two_sets(n):
    r = Pool(n.start("four"), (1, 1), stop=3)
    A, B = r.o["A"]
    return any(apart(r.early[i]["sets"][A], r.early[i]["sets"][B], *(r.state(i)["aux"][x]["entries"] for x in (A, B))) for i in set(A) & set(B))


def two_tries(n):
    r = Pool(n.start("four"), (2,), stop=3)
    i = r.o["A"][0][0]
    return apart(r.early[i]["tries"][0, 0], r.early[i]["tries"][0, 1], r.state(i)["x"][0, 0], r.state(i)["x"][0, 1])


def bare_part(n, g):
    r = Pool(n.start(g, (3, 4)), (1,), edit=dict(names=aim((1, 4, 5))), stop=3)
    pads = sum(draw(PP, n.R.n1, "keypad", n.seed(r.o, (4, 5)), r.o["pid"]) for _ in range(n.K[4].holds("pad on the masked key")))
    return bool(((r.log["early"][5]["part"] + pads + sigma(n, r)[1, 4] - r.state(5)["aux"][1, 4, 5]["share"]) % PP == 0).all())


def wide_kappa(n):
    """Cheater 3 scales kappa by the least integer that lifts tau * H_0 to 2.25 times bh squared, with a long negative last root."""
    R = n.start("four", (3, 4)).R

    def twice(p, A):
        scale = ceil(1.5 * R.bh / sqrt(R.tau * int(p["entries"][R.at["set"]["H"]][0])))
        x = R.fixed(scale * p["kap"], obj(scale**2 * p["g"]))
        H = x[R.at["set"]["H"]]
        R1 = R.bh**2 - R.tau * H[0]
        for e, v in enumerate((2**82 * R1, 2**24 * ((100 * R1)**2 - 2 * R.rms**2 * (H[1:] @ H[1:])))):
            if v < 0:
                x[R.at["set"]["z"].start + e] = v
        return dict(p, kap=scale * p["kap"], prime=scale * p["prime"], hat=scale**2 * p["hat"], g=scale**2 * p["g"], entries=x)
    n.K[3].lie["aux"] = twice
    r = Pool(n, (2,), edit=dict(names=aim((1, 3, 4))))
    return r.ready and R.tau * r.state(3)["aux"][1, 3, 4]["entries"][R.at["set"]["H"]][0] > 2 * R.bh**2


def changed(n, step, key, part):
    """The coordinator changes an entry of honest signer 1 in the lists of all signers."""
    def edit(m, i, r):
        own = dict(m[key][1])
        own[part] = {a: v + np.eye(len(v), dtype=object)[-1] for a, v in own[part].items()}
        return {key: {**m[key], 1: own}}
    return Pool(n.start("four", (3, 4)), (2,), edit={"names": aim((1, 3, 4)), step: edit}).ready


def after_toss(n):
    """Signer 1 tosses on one list, and the others on a list with another direction of the cheater."""
    def edit(m, i, r):
        own = dict(m["early"][3])
        own["tries"] = {a: v + (i != 1) * np.eye(len(v), dtype=object)[0] for a, v in own["tries"].items()}
        return dict(early={**m["early"], 3: own if i != 3 else m["early"][3]})
    return Pool(n.start("four", (3, 4)), (2,), edit=dict(names=aim((1, 3, 4)), toss=edit, line=honest_line)).ready


def high_shell(n, how):
    """The coordinator searches among polynomials for a toss that puts the cheater in shell 10 or higher."""
    R = n.start("four", (3, 4)).R

    def search(line, r):
        o, zero = r.state(3), basis((0, 1, 2, 5), 0, P)
        for t in range(1, 5000):
            x = [(a + t * z) % P for a, z in zip(line + [0], zero)] if how == "degree" else [t] + line[1:]
            if R.shell((o["hat"][0, 0][1] + int.from_bytes(Hs("twist", Hs("turn", o["lst"], o["dig"], x), (0, 0), 3)[16:20], "little")) % 2**32) >= 10:
                return x
    r = Pool(n, (1,), edit=dict(names=aim((1, 3, 4)), line=search))
    o = r.state(3)
    return r.ready and R.shell((o["hat"][0, 0][1] + o["tw"][(0, 0), 3]["shift"]) % 2**32) >= 10


def void_served(n):
    R = n.start("four", (3, 4)).R
    while True:
        r = Pool(n, (3,), edit=dict(names=aim((1, 3, 4))), stop=4)
        o = r.state(3)
        void = {(a, i) for a in r.o["all"] for i in (1, 3, 4) if R.twist(Hs("turn", o["lst"], o["dig"], r.line), a, i)["void"]}
        if void and all(i == 3 for _, i in void):
            return r.rest() and any(a in r.state(1)["pts"] for a, _ in void)


def two_latents(n, how):
    r = Pool(n.start("four"), (3,), stop=4)
    r.rest(5)
    i, u = r.o["A"][0][0], n.R.at["late"]["u"]
    one, old = r.log["late"][i]["proof"]["tries"], dict(r.state(i)["u"])
    a, b = list(one)[:2]
    if how == "attempts":
        return apart(one[a][u], one[b][u], old[a], old[b])
    again = n.K[i].late(h=r.h[i], line=r.line)
    return again and apart(one[a][u], again["proof"]["tries"][a][u], old[a], r.state(i)["u"][a])
