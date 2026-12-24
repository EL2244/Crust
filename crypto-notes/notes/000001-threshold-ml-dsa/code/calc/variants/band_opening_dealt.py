"""Band opening on dealt tapes (proofs/band-opening.md, Table 4, the rows on fresh bytes, members and votes): B.2 and B.5 of specs/gyre.md in place of the ideal tape of band_opening_inputs.py.

Run:  python3 band_opening_dealt.py   (about a minute)

Real: hellos, the name and the seed of a batch, keys under links, headers signed on the name, extraction, bits from opened squares, the layout of A.9, tags under dealt keys, seeds erased at the lock, and seeds shown on votes.
Steps 3 to 6 are those of band_opening_inputs.py. Ideal: signatures, links, products, tests of slots, the rounding and the check. A batch holds one attempt, and rows are dealt up to its last bit.
Left out: spare keys, objections and the test of degree, since no dealer deals falsely. V hashes the name, the dealers and the headers, and takes in nothing later.
A row gives |P| - f values from |P| dealings. One honest dealing that is known, or that serves twice while the corrupt member deals anew, leaves one linear relation on each row.
This relation picks the signs of the roots of the opened squares, which are the bits.
"""
from band_opening_inputs import *

FIRST, SQUARES, KEPT = 2944, 110405, 110402


def dealing(sigma, sid, i, M, f):
    """The keys and streams of dealer i, and its point at any place. The f + 1 members after i take their points from streams."""
    rows, k = -(-(FIRST + SQUARES) // (len(M) - f)), M.index(i)
    keys = {l: H("key", sigma, l) for l in M}
    flows = {l: stream(rows, keys[l], sid, i, l) for l in M}
    base = (M[k + 1:] + M[:k])[:f + 1]
    return keys, flows, lambda z: sum(w * flows[l] % Q for w, l in zip(lagrange(base, z), base)) % Q


def extract(points, f): return np.array([sum(pow(i, g, Q) * p % Q for i, p in points.items()) % Q for g in range(len(points) - f)]).T.ravel()


def layout(b, kept):
    """The values of A.9 from the kept bits, or their shares from shares."""
    slots, m = b[:65090].reshape(-1, 23)[kept], [number(b[i:j].reshape(-1, k)) for i, j, k in ((65090, 84290, 15), (84290, 104258, 13), (104258, KEPT, 4))]
    return dict(xi=number(slots[:N1]), y=number(slots[:N1, 3:]) - Y0, R=number(slots[N1:]), mask=np.r_[m[0], m[1]], u=m[2])


class Dealer(Member):
    mine = None

    def restart(s): s.runs, s.mine = {}, None
    def mask(s, sid, i, l, kappa): return flow(32, s.net.pairs[s.j][l if i == s.j else i], sid, i, l, kappa)
    def tag(s, r, i, l, *what): return flow(32, r["got"][l] if i == s.j else r["gave"][i], i, l, r["sid"], 0 if what[0] == "vote" else r["V"], what)

    @step("task")
    def hello(s, task):
        """A hello starts a process."""
        seed = H("batch seed", s.disk["link"], task, s.fresh(64))
        s.runs, s.mine = {}, dict(seed=seed, nonce=H("nonce", seed))
        return dict(nonce=s.mine["nonce"], sig=s.net.sign(s.disk["sk"], "hello", task, s.mine["nonce"]))

    @step("task", "hellos")
    def join(s, task, hellos):
        """The state of a batch is found by its name and the number of the join."""
        st, M = s.disk["key"], task["S"]
        s.must(s.mine and rising(M) and s.j in M and set(hellos) == set(M) and all(task[k] == st[k] for k in ("T", "f")))
        s.must(all(s.net.valid(st["vk"][i], h["sig"], "hello", task, h["nonce"]) for i, h in hellos.items()), "signature on a hello")
        s.need(members=len(M) <= st["T"] + st["f"], own_bytes=hellos[s.j]["nonce"] == s.mine["nonce"] and not s.runs)
        s.must("seed" in s.mine, "the seed is erased")
        sid = H("sid", task, {i: h["nonce"] for i, h in hellos.items()} if s.holds("bytes in name") else 0)
        sigma = H("sigma", s.mine["seed"], sid, s.j)
        keys, flows, at = dealing(sigma, sid, s.j, M, st["f"])
        parcels = {l: (xor(keys[l], s.mask(sid, s.j, l, kappa := H(keys[l], sid, s.j, l))), kappa, (at(l) - flows[l]) % Q) for l in M if l != s.j}
        head = {l: H(p) for l, p in parcels.items()}
        s.runs[run := (sid, len(s.runs))] = dict(sid=sid, S=M, T=st["T"], f=st["f"], t=st["t"], att={}, sigma=sigma, gave=keys, head=head, point=at(s.j), s2=(st["t"] - times(matrix(st["rho"]), st["s1"])) % Q)
        return dict(run=run, head=head, sig=s.net.sign(s.disk["sk"], "header", sid, head), parcels=parcels)

    @step("sid", "heads", "sigs", "parcels")
    def test(s, sid, heads, sigs, parcels):
        s.must(sid in s.runs and "tape" not in s.runs[sid], "order")
        r, P, sid = s.runs[sid], sorted(heads), sid[0]
        s.must(s.j in P and set(P) <= set(r["S"]) and len(P) >= r["T"] and heads[s.j] == r["head"])
        s.must(all(s.net.valid(s.disk["key"]["vk"][i], sigs[i], "header", sid, heads[i]) for i in P), "signature on a header")
        got, points = {}, {s.j: r["point"]}
        for i in set(P) - {s.j}:
            c, kappa, item = parcels[i]
            got[i] = xor(c, s.mask(sid, i, s.j, kappa))
            s.must(heads[i][s.j] == H(parcels[i]) and kappa == H(got[i], sid, i, s.j), "digest or key")
            points[i] = (item + stream(len(item), got[i], sid, i, s.j)) % Q
        r.update(S=P, got=got, tape=extract(points, r["f"]), V=H(sid, P, heads))
        s.must(len(r["tape"]) >= FIRST + SQUARES, "short tape")
        return {}

    @step("sid", "a", "squares", "kept", "d")
    def prepare(s, sid, a, squares, kept, d):
        s.must(sid in s.runs and "tape" in s.runs[sid] and not s.runs[sid]["att"] and form(squares, SQUARES) and form(d, N2))
        root, at, box = roots()[squares].astype(np.int64), np.flatnonzero(squares)[:KEPT], s.net.boxes[sid]
        s.must(root.min() >= 0 and len(at) == KEPT and len(kept) == N1 + N2, "void")
        o = layout((1 + s.runs[sid]["tape"][FIRST + at] * inv(root[at])) % Q * HALF % Q, kept)
        box.rounds(a, s.j, d)
        x = (16 * (times(matrix(s.disk["key"]["rho"]), o["y"]) + V0) + o["u"]) % Q
        s.runs[sid]["att"][a] = dict(at=0, roots=np.r_[squares, kept], d=d, xi=o["xi"], x=x, E=box.out[a]["E"][s.j], mask=o["mask"], ready=False, spent=False)
        return {}

    def save(s, r):
        """A check that passes erases both seeds."""
        if not s.corrupt and any(x["ready"] for x in r["att"].values()):
            r.pop("sigma"), s.mine.pop("seed", None)

    @step("sid", "tags")
    def disclose(s, sid, tags):
        r = s.runs[sid]
        s.must(r.get("voted") and "sigma" in r, "order")
        s.need(votes=s.count(r, tags, "vote") >= r["T"])
        return dict(sigma=r["sigma"])


class Tape(Box):
    def draw(b, a, A, who):
        """The values behind the shares of the members that take part, if they hold one V."""
        runs = {j: b.net.p[j].runs[b.sid] for j in who}
        if len({r["V"] for r in runs.values()}) > 1:
            return None
        val = b.net.value({j: dict(vec=r["tape"][FIRST:FIRST + SQUARES]) for j, r in runs.items()})
        bits = 1 * (val[val != 0][:KEPT] < HALF)
        kept = np.flatnonzero(bits[:65090].reshape(-1, 23) @ (1 << np.arange(23)) < Q)[:N1 + N2]
        at = layout(bits, kept)
        at["x"] = (16 * (times(A, at["y"]) + V0) + at["u"]) % Q
        at["D"], at["root"] = (at["x"] - at["R"]) % Q, np.r_[val * val % Q, kept]
        b.att[a], b.out[a] = at, {}
        return dict(squares=val * val % Q, kept=kept, d=at["D"])


class Dealt(World):
    kind = Dealer

    def seat(n, *a):
        super().seat(*a)
        ids, n.hellos, n.deals = {j: n.pair("sig") for j in n.p}, {}, {}
        for j, p in n.p.items():
            p.disk.update(link=n.rng.bytes(32), sk=ids[j][0])
            p.disk["key"]["vk"] = {i: vk for i, (_, vk) in ids.items()}
        return n

    def batch(n, who=None, old=()):
        """Members outside who take no part, and their last dealing is sent again. For members in old the list shows their last hello."""
        n.who, task = who or n.S, dict(setting="wide", S=n.S, T=n.T, f=n.f)
        new = {j: n.p[j].hello(task=task) for j in n.who if j not in old or not n.p[j].mine}
        n.hellos |= {j: h for j, h in new.items() if j not in old}
        if not (out := n.each("join", n.who, task=task, hellos=n.hellos)):
            return None
        n.deals |= out
        n.sid, per = out[1]["run"], {j: dict(parcels={i: x["parcels"][j] for i, x in n.deals.items() if i != j}) for j in n.who}
        n.boxes[n.sid] = n.box = Tape(n, n.sid, n.share, None)
        return n.each("test", n.who, per, sid=n.sid, heads={i: x["head"] for i, x in n.deals.items()}, sigs={i: x["sig"] for i, x in n.deals.items()})

    def prepare(n, who=None):
        n.shown = n.box.draw(0, n.A, n.who)
        n.each("prepare", n.who, sid=n.sid, a=0, **n.shown)
        [n.p[j].check(sid=n.sid, a=0) for j in (n.who if who is None else who)]
        return 0

    def values(n, i, sigma=None):
        """The values that dealer i has dealt, from its seed. With no seed given, i is the corrupt party."""
        return dealing(sigma or n.p[i].runs[n.sid]["sigma"], n.sid[0], i, n.S, n.f)[2](0)


def read(n, v, hidden, known, earlier=None):
    """The reader. known holds the values of the dealers that it knows, and the relation vanishes at the dealers in hidden. With the squares of an earlier batch it takes the difference of two relations."""
    alpha, k = np.poly(hidden)[::-1].astype(np.int64), len(hidden) + 1
    total = sum(int(np.prod([i - h for h in hidden])) * p for i, p in known.items()) % Q
    place = np.arange(len(total) * k) - FIRST
    open_ = (place >= 0) & (place < SQUARES)
    terms = [np.where(open_, roots()[g][place % SQUARES], 0).reshape(-1, k) * w % Q for g, w in [(n.shown["squares"], alpha)] + ([] if earlier is None else [(earlier, -alpha)])]
    signs = np.array(list(itertools.product((1, -1), repeat=k * len(terms))))
    whole, part = open_.reshape(-1, k).all(1), open_.reshape(-1, k).any(1)
    fits = ((np.hstack(terms) @ signs.T - total[:, None]) % Q == 0) | ~whole[:, None]
    n.fit = fits[whole].any(1).mean()
    if n.fit < 1:
        return None
    bits, at = signs[fits.argmax(1), :k] > 0, FIRST + np.flatnonzero(n.shown["squares"])[:KEPT]
    doubt = [i for i in np.flatnonzero(part & (fits.sum(1) > 1)) if i * k < at[84290]]
    for guess in itertools.islice(itertools.product(*[np.unique(signs[fits[i], :k] > 0, axis=0) for i in doubt]), 500):
        bits[doubt] = np.array(guess, bool).reshape(-1, k)
        o = layout(1 * bits.ravel()[at], n.shown["kept"])
        s = over((v["psi"][:N1] - o["xi"] - 8 * o["mask"][:N1]) * pow(8, -1, Q) % Q, v["c"])
        if s is not None and np.abs(centre(s)).max() <= 4:
            return s


def use(n, msg, who=None, upto=4):
    n.approve(msg)
    return n.finish(0, msg, who=who, upto=upto)


def same_tape(n, how):
    """A second message in a second batch, in the hope that the tape is the same."""
    n.seat().batch(), n.prepare()
    v = use(n, b"first")
    if how != "again":
        [p.restart() for p in n.p.values()]
    if not n.batch(old=() if how == "name" else n.S):
        return False
    n.prepare()
    w = use(n, b"other")
    return n.key(over((w["psi"] - v["psi"])[:N1] * pow(8, -1, Q) % Q, w["c"] - v["c"]))


def two_joins(n):
    """Each process joins twice on one list before it locks, and the two batches take two messages."""
    first = n.seat().batch() and (n.sid, n.box)
    if not n.batch(old=n.S):
        return False
    n.prepare()
    w = use(n, b"other")
    n.sid, n.box = first
    n.prepare()
    v = use(n, b"first")
    return n.key(over((w["psi"] - v["psi"])[:N1] * pow(8, -1, Q) % Q, w["c"] - v["c"]))


def old_dealing(n, how):
    """All four prepare a batch. After a restart parties 1, 2 and 4 run a second one, with the dealing of party 3 sent again."""
    n.seat().batch(), n.prepare()
    earlier, own, who = n.shown["squares"], n.values(4), [1, 2, 4]
    [p.restart() for p in n.p.values()]
    if not n.batch(who, () if how == "name" else n.S):
        return False
    n.prepare()
    return n.key(read(n, use(n, b"first", who), [1, 2], {4: n.values(4) - own}, earlier))


def shown_seed(n, N, users, voters, late=False, T=None):
    """Some parties use the attempt, and party 3 shows its seed."""
    if not n.seat(N, 1, (N,), T).batch():
        return False
    who = users + [N]
    n.prepare([] if late else who)
    v = None if late else use(n, b"first", who)
    out = n.p[3].disclose(sid=n.sid, **n.tags({i: n.p[i].vote(sid=n.sid) or dict(tags={}) for i in voters + [N]}, [3])[3])
    if late:
        [n.p[i].check(sid=n.sid, a=0) for i in who]
        v = use(n, b"first", who)
    return bool(out) and "psi" in v and n.key(read(n, v, [i for i in n.good if i != 3], {3: n.values(3, out["sigma"]), N: n.values(N)}))


PLAYS = [("own bytes", "at a repeat before the lock, on the same tape", two_joins, 5, "own bytes"), ("own bytes", "at a repeat after the lock, on the same tape", P(same_tape, how="again"), 0, "own bytes"),
         ("own bytes", "after a restart, on the same tape", P(same_tape, how="restart"), 0, "own bytes"), ("bytes in name", "on the same tape", P(same_tape, how="name"), 0, "none"),
         ("own bytes", "after a restart, on an old dealing", P(old_dealing, how="restart"), 5, "own bytes"), ("bytes in name", "on an old dealing", P(old_dealing, how="name"), 5, "signature on a header"),
         ("members", "use beside a shown seed, at 3 of 5", P(shown_seed, N=5, users=[1, 2], voters=[3, 4], T=3), 5, "members"), ("votes", "on a shown seed", P(shown_seed, N=4, users=[1, 2], voters=[3]), 5, "votes"),
         ("no vote after check", "on a shown seed", P(shown_seed, N=4, users=[1, 2], voters=[3, 1]), 5, "no vote after check"),
         ("no check after vote", "on a shown seed", P(shown_seed, N=4, users=[1, 2], voters=[3, 1], late=True), 5, "no check after vote")]

if __name__ == "__main__":
    n, ends = Dealt(0).seat(4, 1, ()), []
    for i in range(40):
        n.batch(), n.prepare()
        v = use(n, b"message %d" % i, upto=6)
        ends.append(("m" in v, n.truth(v)[1], "m" in v and stock(n.rho, n.t, v["msg"], give(n, v)["sig"])))
    check("honest batches: %d signatures from 40 attempts, OpenSSL accepts %d, and none is on values that fail a test" % (sum(a for a, _, _ in ends), sum(c for _, _, c in ends)), not n.refused and any(a for a, _, _ in ends) and all(a == c and not (a and b) for a, b, c in ends))
    for rule, text, play, wanted, why in PLAYS:
        gone, kept = ([(play(n := Dealt(seed, drop)), n.refused[0][2] if n.refused else "none") for seed in range(5)] for drop in ([rule], []))
        won, first = (sum(x for x, _ in gone), sum(x for x, _ in kept)), [", ".join(sorted({y for _, y in runs})) for runs in (gone, kept)]
        check("%s, %s: the key shows in %d of 5 (first refusal: %s), and in %d under the rule (%s)" % (rule, text, won[0], first[0], won[1], first[1]), won == (wanted, 0) and first[1] == why and (first[0] == "none" or not wanted))
    n = Dealt(9).seat()
    n.batch(), n.prepare()
    earlier, own = n.shown["squares"], n.values(4)
    n.batch(), n.prepare()
    v = use(n, b"first")
    for text, known, old in (("on a false seed", {3: n.values(3, b"a seed that party 3 did not use"), 4: n.values(4)}, None), ("on two batches with all dealings new", {4: n.values(4) - own}, earlier)):
        check("control, the reader under all rules %s: a choice of signs fits under 1 row in 1000" % text, read(n, v, [1, 2], known, old) is None and n.fit < 1e-3)
    sys.exit(0 if all(good) else 1)
