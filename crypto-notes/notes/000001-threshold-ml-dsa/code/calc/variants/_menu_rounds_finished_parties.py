"""Parties on messages for finished coins on the lasting key (proofs/glaze-finished-points.md), on the members, samples and relations of _corner_eager_parties.py.
The store is dealt. The engine is ideal: a coin is one slot, and Check accepts only if all honest makers sent one true claim on one view. Pair keys are dealt too, and hashes and tags are calls of SHAKE.
Points, counters, column tests, claims, pads, lists, votes and proofs are real, on the form that the net holds. The key always stands apart, and proofs keep their masks at chosen places.
A list has no host, twin, grid, tree of nodes or sn. A link differs from a mark in what a failed test ends: the end with the keys on it, and each session and list with this partner."""
from _corner_eager_parties import *


def weight(xs, at, x, p):
    out = 1
    for y in xs:
        out = out if y == x else out * (at - y) * pow(x - y, -1, p) % p
    return out


class Engine:
    def __init__(g, net, sid, L, count):
        f = net.form
        g.net, g.L, g.E, g.calls = net, L, [f.coin(net.rng) for _ in range(count)], {}
        g.a = res(f.deg, f.P, "a", sid, net.rng.bytes(16))
        g.parts = {i: res(count + f.deg, f.P, "part", sid, i, net.rng.bytes(16)) for i in L[1:]}

    def shares(g, i): return g.parts[i] if i in g.parts else (cat([O(g.E), g.a]) - sum(g.parts.values())) % g.net.form.P
    def true(g, psi, total): return not any((O(g.E).dot(psi) + g.a - total) % g.net.form.P)
    def accepts(g, i): return i in g.calls and all(g.calls.get(j, [0])[0] == g.calls[i][0] for j in g.L if not g.net.ps[j].corrupt) and g.true(*g.calls[i][1:])


class List:
    """The fields of a member that belong to one list."""
    NAMES = ("sid", "S", "B", "state", "led", "proved", "x", "e", "mu", "kap", "share", "dirs", "secret", "leaf", "hashes", "kx", "ktags", "nodes", "keys", "kk", "cms", "seed", "lam", "r", "pool", "pi", "zeta", "ld", "spectrum", "radius", "over", "entry")


class Holder(Member):
    def __init__(s, *a):
        super().__init__(*a)
        s.pools, s.lists, s.allowed, s.disk, s.run, s.runs, s.ended = {}, {}, [], {}, None, [], set()

    def pads(s, members, count, *label): return sum((1 if s.i < j else -1) * res(count, s.f.P, "pad", s.net.pair(s.i, j), label) for j in members if j != s.i) % s.f.P
    def mac(s, j, h, *x): return H("tag", s.net.pair(j, h), j, h, x)
    def restart(s): s.pools, s.lists, s.run, s.runs = ({} if s.keeps("nothing on disk") else copy_of(s.disk)), {}, None, []

    def free(s, n, label, at):
        f = s.f
        x = f.sample(s, O([0] * n), label, at)
        full = f.centre(x["top"]) + x["res"]
        low = full % f.cell
        top = low >> f.cut
        return dict(top=top, res=low - f.centre(top), w=-(full // f.cell) % f.P, at=at)

    def verdicts(s, ok):
        if s.net.links:
            s.whole(ok)
            for j, x in ok.items():
                if not x and s.keeps("digit test"):
                    s.ends(j)
            s.need(digit_test=all(ok.values()))
        else:
            super().verdicts(ok)

    def ends(s, j):
        """The end on which this party verifies j ends. It takes each open session and each list with j along. It is erased with the keys on it, and held pools stay."""
        s.ended.add(j)
        for x in s.runs:
            if j in x["L"] and s.keeps("a session ends with its end"):
                x["over"] = True
        for x in s.lists.values():
            if j in x["S"] and s.keeps("a list ends with its end"):
                x["over"] = True
        if s.keeps("an end is erased"):
            for x in s.pools.values():
                x["keys"].pop(j, None)

    def whole(s, partners):
        """A digit test needs the digits of its end."""
        if s.ended & set(partners) and s.keeps("an end is erased"):
            raise Refused("an erased end")

    def clean(s, L, at): s.need(**{"unmarked_at_" + at: not (s.marks | s.ended) & set(L)})
    def clear(s, S=None): """Here enter reads the marks, ahead of each step of a block."""

    # ---- the pool
    def spot(s, j, h): return s.run["c"] + s.f.deg + s.f.lanes * [y for y in s.run["L"] if y != j].index(h)

    @step("task")
    def start(s, task):
        L, form, coin, c = task
        s.need(approved_pool=task in s.allowed, enough_makers=len(L) >= s.f.T)
        s.clean(L, "the_task")
        s.run = dict(task=task, L=list(L), c=c, at=0, nonce=s.fresh())
        s.runs.append(s.run)
        return s.run["nonce"]

    def session(s, task, nonces, sid=None): return H("sid", task, nonces) if sid is None or s.uses("sid formed") else sid

    @step("nonces", "sid?")
    def upload(s, nonces, sid=None):
        s.turn(0)
        f, x = s.f, s.run
        L, c = x["L"], x["c"]
        if set(nonces) != set(L):
            raise Refused("form")
        s.need(own_nonce=nonces[s.i] == x["nonce"])
        sid = s.session(x["task"], nonces, sid)
        x.update(sid=sid, at=1, lab=lambda j: (sid if s.uses("sid in the label of points") else 0, j, "point"))
        x["own"] = s.net.engine(sid, list(L), c).shares(s.i)
        x["w"], x["tags"], hand = s.free(c + f.deg, x["lab"](s.i), 0), {}, {}
        for h in L:
            if h != s.i:
                m = s.free(f.lanes, x["lab"](s.i), s.spot(s.i, h))
                ctr, t = s.tagged(h, [[(x["lab"](s.i), 0, c + f.deg, x["w"]["res"]), (x["lab"](s.i), m["at"], f.lanes, m["res"])]])
                cw = s.columns(t.shape[1], c + f.deg, sid, s.i, h, x["w"]["top"], m["top"], ctr)
                y = m["top"], ctr, cw.dot(cat([x["w"]["w"], m["w"]])) % f.P, H("point sums", sid, t.dot(cw.T) % f.P)
                x["tags"][h], hand[h] = t[:, :c + f.deg], (y, s.mac(s.i, h, "points", sid, x["w"]["top"] if s.uses("samples in the tag") else 0, y))
                s.count("points, handed", 15 * f.lanes / 8 + f.size([], ctr) + f.lanes * 5.5 + 96)
        return x["w"]["top"], hand

    def turn(s, at):
        if s.run and s.run.get("over"):
            raise Refused("an ended session")
        if not s.run or s.run["at"] != at and s.keeps("once and in order"):
            raise Refused("once and in order")
        s.run["at"] = 99

    def terms(s, w, j=None):
        """The term of this party in f(x_j) - w_j, or in f(0)."""
        L0 = [y + 1 for y in s.run["L"][:s.f.T]]
        return ((weight(L0, 0 if j is None else j + 1, s.i + 1, s.f.P) if s.i + 1 in L0 else 0) - (j == s.i)) * w % s.f.P

    @step("tops", "hand")
    def takes(s, tops, hand):
        """Toss 1, of which the toy holds the tests on points and the echo on the digest after Upload."""
        s.turn(1)
        x = s.run
        if set(hand) != set(x["L"]) - {s.i} or any(len(t) != x["c"] + s.f.deg for t in tops.values()):
            raise Refused("form")
        s.need(own_samples=all(tops[s.i] == x["w"]["top"]), tag_on_points=all(t == s.mac(j, s.i, "points", x["sid"], tops[j] if s.uses("samples in the tag") else 0, y) for j, (y, t) in hand.items()))
        x.update(tops=tops, hand=hand, dg=H("dg", x["sid"], x["task"], tops if s.uses("samples in the digest") else 0), at=2)
        return {h: s.mac(s.i, h, "upload", x["dg"]) for h in hand}

    @step("tags")
    def opens(s, tags):
        """The test of the echo and step 5. The reply holds the terms of differences, as at Multiply."""
        s.turn(2)
        f, x = s.f, s.run
        n, keys, ok, tops, hand = x["c"] + f.deg, {}, {}, x["tops"], x["hand"]
        s.need(echo_of_toss_1=all(tags.get(j) == s.mac(j, s.i, "upload", x["dg"]) for j in hand))
        s.clean(x["L"], "step_5")
        for j, (y, _) in hand.items():
            k = s.keyed(j, [[(x["lab"](j), 0, tops[j]), (x["lab"](j), s.spot(j, s.i), y[0])]], y[1])
            cw = s.columns(k.shape[1], n, x["sid"], j, s.i, tops[j], y[0], y[1])
            keys[j], ok[j] = k[:, :n], y[3] == H("point sums", x["sid"], (k.dot(cw.T) - np.outer(f.digits(j, s.i), y[2])) % f.P) or not s.keeps("column test of points")
        s.verdicts(ok)
        x.update(keys=keys, at=3)
        w = x["w"]["w"]
        out = cat([s.terms(w, j) for j in x["L"][f.T:]] + [x["own"][x["c"]:] - s.uses("a mask on the claim") * s.terms(w[x["c"]:])])
        return (out + s.uses("pads on differences") * s.pads(x["L"], len(out), "point", x["dg"])) % f.P

    def differences(s, sums):
        x, n = s.run, s.run["c"] + s.f.deg
        far = x["L"][s.f.T:]
        if len(sums) != n * len(far) + s.f.deg:
            raise Refused("form")
        d, t = {j: sums[n * a:n * a + n] for a, j in enumerate(far)}, sums[n * len(far):]
        x.update(d=d, t=t, dg=H("dg", x["dg"], [d, t] if s.uses("differences before the weights") else 0))

    @step("sums")
    def lasts(s, sums):
        """The sums of differences come in, and the terms of last openings leave in a round of their own."""
        s.turn(3)
        x = s.run
        s.differences(sums)
        x["at"] = 4
        return (x["own"][:x["c"]] - s.terms(x["w"]["w"][:x["c"]]) + s.uses("pads on last openings") * s.pads(x["L"], x["c"], "last", x["dg"])) % s.f.P

    def folded(s, v, joined):
        """The sum under the weights of values, or of joined tags or keys."""
        f, x = s.f, s.run
        mask = s.uses("a mask on the claim")
        if joined is None:
            return (v[:x["c"]].dot(x["psi"]) + mask * v[x["c"]:]) % f.P
        return (sum(f.kmul(a, b) for a, b in zip(x["psi"], joined[:x["c"]])) + mask * f.lift(joined[x["c"]:])) % f.P

    @step("sums", "psi?", "again?")
    def weigh(s, sums, psi=None, again=None):
        s.turn(4)
        f, x = s.f, s.run
        if len(sums) != x["c"]:
            raise Refused("form")
        if not s.uses("differences kept") and again is not None:
            s.differences(again)
        x.update(ehat=sums, dg=H("dg", x["dg"], sums if s.uses("last openings before the weights") else 0), at=5)
        x["psi"] = res(x["c"] * f.deg, f.P, "psi", x["dg"]).reshape(-1, f.deg) if psi is None or s.uses("weights formed") else psi
        if not s.uses("a weight for each coin"):
            x["psi"][:] = x["psi"][0]
        x["rho"] = (s.folded(x["w"]["w"], None) + getattr(s, "bend", 0)) % f.P
        hand = {h: H("claim", x["dg"], s.folded(None, f.join(t))) for h, t in x["tags"].items()}
        return x["rho"], {h: (y, s.mac(s.i, h, "claim", x["dg"], x["rho"], y)) for h, y in hand.items()}

    @step("rhos", "hand")
    def check(s, rhos, hand):
        s.turn(5)
        f, x = s.f, s.run
        if set(hand) != set(x["L"]) - {s.i}:
            raise Refused("form")
        s.need(own_claim=all(rhos[s.i] == x["rho"]), tag_on_the_claim=all(t == s.mac(j, s.i, "claim", x["dg"], rhos[j], y) for j, (y, t) in hand.items()))
        s.clean(x["L"], "Values")
        s.verdicts({j: y == H("claim", x["dg"], (s.folded(None, f.join(x["keys"][j])) - f.kmul(f.join(f.digits(j, s.i)[:, None])[0], rhos[j])) % f.P) or not s.keeps("the claim on points") for j, (y, _) in hand.items()})
        L0 = [y + 1 for y in x["L"][:f.T]]
        Y = lambda at: sum(weight(L0, at, y, f.P) * rhos[y - 1] for y in L0) % f.P
        s.need(K10=all(not any((Y(j + 1) - rhos[j] - s.folded(d, None)) % f.P) for j, d in x["d"].items()))
        x.update(dg=H("dg", x["dg"], rhos if s.uses("claims in the digest") else 0), at=6)
        s.net.engines[x["sid"]].calls[s.i] = x["dg"], x["psi"], (x["ehat"].dot(x["psi"]) + Y(0) + x["t"]) % f.P
        return True

    @step()
    def hold(s):
        s.turn(6)
        x = s.run
        s.clean(x["L"], "Check")
        s.whole(x["L"])
        s.need(the_check=s.net.engines[x["sid"]].accepts(s.i))
        s.pools[x["sid"]] = dict({k: x[k] for k in ("sid", "task", "L", "dg", "ehat", "d", "tags", "keys")}, w=x["w"]["w"], coins={}, names=set())
        s.disk, s.run, s.runs = copy_of(s.pools), None, [y for y in s.runs if y is not x]
        return True

    # ---- lists
    def named(s, r, signer=True):
        x = s.pools.get(r["pool"])
        if x is None:
            raise Refused("a held pool")
        (L, form, coin, c), S, coins = x["task"], r["S"], [k for b in r["blocks"] for k in b]
        s.need(approved_list=r in s.allowed, coin_of_the_row=s.f.serves(coin, r["row"]), quorum=form == "voted" or len(S) >= (len(L) + s.f.T + 1) // 2, distinct=len(set(coins)) == len(coins),
               **{"sigma_at_List" if signer else "sigma_at_a_vote": len(r["sigma"]) == 8})
        if len(S) < s.f.T or not set(S) <= set(L) or signer and s.i not in S or not all(0 <= k < c for k in coins) or any(len(b) != s.f.K for b in r["blocks"]):
            raise Refused("form")
        tail = bytes([len(r["blocks"])]) + b"".join(int(k).to_bytes(2, "big") for k in coins) if s.uses("coins in the name") else b""
        return x, H("nm", x["sid"], x["dg"], bytes([r["row"]]) + sum(1 << j for j in S).to_bytes(4, "big") + r["sigma"] + bytes([r["e"], r["apart"]]) + tail)

    def enter(s, nm, digits=False):
        """Each step reads the marks. On links the two steps with digit tests read the ends."""
        if nm not in s.lists or s.lists[nm].get("over"):
            raise Refused("a list")
        vars(s).update(s.lists[nm])
        s.need(unmarked=not (s.marks | (s.ended if digits else set())) & set(s.S))

    def leave(s): s.lists[s.sid] = {k: getattr(s, k, None) for k in List.NAMES}
    def label(s, j, b): return (s.sid if s.uses("name in the label") else s.r["pool"]), j, b
    def coin(s, k): return s.r["blocks"][k // s.f.K][k % s.f.K]
    def point(s, j, k): return s.pool["d"][j][s.coin(k)] if j in s.pool["d"] else 0
    def lag(s, j): return weight([y + 1 for y in s.S], 0, j + 1, s.f.P)

    @step("ask")
    def listing(s, ask):
        r = ask
        f, (x, nm) = s.f, s.named(r)
        s.need(unmarked_at_List=not (s.marks | s.ended) & set(r["S"]), a_new_name=nm not in x["names"])
        x["names"].add(nm)
        s.sid, s.S, s.B, s.r, s.pool, s.over, s.ld = nm, list(r["S"]), len(r["blocks"]), r, x, False, None
        s.state, s.led, s.proved, s.x, s.seed, n = {b: "listed" for b in range(s.B)}, {}, {}, {}, None, s.B * f.K
        name = nm if s.uses("name in the pads") else x["sid"]
        at = lambda k: k if s.uses("block in the pads") else k % f.K
        s.pi = {k: s.pads(s.S, 1, "share", name, at(k) if s.uses("attempt in the pads") else 0)[0] * s.uses("pads on shares") for k in range(n)}
        s.zeta = {k: s.pads(s.S, f.link, "link", name, at(k)) * s.uses("pads on links") for k in range(n)}
        s.pi.update({k: (s.pi[k] + v) % f.P for k, v in getattr(s, "offset", {}).items()})
        s.e = {k: (s.lag(s.i) * (x["w"][s.coin(k)] + s.point(s.i, k)) + s.pi[k]) % f.P for k in range(n)}
        s.kap, s.share = f.key(s)
        s.dirs, s.secret = {k: f.direction(s) for k in range(n)}, s.fresh()
        nodes, key = s.bind(), s.key_step()
        s.entry = dict(nodes=nodes, key=H("key", nm, s.i, key[0]), cm=H("cm", nm, s.i, s.secret))
        s.leave()
        return s.entry, {h: (key[0], y) for h, y in key[1].items()}

    def bind(s):
        keep, s.e, s.mu = s.e, s.pi, s.zeta
        out, s.e = super().bind(), keep
        return out

    @step("nm", "entries", "hand")
    def toss(s, nm, entries, hand):
        s.enter(nm, True)
        if set(hand) != set(s.before()) or s.ld is not None and s.keeps("one toss"):
            raise Refused("one toss")
        s.need(own_entry=H(entries[s.i]) == H(s.entry), hash_on_the_key=all(entries[j]["key"] == H("key", nm, j, top) for j, (top, _) in hand.items()))
        s.lists[nm]["over"] = True
        s.need(tag_on_the_key=all(t == s.tag(j, s.i, "key", top, y) for j, (top, (y, t)) in hand.items()))
        got = {j: s.key_of(j, top, y) for j, (top, (y, _)) in hand.items()}
        s.verdicts({j: ok for j, (_, ok) in got.items()})
        s.nodes, s.kk, s.cms, s.ld = {j: y["nodes"] for j, y in entries.items()}, {j: k for j, (k, _) in got.items()}, {j: y["cm"] for j, y in entries.items()}, H("ld", nm, entries)
        s.leave()
        return s.secret, {h: s.mac(s.i, h, "echo", s.ld) for h in s.S if h != s.i}

    @step("nm", "secrets", "tags")
    def seeded(s, nm, secrets, tags):
        s.enter(nm)
        if s.ld is None or s.seed is not None:
            raise Refused("state")
        s.lists[nm]["over"] = True
        if set(secrets) != set(s.S):
            raise Refused("form")
        s.need(commitments=all(s.cms[j] == H("cm", nm, j, secrets[j]) for j in s.S), echo=all(tags.get(j) == s.mac(j, s.i, "echo", s.ld) for j in s.S if j != s.i))
        s.seed = H("seed", s.ld, secrets)
        s.lam = {k: res(s.f.link, s.f.P, "lambda", s.seed, k) for k in s.dirs}
        s.mu = {k: (s.zeta[k] - s.lam[k] * (s.e[k] - s.pi[k])) % s.f.P for k in s.dirs}
        s.leave()
        return True

    @step("ask", "bs")
    def vote(s, ask, bs):
        r = ask
        x, nm = s.named(r, False)
        s.clean(r["S"], "a_vote")
        if not all(0 <= b < len(r["blocks"]) for b in bs):
            raise Refused("form")
        coins = [(k, b) for b in bs for k in r["blocks"][b]]
        s.need(votes_in_the_voted_form=x["task"][1] == "voted", unspent_at_a_vote=all(k not in x["coins"] for k, _ in coins))
        x["coins"].update({k: (nm, b) for k, b in coins})
        return {h: (bs, s.mac(s.i, h, "vote", nm if s.uses("name in a vote") else 0, bs if s.uses("blocks in a vote") else 0)) for h in r["S"]}

    def within(name):
        def run(s, nm, **m):
            s.enter(nm)
            try:
                return getattr(Member, name).__wrapped__(s, **m)
            finally:
                s.leave()
        run.__name__ = name
        return run
    lead, reveal, prove = step("nm", "b", "ks")(within("lead")), step("nm", "b", "msg", "e")(within("reveal")), step("nm", "b", "k", "total?", "path?", "seeds?")(within("prove"))

    @step("nm", "b")
    def commit(s, nm, b):
        s.enter(nm)
        if s.seed is None:
            raise Refused("state")
        out = Member.commit.__wrapped__(s, b)
        s.leave()
        return out

    @step("nm", "b", "cts", "eager", "path?", "seeds?", "votes?", "coins?")
    def score(s, nm, b, cts, eager, path=None, seeds=None, votes=None, coins=None):
        s.enter(nm)
        s.block(b, "bound")
        x, (L, form, _, _) = s.pool, s.pool["task"]
        if coins is not None and not s.keeps("coins from the request"):
            s.r = dict(s.r, blocks=[coins if a == b else y for a, y in enumerate(s.r["blocks"])])
            for k in range(b * s.f.K, b * s.f.K + s.f.K):
                s.e[k] = (s.lag(s.i) * (x["w"][s.coin(k)] + s.point(s.i, k)) + s.pi[k]) % s.f.P
        good = {j for j, (bs, t) in (votes or {}).items() if j in L and (b in bs or not s.uses("blocks in a vote")) and t == s.mac(j, s.i, "vote", nm if s.uses("name in a vote") else 0, bs if s.uses("blocks in a vote") else 0)}
        s.need(votes=form != "voted" or len(good | {s.i}) >= (len(L) + s.f.T + 1) // 2,
               unspent=all(k not in x["coins"] or form == "voted" and (x["coins"][k] == (nm, b) or x["coins"][k] != "taken" and not s.keeps("given to this pair")) for k in s.r["blocks"][b]))
        if s.keeps("taken at Score"):
            x["coins"].update(dict.fromkeys(s.r["blocks"][b], "taken"))
        try:
            out = Member.score.__wrapped__(s, b, cts, eager, path, seeds)
        finally:
            s.leave()
        s.net.seen.scored(s, b)
        return out

    def tied(s, named, j, k, at, digit=None):
        """The relation reads E = lambda (w + d) + pi, and the link on pi. at is the joined tag or key of the point."""
        f, lam = s.f, s.lag(j)
        at = lam * (at + (0 if digit is None else int(s.point(j, k)) * digit)) % f.P
        return dict(named, E=f.stack([named["E"][0] + at]) % f.P, mu=f.stack([m - int(y) * at for m, y in zip(named["mu"], s.lam[k])]) % f.P)

    def late(s, k, **lie):
        f, old = s.f, s.f.named
        to = iter(s.after(s.i))
        f.named = lambda *a: s.tied(old(*a), s.i, k, f.join(s.pool["tags"][next(to)][:, [s.coin(k)]])[0])
        try:
            return super().late(k, **lie)
        finally:
            f.named = old

    def expected(s, j, k, o, p):
        f, form = s.f, super().expected(j, k, o, p)

        def run():
            old = f.named
            f.named = lambda *a: s.tied(old(*a), j, k, f.join(s.pool["keys"][j][:, [s.coin(k)]])[0], f.join(f.digits(j, s.i)[:, None])[0])
            try:
                return form()
            finally:
                f.named = old
        return run

    @step("nm", "b", "k", "scores", "links", "proofs", "ehat?")
    def answer(s, nm, b, k, scores, links, proofs, ehat=None):
        s.enter(nm, True)
        s.block(b, "scored")
        f, x = s.f, s.x[b]
        if k // f.K != b or k not in s.proved or set(proofs) != set(s.before()) or not set(scores) == set(links) == set(s.S):
            raise Refused("form")
        s.state[b] = "answered"
        s.pool["coins"].update(dict.fromkeys(s.r["blocks"][b], "taken"))
        at = s.coin(k) if s.keeps("the coin follows k") else s.coin(x.get("last", k))
        ehat = s.pool["ehat"][at] if ehat is None or s.keeps("the last opening from the pool") else ehat
        s.need(own_score=scores[s.i] == x["o"][k], window=f.inside(ehat + sum(scores.values())))
        s.lists[nm]["over"] = True
        s.need(own_link=all(links[s.i] == s.proved[k]), sum_of_links=not any(sum(links.values()) % f.P), link_of_the_list=all(all(p[1] == links[j]) for j, p in proofs.items()))
        if not set(proofs) <= set(s.pool["keys"]):
            raise Refused("an erased end")
        forms = {j: s.expected(j, k, scores[j], p) for j, p in proofs.items()}
        s.verdicts({j: proofs[j][3][0][2] == g() for j, g in forms.items()})
        label = H("label", x["content"], k, scores, links if s.uses("shares in the label") else 0)
        s.leave()
        if not s.corrupt:
            s.net.seen.answer(s, b, k, label, ehat + sum(scores.values()))
        return f.respond(s, k, x["ct"][k], label)


def copy_of(pools): return {a: dict(x, coins=dict(x["coins"]), names=set(x["names"])) for a, x in pools.items()}


class Watch(Seen):
    """It also notes each name that is full for a coin."""

    def __init__(o, net):
        super().__init__(net)
        o.took, o.runs = {}, {}

    def scored(o, s, b):
        for k in s.r["blocks"][b]:
            o.took.setdefault((s.r["pool"], k, s.sid, b), set()).update(() if s.corrupt else (s.i,))

    def twice(o):
        full = [(p, k) for (p, k, nm, b), who in o.took.items() if who and who == {i for i in o.runs[nm].S if not o.net.ps[i].corrupt}]
        return len(full) > len(set(full))

    def answer(o, s, b, k, label, v):
        o.run = o.runs[s.sid]
        super().answer(s, b, k, label, v)


class Field(Small):
    deg, cell, cut = 2, tiny.Q2 // 257, tiny.CUTS[257]
    kmul, lift = staticmethod(tiny.kmul), staticmethod(tiny.lift)
    def join(f, t): return [tiny.pack(v) for v in t.T]
    def stack(f, xs): return np.array(list(xs), object)
    def serves(f, coin, row): return coin >= row


class Earth(World):
    def __init__(n, seed=0, drop=(), form=None):
        super().__init__(seed, drop, form or Field)
        n.seen, n.engines, n.links = Watch(n), {}, False

    def engine(n, sid, L, c): return n.engines.setdefault(sid, Engine(n, sid, L, c))


class Make:
    """A coordinator that makes a pool. hook works as in Run. It may send other nonces than those of this run, or a sid of its own. Cheaters echo the digest of each receiver, which is a hash of sent values. Each run draws new coins."""
    all = Run.all

    def __init__(r, net, L, form="plain", c=4, coins=None, bad=(), coin=1, allow=True, nonces=None, sid=None, **hook):
        net.ps = getattr(net, "ps", None) or [Holder(net, i, i in bad) for i in range(net.form.N)]
        r.net, r.f, r.hook, r.p, r.log, r.task = net, net.form, hook, {i: net.ps[i] for i in L}, {}, (tuple(L), form, coin, c)
        [p.allowed.append(r.task) for p in r.p.values() if allow or p.corrupt]
        a = r.all("start", task=r.task)
        r.nonces = nonces or a
        r.sid = net.ps[0].session(r.task, r.nonces, sid)
        g = r.engine = net.engines[r.sid] = Engine(net, r.sid, list(L), c)
        g.E = list(coins) if coins else g.E
        to = lambda a: lambda h: {j: x[1][h] for j, x in a.items() if j != h}
        a = a and r.all("upload", nonces=r.nonces, **({"sid": sid} if sid else {}))
        a = a and r.all("takes", tops={j: x[0] for j, x in a.items()}, hand=to(a))
        a = a and r.all("opens", tags=lambda h: {j: r.p[j].mac(j, h, "upload", r.p[h].run["dg"]) if r.p[j].corrupt else x[h] for j, x in a.items() if j != h})
        a = a and r.all("lasts", sums=sum(a.values()) % r.f.P)
        a = a and r.all("weigh", sums=sum(a.values()) % r.f.P)
        a = a and r.all("check", rhos={j: x[0] for j, x in a.items()}, hand=to(a))
        r.ok = a and r.all("hold")


class Sign(Run):
    """A coordinator that runs one list on a pool."""

    def __init__(r, pool, S, blocks, row=1, sigma=0, allow=True, stop=None, **hook):
        net = r.net = pool.net
        r.f, r.S, r.hook, r.p, r.y, r.log, r.made, r.votes = net.form, list(S), hook, {i: net.ps[i] for i in S}, {}, {}, pool, {}
        r.r = dict(pool=pool.sid, row=row, S=tuple(S), sigma=sigma.to_bytes(8, "big"), e=0, apart=1, blocks=[list(b) for b in blocks])
        [p.allowed.append(r.r) for p in net.ps if allow or p.corrupt]
        a = Run.all(r, "listing", ask=r.r)
        r.ok = False
        if a:
            r.sid = r.p[r.S[0]].sid
            net.seen.runs[r.sid] = r
            r.bound = {i: (dict(p.dirs), p.kap.copy()) for i, p in r.p.items()}
            a = stop != "list" and r.all("toss", entries={j: x[0] for j, x in a.items()}, hand=lambda h: {j: x[1][h] for j, x in a.items() if h in x[1]})
            r.ok = a and r.all("seeded", secrets={j: x[0] for j, x in a.items()}, tags=lambda h: {j: x[1][h] for j, x in a.items() if j != h})

    def poll(r, voters, bs):
        got = {j: r.net.ps[j].vote(ask=r.r, bs=bs) for j in voters}
        for h in r.S:
            r.votes.setdefault(h, {}).update({j: x[h] for j, x in got.items() if x})

    def all(r, name, **m):
        if name == "score" and r.votes:
            m["votes"] = lambda h: r.votes[h]
        out = super().all(name, nm=r.sid, **m)
        [vars(p).update(p.lists[r.sid]) for p in r.p.values() if r.sid in p.lists]
        return out

    def ehat(r, k): return r.p[r.S[0]].pools[r.made.sid]["ehat"][r.r["blocks"][k // r.f.K][k % r.f.K]]
    def passing(r, b): return [k for k, o in r.y[b]["o"].items() if None not in o.values() and r.f.inside(r.ehat(k) + sum(o.values()))]

    def call(r, b, k):
        y = r.y[b]
        if (r.S[0], k) not in y["late"]:
            out = r.all("prove", b=b, k=k, total=y["sums"][k], path=y["path"], seeds=y["seeds"])
            if not out:
                return None
            [r.keep(b, j, k, v) for j, v in out.items()]
        return r.all("answer", b=b, k=k, scores=y["o"][k], links={j: y["late"][j, k]["link"] for j in r.S}, proofs=lambda h: {j: r.message(b, k, j, h) for j in r.p[h].before()})

    def true(r, b, k, ct, v):
        for p in r.p.values():
            vars(p).update(p.lists[r.sid])
        total = r.made.engine.E[r.r["blocks"][b][k % r.f.K]] + sum(r.f.exact(r.p[j], k, ct, *r.bound[j]) for j in r.S)
        return ct == r.y[b]["pick"][k] and r.f.inside(v) and r.f.near(v, total)
