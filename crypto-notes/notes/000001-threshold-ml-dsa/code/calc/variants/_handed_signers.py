"""The second part of _handed_parties.py: batches of ideal kits, lists and showings, and the net with the ideal key generation, set-up and kits. The coordinator is in _handed_runs.py."""
import copy
from collections import defaultdict

from _handed_parties import *

WIDTH = 8      # bytes for a residue modulo p' in a body


def raw(x): return np.asarray(x, np.int64).tobytes()
def field(xs): return b"".join(int(x).to_bytes(32, "big") for x in xs)


class Holder(Preparer):
    @step("kid")
    def draw_salt(s, kid):
        s.need(certified=held(s.keys, kid)["cert"])
        s.salt = kid, held(s.beside, kid), s.fresh(64)
        return s.salt[2]

    @step("M", "outsiders", "kits", "coins", "salts")
    def join(s, M, outsiders, kits, coins, salts):
        """The name of a batch. All later steps are the ideal engine."""
        if not s.salt or s.j not in M + outsiders or salts.get(s.j) != s.salt[2]:
            raise Refused("fields")
        (kid, su, _), s.salt = s.salt, None
        pr = s.keys[kid]["pr"]
        s.need(batch_set=not outsiders and (len(M) == pr["T"] and rising(M) and set(M) <= set(range(1, pr["N"] + 1)) if pr["A"] else M == pr["M"]))
        rid = Hs("name", kid, su, M, outsiders, kits, coins, salts)
        s.runs[rid] = dict(kid=kid, su=su, named=M if pr["A"] else None, mark="free", coins=coins)
        return rid

    def passed(s, rid, points):
        run = s.runs.pop(rid)
        for name, x in [((rid, "kit", t), dict(kind="kit", b=b)) for t, b in enumerate(points)] + [((rid, "coin", t), dict(kind="coin")) for t in range(run["coins"])]:
            s.items[name] = s.copy[name] = run | x

    def mark(s, x, mark):
        """Spent is final and erases the item, with its copy and the points that step 9 reads. Cheaters keep theirs."""
        if mark == "spent" and s.keeps("spent erased"):
            s.copy.pop(x, None)
            if s.items.pop(x, {}).get("kind") == "attempt" and "m" in s.pools.get(x[0], ()):
                s.pools[x[0]]["h"][x[1]] = s.pools[x[0]]["m"][x[1]] = None
        elif x in s.items:
            s.items[x] = dict(s.items[x], mark=mark)

    def close(s, lid, back=()):
        st = s.lists.pop(lid, None)
        for x in [x for y in st["pos"] for x in y] if st else ():
            s.mark(x, "free" if x in back else "spent")

    def end(s, pid, lid):
        if pid in s.pools:
            s.pools[pid]["at"] = ENDED
        if lid in s.lists and s.does("refusal closes"):
            s.close(lid, () if s.does("closing spends") else [y for y, _ in s.lists[lid]["pos"]])

    @step("items")
    def spend(s, items):
        for lid in [lid for lid, st in s.lists.items() if set(items) & {st["coin"][1], *(x for y in st["pos"] for x in y)} and s.does("spend closes")]:
            s.close(lid)
        [s.mark(x, "spent") for x in items]
        return True

    @step("kid", "S", "ctx", "msg", "coin", "pos", "form", "approvers?", "mu?")
    def list(s, kid, S, ctx, msg, coin, pos, form, approvers=None, mu=None):
        key, j = held(s.keys, kid), s.j
        pr, su, names = key["pr"], held(s.beside, kid), [x for y in pos for x in y] + [coin]
        if j not in S or form not in (3, 4) or not pos or len(ctx) > 255:
            raise Refused("fields")
        s.need(certified=key["cert"], option_fields=(approvers is None) == (pr["T0"] is None), signers_size=len(S) == pr["T"], signers_once=rising(S), signers_prepare=set(S) <= set(pr["M"] or range(1, pr["N"] + 1)), longest=len(pos) <= pr["long"])
        if approvers is not None:
            s.need(approvers_size=len(approvers) == pr["T0"] or pr["T0"] is None, approvers_once=rising(approvers), approvers_sign=set(approvers) <= set(S))
        s.need(approval=approvers is not None and j not in approvers or (kid, ctx, msg) in s.net.approved)
        items = [held(s.items, x) for x in names]
        att = items[0:-1:2]
        if [x["kind"] for x in items] != ["attempt", "kit"] * len(pos) + ["coin"]:
            raise Refused("fields")
        s.need(items_once=len(set(names)) == len(names), items_free=all(x["mark"] == "free" for x in items), items_key=all(x["kid"] == kid for x in items),
               one_pool=len({a["frame"]["pd"] if pr["G"] else y[0] for a, (y, _) in zip(att, pos)}) == 1, same_set=not pr["A"] or all(x["named"] == S for x in items))
        [s.mark(x, "spent" if x == coin else "listed") for x in names]
        mu = mu if mu and not s.does("own mu") else message_hash(key["rec"]["pk"], ctx, msg)
        d = Hs("list", kid, S if s.does("d1 signers") else None, mu, form if s.does("d1 form") else None, approvers if s.does("d1 approvers") else None, coin, [(a["da"], y[1]) for a, y in zip(att, pos)])
        S, cs = tuple(sorted(set(S))), items[-1]["su"]
        st = s.lists[d] = dict(kid=kid, pr=pr, su=su, S=S, mu=mu, pos=pos, form=form, d1=d, d=d, n=2, at=0, I=range(0), pk={}, val={}, g={}, kept={}, first=True, coin=(cs, coin), old={},
                               kp=s.point(cs, P0, 2, "coin", coin), ch=Hs("chain", d, j, s.value(cs, P0, 1, "key", coin, j)[0] * s.does("coin key")))
        return dict(d=d, term=s.term(st, "list", P0, st["kp"]))

    def term(s, st, use, p, x, *label): return (lag(s.j, st["S"], p) * x + s.pad(st["su"], st["S"], p, len(x), use, st["kid"], st["d"], *label)) % p

    @ends
    @step("lid", "n", "reply", "count", "picks?", "keepers?", "file?")
    def next(s, lid, n, reply, count, picks=None, keepers=None, file=None):
        st = held(s.lists, lid)
        if n != st["n"]:
            s.need(list_order=False)
            st = s.lists[lid] = copy.copy(held(st["old"], n))
        st["old"][n] = {y: copy.copy(v) if y in ("pk", "val", "g") else v for y, v in st.items()}
        return s.answer(st, reply, count, picks, keepers, file)

    def answer(s, st, reply, count, picks, keepers, file):
        R, j, P, S, pos, I, rec, out = s.R, s.j, s.R.P, st["S"], st["pos"], st["I"], s.keys[st["kid"]]["rec"], {}
        if not 0 <= count <= len(pos) - st["at"] or not (I or count) or len(reply) != (len(I) if st["n"] > 2 else 2):
            raise Refused("fields")
        s.need(reply_form=st["n"] == 2 or all(0 <= x < P for x in reply), coin_form=st["n"] > 2 or under(reply, P0))
        st["kappa"], J = st.get("kappa", reply), range(st["at"], st["at"] + count)
        for i in J:
            a = held(s.items, pos[i][0])
            st["pk"][i] = picks[i] if picks and not s.does("own pick") else choose(R, rec, st["mu"], a["w"], st["kappa"], st["d1"], i, file if file and not s.does("own file") else a["file"])
            if st["pk"][i] is None:
                raise Refused("no pick")
        d = st["d"] = Hs("step", st["d"], reply, count, [(st["pk"][i]["ct"], st["pk"][i]["plus"]) for i in J] if s.does("d picks") else None)
        if I:
            cs, coin = st["coin"]
            if st["first"]:
                out["xi"] = {l: s.term(st, "key", P0, s.point(cs, P0, 1, "key", coin, l, owner=l) + s.point(cs, P0, 2, "blind", coin, l) @ (st["kp"] - obj(st["kappa"])), l) for l in S}
            w, first, keep = {i: draw(P, 4, "weight", d, i) if s.does("weights") else obj([1, 0, 0, 0]) for i in I}, pos[I[0]][1], keepers if keepers and not s.does("own keepers") else S[:st["pr"]["f"] + 1]
            fr, ks, out["keep"], out["body"], st["first"] = {i: held(s.items, pos[i][0])["frame"] for i in I}, held(s.items, first)["su"], {}, {}, False
            for g in keep:
                x = sum(R.mul(w[i], (sum(held(fr[i]["mac"], (g, y)).T @ v for y, v in st["g"][i].items()) + fr[i]["lam"][g] * (st["val"][i] - D)) % P) for i, D in zip(I, reply))
                out["keep"][g] = s.term(st, "keeper", P, s.point(ks, P, 4, "keeper", first, g, owner=g) + x, g)
            if j in keep and s.does("keeper key"):
                st["ch"] = Hs("chain", st["ch"], list(s.value(ks, P, 4, "keeper", first, j)))
            for i, D in zip(I, reply):
                (name, kit), c, lanes = pos[i], st["pk"][i]["c"], st["pr"]["T"] - st["pr"]["f"]
                a, k = s.items[name], held(s.items, kit)
                seed = lambda x, l: s.point(k["su"], P0, 1, x, kit, l, owner=l)
                terms = [s.term(st, "seed", P0, seed("reject", l) + k["b"][R.index(D, st["pr"]["level"])] * seed("gap", l), i, l)[0] for l in S]
                each = [weight(tuple(-1 - u for u in range(lanes) if u != t), -1 - t, j, R.pp) * ((R.times(c, a["frame"]["sigma"][t]) - a["m"][t]) % R.pp) % R.pp for t in range(lanes)]
                point = raw(sum(np.append(x, [0] * lanes)[t::lanes][:-(-R.n1 // lanes)] for t, x in enumerate(each)) % R.pp)
                k0 = s.value(k["su"], P0, 1, "reject", kit, j)[0]
                k1, four = (k0 + s.value(k["su"], P0, 1, "gap", kit, j)[0]) % P0, st["form"] == 4
                lock, outer = Hs("lock", d, i, j, k1, size=len(point) + 8), Hs("body", d, i, st["ch"], size=32 * len(S) + len(point) + 8)
                text = field(terms) + (lock[:8] if four else xor(point, lock[:len(point)]))
                out["body"][i], st["kept"][i] = xor(text, outer[:len(text)]), (k1, xor(xor(point, lock[8:]), outer[32 * len(S) + 8:]) if s.does("streams") else point)
                st["ch"] = Hs("chain", st["ch"], k0 * s.does("reject key"))
                s.net.truth[name, j, "point"] = s.net.truth.get((name, j, "point"), []) + [(point, st["pk"][i]["ct"])]
        out["mask"] = {}
        for i in J:
            (name, kit), c = pos[i], st["pk"][i]["c"]
            a = s.items[name]
            s.items[kit] = dict(held(s.items, kit), mark="masked")
            st["g"][i] = {y: R.paired(c, h) for y, h in a["h"].items()}
            st["val"][i] = (R.g2 * (R.form(c) @ a["frame"]["H"]) + s.point(s.items[kit]["su"], P, 1, "kit", kit)[0]) % P
            out["mask"][i] = s.term(st, "mask", P, obj([st["val"][i] + sum(held(a["frame"]["kap"], y, "no points") @ v for y, v in st["g"][i].items())]), i)[0]
        st |= dict(I=J, at=J.stop, n=st["n"] + 1)
        return out

    @ends
    @step("lid", "i", "key")
    def show(s, lid, i, key):
        st = held(s.lists, lid)
        k1, rest = held(st["kept"], i)
        s.need(showing=key == k1)
        later = st["pos"][i + s.does("later only"):]
        s.close(lid, [y for y, _ in later] + [y for _, y in later if s.items.get(y, {}).get("mark") != "masked" or not s.does("masked kit")])
        return dict(point=rest if st["form"] == 4 else None)


def choose(R, rec, mu, w, kappa, d1, i, file):
    wide = 65 if file else 9
    return R.pick(rec["rho"], raw(rec["t"]), mu, raw(w), raw(draw(wide, R.n1, "shift", tuple(kappa), d1, i) - wide // 2), file)


class World(Net):
    """The net with the ideal parts: key generation, set-up and kits. truth serves the judges of plays. Sign.release copies verdict bits from it into bit and opened, and no move reads them."""

    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.truth, n.approved, n.flag, n.key, n.su, n.item, n.runs = {}, set(), set(), {}, {}, {}, 0

    def start(n, N, C, row="3 of 4, 2 stock teams", true=False, level=0.3):
        n.R, n.C, n.N = ring(row, true), set(C), N
        n.level, n.shape = n.R.level if true else level, lru_cache(None)(n.R.shape)
        n.drift = int(n.R.P * n.level / n.R.L)      # a reply that is false by this much passes the test
        n.p = {j: Holder(n, j, j in n.C) for j in range(1, N + 1)}
        n.good = [j for j in n.p if j not in n.C]
        return n

    def born(n, T, f, teams=None, M=None, su=True, cert=True, **more):
        """Key generation on a description, then the certificate and a set-up. Gives kid."""
        pr = dict(N=n.N, T=T, f=f, n=len(teams) if teams else f + 1, teams=teams, kind="sets", M=M or (None if more.get("A") else tuple(n.p)), A=False, G=False, C=False, T0=None, level=n.level, K=64, long=64, cap=10**6, names=10**6,
                  ids=tuple(p.id for p in n.p.values())) | more
        if not all([p.describe(pr=pr) for p in n.p.values()]):
            return None
        R, sets = n.R, [A for A in combinations(n.p, pr["n"]) if allowed(pr, A)]
        while True:
            s = [(U, n.rng.integers(-4, 5, (R.l + R.k, R.D))) for U in blocks(pr)]
            if all(n.shape(sum(6 // len(set(A) - set(U)) * x for U, x in s if i not in U).tobytes()) for A in sets for i in A if any(i not in U for U, _ in s)):
                break
        kid, whole = n.rng.bytes(64), sum(x for _, x in s).ravel()
        rec = n.key[kid] = R.record(n.rng.bytes(32), whole) | dict(s=whole[:R.n1], pr=pr, sets=sets, known=[U for U, _ in s if n.C - set(U)], pieces=s)
        for j, p in n.p.items():
            p.born(kid, pr, [(U, x) for U, x in s if j not in U], {y: rec[y] for y in ("rho", "t", "pk")})
            cert and p.certify(kid=kid)
        return kid if not su or n.setup(kid) else None

    def setup(n, kid, f=None, strangers=(), pairs=None, to=None, name=None):
        """A run of the engine's set-up. The adversary knows a seed with a corrupt holder or a stranger, and all seeds on the pair keys of a key with fewer than |C| allowed cheaters."""
        if name is None:
            pr, name = n.key[kid]["pr"], n.rng.bytes(64)
            f, bad = pr["f"] if f is None else f, n.C | set(strangers)
            if pairs and not all([n.p[j].on_pairs(pr=pr, pairs=pairs) for j in to or n.p]):
                return None
            seeds = {U: n.rng.bytes(32) for U in combinations(n.p, f)}
            n.su[name] = dict(name=name, f=f, pairs=pairs, ids=tuple(n.rng.bytes(16) if j in strangers else p.id for j, p in n.p.items()), seeds=seeds, pair={x: n.rng.bytes(32) for x in combinations(n.p, 2)},
                              known={U: k for U, k in seeds.items() if bad - set(U) or pairs and n.key[pairs]["pr"]["f"] < len(n.C)})
        x = n.su[name]
        view = lambda j: {y: x[y] for y in ("name", "f", "pairs", "ids")} | dict(seeds={U: k for U, k in x["seeds"].items() if j not in U}, pair={y: k for y, k in x["pair"].items() if j in y})
        return name if all([n.p[j].setup(kid=kid, su=view(j)) for j in to or n.p]) else None

    def batch(n, kid, kits, coins, M=None, outsiders=(), shadow=()):
        """Gives lists of kits and coins, or None."""
        pr, R = n.key[kid]["pr"], n.R
        M = M or pr["M"]
        salts = {j: n.p[j].draw_salt(kid=kid) for j in M + outsiders}
        rid = {n.p[j].join(M=M, outsiders=outsiders, kits=kits, coins=coins, salts=salts) for j in salts}
        if len(rid) > 1 or None in rid:
            return None
        rid, points = rid.pop(), []
        su = n.p[M[0]].runs[rid]["su"]
        for t in range(kits):
            r, E = int(sum(draw(R.P, 1, "kit", k, su, U, (rid, "kit", t)) for U, k in n.su[su]["seeds"].items())[0] % R.P), int(n.rng.exponential() * 2**22 / R.L)
            o, hi, k0 = ((r * 2**22 + int(n.rng.integers(2**62)) * R.P // 2**62) // R.P + E % 2**15) % 2**22, min(E >> 15, G - 1 - R.g["k0"]), R.g["k0"]
            b = n.truth[rid, "kit", t] = [int(((o >> 15) - j0 - k0 - 1) % G + k0 + 1 - G + hi >= 0) for j0 in range(G)]
            points.append([obj(b)] + list(hw.draw(P0, G * n.su[su]["f"], "dealt", n.rng.bytes(16)).reshape(-1, G)))
        for j in shadow:
            n.p[j].runs[rid] = dict(n.p[M[0]].runs[rid])
        for j in (*shadow, *salts):
            n.p[j].passed(rid, [at(x, j, P0) for x in points])
        return [(rid, "kit", t) for t in range(kits)], [(rid, "coin", t) for t in range(coins)]
