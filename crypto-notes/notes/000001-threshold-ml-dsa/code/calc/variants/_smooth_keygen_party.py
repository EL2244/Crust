"""Parties of key generation that take messages."""
from _inputs_kit import Party, Refused, rising, step
from _smooth_keygen_table import *

FORM = b"smoothg1"


def table_hash(net, tab): return H("table", tab["head"] if net.uses("head in hash") else None, tab["seed"] if net.uses("seed in hash") else None, tab["ct0"])
def committee(T, N, name): return dict(T=T, N=N, name=name)
def key_of(gk): return H(gk["pk"], gk["table"])      # the key that a place serves
def stream(net, sid, coin, c): return ("claim", sid, coin, c)


def weights(net, sid, coin, q0, tab, t, rho, pr, Pi):
    """The claims: weights on the secrets and projection masks, the public total, and the plain vector of each claim on shares."""
    M, out = net.halves(tab["seed"], q0), []
    group = lambda r: r if net.uses("own mask") else min(r, ZERO[0])
    for c, (kind, p) in enumerate(claims(net.uses("special primes"))):
        w, draw = np.zeros(NX + NR * KR, np.int64), below(p, NR + KR, "claim", sid, coin, c)
        alpha, beta, total = draw[:NR], draw[NR:], 0
        if kind == "rows":
            for r, row in enumerate(rows(q0)[:len(pr)]):
                if p in row[2]:
                    g = beta @ Pi[:, :VALUES[r]] % p * alpha[r] % p
                    total += int(alpha[r] * (beta * (pr[r] % p) % p).sum() % p) - int((g * tab["ct0"][r][row[2].index(p)] % p).sum())
                    w[:NX] -= phi_back(M, q0, r, p, g)
                    w[NX + group(r) * KR:NX + group(r) * KR + KR] += alpha[r] * beta % p
        elif kind == "t":
            part(w, "s")[:] = beta[:16] @ matrix(rho) % p
            total = int(beta[:16] @ t)
        else:
            part(w, "ok")[:], total = beta[:16], None
        out.append((kind, p, digits(centred(w, p), width(p)), total if total is None else total % p, beta[:16]))
    return out


def once(at, *fields, early=None):
    """A step of a run. A message out of order changes nothing, and a failed test ends the run."""
    def mark(f):
        def inner(s, **m):
            if s.run is None or s.run["at"] != at and (early is None or s.keeps(early)):
                raise Refused("order")
            try:
                out = f(s, s.run, **m)
            except (KeyError, IndexError, TypeError, ValueError, StopIteration):
                raise Refused("form")
            return out
        inner.__name__ = f.__name__
        stepped = step(*fields)(inner)

        def run(s, **m):
            before, out = len(s.net.refused), stepped(s, **m)
            if len(s.net.refused) > before and s.net.refused[-1][2] != "order":
                s.run = None
            return out
        return run
    return mark


class Holder(Party):
    def __init__(s, net, name, corrupt=False, build=None):
        super().__init__(net, name, corrupt)
        s.build, s.hk, s.told, s.store, s.run = build or {}, s.fresh(64), {}, {}, None

    def own(s, rule, mine, copy): return mine if s.keeps(rule) or copy is None else copy
    def base(s, name, holds):
        if not (holds or s.corrupt):
            raise Refused(name)
    def link(s, j): return s.net.link(s.run["ctx"], s.run["i"], j)
    def pad(s, label, n): return sum((1 if s.run["i"] < j else -1) * uniform(PM, n, "pad", s.link(j), label, s.run["dg"]) for j in s.run["all"] if j != s.run["i"])
    def took(s, at, *common): s.run.update(dg=H("view", s.run["dg"], *common), at=at)
    def tags(s, name, view, to): return {j: H("tag", s.link(j), name, s.run["i"], view) for j in to if j != s.run["i"]}
    def tagged(s, name, view, got, of): return all(got.get(j) == H("tag", s.link(j), name, j, view) for j in of if j != s.run["i"])
    def echo(s, name, x, to): return s.tags(name, (s.run["dg"], x), to)      # tags on the digest and on the value that is sent
    def echoed(s, name, xs, got): return all(got.get(j) == H("tag", s.link(j), name, j, (s.run["dg"], x)) for j, x in zip(s.run["all"], xs, strict=True) if j != s.run["i"])
    def coin(s, k): return (s.run["e"]["value"][-12:][3 * k:3 * k + 3] + s.pad(("coin", k), 3)) % PM

    def opens(s, at, k):
        s.run["at"] += 0.5 * (s.run["at"] == at)
        return s.coin(k)

    def load(s, gk, tab):
        """The tests of a load on table, head and constants."""
        s.need(table_hash=lambda: table_hash(s.net, tab) == gk["table"], size_bounds=lambda: 2 <= tab["head"][0] <= 128, constants=lambda: tab["head"] == head(tab["head"][0], s.build))
        return s.rows_of_zero(tab)

    def rows_of_zero(s, tab):
        M = s.net.halves(tab["seed"], s.build.get("q0", 1048573))
        M = flipped(M) if s.build.get("flip") else M
        s.need(rows_of_zero=lambda: all((np.array([POINTS[p] @ M[r, p][:, 0] % p for r in ZERO]) != 0).any(0).all() for p in PR[:2]))
        return M

    def write(s, place, gk, share, tab):
        s.need(place_free=place not in s.store, binding=lambda: s.store.setdefault(("bound", place), key_of(gk)) == key_of(gk))
        expect = {j: H("tag", s.link(j), "stored", j, H(gk)) for j in s.run["new"] if j != s.run["i"]}
        s.store[place] = dict(gk=gk, share=share, table=tab, expect=expect, mark=False)
        out, s.run = s.tags("stored", H(gk), s.run["new"]), None
        return out

    @step("place", "tags")
    def mark(s, place, tags):
        if s.store[place]["expect"] == tags:
            s.store[place]["mark"] = True
        return s.store[place]["mark"]

    # Key generation
    @step("task", "i")
    def admit(s, task, i):
        com, size = s.told["generate"]
        s.need(size_range=com["T"] <= size <= 128, place_free=(H(com), i) not in s.store, binding=("bound", (H(com), i)) not in s.store, note=("note", H(com), i) not in s.store)
        mine = head(size, s.build)
        s.need(task_formed=task == make_task(s.net, com, mine))
        top = mine if s.keeps("task formed") or task[2] is None else task[2]
        fresh = s.fresh(64)
        s.run = dict(at=1, task=task, com=com, i=i, T=com["T"], all=range(1, com["N"] + 1), new=range(1, com["N"] + 1), head=top, q0=s.build.get("q0", 1048573), fresh=fresh, nonce=flow(64, s.hk, fresh, task))
        return s.run["nonce"]

    @once(1, "nonces")
    def r23(s, b, nonces):
        s.base("own nonce", len(nonces) == len(b["all"]) and 1 <= b["i"] <= len(b["all"]) and nonces[b["i"] - 1] == b["nonce"])
        b["sid"] = b["dg"] = b["ctx"] = H("sid", b["task"], nonces)
        b["cl"] = claims(s.net.uses("special primes"))
        counts, up, key = [width(p) for _, p in b["cl"]], int(b["i"] <= b["T"]), flow(32, s.hk, b["fresh"], b["sid"])
        b["e"] = s.net.engine(b["sid"], len(b["all"]), NR * KR + KR + sum(counts), b["i"])
        b["a"], b["m2"] = up * gauss(MASK, NX, key, 1), up * gauss(M2, KR, key, 5)
        b["m"] = up * np.array([gauss(WIDTH[v if s.keeps("mask width") else 16], KR, key, 3, r) for r, v in enumerate(VALUES)])
        b["n"] = [up * gauss(MASK, n, key, 6, c) for c, n in enumerate(counts)]
        for c, (kind, p) in enumerate(b["cl"]):
            if kind != "shares":
                b["n"][c] -= digits(np.array(centred(sum(3**k * int(x) for k, x in enumerate(b["n"][c])), p)), counts[c])
        b.update(up=up, key=key, at=24)
        mine = np.r_[b["a"], 0, 0, b["m"].ravel(), b["m2"], np.concatenate(b["n"])]
        return dict(open=(b["e"]["value"][:-12] - mine + s.pad(23, len(mine))) % PM, coin=s.coin(0))

    @once(24, "open", "coin")
    def r24(s, b, open, coin):
        s.base("count", len(open) == len(b["e"]["value"]) - 12 and len(coin) == 3)
        s.need(key_bit=open[NX] == 1, weight_bit=open[NX + 1] == 1, note=lambda: s.store.setdefault(("note", H(b["com"]), b["i"]), b["sid"]) == b["sid"])
        s.took(24.5, open, coin)
        b.update(o=centred(open[:NX], PM), bits=open[NX:NX + 2], d=open[NX + 2:], coins={0: coin}, rho=H("rho", coin), seed=H("seed", coin))
        if not b["up"]:
            return {}
        M, i, T = s.net.halves(b["seed"], b["q0"]), b["i"], b["T"]
        b["err"] = [gauss(SIG, v, b["key"], 7, b["dg"], r if s.keeps("own error") else v) for r, v in enumerate(VALUES)]
        if not s.net.uses("error for each part"):      # one error polynomial of the degree of the key serves all parts
            b["err"] = [np.resize(e[:SIZE[row[1]]], len(e)) for e, row in zip(b["err"], rows(b["q0"]))]
        if not s.net.uses("whole error"):      # an error with the values of the payload, at the powers of X
            b["err"] = [e * (np.arange(len(e)) % (len(e) // 8 if r in INX else 1) == 0) for r, e in enumerate(b["err"])]
        ct0 = [np.array([(phi(M, b["q0"], r, p, b["a"]) + b["err"][r]) % p for p in row[2]]) for r, row in enumerate(rows(b["q0"]))]
        sums = [[sum(3**k * int(x) for k, x in enumerate(n)) % p for n, c in zip(b["n"], b["cl"]) if c == ("shares", p)] for p in PR[:2]]
        follow = [(i - 1 + d) % len(b["all"]) + 1 for d in range(1, T)]
        pts = [{0: np.r_[part(b["a"], "ok") % p, sums[t]]} | {j: s.point("point", i, j, p) for j in follow} for t, p in enumerate(PR[:2])]
        b["mine"] = np.array([through(x, i, p) for x, p in zip(pts, PR)])
        sent = {j: np.array([(through(x, j, p) + s.point("encrypt", i, j, p)) % p for x, p in zip(pts, PR)]) for j in b["all"] if j != i and j not in follow}
        return dict(ct0=ct0, t=matrix(b["rho"]) @ (part(b["a"], "s") % q) % q, points=sent)

    def point(s, label, j, i, p): return below(p, 16 + CLAIMS, label, s.link(i + j - s.run["i"]), s.run["sid"], j, i, s.run["dg"], p)

    @once(24.5, "ct0", "t", "points", "head?")
    def table(s, b, ct0, t, points, head=None):
        M, i, N = s.net.halves(b["seed"], b["q0"]), b["i"], len(b["all"])
        s.base("form", [x.shape for x in ct0] == [(len(r[2]), v) for r, v in zip(rows(b["q0"]), VALUES)] and t.shape == (16,))
        f = 0
        for j in range(1, b["T"] + 1):
            near = 0 < (i - j) % N < b["T"]
            f = f + (b["mine"] if j == i else np.array([s.point("point", j, i, p) if near else points[j][n] - s.point("encrypt", j, i, p) for n, p in enumerate(PR[:2])]))
        mod = np.array(PR[:2])[:, None]
        b["tab"] = dict(head=s.own("own head", b["head"], head), seed=b["seed"], ct0=[np.array([(phi(M, b["q0"], r, p, b["o"]) + ct0[r][n]) % p for n, p in enumerate(row[2])]) for r, row in enumerate(rows(b["q0"]))])
        b.update(t=(matrix(b["rho"]) @ (part(b["o"], "s") % q) + t) % q, f=f % mod, share=(f[:, :16] + part(b["o"], "ok")) % mod)
        s.rows_of_zero(b["tab"])
        s.took(25, ct0, t)
        return True

    @once(25, early="coin 2 in order")
    def r25(s, b): return s.opens(25, 1)

    def shared(s, what):
        """Own shares, or MAC shares, of the secrets with the masks m, of m2, and of the values n."""
        b, e = s.run, s.run["e"]
        shift = b["d"] * (b["i"] == 1) if what == "value" else (b["d"].astype(object) * int(e["key"][0]) % PM).astype(np.int64)
        bare = (e[what][NX + 2:-12] - shift) % PM
        return np.r_[e[what][:NX], bare[:NR * KR]], bare[NR * KR:NR * KR + KR], bare[NR * KR + KR:]

    @once(25.5, "coin")
    def r26(s, b, coin):
        s.took(26.5, coin)
        b["coins"][1], b["Pi"] = coin, projection(b["sid"], coin.tobytes())
        z, m2, _ = s.shared("value")
        pr = [b["Pi"][:, :v] @ b["err"][r] + b["m"][r if s.net.uses("own mask") else min(r, ZERO[0])] for r, v in enumerate(VALUES)] if b["up"] else None
        return dict(pr=pr, masks=(b["Pi"] @ z[NX:] + m2 + s.pad(26, KR)) % PM)

    @once(26.5, "pr", "masks")
    def lengths(s, b, pr, masks):
        s.need(all_rows=len(pr) == NR, K1=lambda: all(len(x) == KR and abs(x).max() < 2**24 and int(x @ x) <= bound2(v if s.keeps("K1 by size") else 256, b["T"]) for x, v in zip(pr, VALUES)),
               K2=lambda: sum(int(x) ** 2 for x in centred(masks, PM)) <= 3 * KR * b["T"] * M2**2)
        b.update(pr=pr, masks=masks)
        s.took(27, pr, masks)
        return True

    @once(27, early="coin 3 in order")
    def r27(s, b): return s.opens(27, 2)

    @once(27.5, "coin")
    def r28(s, b, coin):
        s.took(28.5, coin)
        b["coins"][2], b["w"] = coin, weights(s.net, b["sid"], coin, b["q0"], b["tab"], b["t"], b["rho"], b["pr"], b["Pi"])
        b["V"] = np.concatenate([w[2] for w in b["w"]])
        z, _, n = s.shared("value")
        return dict(J=(b["V"] @ z + n + s.pad(28, len(n))) % PM, tags=s.tags("weights", b["dg"], b["all"]))

    @once(28.5, "J", "tags", "skip?")
    def sums(s, b, J, tags, skip=None):
        s.base("count", len(J) == len(b["V"]))
        s.need(echo=s.tagged("weights", b["dg"], tags, b["all"]), K4_size=abs(centred(J, PM)).max() <= 7 * MASK * b["T"] ** 0.5)
        at = np.cumsum([0] + [len(w[2]) for w in b["w"]])
        b["sum"] = [sum(3**k * int(x) for k, x in enumerate(centred(J[at[c]:at[c + 1]], PM))) % w[1] for c, w in enumerate(b["w"])]
        fits = lambda kind: all(y == w[3] for c, (y, w) in enumerate(zip(b["sum"], b["w"])) if w[0] == kind and c not in s.own("number of claims", (), skip))
        s.need(totals_on_rows=fits("rows"), totals_on_t=fits("t"))
        b["J"], b["list"] = J, [(w[4] @ b["f"][PR.index(w[1]), :16] + b["f"][PR.index(w[1]), 16 + c % CLAIMS]) % w[1] for c, w in enumerate(w for w in b["w"] if w[0] == "shares")]
        s.took(29, J)
        return b["list"]

    @once(29, early="coin 4 in order")
    def r29(s, b): return s.opens(29, 3)

    @once(29.5, "coin", "lists")
    def r30(s, b, coin, lists):
        mine, T, e = [(y, w) for y, w in zip(b["sum"], b["w"]) if w[0] == "shares"], b["T"], b["e"]
        def fits(c, y, w):
            pts = {0: int(y - w[4] @ (part(b["o"], "ok") % w[1])) % w[1]} | {j: int(lists[j - 1][c]) for j in range(1, T)}
            return all(through(pts, j, w[1]) == lists[j - 1][c] for j in range(T, len(b["all"]) + 1))
        s.need(own_list=list(lists[b["i"] - 1]) == list(b["list"]), K5=lambda: all(fits(c, *x) for c, x in enumerate(mine) if x[1][1] == PR[0] or s.keeps("K5 at each prime")))
        s.took(31, coin, lists)
        b["coins"][3] = coin
        z, m2, n = s.shared("mac")
        mac, got = np.r_[e["mac"][NX:NX + 2], (b["Pi"] @ z[NX:] + m2) % PM, (b["V"] @ z + n) % PM], np.r_[b["bits"], b["masks"], b["J"]]
        use = np.r_[[s.net.uses(x) for x in ("key bit in K6", "weight bit in K6")], np.full(KR, s.net.uses("K2 in K6")), np.full(len(n), s.net.uses("sums in K6"))]
        w = uniform(PM, len(got), "forms", b["sid"], coin) * use
        coins = (e["mac"][-12:] - e["key"][1:].astype(object) * np.concatenate([b["coins"][k] for k in range(4)])) * np.repeat([s.net.uses("coin %d in K6" % (k + 1)) for k in range(4)], 3)
        b["check"] = ((np.r_[(w.astype(object) * (mac - int(e["key"][0]) * got.astype(object))).sum(), coins] + s.pad("check", 13)) % PM).astype(np.int64)
        b["op"] = flow(32, b["key"], "opener")
        cm = H("commit", b["sid"], b["i"], b["check"], b["op"])
        return dict(cm=cm, tags=s.echo("commit", cm, b["all"]))

    @once(31, "cms", "tags")
    def r31(s, b, cms, tags):
        s.base("count", len(cms) == len(b["all"]))
        s.need(echo_30=s.echoed("commit", cms, tags))
        s.base("own commitment", cms[b["i"] - 1] == H("commit", b["sid"], b["i"], b["check"], b["op"]))
        s.took(32, cms)
        b["cms"] = cms
        return dict(open=(b["check"], b["op"]), tags=s.echo("open", (b["check"], b["op"]), b["all"]))

    @once(32, "opens", "tags")
    def r32(s, b, opens, tags):
        s.base("count", len(opens) == len(b["all"]))
        s.need(echo_31=s.echoed("open", opens, tags), commitments_open=all(H("commit", b["sid"], j, *x) == c for j, x, c in zip(b["all"], opens, b["cms"])), K6=not (sum(x[0] for x in opens) % PM).any())
        s.took(33, opens)
        gk = dict(handle=b["dg"], T=b["T"], N=len(b["all"]), pk=(b["rho"], b["t"]), table=table_hash(s.net, b["tab"]))
        return s.write((H(b["com"]), b["i"]), gk, b["share"], b["tab"])

    # Resharing. Old party j has the number j in a run, and new party i the number 128 + i.
    @step("request", "i", "table?")
    def move(s, request, i, table=None):
        s.base("told", "move" in s.told)
        gk, old, new, S = s.told.pop("move")      # a telling admits one run
        s.base("request", request == (H(gk), H(old), H(new), S) and (gk["T"], gk["N"]) == (old["T"], old["N"]) and all(1 <= j <= old["N"] for j in S))
        s.need(enough_dealers=len(S) >= gk["T"], distinct_dealers=rising(S))
        b = dict(at=41, i=i, gk=gk, S=S, com=new, T=new["T"], new=range(129, 129 + new["N"]), tid=H("task", request), fresh=s.fresh(48), nonce=s.fresh(64))
        if i > 128:
            s.need(place_free=(H(new), i - 128) not in s.store, binding=lambda: s.store.setdefault(("bound", (H(new), i - 128)), key_of(gk)) == key_of(gk))
            b.update(tab=table, M=s.load(gk, table))
            s.need(threshold_fits=new["T"] <= table["head"][0])
        else:
            b["share"] = s.store[H(old), i]["share"]
            s.base("own share", i in S and H(s.store[H(old), i]["gk"]) == H(gk))
            s.keeps("old load") and s.load(gk, s.store[H(old), i]["table"])
        s.run = b
        return b["nonce"]

    @once(41, "nonces")
    def m2(s, b, nonces):
        s.base("own nonce", nonces.keys() == set(b["S"]) | set(b["new"]) and nonces[b["i"]] == b["nonce"])
        b["rid"] = b["ctx"] = H("rid", b["tid"], b["S"], nonces)
        b["at"] = 43 if b["i"] <= 128 else 44
        return s.tags("joined", b["rid"], b["S"])

    def dealt(s, label, j, i, p): return below(p, 16 + BLINDS, label, s.link(i + j - s.run["i"]), s.run["rid"], j, i, p)

    @once(43, "tags", "blind?")
    def m3(s, b, tags, blind=None):
        s.base("joined", s.tagged("joined", b["rid"], tags, set(b["S"]) | set(b["new"])))
        j, bl = b["i"], gauss(s.own("blinds", s.build.get("blind", BLIND), blind), BLINDS, s.hk, b["fresh"], b["rid"])
        weight = lambda p: math.prod(l * pow(l - j, -1, p) for l in b["S"] if l != j) % p
        pts = [{0: np.r_[b["share"][n] * weight(p) % p, bl % p]} | {i - 128: s.dealt("point", j, i, p) for i in b["new"][:b["T"] - 1]} for n, p in enumerate(PR[:2])]
        out = dict(tags=s.tags("dealt", b["rid"], b["new"]), points={i: np.array([(through(x, i - 128, p) + s.dealt("pad", j, i, p)) % p for x, p in zip(pts, PR)]) for i in b["new"][b["T"] - 1:]})
        s.run = None
        return out

    @once(44, "tags", "points")
    def m4(s, b, tags, points):
        i = b["i"]
        s.base("dealt", s.tagged("dealt", b["rid"], tags, b["S"]))
        f = sum(np.array([s.dealt("point", j, i, p) if i - 128 < b["T"] else points[j][n] - s.dealt("pad", j, i, p) for n, p in enumerate(PR[:2])]) for j in b["S"]) % np.array(PR[:2])[:, None]
        b.update(share=f[:, :16], bl=f[:, 16:], bytes=flow(64, s.hk, b["fresh"], "weights", b["rid"]), at=45)
        return b["bytes"]

    @once(45, "parts", "wt?")
    def m5(s, b, parts, wt=None):
        s.need(own_bytes=len(parts) == len(b["new"]) and parts[b["i"] - 129] == b["bytes"])
        b.update(view=H("view", b["rid"], parts), wt=s.own("weights formed", move_weights(b["rid"], parts), wt), at=46)
        return s.tags("weights", b["view"], b["new"])

    @once(46, "tags", "use?", "half?")
    def m6(s, b, tags, use=None, half=None):
        s.need(tags_on_weights=s.tagged("weights", b["view"], tags, b["new"]))
        order, use = s.build.get("zero", ZERO), s.own("six rows", ZERO, use)
        M = s.own("own rows", b["M"], half and {(r, p): half * np.eye(16, dtype=np.int64) % p for r in ZERO for p in PR[:2]})
        phase = lambda n, p: np.concatenate([(b["tab"]["ct0"][r][n] + M[r, p] @ b["share"][n]) % p * (r in use) for r in order])
        b.update(list=np.array([(b["wt"] % p @ phase(n, p) + b["bl"][n]) % p for n, p in enumerate(PR[:2])]), at=47)
        return b["list"]

    @once(47, "lists", "gk?")
    def m7(s, b, lists, gk=None):
        T, N = b["T"], len(b["new"])
        s.base("count", len(lists) == N and all(x.shape == (2, BLINDS) for x in lists))
        at = lambda x: np.array([through({i + 1: lists[i][n] for i in range(T)}, x, p) for n, p in enumerate(PR[:2])])
        s.need(R3=(lists[b["i"] - 129] == b["list"]).all(), R4=all((at(i + 1) == lists[i]).all() for i in range(T, N)), R5=abs(crt(at(0))).max() < (R5 if s.keeps("R5 bound") else Q >> 13))
        mine = b["gk"] | dict(handle=H("handle", b["view"], lists), T=T, N=N)
        return s.write((H(b["com"]), b["i"] - 128), s.own("group key kept", mine, gk and mine | gk), b["share"], b["tab"])


def move_weights(rid, parts): return np.frombuffer(flow(BLINDS * 96, "weights", rid, parts), np.uint8).reshape(BLINDS, 96).astype(np.int64) - 128
def make_task(net, com, top): return (FORM, H(com), top if net.uses("head in task") else None)
