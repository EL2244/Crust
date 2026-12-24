"""Signers, coordinator and judge for glaze_centred_inputs.py (Table B of proofs/glaze-centred.md)."""
from _centred_keys import *


def hedged(net, pair, i, step, request, given): return net.join(tuple(k for _, k in sorted(pair.items())), "hedge", i, step, request, given)


class Signer(Keeper):
    hedges = False      # a build whose calls take the hedge of section 7 of specs/glaze.md

    def bytes(s, key, step, request, given):
        """The bytes of a call. With the rule dropped on a key with no own key, the host hedges bytes that others know under a hash of its pair keys.
        A build with the hedge hashes its root in their place."""
        if not key.get("made") or not s.hedges and s.keeps("fresh bytes"):
            return s.fresh()
        return hedged(s.net, {0: key["root"]} if s.hedges and s.keeps("own key") else key["pair"], key["i"], step, request, given)

    @step("name", "S", "no", "B", "bytes?")
    def admit(s, name, S, no, B, bytes=None):
        """The request, with (B0), (B5) and (B6)."""
        key = s.keys.get(name)
        s.must(key, (S, no) in key["values"], not BUILD[no]["centred"] or (name, no) in s.tables)
        e, run = key["values"][S, no], s.net.rng.bytes(16)
        tab = s.tables[name, no] if BUILD[no]["centred"] else key["pub"] | dict(file=None, sn=None)
        s.pools[run] = dict(key=key, e=e, row=e["row"], S=S, B=B, tab=tab, i=key["i"], run=run, seed=s.bytes(key, 1, (S, no, B, run), bytes), others=[j for j in S if j != key["i"]])
        return run

    def leaves(s, r, pool, coins):
        n, K = s.net, r["row"]["K"]
        r.update(pool=pool, coins=coins, g=[n.alg.latent(r["seed"], k) for k in range(len(coins))], blocks={b: dict(at="fresh") for b in range(r["B"])}, secret=flow(32, r["seed"], "toss"))
        r["tree"] = [n.hash("leaf", pool, r["i"], k, g, r["e"]["kappa"], coins[k], flow(32, r["seed"], "salt", k)) for k, g in enumerate(r["g"])]
        return n.hash("root", r["tree"])

    def block(s, run, b, given):
        r = s.pools.get(run)
        s.must(r and b in r["blocks"])
        return r, r["blocks"][b], r["key"]["forms"] if s.forms("forms") or given is None else given

    def leaf(s, r, j, b, k, cells): return s.net.hash("cells", *((r["pool"], j, b, k) if s.forms("leaf name") else ()), cells)

    @step("run", "b", "bytes?")
    def commit(s, run, b, bytes=None):
        r, x, _ = s.block(run, b, None)
        s.must(x["at"] == "fresh")
        a, row = s.net.alg, r["row"]
        seed = s.bytes(r["key"], 3, (r["pool"], b), bytes)
        draws = [a.nonce(seed, k, r["g"][b * row["K"] + k], r["e"], r["key"]["pub"]["rho"]) for k in range(row["K"])]
        x.update(at="committed", pad=flow(32, seed, "pad"), y=[y for y, _ in draws])
        x["cm"] = s.net.hash("pad", r["pool"], r["i"], b, x["pad"])
        cells = [(w + a.pad(row, r["pool"], r["i"], b, x["pad"], k)) % 2 ** row["bits"] for k, (_, w) in enumerate(draws)]
        x["root"] = tree(s.net, [s.leaf(r, r["i"], b, k, w) for k, w in enumerate(cells)], depth(row))[-1][0]
        return x["cm"], cells

    @step("run", "b", "msg", "cms", "sums?", "roots?", "forms?")
    def reveal(s, run, b, msg, cms, sums=None, roots=None, forms=None):
        r, x, f = s.block(run, b, forms)
        n, key, sent = s.net, r["key"], "sent" in f
        fit = [y for y in s.approvals if (y[0], *y[2:]) == (key["g"], r["S"], msg)]
        s.must(fit, x["at"] == "committed", tuple(cms) == r["S"], cms[r["i"]] == x["cm"], (roots is None, sums is None) == (not sent, sent))
        s.need(approval_name=any(y[1] == key["name"] for y in fit))
        s.must(tuple(roots) == r["S"] if sent else len(sums) == r["row"]["K"])
        s.need(own_root=not sent or roots[r["i"]] == x["root"])
        mu = ml.message_hash(key["pub"]["pk"], b"", msg)
        x.update(at="bound", msg=msg, mu=mu, cms=cms, sums=sums, roots=roots, content=H("content", sent, r["pool"], r["toss"], b, r["S"], mu, cms, sums, roots if s.forms("roots in content") else 0))
        for k in range(r["row"]["K"] * (not s.corrupt)):      # the game reads cells and seeds from the log at the binding
            parts, seeds = [under(n, roots[j], k, depth(r["row"])) for j in r["S"]] if sent else [sums[k]], {j: n.log.get(c, [None])[-1] for j, c in cms.items()}
            known = not any(y is None for y in [*parts, *seeds.values()])
            n.bound[r["pool"], b, r["i"], k] = known and n.alg.steer(r["tab"], mu, s.opened_sum(r, b, k, parts, seeds), r["row"])
        return x["pad"]

    def opened_sum(s, r, b, k, parts, seeds): return (sum(parts) - sum(s.net.alg.pad(r["row"], r["pool"], j, b, y, k) for j, y in seeds.items())) % 2 ** r["row"]["bits"]

    @step("run", "b", "seeds?", "cts?", "cs?", "forms?")
    def score(s, run, b, seeds=None, cts=None, cs=None, forms=None):
        r, x, f = s.block(run, b, forms)
        a, row = s.net.alg, r["row"]
        s.must(x["at"] in ("bound", "scored"))
        s.need(one_score=x["at"] == "bound")
        if "sent" in f:
            s.must(seeds is None, cts and len(cts) == row["K"] and all(len(y) == 48 for y in cts))
            pick = [dict(ct=y, c=a.ball(y) if s.forms("expand") or cs is None else cs[k]) for k, y in enumerate(cts)]
            pick = [y if admissible(y["c"]) or not s.keeps("admissible") else None for y in pick]
        else:
            s.must(cts is None, x["sums"] is not None, tuple(seeds) == r["S"], *(H("pad", r["pool"], j, b, y) == x["cms"][j] for j, y in seeds.items()))
            pick = [a.steer(r["tab"], x["mu"], s.opened_sum(r, b, k, [w], seeds), row) for k, w in enumerate(x["sums"])]
            pick = [y and dict(ct=y["ct"], c=a.ball(y["ct"])) for y in pick]
        theta = [y and a.score(r["g"][b * row["K"] + k], y["c"], r["e"]["kappa"], row) for k, y in enumerate(pick)]
        if any(y and t is None for y, t in zip(pick, theta)):
            raise Refused("kappa c")
        s.corrupt or s.net.scores.append((r["pool"], b, r["i"], theta))
        x.update(at="scored", pick=pick, theta=theta, o=[(r["coins"][b * row["K"] + k][0] + t) % P if y else 0 for k, (y, t) in enumerate(zip(pick, theta))])
        return x["o"]

    def claim(s, r, x, j, o, link, leaf): return H("claim", j, x["content"], x["a"], x["pick"][x["k"]]["c"], r["toss"], o, link, leaf, r["row"])
    def seen(s, r, x): return H("pick-view", x["content"], x["pick"][x["k"]]["ct"]) if r["row"]["centred"] else x["content"]

    @step("run", "b", "k", "scores", "seeds?", "cells?", "paths?", "roots?", "places?", "forms?")
    def prove(s, run, b, k, scores, seeds=None, cells=None, paths=None, roots=None, places=None, forms=None):
        r, x, f = s.block(run, b, forms)
        n, i, S, row = s.net, r["i"], r["S"], r["row"]
        s.must(x["at"] == "scored", 0 <= k < row["K"], all(0 <= o < P for o in scores.values()))
        x.update(at="used", k=k, a=b * row["K"] + k)
        s.must(x["pick"][k])
        if "sent" in f:
            s.must(seeds and cells and paths and set(S) <= set(seeds) and set(S) <= set(cells) and set(S) <= set(paths), *(len(w) == n.alg.n2 and 0 <= w.min() and w.max() < 2 ** row["bits"] for w in cells.values()))
            s.need(one_each=tuple(seeds) == tuple(cells) == tuple(paths) == S)
            roots = x["roots"] if s.keeps("kept roots") or roots is None else roots
            for j in S:
                place = k if s.keeps("places") or places is None else places[j]
                s.on(j, "no name at prove", seeds=H("pad", r["pool"], j, b, seeds[j]) == x["cms"][j], depth=len(paths[j]) == depth(row), paths=climb(s.leaf(r, j, b, k, cells[j]), place, paths[j]) == roots[j])
            pick = n.alg.steer(r["tab"], x["mu"], s.opened_sum(r, b, k, cells.values(), seeds), row)
            s.need(pick=pick and pick["ct"] == x["pick"][k]["ct"])
        s.need(score_count=set(scores) | {i} == set(S), own_score=scores.get(i, x["o"][k]) == x["o"][k])
        scores = {i: x["o"][k]} | scores
        s.must(inside(row, sum(scores.values())))
        coin, o = r["coins"][x["a"]], scores[i] if s.corrupt else x["o"][k]
        link = [(m + l * coin[0]) % P for m, l in zip(coin[1:], r["lam"])]
        token = n.rng.bytes(32)
        if o == x["o"][k] or r["key"]["level"] not in LEVELS:      # the ideal argument, which proves any score at a weak set of parameters
            n.proved[token] = (s.claim(r, x, i, o, link, r["tree"][x["a"]]), r["key"]["level"])
        x.update(at="proved", asked=scores, pair=(x["o"][k], link))
        out = dict(view=(s.seen(r, x), k, o), link=link, tree=r["tree"], token=token)
        n.sent.add(H(s.name, out))      # the channel binds the sender of a reply, as a name asks (section 11 of specs/glaze.md)
        return out

    @step("run", "b", "replies", "pairs?", "f?", "order?", "forms?")
    def answer(s, run, b, replies, pairs=None, f=None, order=None, forms=None):
        r, x, form = s.block(run, b, forms)
        n, i, S, row, key = s.net, r["i"], r["S"], r["row"], r["key"]
        s.must(x["at"] == "proved")
        x["at"] = "used"
        s.must(*(H((s.name[0], j), y) in n.sent for j, y in replies.items()))
        opens = lambda j, y: H("root", y["tree"]) == r["list"][j]
        holds = lambda j, y, o, link: n.proved.get(y["token"]) == (s.claim(r, x, j, o, link, y["tree"][x["a"]]), key["level"])
        total = lambda links: [sum(y[t] for y in links) % P for t in range(LINK)] == r["links"][x["a"]]
        if "few" in form:
            s.must(pairs and i in pairs, all(len(y) == LINK and all(0 <= v < P for v in (o, *y)) for o, y in pairs.values()))
            s.need(pairs=tuple(pairs) == S, own_pair=H(pairs[i]) == H(x["pair"]), link_sum=total([y for _, y in pairs.values()]), window=inside(row, sum(o for o, _ in pairs.values())))
            f, order = key["T"] - 1 if s.keeps("verifiers") or f is None else f, S if s.keeps("order") or order is None else order
            s.need(replies=set(replies) == {order[(order.index(i) - 1 - t) % len(order)] for t in range(f)})
            for j, y in replies.items():
                s.on(j, "no name at answer", leaves=opens(j, y), proofs=holds(j, y, *(pairs[j] if s.keeps("listed pair") else (x["asked"][j], y["link"]))))
            label = H("label", r["list"] if s.forms("label pool") else 0, x["content"], x["a"], pairs if s.forms("label list") else 0)
        else:
            s.must(pairs is None, list(replies) == r["others"], *(H(y["view"]) == H((s.seen(r, x), x["k"], x["asked"][j])) for j, y in replies.items()))
            for j, y in replies.items():
                s.corrupt or opens(j, y) and holds(j, y, x["asked"][j], y["link"]) or n.named.append((s.name, j)) or s.must(False)      # (V14) and (V15) name j
            s.must(total([y["link"] for y in replies.values()] + [x["pair"][1]]))
            label = H("label", x["content"], x["a"])
        ring = P1 if "short" in form else Q
        z = n.alg.respond(x["y"][x["k"]], x["pick"][x["k"]]["c"], r["e"]["share"], r["e"]["D"], ring, None if s.forms("one ring") else Q)
        out = (z + sum((1 if i < j else -1) * n.alg.mask(key["pair"][j], label, ring) for j in r["others"])) % ring
        s.corrupt or n.answers.append(dict(s=s, r=r, x=dict(x), b=b, label=label, ring=ring, z=z, out=out))
        return out


def stripped(net):
    """Honest answers less the masks that the cheaters know."""
    known = net.close()
    return [(a, a["out"] - sum((1 if i < j else -1) * net.alg.mask(pair[j], a["label"], a["ring"]) for j in a["r"]["others"] if pair[j] in known)) for a in net.answers for i, pair in [(a["r"]["i"], a["r"]["key"]["pair"])]]


def opened(net):
    """The sets of honest answers in one ring whose other masks cancel, each with the sum that shows."""
    by = {}
    for a, bare in stripped(net):
        by.setdefault((a["r"]["pool"], a["b"], a["ring"]), []).append((a, bare))
    return [([a for a, _ in G], mid(sum(y for _, y in G), ring)) for (_, _, ring), xs in by.items() for z in range(1, len(xs) + 1) for G in combinations(xs, z)
            if not (sum(y - a["z"] for a, y in G) % ring).any()]


def stray(net):
    """Why responses that opened are no release of the theorem."""
    out = []
    for G, _ in opened(net):
        r, x = G[0]["r"], G[0]["x"]
        S, row, c, total = r["S"], BUILD[r["row"]["no"]], x["pick"][x["k"]]["c"], net.true[r["pool"], x["a"]]
        for j in S:
            leaf = net.log[net.log[r["list"][j]][1][x["a"]]]
            total += net.alg.score(leaf[4], c, leaf[5], row) or 0
        tests = dict(part=sorted(a["r"]["i"] for a in G) == [j for j in S if j in net.good], window=inside(row, total), below=not below(row, total))
        for a in G:
            e, key, i, pick = a["r"]["e"], a["r"]["key"], a["r"]["i"], net.bound[r["pool"], a["b"], a["r"]["i"], a["x"]["k"]]
            share, D, rest = net.shares[key["g"], i, S]
            more = dict(row=e["row"] == row, checked=net.checked.get((key["g"], i, S, row["no"])) == digest(e), rest=(e["rest"] == rest).all() and e["D"] == D,
                        share=(a["z"] == net.alg.respond(a["x"]["y"][x["k"]], c, share, D, a["ring"])).all(), approval=(a["s"].name, key["name"], S, x["msg"]) in net.approved,
                        pick=pick and (ml.sample_in_ball(PS, pick["ct"]) == a["x"]["pick"][x["k"]]["c"]).all())
            tests |= {t: False for t, ok in more.items() if not ok}
        out += [t for t, ok in tests.items() if not ok]
    return out


class Group:
    """The places of a key and their coordinator, which sees each message and reads the state of corrupt parties only."""

    def __init__(K, net, T, N, C=()):
        K.net, K.T, K.N, K.C, net.count = net, T, N, sorted(C), net.count + 1
        K.p = {j: Signer(net, (net.count, j), j in C) for j in range(1, N + 1)}
        net.good = set(K.p) - set(C)

    def ask(K, who, name, each):
        out = {j: K.net.show(getattr(K.p[j], name)(**each(j))) for j in who}
        if any(x is None for x in out.values()):
            raise Stop(name)
        return out

    def deal(K, rows, forms=(), kept="whole", dealer=None, made=False, sets=(), **more):
        K.dealer = dealer or Dealer(K.net, "dealer")
        K.desc = dict(T=K.T, N=K.N, rows=rows, sets=sets, level=192, kept=kept) | ({} if made else dict(forms=forms))
        out = K.dealer.deal(desc=K.desc, **dict(keep="centred" if made else None) | more)      # a description with no field for forms stands for a key from five rounds
        if out is None:
            raise Stop("deal")
        K.name, K.forms, K.pub, K.u0 = ("deal", K.net.count), forms, K.net.alg.public(out[1]["rho"], out[1]["t"]), K.dealer.u0
        K.ask(K.p, "take", lambda j: dict(name=K.name, key=out[j]))
        return K.installed()

    def generate(K, rows, **more):
        K.desc = dict(suite=SUITE, T=K.T, N=K.N, keys=[p.vk for p in K.p.values()], rows=rows, sets=(), level=192) | more
        part = lambda out, name="entry": [x[name] for x in out.values()]
        out = K.ask(K.p, "first", lambda j: dict(desc=K.desc))
        out = K.ask(K.p, "second", lambda j: dict(entries=part(out)))
        out = K.ask(K.p, "third", lambda j: dict(entries=part(out), sigs=part(out, "sig")))
        out = K.ask(K.p, "fourth", lambda j: dict(entries=part(out), private={l: x["private"][j] for l, x in out.items() if l < j}))
        out = K.ask(K.p, "certify", lambda j: dict(entries=part(out)))
        K.data = dict(desc=K.desc, view=out[1]["view"], public=out[1]["public"], certs=part(out, "cert"))
        pid, K.name, K.pub = Base(K.net, "anyone", True).checked(K.data)
        K.forms, K.trusted, K.u0 = (), (pid, K.name), np.zeros(2816, np.int64)      # the word of the group on its channel
        return K

    def recover(K, each=lambda j: {}):
        K.ask(K.p, "recover", lambda j: dict(data=K.data | dict(desc=K.desc | each(j))))
        return K.installed()

    def installed(K):
        rho = K.pub["rho"]
        K.file = (REFERENCE / "glaze-centred-reduced.bin").read_bytes() if K.net.alg.full else next(x for x in iter(lambda: K.net.rng.bytes(32), 0) if good(rho, x))
        K.sn = {r: K.ask(K.p, "install", lambda j: dict(name=K.name, file=K.file, no=r))[1] for r in K.desc["rows"] if BUILD[r]["centred"]}
        return K


class Pool:
    """One pool. hooks[step](L, requests) may change the requests, a dict for each receiver, before they leave."""

    def __init__(L, K, no, B=3, S=None, row=None, given=None, lie=0, **hooks):
        n, L.K, L.net, L.row, L.B, L.hooks, L.forms, L.given = K.net, K, K.net, row or BUILD[no], B, hooks, K.forms, {} if given is None else dict(bytes=given)
        L.S = tuple(S or range(1, L.row["size"] + 1))
        L.good, L.bad = [j for j in L.S if j not in K.C], [j for j in L.S if j in K.C]
        L.run = K.ask(L.S, "admit", lambda j: dict(name=K.name, S=L.S, no=no, B=B) | L.given)
        L.tab = K.pub | dict(file=K.file if L.row["centred"] else None, sn=K.sn.get(no))
        rs, L.id, count = {j: K.p[j].pools[L.run[j]] for j in L.S}, n.rng.bytes(32), B * L.row["K"]      # the ideal pool: true coins, one list, one toss and true links
        lead = np.minimum(n.rng.geometric(0.5, count) - 1, L.row["n"])
        E = np.where(lead == L.row["n"], L.row["level"] + WIDE // 2 + P // 2, lead * LN2) + n.rng.choice(COMB, count)
        n.true.update({(L.id, k): int(e) for k, e in enumerate(E)})
        num = n.rng.integers(0, P, (len(L.S), count, 1 + LINK))
        num[0, :, 0] = (num[0, :, 0] + E - num[:, :, 0].sum(0)) % P
        roots = {j: K.p[j].leaves(r, L.id, ((x + [lie * (j in L.bad[:1]), 0, 0]) % P).tolist()) for x, (j, r) in zip(num, rs.items())}      # a cheater may commit to a false share
        for r in rs.values():
            r["list"], r["toss"] = roots, H("toss", r["key"]["g"], r["tab"]["sn"], L.id, roots, [y["secret"] for y in rs.values()])
            r["lam"] = [int(v) % P for v in np.frombuffer(flow(8 * LINK, r["toss"]), np.uint64)]
            r["links"] = [[int(num[:, k, 1 + t].sum() + r["lam"][t] * E[k]) % P for t in range(LINK)] for k in range(count)]

    def mine(L, c): return L.K.p[c].pools[L.run[c]]

    def turn(L, name, each, who=None):
        ask = {j: dict(each(j), run=L.run[j], b=L.b) for j in who or L.S}
        L.hooks.get(name, lambda *a: 0)(L, ask)
        return L.K.ask(ask, name, lambda j: ask[j])

    def leaf(L, j, k, w): return Signer.leaf(L.K.p[j], dict(pool=L.id), j, L.b, k, w)      # public
    def opened(L, k, cells=None): return Signer.opened_sum(L.K.p[L.S[0]], dict(pool=L.id, row=L.row), L.b, k, (cells or {j: w[k] for j, w in L.cells.items()}).values(), L.seeds)
    def steer(L, x): return L.net.alg.steer(L.tab, L.mu, x, L.row)

    def bind(L, b, msg):
        L.b, L.mu = b, ml.message_hash(L.K.pub["pk"], b"", msg)
        out = L.turn("commit", lambda j: L.given)
        L.cms, L.cells = {j: x[0] for j, x in out.items()}, {j: x[1] for j, x in out.items()}
        L.trees = {j: tree(L.net, [L.leaf(j, k, w) for k, w in enumerate(x)], depth(L.row)) for j, x in L.cells.items()}
        L.roots, L.sums = {j: x[-1][0] for j, x in L.trees.items()}, [sum(x) % 2 ** L.row["bits"] for x in zip(*L.cells.values())]
        L.seeds = L.turn("reveal", lambda j: dict(msg=msg, cms=dict(L.cms)) | (dict(roots=dict(L.roots)) if "sent" in L.forms else dict(sums=L.sums)))
        L.picks = [L.steer(L.opened(k)) for k in range(L.row["K"])]

    def score(L):
        L.o = L.turn("score", lambda j: dict(cts=[x["ct"] if x else bytes(48) for x in L.picks]) if "sent" in L.forms else dict(seeds=dict(L.seeds)))
        return [sum(x) % P for x in zip(*L.o.values())]

    def before(L, j, f=None, order=None):
        order = order or L.S
        return [order[(order.index(j) - 1 - t) % len(order)] for t in range(L.K.T - 1 if f is None else f)]

    def call(L, k):
        L.k = k
        more = lambda: dict(seeds=dict(L.seeds), cells={j: w[k] for j, w in L.cells.items()}, paths={j: path(x, k) for j, x in L.trees.items()}) if "sent" in L.forms else {}
        L.pr = L.turn("prove", lambda j: dict(k=k, scores={i: x[k] for i, x in L.o.items()}) | more())
        L.pairs = {j: (x["view"][2], x["link"]) for j, x in L.pr.items()}
        few = "few" in L.forms
        return L.turn("answer", lambda j: dict(replies={i: L.pr[i] for i in (L.before(j) if few else L.S) if i != j}) | (dict(pairs=dict(L.pairs)) if few else {}), L.hooks.get("only"))

    def sign(L, msg=b"m", want=True, ask=True):
        """Block after block, the first attempt whose scores lie inside the window, or below it if want is False."""
        [L.K.p[j].approve(L.K.name, L.S, msg) for j in L.S if ask or j in L.bad]
        for b in range(L.B):
            L.bind(b, msg)
            for k, v in enumerate(L.score()):
                if L.picks[k] and (inside if want else below)(L.row, v) and L.hooks.get("take", lambda *a: True)(L, k):
                    yield L.picks[k], L.call(k)
                    break

    def combine(L, pick, z, centred=("U", "u0")):
        """centred names the values that enter as centred integers. The others enter as residues modulo q."""
        ring, A, c = P1 if "short" in L.forms else Q, ml.expand_a(PS, L.tab["rho"]), ml.sample_in_ball(PS, pick["ct"])
        U, u0 = (x if name in centred else x % Q for name, x in (("U", pick["U"]), ("u0", L.K.u0[:1280])))
        return st.combine(PS, A, L.tab["t1"], pick["w1"], pick["ct"], c, mid(U + sum(z) - ml.times(c, u0), ring))
