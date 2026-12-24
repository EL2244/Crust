"""Table C for serac_variants_inputs.py: the steps of a signer after the message, in both kinds."""
from _serac_seeds_batch import *

WIRES = "2qP2"
def forms(p, c, D, pool, kit, non):
    """lambda times Delta_1 and lambda' times Delta', on shares or on sums of deposits."""
    return [(p.number(c, non["u"], pool["Gam"], kit["r"]) - mp(D, pool["one"])) % P, pool["one2"] ^ xsum(kit["cell"][p.cells(D)])]
wrap = lambda use, vw, i, n, *keys: raw("2", (n, 52), H(use, vw, i, keys))
lock = lambda use, vw, i, *keys: raw("q", (1280,), H(use, vw, i, keys))
def chi(net, vw, told=None): return told if told and not on(net, "weights from the view") else (raw("2", (24, 52), H("chi", vw)), raw("q", (140, 11), H("chi'", vw)))


class Holder(Batches):
    def approve(s, kid, S, ctx, msg): s.approved.add((kid, tuple(S), ctx, msg))
    def take_back(s, kid, S, ctx, msg):
        s.approved.discard((kid, tuple(S), ctx, msg))
        for al in [al for al, x in s.att.items() if (x["kid"], x["S"], x.get("M")) == (kid, tuple(S), formatted(ctx, msg))] if s.keeps("take back closes") else (): s.close(al)
    def at(s, al, *steps):
        x = held(s.att, al); r = s.keys[x["kid"]]; s.closing(al, order=x["step"] in steps); return x, r, s.profs[r["prof"]]
    def closing(s, al, **tests):
        try: s.need(**tests)
        except Refused: s.close(al); raise
    def phi(s, su, X, lab, without=None, zero=False):
        """The point of a source over all sets, or over all sets without one party. With zero set, its value, which that party knows."""
        return plus(X, [times(X, 1 if zero else weights(X, (0, *U), s.j)[0], F(k, X, SHAPE[X], *lab, U)) for U, k in su["seeds"].items() if without not in U])
    @step("al", "ctx", "msg", "M?", "run?")
    def top(s, al, ctx, msg, M=None, run=None):
        x = held(s.att, al); r = s.keys[x["kid"]]; p = s.profs[r["prof"]]; k, S = s.keeps("approval for this kid"), s.keeps("approval for this S")
        s.closing(al, ready=x["step"] == "ready", approved=any((a[0] == x["kid"] or not k) and (a[1] == x["S"] or not S) and a[2:] == (ctx, msg) for a in s.approved), short_context=len(ctx) < 256)
        if run and not s.keeps("run from the record"): x["run"] = run
        x["M"] = M if M and not on(s.net, "form M") else formatted(ctx, msg); x.update(step="top", d=H("d1", x["g"], al, x["M"] if on(s.net, "message in d") else 0)); out = {}
        for b in p.blocks:
            O = p.openers(x["S"], b[1])
            if s.j in O: W = x["W"][:, p.at(*b)]; out[b] = ((MUL[W, wt("2", O, s.j)] & 1) << np.arange(4)[:, None]).sum(0) ^ s.pad(x, O, "n", W.shape[1:], x["d"], "top", b)
        return out
    @step("al", "W", "mu?", "c?", "J?")
    def top_reply(s, al, W, mu=None, c=None, J=None):
        x, r, p = s.at(al, "top"); s.closing(al, forms=W.shape == (1536,) and 0 <= W.min() and W.max() < 16); w1 = (W + (x["J"] >> (p.r - 4))) % 16
        if J is not None and not s.keeps("J from the record"): x["told"] = J
        c = c if c is not None and not on(s.net, "form c") else sample_in_ball(challenge(mu if mu and not on(s.net, "form mu") else mu_of(r["rho"], r["t"], x["M"]), w1.reshape(6, 256)))
        s.closing(al, admitted_challenge=(star(c, c)[1:128] ** 2).sum() <= SC["GMAX"]); x.update(c=c, Ws=W, d=H("reply", x["d"], W if on(s.net, "W in d") else 0), step=0); x.setdefault("sums", np.zeros(1536, np.int64)); return True
    @step("al", "kit?")
    def stage(s, al, kit=None):
        x, r, p = s.at(al, 0, 1); st, S, out = x["step"] if x["step"] in (0, 1) else int(bool(kit)), x["S"], {}; mine = [(b, n) for b, n in zip(p.blocks, x["blocks"]) if b[0] == st]
        if (kit is None) != (st == 0): s.close(al); raise Refused("fields")
        s.closing(al, block_bound=all(s.mem[n]["st"] == ("bound", al) for _, n in mine))
        if kit:
            if kit not in s.mem or s.mem[kit]["kind"] != "kit": s.close(al); raise Refused("not held")
            y, non = s.mem[kit], s.mem[x["nonce"]]
            s.closing(al, kit_as_signer=y["signer"], kit_free=y["st"] == ("free",), kit_kid=y["kid"] == x["kid"], kit_setup=y["setup"] == x["setup"], kit_S=y["S"] == S)
            if p.kind == 1: s.closing(al, **(dict(kit_preparers=y["prep"] == non["prep"] == x["prep"]) if "3" in p.V else dict(pool_of_the_nonce=y["g"] == non["pool"])))
            y["st"] = ("spent",) if s.keeps("mark the kit") else y["st"]; x.update(kit=y, d=H("kit", x["d"], kit if on(s.net, "kit in d") else 0))
        for b, n in mine:
            s.mem[n]["st"] = ("spent",) if s.keeps("mark the block") else s.mem[n]["st"]; O = p.openers(S, b[1]); v = (s.mem[n]["xi"] - 16 * cmul(x["c"], r["pts"]["s2"])[p.at(*b)]) % Q; x.setdefault("low", {})[b] = v
            if s.j in O: out[b] = (wt("q", O, s.j) * v + s.pad(x, O, "q", v.shape, x["d"], "stage", b)) % Q
        if kit:
            x["T"] = p.number(x["c"], non["u"], r["pts"]["Gam"], y["r"]); out["D"] = (mp(wt("P", S, s.j), x["T"]) + s.pad(x, S, "P", (1,), x["d"], "mask")) % P
            if p.kind == 1:
                L, L2, ch = wt("q", S, s.j), wt("2", S, s.j), ntt(x["c"])
                x["tags"] = {v: ((L * ((z + ch @ r["pts"]["sig", v]) % Q) + s.pad(x, S, "q", (11,), x["d"], "tag", v)) % Q, MUL[z2, L2] ^ s.pad(x, S, "2", (52,), x["d"], "tag", v)) for v, (z, z2) in x["z"].items()}
                out["tags"] = {v: t for v, t in x["tags"].items() if v != s.j}
        x["step"] = ("sent", st); return out
    @step("al", "sums", "D?", "tags?")
    def stage_reply(s, al, sums, D=None, tags=None):
        x, r, p = s.at(al, ("sent", 0), ("sent", 1)); st = x["step"][1]; at = slice(768 * st, 768 * st + 768)
        s.closing(al, forms=sums.shape == (768,) and 0 <= sums.min() and sums.max() < Q and (D is None) == (st == 0) and 0 <= (D or 0) < P)
        s.closing(al, window=p.inside((sums + 16 * p.om * x.get("told", x["J"])[at] * s.keeps("form psi")) % Q)); x["sums"][at] = sums; x.update(d=H("reply", x["d"], sums if on(s.net, "sums in d") else 0, D if on(s.net, "D in d") else 0), D=D, step=1 if st == 0 else "release")
        if st and p.kind == 1:
            (K, K2), (a, b), own = r["pts"]["tag"], x["tau"], x["tags"][s.j]
            good = lambda: tags is not None and same((tags[0] + own[0] + a) % Q, inner(K, slots(x["sums"].reshape(6, 256)))) and same(tags[1] ^ own[1] ^ b, xsum(m52(K2, elems(bits4(x["Ws"])))))
            if s.keeps("a false tag closes") or s.corrupt or "tags" in s.net.drop: s.closing(al, tags=good)
            elif not good(): x["step"] = ("sent", 1); raise Refused("tags")
        return True
    @step("al", "keepers?", "setup?", "batch?", "weights?")
    def release(s, al, keepers=None, setup=None, batch=None, weights=None):
        x, r, p = s.at(al, "release"); n, S, net = s.mem[x["nonce"]], x["S"], s.net
        s.closing(al, nonce_bound=n["st"] == ("bound",) and al in n["set"])
        if s.keeps("mark the nonce"): n["st"] = ("spent",)
        for o in list(n["set"] - {al}) if s.keeps("close the set") else (): s.close(o)
        x["vw"] = vw = x["d"]; x["z"] = (x["y"] + wt("q", S, s.j) * cmul(x["c"], r["pts"]["s1"])) % Q; y = x["kit"]
        if p.kind == 1:
            pool = s.mem.get((y["g"], "pool")); s.closing(al, pool_held=pool is not None and pool["st"][0] != "dropped"); panel = p.panel(pool["S"], pool["prep"]); hs = [h for h in panel if h not in S]
            x["kp"] = s.part(pool, None, "kit", y, panel, hs, False); own = s.part(pool, batch if batch and not s.keeps("batch from the record") else n["g"], "non", n, panel, hs, False)
            f = forms(p, x["c"], x["D"], s.part(pool, None, "pool", pool, panel, hs, False), x["kp"], own); x["step"] = "answer"
            return [plus(X, [v, neg(X, times(X, wt(X, S, s.j), y["a" + X])), s.pad(x, S, X, SHAPE[X], vw, "open")]) for X, v in zip("P2", f)]
        K = keepers if keepers and not on(net, "form keepers") else S[:p.f + 1]; name = setup if setup and not on(net, "setup from the record") else x["setup"]; su = held(s.setups, name); c1, c2 = chi(net, vw, weights)
        low = np.concatenate([x["low"][b] for b in p.blocks]); w = [xsum(m52(c1, elems(x["W"] ^ bits4(x["Ws"])))), inner(c2, groups((low - x["sums"]) % Q)), (x["T"] - x["D"]) % P, xsum(y["cell"][p.cells(x["D"])]) ^ 1]
        lab = lambda i, t, use: ("release", x["kid"], vw if on(net, "view in Release") else 0, name if on(net, "setup in Release") else 0, use, t if on(net, "wire in Release") else 0, i); vals, keys = {}, []
        for i in K:
            for t, X in enumerate(WIRES):
                bl = s.phi(su, X, lab(i, t, "blind")); v = prod(X, bl, w[t]) if t < 2 else mp(bl, w[t]) if t == 2 else MUL[bl, w[t]]
                vals[i, t] = plus(X, [times(X, wt(X, S, s.j), plus(X, [s.phi(su, X, lab(i, t, "key"), i), v])), s.pad(x, S, X, SHAPE[X], vw, "release", i, t if on(net, "wire in Release") else 0)])
                if i == s.j: keys.append(s.phi(su, X, lab(i, t, "key"), i, True))
        last, z = np.array([vals.pop((i, 3)) for i in K]), x["z"] + s.pad(x, S, "q", (1280,), vw, "response")
        if keys: last, z = last ^ wrap("wrap", vw, s.j, len(K), *keys[:3]) * on(net, "wrap of Release"), z + lock("lock", vw, s.j, *keys[:4])
        if s.corrupt: s.kept = dict(keys=keys)
        s.close(al); return dict(first=vals, last=last, z=z % Q)
    @step("al", "e")
    def answer(s, al, e):
        x = held(s.att, al); r = s.keys[x["kid"]]; S, y, out = x["S"], x.get("kit"), []
        s.closing(al, Answer_after_Open=x["step"] == "answer", forms=all(v.shape == SHAPE[X] and 0 <= v.min() and v.max() < MOD.get(X, 32) for X, v in zip("P2", e)))
        if "kp" not in x:      # with no Open before, it forms what Open would have kept
            pool = held(s.mem, (held(x, "kit")["g"], "pool")); panel = s.profs[r["prof"]].panel(pool["S"], pool["prep"])
            x.update(vw=x["d"], z=(x["y"] + wt("q", S, s.j) * cmul(x["c"], r["pts"]["s1"])) % Q, kp=s.part(pool, None, "kit", y, panel, [h for h in panel if h not in S], False))
        vw = H("opened", x["vw"], *(e if on(s.net, "e in the view") else ())); xi = [F(r["own"], X, SHAPE[X], "key", vw) for X in "P2"]
        for X, v, k, fa in zip("P2", e, xi, (x["kp"]["fa"], x["kp"]["fa2"])):
            mine = np.array([k * (i == s.j) for i in S])
            out.append(plus(X, [times(X, wt(X, S, s.j), prod(X, y["f" + X], v)), fa, mine, np.array([s.pad(x, S, X, SHAPE[X], vw, "answer", i) for i in S])]))
        out[1] = out[1] ^ wrap("answer wrap", vw, s.j, len(S), xi[0]) * on(s.net, "wrap of Answer")
        z = (x["z"] + s.pad(x, S, "q", (1280,), vw, "answer mask") + lock("answer lock", vw, s.j, *xi)) % Q
        if s.corrupt: s.kept = dict(keys=xi)
        if s.keeps("Answer closes"): s.close(al)
        return dict(P=out[0], K=out[1], z=z, vw=vw)
