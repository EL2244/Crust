"""Replies, rows, the check and the pass at a holder (Table D, rows D2 to D21), for large_engine_inputs.py."""
from _engine_inputs_rounds import *


@lru_cache(None)
def low(r, n):
    B, R = BIGS[r], RINGS[r]; nodes = B.up(np.array([R.at(m) for m in range(n)]))
    return B.inv(np.array([reduce(B.lm, [B.sub(nodes[t], nodes[m]) for m in range(n) if m != t]) for t in range(n)]))


@lru_cache(4096)
def basis(r, n, g):
    B, R = BIGS[r], RINGS[r]; nodes, z = B.up(np.array([R.at(m) for m in range(n)])), B.rnd((), "fold", r, g)
    return B.lm(np.array([reduce(B.lm, [B.sub(z, nodes[m]) for m in range(n) if m != t]) for t in range(n)]), low(r, n))


@lru_cache(None)
def nodes(r, n): R = RINGS[r]; xs = np.array([R.at(m) for m in range(2 * n - 1)]); return BIGS[r].up(R.lagrange(xs[:n], xs[1:]))


def weights(r, g, rows, values): B = BIGS[r]; return B.rnd((rows,), "rows", r, g), B.rnd((values,), "values", r, g)
DOMAIN = dict(drawn="sources", owned="sources", chosen="chosen wires", mixed="mixed rows", kept="kept wires", late="late inputs", back="roots")


class Node(Sender):
    @step("rid")
    def timeout(s, rid): s.mem["batches"].pop(rid, None)

    @step("rid", "at", "sum", "pub", "slices", "priv")
    def reply(s, rid, at, sum, pub, slices, priv):
        b = s.mem["batches"].get(rid)
        if b is None: raise Refused("held")
        try:
            if at == b["at"] - 1 and not s.keeps("one reply") and "before" in b: b = s.mem["batches"][rid] = b["before"]
            if at != b["at"]: raise Refused("one reply")
            if not s.keeps("one reply"): b["before"] = dict(copy.deepcopy({k: v for k, v in b.items() if k not in ("before", "pr")}), pr=b["pr"])
            return s.advance(b, b["pr"].phases[at], sum, pub, slices, priv)
        except Refused:
            s.timeout(rid=rid)
            raise

    def advance(s, b, ph, mac, pub, slices, priv):
        pr, rnd = b["pr"], 1 if ph == "deal" else ph; pf = pr.pf
        if ph in ("deal", 2, "echo"):
            use = {"deal": "join", 2: "echo 1", "echo": "echo 2"}[ph]
            s.need(**{"sum_of_" + use.replace(" ", "_"): lambda: s.summed(b, use, mac)})
        due = {x for x in pr.sliced(rnd) if (s.j not in pr.w[x]["turn"] or pr.w[x]["how"] == "back") and pr.w[x]["owner"] != s.j}
        if not all(x in b["draft"] and np.shape(v) == b["draft"][x].shape for x, v in slices.items()): raise Refused("form")
        mine = {x for x in slices if pr.w[x]["owner"] == s.j}
        s.need(own_slice=not mine, slices_in_their_round=set(slices) - mine == due and mine <= set(pr.sliced(rnd)), range_of_slices=all(good(v, v.shape, RINGS[pr.w[x]["ring"]].mod) for x, v in slices.items()))
        for x in pr.sliced(rnd):
            if pr.w[x]["owner"] != s.j: b["pt"][x] = b["draft"][x]
        for x, v in slices.items(): b["pt"][x] = (b["draft"][x] + v) % RINGS[pr.w[x]["ring"]].mod
        if ph == "deal" and (pub or priv) or not isinstance(rnd, int) and priv: raise Refused("form")
        if isinstance(ph, int): s.program(b, rnd, pub, priv)
        if ph == "notes": s.need(own_note=len(pub["notes"]) == pf.M and pub["notes"][s.j] == b["sent"])
        if ph in ("form", "last"):
            own, lists = b["sent"], ph == "last" and pf["end"] == "lists"
            seen = pub["pts"] if lists else {r: mm(pub["pts"][r].reshape(len(x), -1), pf.G(r).through(0, tuple(range((pf.D if ph == "form" else pf.f) + 1))), RINGS[r].mod).reshape(len(x), pf.M, -1) for r, x in own.items()}
            s.need(**{"own_point_in_the_lists" if lists else "own_point_at_" + ph: all((seen[r][:, s.j] == own[r]).all() for r in own), "MACs_at_" + ph: lambda: s.summed(b, ph, mac, lambda j: [seen[r][:, j] for r in own])})
        if ph == "last":
            if lists:
                g, B, (x, y, z) = pf.G("F"), BIGS["F"], seen["F"].reshape(3, 3, pf.M, 1)
                ok = g.fits(x, pf.D + pf.K - 1) and g.fits(y, pf.D) and g.fits(z, pf.f) and (B.sum(B.lm(g.slots(x).T, g.slots(y).T)) == g.slots(z)[:, 0]).all()
            else:
                ok = not any(BIGS[r].add(BIGS[r].pack(pf.G(r).slots(seen[r])[:, :RINGS[r].w]), b["view"]["blind"][r]).any() for r in seen)
            s.need(last_sum=ok)
            return s.passed(b)
        if ph != "blind" or s.on("last sum in the digest"): b["g"] = H("chain", b["at"], b["g"], pub)
        b["at"] += 1
        if not isinstance(rnd, int): b["view"][ph] = pub
        nxt = pr.phases[b["at"]]
        return s.send(b, nxt) if isinstance(nxt, int) else s.check(b, ph, nxt)

    def rows(s, b):
        """All rows, on the points that the party holds when the notes have come. A row is a list of terms (x, y, U) and a constant for each value."""
        pr, rows, wrows, view = b["pr"], {r: [] for r in RINGS}, [], b["view"]; pf = pr.pf
        def terms(r, ts, U0=None):
            R, out = pf.ring(r), []
            for c, x, y, U in ts:
                if U is None: U = U0 if c is None else np.einsum("sij,vsj->vsi", R.mat((coef(view, pr, c, r, pf.G(r).V) @ pf.G(r).inn % R.mod).reshape(pf.K, -1)), U0)
                else: U = U * coef(view, pr, c, r, len(U))[:, None, None]
                out.append((s.pt(b, x)[0] % R.mod, y if y is None else s.pt(b, y)[0] % R.mod, U % R.mod))
            return out
        const = lambda x, n, less=0: (coef(view, pr, x["const"], x["ring"], n, True) - less) % RINGS[x["ring"]].mod
        for pl in pr.places:
            r, x = pl["ring"], pl["name"]
            if pl["kind"] == "keep" and s.on("rows of kept places"):
                for i, z in enumerate(pl["new"]):
                    w = pr.w[z]; U = pf.dual(r, w["dom"], w["single"]); U = U[pl["pos"]] if pl["panel"] else U
                    U0 = None if pl["panel"] else (U.reshape(len(U), -1)[:, :aims(r, pl["aim"], pf.shape)[i][0].shape[1]] @ aims(r, pl["aim"], pf.shape)[i][0].T).reshape(len(U), pf.K, -1)
                    rows[r].append((terms(r, pl["terms"], U0) + [(b["pt"][z][0], None, -U % RINGS[r].mod)], const(pl, len(U))))
            if pl["kind"] == "open" and pl["to"] == "all" and s.on("rows of open places"): rows[r].append((terms(r, pl["terms"], pr.U(r)), const(pl, len(view[x]), view[x])))
            if pl["kind"] == "lift":
                U, k, rho, zero = pr.U("R"), 1 << N4 - pl["m"], b["pt"]["rho", x][0], np.zeros(8, np.int64)
                if pl["terms"] and s.on("row of the bits"): rows["E"].append((terms("E", pl["terms"], pr.U("E")) + [(s.pt(b, x)[0], None, pr.U("E"))], zero))
                if pl["public"]:
                    if s.on("row of a square"): rows["R"].append(([(rho, rho, k * U % 16), (rho, None, k * U % 16)], -k * view["sq", x] % 16))
                    continue
                r1, io = b["pt"]["root", x][0], b["pt"]["iota", x][0]
                if not pl["terms"] and s.on("parity of a root"): rows["E"].append(([(r1 % 2, None, pr.U("E"))], zero))
                if s.on("row of the root"): rows["R"].append(([(r1, r1, k * U % 16), (r1, None, k * U % 16), (rho, rho, -k * U % 16), (rho, None, -k * U % 16)], zero))
                if s.on("row of iota"): rows["R"].append(([(io, None, k * U % 16), (io, r1, 2 * k * U % 16)], zero + k))
        for cl in pr.claims:
            if cl["more"] or s.on("rows of claims"): rows[cl["ring"]].append((terms(cl["ring"], cl["terms"]), const(cl, len(cl["terms"][0][3]))))
        for x, w in pr.w.items():
            U = pf.off(w["ring"], w["dom"], w["single"])
            if x in pr.sliced(w["rnd"]) and len(U) and s.on("domain of the blind" if x[0] == "beta" else "domain of " + DOMAIN[w["how"]]): rows[w["ring"]] += [([(y, None, U)], np.zeros(len(U), np.int64)) for y in b["pt"][x]]
        if pr.ties:
            t = SUMS[2]; c = np.array([sum(view["e", p][u] for p in pr.dealers) % Q for u in range(t)])
            row = [(b["pt"]["nu", p][u // 2], None, I(t * 2)[u * 2 + u % 2].reshape(t, 2, 1)) for p in pr.dealers for u in range(t)]
            for n, tie in enumerate(pr.ties):
                l = lam(b["rid"], view["coin", 0], n); c = (c - mm(l, coef(view, pr, tie["const"], "F", 8)[:, None], Q)[:, 0]) % Q
                row += [(s.pt(b, x)[0], None, (-l[:, lane::4] * coef(view, pr, cf, "F", 2) % Q)[..., None]) for lane, side in tie["side"].items() for cf, x in side]
            if s.on("row of the ties"): rows["F"].append((row, c))
            one = "one coin" in pr.opt
            wrows += [([], [(KK.one, KK.pack(b["pt"]["coin", i * (not one)]), i * one)], [], view["coin", i]) for i in range(2) if s.on("rows of coins")]
        for p, d in pr.dealers.items():
            cf, where, top = leaves(pr, b["rid"], view, p); key = H("walk", b["link"], p, top, cf, view["tree", p])
            if key not in MEMO: out = walk(d, top, b["link"], p, lambda at, *_: view["tree", p][at]); MEMO[key] = out + (KK.lm(eq(out[3])[:len(cf)], cf),)
            steps, c, cc, _, cw = MEMO[key]; pts = KK.pack(b["pt"]["tree", p].reshape(-1, 9, 8))
            wrows += [([(pts[x[0]], pts[y[0]], x[1])], [(a, pts[w], sl) for a, w, sl in ts], [], k) for (x, y), ts, k in steps]
            th = np.array([E.OUT[:, v % 4] @ E.dual % 2 for v in range(4)])
            tr = [(cw[at], E.mul(np.array([b["pt"][where[i][0]][where[i][1]] for i in at]), th[[where[i][2] % 4 for i in at]]), sl) for sl in range(2) for at in [[i for i, x in enumerate(where) if x[2] // 4 == sl]]]
            wrows.append(([], [(a, pts[w], sl) for a, w, sl in c], tr, KK.add(cc, KK.one)))
        return rows, wrows

    def check(s, b, done, nxt):
        """Section 3, on the points of one party. Arrays keep an axis of length one for the party."""
        pr, j, st, out = b["pr"], s.j, b["st"], {}; pf = pr.pf; K, lists = pf.K, pf["end"] == "lists"
        if nxt == "notes":
            b["sent"] = s.fresh() if s.on("fresh notes") else H("note", b["rid"], j)
            return dict(note=b["sent"])
        wide = lambda r, x: BIGS[r].pack(x.reshape(RINGS[r].e, RINGS[r].w, 1, RINGS[r].w).transpose(2, 3, 0, 1))
        if done == "notes":
            rows, wrows = s.rows(b); b["rows"] = rows
            for r in pr.rings:
                R, B, L = RINGS[r], BIGS[r], pf.G(r).L[:, [j]]
                a, a2 = b["weights", r] = weights(r, b["g"], len(rows[r]), max([len(U) for ts, _ in rows[r] for _, _, U in ts] + [1]))
                size = int(np.prod(pr.levels[r])); X, Y, Z, parts, at, groups = B.zero(size, 1, R.w), B.zero(size, 1, R.w), B.zero(), [], 3, {}
                Y[0], Y[2] = B.right(R.one[None]), wide(r, b["pt"]["y0", r]) * s.on("y0")
                parts.append(([1], np.array([B.left(B.one)] * K), wide(r, b["pt"]["x0", r])[None] * s.on("x0")))
                for i, (ts, c) in enumerate(rows[r]):
                    for x, y, U in ts: groups.setdefault((U.shape, U.tobytes(), y is None), []).append((i, x[None], y, U))
                    if c.any(): Z = B.sub(Z, B.lm(a[i], B.sum(B.tens(c[:, None] % R.mod, a2[:len(c)])[:, 0])))
                for ts in groups.values():
                    U = ts[0][3]; th, pts = B.sum(B.tens(U @ R.dual % R.mod, a2[:len(U), None])), B.tens(np.array([t[1] for t in ts]), a[[t[0] for t in ts]][:, None])
                    if ts[0][2] is None:
                        parts.append(([0], th, B.sum(pts)[None]))
                    else:
                        ids = list(range(at, at + len(ts))); at += len(ts); parts.append((ids, th, pts)); Y[ids] = B.right(np.array([t[2][None] for t in ts]))
                slot, lin = lambda sl, v: np.array([v if t == sl else 0 * v for t in range(K)]), [B.zero() for _ in range(K)]
                for i, (pairs, ts, traces, c) in enumerate(wrows if r == "E" else ()):
                    om = B.rnd((), "whole", i, b["g"]); Z = B.sub(Z, B.lm(om, c))
                    for A, A2, sl in pairs: parts.append(([at], slot(sl, B.lw(om, B.eps)), B.left(A[None])[None])); Y[at] = B.wm(B.eps, B.left(A2[None])); at += 1
                    for sl in range(K):
                        here = [t for t in ts if t[2] == sl]
                        if here: lin[sl] = B.add(lin[sl], B.lm(om, B.sum(B.lm(np.array([t[0] for t in here]), np.array([t[1] for t in here])))))
                    for cf, x, sl in traces: parts.append(([0], slot(sl, B.left(om)), B.sum(B.tens(x[:, None], cf[:, None]))[None]))
                parts += [([0], slot(sl, B.eps), B.left(lin[sl][None])[None]) for sl in range(K) if r == "E" and wrows]
                for ids, th, pts in parts: X[ids] = B.add(X[ids], B.wm(pts, B.sum(B.sw(L, th[:, None]))[None]))
                st[r] = dict(X=X, Y=Y, Z=B.sl(L[0], Z), c=np.tile(B.one, (size, 1)), parts=parts, at=np.arange(size), lead=B.one)
        for r in pr.rings:
            R, B, L, a, bs = RINGS[r], BIGS[r], pf.G(r).L[:, [j]], st[r], pr.levels[r]
            if done[0] == "level" and done[1] < len(bs):
                n = bs[done[1]]; small, large = basis(r, n, b["g"]), basis(r, 2 * n - 1, b["g"])
                fold = lambda V: B.sum(B.lm(small[:, None, None, None], V.reshape((n, -1) + V.shape[1:])))
                kept = B.add(a["keep"], B.sl(L[0][None], b["view"][done][r][:, None])); kept = np.r_[[B.sub(a["Z"], B.sum(kept[:n - 1]))], kept]
                m = len(a["X"]) // n
                a.update(X=fold(a["X"]), Y=fold(a["Y"]), Z=B.sum(B.lm(large[:, None], kept)), c=B.lm(a["c"], small[a["at"] // m]), at=a["at"] % m, lead=B.lm(a["lead"], large[0]))
            if nxt[0] == "level" and nxt[1] < len(bs):
                k = 1 if lists else K; n, first = bs[nxt[1]], sum(-(-(2 * x - 2) // k) for x in bs[:nxt[1]])
                lag, cut = nodes(r, n), lambda V: V.reshape((n, -1) + V.shape[1:])
                ext = lambda V, m: cut(V)[m + 1] if m + 1 < n else B.sum(B.lm(lag[m][:, None, None, None], cut(V)))
                masks = B.pack(b["pt"]["masks", r].reshape(-1, 1, R.e, R.w))
                a["keep"] = np.array([B.sl(L[m % k], masks[first + m // k]) for m in range(2 * n - 2)])
                term = np.array([B.sum(B.txy(ext(a["X"], m), ext(a["Y"], m))) for m in range(2 * n - 2)])
                out[r] = B.add(B.sub(term, a["keep"])[:, 0], B.pack(s.pads(b, r, (2 * n - 2, R.e, R.w), "level")))
            if nxt == "form":
                xs = []
                for x, w in pr.w.items():
                    if w["ring"] == r and x in pr.sliced(w["rnd"]) and x != ("by", r) and (w.get("link") or s.on("form of " + DOMAIN[w["how"]])):
                        up = b["pt"][x]
                        for _ in range(K - 1): up = up @ R.mat(pf.G(r).p[j]) % R.mod
                        xs += [b["pt"][x]] + [up] * (w["single"] and s.on("raised entries"))
                xs = np.concatenate(xs)
                y = B.bits(B.add(B.pack(b["pt"]["by", r]), B.sum(B.lm(B.up(xs), B.rnd((len(xs),), "form", r, b["view"]["form coin"])))))
                at = pr.opt["cover", r]
                out[r] = y.astype(np.int64), (B.bits(a["Y"][0]).transpose(2, 3, 0, 1).reshape(-1, R.w) - b["pool"][at[:2]][at[2]:at[2] + R.e * R.w, 0]) % R.mod
            if nxt == "blind":
                W = B.neg(B.lw(a["Z"], B.eps))
                for ids, th, pts in a["parts"]: W = B.add(W, B.wm(B.sum(B.lm(a["c"][ids][:, None, None], pts)), B.sum(B.sw(L, B.wm(b["view"]["form"]["shown"][r], th)[:, None]))))
                beta = wide(r, b["pt"]["beta", r]) if s.on("the blind") else B.right(R.one[None])
                out[r] = B.add(B.sub(B.txy(beta, W), B.sl(L[0], B.pack(b["pt"]["mu", r])[None]))[0], B.pack(s.pads(b, r, (R.e, R.w), "blind")))
            if nxt == "last" and lists:      # the end of the packed file, on residues and two slots, where a low wire has the degree f
                g = pf.G(r); hat = B.lm(B.up(R.mul(g.p[j] - g.a[0], g.p[j] - g.a[1])), B.pack(b["pt"]["mu", r]))
                for ids, th, pts in a["parts"]: hat = B.add(hat, B.lm(B.sum(B.lm(a["c"][ids][:, None, None], pts))[0, 0], B.sum(B.sw(np.array([pf.In(r, I(K)[t])[0, j] for t in range(K)]), th))[0]))
                out[r] = np.r_[hat, a["Y"][0, 0, 0], B.lm(a["Z"][0], B.inv(B.up(L[0, 0])))][:, None]
        if nxt == "echo":
            b["view"]["form coin"] = b["g"]
            return dict(macs=s.macs(b, "echo 2"))
        if nxt in ("form", "last"):
            b["sent"] = {r: out[r][0] if nxt == "form" else out[r] if lists else b["pt"]["mu", r] for r in pr.rings}
            return dict(macs=s.macs(b, nxt, list(b["sent"].values())), pts=b["sent"], open={r: x[1] for r, x in out.items() if nxt == "form"})
        return dict(terms=out)

    def passed(s, b):
        pr = b["pr"]
        mark = s.keeps("mark at a pass") and (any(w["how"] == "lasting" for w in pr.w.values()) or any(s.mem["wires"][x]["mark"] for x in b["body"]["wires"].values()))
        for x, o in pr.outs.items():
            w = pr.w[x]
            s.mem["wires"][b["g"], x] = dict(ring=w["ring"], dom=w["dom"], single=w["single"], pt=s.pt(b, x), kid=b["kid"], own=b["own"].get(x), all=set(o["addresses"].values()), mark=mark, owner=o["owner"])
            for a, v in o["addresses"].items(): s.mem["addr"][b["rid"], a] = dict(key=(b["g"], x), pos=v, free=True)
        s.mem["kept"] = dict(view=b["view"], priv=b["priv"], own=b["own"]); del s.mem["batches"][b["rid"]]
        return dict(passed=b["g"])
