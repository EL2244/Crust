"""Parts of helped_adders_inputs.py: one batch at one helper, step by step. Folds and the tree are one ideal step, which ends in one real list."""
from _adders_batch import *


def theta(n, coin, t): return np.array([0, OFF[0], OFF[1], OFF[0] ^ OFF[1]], np.uint8)[raw(n, coin, "image", t) & 3]      # weights of the claim on the image
def big(f, v): return (int((f * v >> 24).sum()) << 24) + int((f * v & (1 << 24) - 1).sum())


def decode(p, get):
    """The numbers that the wires and witness elements of one dealer hold."""
    o, bits = {}, lambda x, n: unlane(OUT[x]).reshape(n, -1, 3)
    for s in (0, 1):
        low = planes(get("low%d" % s).astype(np.int64), 5).T.reshape(-1, 5 * p.low[s])[:, :3 * (23 - p.b[s])].reshape(-1, 23 - p.b[s], 3)
        o["F", s] = number(np.concatenate([low.swapaxes(0, 1), bits(get("top%d" % s), p.b[s])]))
        o["a", s], o["u", s], o["carry", s] = number(bits(get("a%d" % s), p.top[s])), number(bits(get("u%d" % s), p.top[s])), unlane(get("carry%d" % s))
        o["m", s] = np.tensordot(p.wt[s], bits5(get("m%d" % s), len(p.wt[s]), len(o["u", s]), 3), 1)
    o["nu"] = number(bits5(get("nub"), 23, NR))
    return o


class Run(Dealer):
    def __init__(s, node):
        Party.__init__(s, node.net, ("run", node.me), node.corrupt)
        s.node, s.rec, s.me, s.keys, s.lie = node, node.rec, node.me, node.rec["keys"], node.lie
        s.M, s.h, s.ring = s.rec["M"], s.rec["h"], s.net.ring
        s.peers, s.pt, s.own, s.given, s.passed, s.round, s.used, s.log = [j for j in range(s.M) if j != s.me], {}, {}, {}, False, 0, dict(xw=0, xq=0, xe=0), []
        s.Lq, s.Le = lag(at(range(s.M)))[s.me], lage(at(range(s.M)))[s.me]

    @step("task", "row?", "order?", "dithers?")
    def start(s, task, row=None, order=None, dithers=None):
        s.turn(0)
        n, who, don = task["n"], list(task["signers"]), task["donors"]
        s.form(set(task) == {"name", "n", "signers", "donors"} and n >= 1 and set(who) <= set(range(s.M)) and set(don) <= set(range(n)) and all(d in s.node.old for d in don.values()))
        s.need(new_task=task["name"] not in s.node.tasks, cap=n <= CAP, signer_list=len(who) >= s.h + 1 and rising(who), no_donors=s.rec["form"] == "reuse" or not don,
               donors_distinct=len(set(don.values())) == len(don), donor_free=all(s.node.old[d]["free"] for d in don.values()))
        s.node.tasks.add(task["name"])
        s.old = {a: s.node.old[d] if "donor moves" in s.net.drop else s.node.old.pop(d, s.old_of(don, d)) for a, d in don.items()}
        s.net.met.add("donor moves")
        s.w = globals()["row"](s.M, row if row and not forms(s, "row formed") else s.h, s.rec["form"], s.ring)
        s.p = Plan(s.w, s.M, s.h, n, who, don, order if not forms(s, "columns formed") else None, dithers if not forms(s, "dithers formed") else None)
        s.task, s.nonce = task, H("nonce", s.keys[s.me], s.me, s.fresh(), task["name"])
        return s.nonce

    def old_of(s, don, d):
        s.seen = getattr(s, "seen", {})
        return s.seen.setdefault(d, s.node.old.get(d))

    def shape(s, name, v):
        if name[0] != "u" or forms(s, "spare dither"):
            return v
        k = int(name[1])
        real = s.w.grid(np.ones((s.p.n, (s.ring.ny, s.ring.nw)[k]), np.int64), k)
        return IN[OUT[v].reshape(s.p.top[k], -1) & lanes(np.broadcast_to(real, s.p.dit[k].shape + (3,))[s.p.dit[k] == s.me])].ravel()

    @step("nonces")
    def names(s, nonces):
        s.turn(1)
        s.form(len(nonces) == s.M)
        s.need(own_nonce=nonces[s.me] == s.nonce)
        t = s.task
        s.rid = s.dg = H("batch", s.rec["kid"], t["name"], t["n"] if forms(s, "count in rid") else 0, t["signers"] if forms(s, "list in rid") else 0, t["donors"] if forms(s, "donors in rid") else 0, nonces)
        s.told = s.deal(s.p.first)
        return s.told

    @step("part")
    def dealt(s, part):
        s.turn(2)
        s.take(s.p.first, part)
        s.part = part
        s.x = {k: s.extract(k, k[1]) for k in s.used}
        p, o, places, new = s.p, decode(s.p, s.own.get), [], []
        bad = lambda F: (F % s.net.period == s.net.period - 1) & (F < (1 << 23) - 1)
        for k in (0, 1):
            for i in np.flatnonzero(bad(o["F", k]).any(1)):
                F = words(64, s.keys[s.me], s.rid if forms(s, "draw name") else 0, "F", k, int(i)) & (1 << 23) - 1
                o["F", k][i] = F = np.where(bad(o["F", k][i]), F[~bad(F)][:3], o["F", k][i])
                top, low = s.spare(s.own.get, k, i, len(places))
                places.append((k, int(i)))
                new.append((OUT[top] ^ lanes(planes(F >> 23 - p.b[k], p.b[k])), low ^ pack5(np.append(planes(F, 23 - p.b[k]), [0] * (5 * p.low[k] - 3 * (23 - p.b[k]))))))
        s.form(len(places) <= p.spare(s.me))
        mine = dict(places=places, new=new, nub=s.own["nub"] ^ pack5(planes(s.own["nu"], 23)))
        for k in (0, 1):
            F, mod = o["F", k], 1 << p.top[k]
            a = (-gamma(F) + s.lie.get("a", 0)) % mod
            m = words(o["u", k].size, s.keys[s.me], s.rid if forms(s, "draw name") else 0, "m", k).reshape(-1, 3) % (int(p.wt[k].sum()) + 1)
            wire = OUT[s.own["a%d" % k]] ^ lanes(planes(a, p.top[k])).ravel()
            mine |= {"a%d" % k: (wire if forms(s, "list bits") else IN[wire]) ^ np.uint8(s.lie.get("off", 0)), "carry%d" % k: s.own["carry%d" % k] ^ lanes((a + F % mod - (F >> 10) % mod) // mod & 1), "m%d" % k: s.own["m%d" % k] ^ pack5(pieces(m, p.wt[k]))}
        s.mine = mine
        return mine

    def spare(s, get, k, i, nth):
        p = s.p
        if not forms(s, "fresh mask"):
            return get("top%d" % k).reshape(p.b[k], -1)[:, i], get("low%d" % k).reshape(-1, p.low[k])[i]
        nth *= forms(s, "spare once")
        return get("sptop").reshape(-1, max(p.b))[nth, :p.b[k]], get("splow").reshape(-1, max(p.low))[nth, :p.low[k]]

    @step("lists")
    def inputs(s, lists):
        s.turn(3)
        p, names = s.p, [x + k for x in ("a", "carry", "m") for k in "01"] + ["nub"]
        s.form(len(lists) == s.M and all(set(x) == set(s.mine) and len(x["places"]) == len(x["new"]) and all(sized(x[y], s.pt[y, J].shape, 8 if y[0] == "a" and forms(s, "list bits") else 32) for y in names) for J, x in enumerate(lists)))
        s.form(all(k in (0, 1) and 0 <= i < (p.col[k] == J).sum() and sized(t, p.b[k], 8) and sized(l, p.low[k], 32) for J, x in enumerate(lists) for (k, i), (t, l) in zip(x["places"], x["new"])) and all(len(x["places"]) <= p.spare(J) for J, x in enumerate(lists)))
        s.need(places_rise=all(rising(x["places"]) for x in lists), own_inputs=plain(lists[s.me]) == plain(s.mine))
        s.absorb(lists if forms(s, "lists enter") else 0)
        s.dealt_values = {k: v.copy() for k, v in s.pt.items()}
        s.apply(s.own, lambda y: y, s.mine)
        [s.apply(s.pt, lambda y: (y, J), x) for J, x in enumerate(lists)]
        s.val, s.gen = decode(p, s.own.get), s.program()
        return s.send(next(s.gen))

    def apply(s, store, key, x):
        p, got = s.p, [[v.copy() for v in s.spare(lambda y: store[key(y)], k, i, nth)] for nth, (k, i) in enumerate(x["places"])]
        for (k, i), (t, l), (top, low) in zip(x["places"], x["new"], got):
            store[key("top%d" % k)].reshape(p.b[k], -1)[:, i], store[key("low%d" % k)].reshape(-1, p.low[k])[i] = top ^ IN[t], low ^ l
        for y in set(x) - {"places", "new"}:
            store[key(y)] = store[key(y)] ^ (IN[x[y]] if y[0] == "a" and forms(s, "list bits") else x[y])

    def spread(s, name, n, where):
        out = np.zeros((n,) + where.shape, np.uint8)
        for J in range(s.M):
            out[:, where == J] = s.pt[name, J].reshape(n, -1)
        return out

    def mine_at(s, v, where):
        out = np.zeros(where.shape + (3,), np.int64)
        out[where == s.me] = v
        return out

    def more(s, name, shape):
        n, i = int(np.prod(shape)), s.used[name]
        s.used[name] += n
        return s.x[name][i:i + n].reshape(shape)

    def program(s):
        w, p, r, rho = s.w, s.p, s.ring, s.rec["rho"]
        X = [np.concatenate([s.spread("top%d" % k, p.b[k], p.col[k]), s.spread("a%d" % k, p.top[k], p.col[k])]).swapaxes(0, 1) for k in (0, 1)]
        U = [s.spread("u%d" % k, p.top[k], p.dit[k]).swapaxes(0, 1) for k in (0, 1)]
        term = lambda k, n: (w.flat(np.tensordot(w.E, s.mine_at(gamma(s.val["F", k]), p.col[k]), 1))[:, :n] + s.lie.get("sum%d" % k, 0)) % Q
        (xi, s.xi2), rows, rows2 = yield from both(once(("sum", term(0, r.ny)), ("sum", term(1, r.nw))), chain(w, X[0], *w.carry), chain(w, X[1], (), [0] * w.k))
        s.xi, top = np.zeros((p.n, r.ny), np.int64), np.zeros((3, w.k, p.n, w.cols[0]), np.uint8)
        s.xi[p.new], top[:, :, p.new] = xi, rows[w.b:]
        for a, o in s.old.items():
            s.xi[a], top[:, :, a] = o["xi"], o["top"]
        s.top = top
        for u in U[0]:
            top = yield from add(top, u, 0)
        s.gbits, = yield [("out", top)]
        s.gwire, s.g = top, w.flat(number(unlane(s.gbits)))[:, :r.ny]
        s.m0, s.m2, s.void = s.net.joint(s.rid, s.me, s.h, p.n, w)
        own = lambda x, k, n: w.flat(s.mine_at(s.val[x, k], p.dit[k]).sum(0))[:, :n]
        s.piece = w.flat(s.mine_at(8 * s.val["m", 0] + s.val["u", 0], p.dit[0]).sum(0))[:, :r.ny]
        s.shared = (r.times(rho, (s.xi * I8 - s.m0) % Q) + s.m2 - s.xi2 * I16) % Q
        s.pub = (r.times(rho, (-2 * G * s.g - G + w.c0) % Q) - w.c2) % Q
        s.D, = yield [("open", ((s.shared + s.pub) * s.Lq + r.times(rho, (-own("u", 0, r.ny) * I8 - own("m", 0, r.ny)) % Q) + own("m", 1, r.nw) + own("u", 1, r.nw) * I16 + s.lie.get("D", 0)) % Q)]
        XD = (16 * s.D + 8 * G) % (16 * Q)
        s.xw = (s.xi2 + XD) % Q
        word = IN[lanes(planes((w.grid((XD << w.b2) // Q, 1) + w.add2[:, None, None, None]) % (1 << w.b2 + 4), w.b2 + 4))]
        top = (yield from add(rows2, word, 0))[w.b2:]
        s.top2 = top
        for u in U[1]:
            top = yield from add(top, u, 0)
        s.w1 = top

    def pad(s, kind, shape, i, rule):
        n, name = int(np.prod(shape)) if forms(s, "pad place") else 1, (s.rid if forms(s, "pad name") else 0, "pad", s.round, i)
        if kind == "q":
            return (sum((1 if s.me < j else -1) * vals(n, s.keys[j], name) for j in s.peers) + np.zeros(shape, np.int64).ravel()).reshape(shape) * forms(s, rule)
        return ((xsum(np.stack([raw(n, s.keys[j], name) for j in s.peers])) & (7 if kind == "b" else 31)) + np.zeros(shape, np.uint8).ravel()).reshape(shape) * np.uint8(forms(s, rule))

    def send(s, ops):
        s.ops, out = [], []
        for i, (kind, x, *y) in enumerate(ops):
            if kind == "and":
                m = s.more("xw", x.shape)
                out.append(OUT[MUL[s.Le][MUL[x, y[0]] ^ m]] ^ s.pad("b", x.shape, i, "and pad"))
            elif kind == "out":
                m = None
                out.append(OUT[MUL[s.Le][x]] ^ s.pad("b", x.shape, i, "and pad"))
            elif kind == "whole":
                m = s.more("xe" if forms(s, "whole mask") else "xw", x.shape)
                out.append(MUL[s.Le][x ^ m] ^ s.pad("e", x.shape, i, "binary tag pad"))
            else:
                m, tag = None if kind == "open" else s.more("xq", x.shape), s.at == 6
                if m is not None and m.size and not forms(s, "tag mask" if tag else "sum mask"):      # one mask for an attempt
                    m = np.broadcast_to(m[:, :1], m.shape)
                out.append((x - (0 if m is None else s.Lq * m) + s.pad("q", x.shape, i, "D pad" if m is None else "tag pad" if tag else "sum pad")) % Q)
            s.ops.append((kind, x, y, m))
        return s.lie["send"](s, out) if "send" in s.lie else out

    def recv(s, sums):
        s.form(len(sums) == len(s.ops) and all(sized(e, x.shape, dict(whole=32, sum=Q, open=Q).get(k, 8)) for e, (k, x, _, _) in zip(sums, s.ops)))
        s.absorb(sums if forms(s, "replies enter") else 0)
        s.round += 1
        out = [e if m is None else (e + m) % Q if k == "sum" else (IN[e] if k == "and" else e) ^ m for e, (k, _, _, m) in zip(sums, s.ops)]
        s.log += [(x.ravel(), y[0].ravel(), z.ravel()) for z, (k, x, y, _) in zip(out, s.ops) if k == "and"]
        return out

    @step("sums")
    def reply(s, sums):
        s.form(s.at == 4)
        try:
            return s.send(s.gen.send(s.recv(sums)))
        except StopIteration:
            s.at = 5
            deal = s.deal(s.p.second)
            return dict(macs={j: s.first(s.me, j, s.told[j], deal[j]) for j in s.peers}, deal=deal)

    def first(s, a, b, one, two): return s.mac(a, b, s.rid, "first", s.dg, (one, two) if forms(s, "told mac") else 0)

    @step("macs", "part")
    def echo1(s, macs, part):
        s.turn(5)
        s.form(sorted(part) == s.peers)
        s.need(echo_first=lambda: all(macs.get(j) == s.first(j, s.me, s.part[j], part[j]) for j in s.peers))
        s.take(s.p.second, part)
        s.cq, V = s.extract("cq", "q"), s.ring.slots(s.xi, s.xw)
        t1 = np.array([[(s.rec["K"][i] * v % Q).sum() % Q * s.Lq % Q for i in s.p.signers] for v in V])
        t2 = np.array([[kdot(s.rec["K2"][i], s.w1[:, :, a]) for i in s.p.signers] for a in range(s.p.n)])
        return dict(sums=s.send([("sum", t1), ("whole", t2)]), macs=s.macs("second"))

    @step("macs", "sums")
    def echo2(s, macs, sums):
        s.turn(6), s.hear(macs, "second")
        s.t1, s.t2 = s.recv(sums)
        s.mine = [s.cq[:1]]
        return s.mine

    def weights(s, n, use): return vals(n, s.coin, use if forms(s, "weight label") else 0)

    def zed(s, o, J):
        p = s.p
        return [sum(big(f[where == J], v) for f, where, v in ((s.f[t][0], p.col[0], gamma(o["F", 0])), (s.f[t][1], p.col[1], gamma(o["F", 1])), (s.f[t][2], p.dit[0], o["u", 0]), (s.f[t][3], p.dit[0], o["m", 0]), (s.f[t][4], p.dit[1], o["m", 1]), (s.f[t][5], p.dit[1], o["u", 1]))) for t in range(NR)]

    @step("lists")
    def coin1(s, lists):
        s.turn(7)
        got = s.lists(lists, "q", "coin")
        s.coin, w, p, r = H("coin", s.dg, 1, got), s.w, s.p, s.ring
        s.f, s.comb, s.r0 = [], [], []
        for t in range(NR):
            a = s.weights(p.n, ("attempt", t))[:, None]
            r0, r1, rD = (a * s.weights(n, (x, t)) % Q * forms(s, "link " + x) for x, n in (("xi", r.ny), ("xi2", r.nw), ("D", r.nw)))
            s.r0.append(int(r0.sum()))
            back, wide = r.adjoint(s.rec["rho"], rD), lambda v, k: np.broadcast_to(w.grid(v % Q, k), p.dit[k].shape + (3,))
            s.f.append([np.tensordot(w.E.T, w.grid(r0[p.new], 0), 1) % Q, np.tensordot(w.E.T, w.grid(r1, 1), 1) % Q, wide(-back * I8, 0), wide(-back, 0), wide(rD, 1), wide(rD * I16, 1)])
            s.comb.append(int((r0[p.new] * s.xi[p.new] % Q).sum() + (r1 * s.xi2 % Q).sum() + (rD * ((s.D - s.pub - s.shared) % Q) % Q).sum()) % Q)
        Z, nu = s.zed(s.val, s.me), [int(x) for x in s.own["nu"]]
        e = [(z - v) % Q for z, v in zip(Z, nu)]
        k = [(z - x - v) // Q + 1 for z, x, v in zip(Z, e, nu)]
        e, k = s.lie["e"](s, Z, nu, e, k) if "e" in s.lie else (e, k)
        s.mine = dict(e=e, kb=s.own["kb"] ^ pack5(planes(np.array(k), 43)))
        return s.mine

    @step("lists")
    def listed(s, lists):
        s.turn(8)
        s.form(len(lists) == s.M and all(set(x) == {"e", "kb"} and len(x["e"]) == NR and sized(x["kb"], s.own["kb"].shape, 32) for x in lists))
        s.need(e_range=all(0 <= e < Q for x in lists for e in x["e"]), own_e=plain(lists[s.me]) == plain(s.mine))
        s.absorb(lists)
        s.e = [x["e"] for x in lists]
        for J, x in enumerate(lists):
            s.pt["kb", J] = s.pt["kb", J] ^ x["kb"]
        return s.macs("third")

    @step("macs")
    def echo3(s, macs):
        s.turn(9), s.hear(macs, "third")
        all_of = lambda names, src: np.concatenate([src[y, J] for y in names for J in range(s.M)])
        kinds = s.p.first(0)
        some = lambda ok: np.concatenate([all_of([y for y in kinds if kinds[y][0] == "w" and y != "xw" and ok(y)], s.dealt_values), s.x["xw"]])
        wires = some(lambda y: y[0] == "t" or forms(s, "image of masks"))
        elems = np.concatenate([some(bool), all_of([y for y in kinds if kinds[y][0] == "e" and y != "xe"], s.dealt_values), all_of(["kb"], s.pt), s.x["xe"]])
        qs = np.concatenate([all_of(["nu"], s.pt), s.x["xq"]])
        blind = lambda y, k, who: functools.reduce(lambda a, b: plus(k, a, b), [s.pt[y, J] for J in who]) * forms(s, "blinds")
        use, g = forms(s, "check a"), lambda *a: gen(s.coin, *a)
        rows = np.array([(sum(int(s.pt["nu", J][t]) + s.e[J][t] for J in range(s.M)) - s.comb[t]) % Q for t in range(NR)])
        aq = (blind("bq", "q", range(s.M)) + use * (s.weights(len(qs), "a") * qs % Q).sum()) % Q
        ae = blind("be", "e", range(s.M)) ^ np.array([xsum(MUL[g("a", t).integers(0, 32, len(elems), np.uint8), elems]) * use for t in range(RA)], np.uint8)
        tr = blind("z", "e", range(s.h + 1)) ^ np.array([xsum(MUL[theta(len(wires), s.coin, t), wires]) for t in range(LT)], np.uint8)
        s.mine, s.bare = [rows, aq, ae, tr, s.cq[1:2]], (s.weights(len(qs), "a") * qs % Q).sum() % Q
        return s.mine

    @step("lists")
    def opened(s, lists):
        s.turn(10)
        rows, _, _, tr, c = s.lists(lists, "qqeeq", "open")
        s.need(rows_zero=not rows.any(), image=not TR[tr].any())
        s.coin2 = H("coin", s.dg, 2, c)
        s.net.box.setdefault(s.rid, {})[s.me] = s
        return s.macs("fourth")

    @step("macs")
    def folds(s, macs):
        s.turn(11), s.hear(macs, "fourth")
        v = s.net.verdict(s.rid)
        s.need(folds=v["same"], g_claim=v["g"], exponent=v["exponent"])
        s.mine = [s.net.last(s.rid, s.me, s.h)]
        return s.mine

    @step("lists")
    def last(s, lists):
        s.turn(12)
        s.need(and_claims=not s.lists(lists, "q", "last")[0].any())
        return s.macs("last")

    @step("macs")
    def done(s, macs):
        s.turn(13), s.hear(macs, "last")
        s.passed = True
        s.node.keep(s)
        return True


def verdict(net, runs):
    """The ideal folds and tree. They read the points of the honest helpers that have called."""
    a, js = runs[0], tuple(x.me for x in runs)
    out = dict(same=len(runs) == a.M - len(net.bad) and len({(x.dg, x.coin2) for x in runs}) == 1)
    val = lambda f: value([f(x) for x in runs[:a.h + 1]], js[:a.h + 1], "e")
    cat = lambda x, i: np.concatenate([y[i] for y in x.log])
    fit = all(fits([cat(x, i) for x in runs], js, a.h, "e") for i in range(3))
    out["and"] = fit and bool((OUT[MUL[val(lambda x: cat(x, 0)), val(lambda x: cat(x, 1))]] == OUT[val(lambda x: cat(x, 2))]).all())
    out["g"] = all((OUT[val(lambda x: x.gwire)] == x.gbits).all() for x in runs)
    out["exponent"], chi = True, lambda *b: int.from_bytes(flow(40, a.coin2, *b), "little")
    for J in range(a.M):
        o = decode(a.p, lambda y: val(lambda x: x.pt[y, J]))
        k = number(bits5(val(lambda x: x.pt["kb", J]), 43, NR))
        total = sum(chi(J, t) * (z - a.e[J][t] - int(o["nu"][t]) - Q * (int(k[t]) - 1)) for t, z in enumerate(a.zed(o, J)))
        for s, mod in ((0, 8), (1, 16)) if forms(a, "equations for a") else ():
            gap = (o["a", s] + o["F", s] % mod - (o["F", s] >> 10) % mod - mod * o["carry", s]).ravel()
            total += sum(chi(J, s, int(i)) * int(gap[i]) for i in np.flatnonzero(gap))
        out["exponent"] &= total % ((1 << ELL) - 1) == 0
    return out
