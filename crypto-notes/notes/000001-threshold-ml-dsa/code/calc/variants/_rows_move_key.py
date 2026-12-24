"""Rows, repair, claims and loads of proofs/key-moves-by-rows.md, as steps of a place. A row is held by its values at the points 0 to f."""
from _rows_move import *


def dealt(S, seed, f, g, wd):
    """The polynomials of one dealer: M by coefficients, m and the coins."""
    nd = {x: -(-n // max(wd, 1)) for x, n in S.cell.items()}
    M = {x: {ab: S.of[x].draw(n, seed, "M", x, ab) for ab in combinations(range(g + 1), 2)} | {(a, a): S.of[x].draw(n, seed, "M", x, a) for a in range(g + 1)} for x, n in nd.items()}
    m = {x: [M[x][0, 0]] + [S.of[x].draw(n, seed, "m", x, a) for a in range(f)] for x, n in nd.items()}
    return M, m, {c.name: [c.R.draw(c.e, seed, "coin", c.name, a) for a in range(f + 1)] for c in S.checks}


def handed(S, D, to, g):
    M, m, coin = D
    if to > 128:
        return [{x: S.of[x].horner([S.of[x].horner([M[x][pair(a, b)] for a in range(g + 1)], to - 128) for b in range(g + 1)], y) for x in M} for y in range(g + 1)]
    return [{x: S.of[x].horner(m[x], to) for x in m}, {"c" + c.name: c.R.horner(coin[c.name], to) for c in S.checks}]


def padded(S, parts, rk, i, to, sign):
    of = dict(S.of, **{"c" + c.name: c.R for c in S.checks})
    return [{x: (v + sign * of[x].draw(len(v), rk, "deal", i, to, t, x)) % of[x].m for x, v in V.items()} for t, V in enumerate(parts)]


# with no output of the deal, where "held" is dropped, the mask and the rows are zero
def joined(S, got, wd): return {x: 0 * v for x, v in got[min(got)].items()} if wd < 1 else {x: np.stack([sum(S.of[x].times(V[x], S.of[x].power(S.of[x].point(i), h)) for i, V in got.items()) % S.of[x].m for h in range(wd)], 1).reshape(-1, got[min(got)][x].shape[-1])[:n] for x, n in S.cell.items()}
def bump(S, V, x=None): return dict(V, **{y: (V[y] + S.of[y].unit(len(V[y]))) % S.of[y].m for y in [x or min(S.ring)]})


def deal(s, key):
    st = s.runs.get(key)
    if not st or st["step"] != 2 or key[1] > 128 or s.does("silent deal"):
        return None
    (old, new), g = st["task"]["sets"], st["g"]
    st.update(step=3, seed=s.fresh())
    D, out = dealt(s.S, st["seed"], st["f"], g, len(old) - st["f"]), {}
    for to in old + new:
        parts = handed(s.S, D, to, g)
        parts[0] = bump(s.S, parts[0]) if s.does("deal", to) else dict(parts[0], s1r=parts[0]["s1r"] ^ 2 ** 17) if s.does("top bit", to) else parts[0]
        out[to] = parts if to == s.j else [s.net.show(V) for V in padded(s.S, parts, st["rk"][to], s.j, to, 1)]
    st["own"] = out.pop(s.j)
    return H(st["seed"]), out


def bind(s, key, hashes, got):
    """The reply on the deal, and the echo of round 3."""
    st, S = s.runs.get(key), s.S
    if not st or st["step"] != (2 if key[1] > 128 else 3) or (key[1] < 128 and hashes[s.j] != H(st["seed"])) or s.does("silent bind"):
        return None
    old, f = st["task"]["sets"][0], st["f"]
    if set(hashes) != set(old) or any(len(got.get(i) or ()) != (st["g"] + 1 if key[1] > 128 else 2) for i in old if i != key[1]) or s.fails(held=len(old) > f):
        return None
    clear = {i: st["own"] if i == key[1] else padded(S, got[i], st["rk"][i], i, key[1], -1) for i in old}
    st.update(step=4, th=H(st["th"], hashes))
    if key[1] < 128:
        st["m"], st["coin"] = joined(S, {i: v[0] for i, v in clear.items()}, len(old) - f), {c.name: sum(v[1]["c" + c.name] for v in clear.values()) % c.R.m for c in S.checks}
        return echo(s, st, "bind", None)
    st["row"] = [joined(S, {i: v[y] for i, v in clear.items()}, len(old) - f) for y in range(st["g"] + 1)]
    st["salts"] = {u: s.net.F(s.salt, st["rid"], s.K.dsc, u) for u in s.K.all if u != s.j}
    return echo(s, st, "bind", {u: H(t, bump(S, cell(S, st["row"], u)) if s.does("hash", u) else cell(S, st["row"], u)) for u, t in st["salts"].items()})


def cell(S, row, u, of=None): return S.read(dict(enumerate(row)), u, of)


def echo(s, st, label, x):
    st["echo"] = x
    return x, {l: s.tag(st, l, label, x) for l in st["task"]["sets"][0] if l != st["num"] and l in st["rk"]}


def hear(s, key, step, label, entries, tags, own):
    """Own and, at an old party, Auth. Gives a complaint, None or True. own: the entry that the coordinator names, read only if the rule is dropped."""
    st = s.runs.get(key)
    if not st or st["step"] != step or H(entries.get(key[1])) != H(st.get("echo") if s.keeps("own entry") else own) or \
            (s.keeps("senders") and set(entries) != set(st["task"]["sets"][0] + (() if label == "offset" else st["task"]["sets"][1]))):
        s.runs.pop(key, None)
        return None
    for l in entries if key[1] < 128 else ():
        if l != key[1] and ((not s.auth(st, l, label, entries[l], tags.get(l)) and s.keeps("auth " + label)) or s.does("complain " + label, l)):
            return s.complain(key, l)
    st.update(step=step + 1, th=H(st["th"], entries))
    st.setdefault("heard", {})[label] = entries
    return True


def combs(s, key, shares):
    """The reply on the coins, and the message of round 5."""
    st, S = s.runs.get(key), s.S
    if not st or st["step"] != 5 or set(shares) != set(st["task"]["sets"][0]) or not fit(S, shares, min(st["f"], len(shares) - 1), len(shares), S.chk()) or (key[1] < 128 and not same(shares[s.j], st["said"])) or s.does("silent comb"):
        s.runs.pop(key, None)
        return None
    st.update(step=6, coins=S.read(shares, 0, S.chk()), th=H(st["th"], shares))
    st["G"] = S.powers(st["coins"])
    st["said"] = [s.net.show(S.comb(st["G"], bump(S, V) if s.does("comb") else V)) for V in ([st["m"]] if key[1] < 128 else st["row"])]
    for u in s.lie.get("long row", ()) if s.corrupt else ():      # a row of higher degree, which fits the false cell for an absent line
        V, zeros = cell(S, st["row"], u), (0, *(n - 128 for n in st["task"]["sets"][1] if n != key[1]))
        d = S.add(S.comb(st["G"], bump(S, V)), S.comb(st["G"], V), -1, S.chk())
        st["said"] = [{x: (v + S.chk()[x].times(d[x], S.chk()[x].weight(zeros, y, u))) % S.chk()[x].m for x, v in cell(S, st["said"], y, S.chk()).items()} for y in range(len(zeros) + 1)]
    return st["said"]


def rows_hold(S, lists, old, new, f, g):
    of, hat = S.chk(), {j - 128: lists[j] for j in new}
    return bool(fit(S, {i: lists[i][0] for i in old}, min(f, len(set(old)) - 1), len(set(old)), of)) and all(same(cell(S, hat[j], u, of), cell(S, hat[u], j, of)) for j, u in combinations(hat, 2)) and \
        same(S.read({j: hat[j][0] for j in sorted(hat)[:g + 1]}, 0, of), S.read({i: lists[i][0] for i in old}, 0, of))


def commit(s, key, lists):
    st = s.runs.get(key)
    if not st or st["step"] != 6 or set(lists) != set(sum(st["task"]["sets"], ())) or s.fails(row_degree=all(len(x) == (st["g"] + 1 if n > 128 else 1) for n, x in lists.items())) or H(lists[key[1]]) != H(st["said"]) or (s.keeps("row test") and not rows_hold(s.S, lists, *st["task"]["sets"], st["f"], st["g"])) or s.does("silent commit"):
        return None
    st.update(step=7, th=H(st["th"], lists), lists=lists, locked="lock rows")
    st["th6"] = st["th"]
    if s.keeps("erase halves"):
        st.update(half={}, rk=dict.fromkeys(st["rk"], b""), seed=b"")
    return echo(s, st, "commit", None)


def offset(s, key):
    st, S = s.runs.get(key), s.S
    if not st or (st["step"] != 8 and s.keeps("step offset")):
        return None
    D = S.add(st["point"], st["m"], -1)
    st["said"] = s.net.show(bump(S, D) if s.does("offset") else D)
    return None if s.does("silent offset") else echo(s, st, "offset", st["said"])


def confirm(s, key, entries):
    """entries: a list that the coordinator hands anew, read only if the rule is dropped."""
    st, S = s.runs.get(key), s.S
    entries = st["heard"]["offset"] if st and st["step"] == 9 and s.keeps("heard lists") else entries
    if not st or st["step"] != 9 or (s.keeps("fit offset") and not fit(S, entries, st["f"], len(entries))) or (st["inv"]["ticket"], st["inv"]["new"]) in s.spent or s.does("silent confirm"):
        return None
    s.spent.add((st["inv"]["ticket"], st["inv"]["new"]))
    D = S.read(entries, 0)
    out = {j: s.tag(st, j, "confirm", bump(S, D) if s.does("confirm") else D, st["th6"]) for j in st["task"]["sets"][1]}
    del s.runs[key]
    return out


def store(s, key, hashes, D, tags):
    st = s.runs.get(key)
    if not st or st["step"] != 7 or key[1] < 128 or s.count(tags, lambda i, t: i in st["task"]["sets"][0] and s.auth(st, i, "confirm", D, t, st["th6"])) < (st["T"] if s.keeps("confirmations") else st["f"]):
        return None
    new = st["task"]["sets"][1]
    hashes = {n: st["heard"]["bind"][n] for n in new} if s.keeps("heard lists") else hashes
    sheet = dict(rid=st["rid"], old=st["inv"]["old"], new=s.K.dsc, set=new, hashes=hashes, coins=st["coins"], hat={j - 128: st["lists"][j] for j in new[:st["g"] + 1]}, offset=D, key=s.gen["key"])
    del s.runs[key]
    return keep(s, st["row"], sheet, H("sheet", sheet))


def keep(s, row, sheet, R):
    s.rows.setdefault(R, dict(row=row, sheet=sheet, point=s.S.add(sheet["offset"], row[0]), key=sheet["key"]))
    return R


def request(u, K, j, names):
    """A request to line j of a list in the view."""
    if u.gone or not u.gen or not K.line.get(j):
        return None
    ct, ss, _ = u.toward(K.dsc, j, K.line[j][0])
    q = dict(dsc=K.dsc, asker=u.j if K is u.K else 0, names=tuple(names), nc=u.fresh(), ct=ct)
    u.asked[H(q)] = (j, K.line[j][0], ss)
    return q


def padded_cell(S, V, ss, q, ek, R, sign): return {x: (v + sign * S.of[x].draw(len(v), ss, "cell", H(q), ek, R, x)) % S.of[x].m for x, v in V.items()}


def answer(o, q, say={}):
    """The answer to any request, with its tag."""
    if o.gone or not o.gen or o.does("no answer") or o.fails(own_list=q["dsc"] == o.K.dsc):
        return None
    S, n, u, K = o.S, o.net, q["asker"], o.K if o.keeps("asker list") else o.net.coms[q["dsc"]]
    line = ("asker key" in n.drop and say.get("key")) or K.line.get(u) or ("lines" in n.drop and 0 < u <= K.N and n.filler)
    a = dict(claims=[(o.K.dsc, R, o.gen["key"]) for R in o.rows] + [x if isinstance(x, tuple) else (o.K.dsc, x, o.gen["key"]) for x in o.lie.get("claims", ()) if o.corrupt and x not in o.rows], ct=None, cells={})
    if o.corrupt and "line" in o.lie:      # the line for which its claims should count
        a["line"] = o.lie["line"]
    if u != o.j and line:
        a["ct"], ss, _ = o.toward(K.dsc, u, line[0])
        for R in q["names"]:
            if R in o.rows and o.rows[R]["row"]:
                sheet = o.rows[R]["sheet"]
                V, salt = cell(S, o.rows[R]["row"], u), n.F(o.salt, sheet["rid"], o.K.dsc, u)
                V = bump(S, V) if o.does("cell") else V
                sheet = dict(sheet, offset=bump(S, sheet["offset"])) if o.does("sheet") else sheet      # a false offset, under which true cells pass
                n.rule((ss,), salt)
                a["cells"][R] = (n.show(padded_cell(S, V, ss, q, o.ek, R, 1)), xor(salt, flow(32, "salt", ss, H(q), R)), sheet)
    return a, flow(32, "answer", n.decaps(o.dk, q["ct"]), q, a["ct"] and line[0], a)


def file(u, q, a, tag):
    """Files the claims and cells of one answer under the line that was asked, and notes the sheets that hash to their names."""
    j, ek, ss = u.asked.get(H(q), (0, 0, 0))
    if not j or u.gone or len({R for _, R, _ in a["claims"]}) < len(a["claims"]) or u.fails(answer_tag=tag == flow(32, "answer", ss, q, a["ct"] and u.ek, a), asked_list=all(x[0] == q["dsc"] for x in a["claims"])):
        return
    del u.asked[H(q)]
    S, n = u.S, u.net
    for x in a["claims"]:
        u.claims.setdefault(x, set()).add((q["dsc"], j if u.keeps("line said") else a.get("line", j)))
    for R, (V, salt, sheet) in a["cells"].items() if q["dsc"] == u.K.dsc else ():
        ss = n.decaps(u.dk, a["ct"])
        if R in q["names"]:
            u.cells.setdefault(R, {})[j] = (padded_cell(S, V, ss, q, ek, R, -1), xor(salt, flow(32, "salt", ss, H(q), R)))
            if sheet["key"] == u.gen["key"] and not u.fails(sheet_name=H("sheet", sheet) == R):
                u.sheets.setdefault(R, {}).setdefault(H("sheet", sheet), sheet)


def lines(u, x): return {j for dsc, j in u.claims[x] if dsc == x[0] or not u.keeps("asked line")}      # the lines of the claimed committee that were asked


def passing(u, R, sheet):
    """The cells for R that pass on this one sheet."""
    S, G = u.S, u.S.powers(sheet["coins"])
    hat = {l: cell(S, r, u.j, S.chk()) for l, r in sheet["hat"].items()}
    bound = lambda j, V, salt: H(salt, V) == sheet["hashes"].get(128 + j, {}).get(u.j) or H(u.net.F(u.salt, sheet["rid"], u.K.dsc, j), V) == sheet["hashes"].get(128 + u.j, {}).get(j)
    return {j: V for j, (V, salt) in u.cells[R].items() if not u.fails(cell_test=bound(j, V, salt) and same(S.comb(G, V), S.read(hat, j, S.chk())))}


def ask(u, o, names):
    q = request(u, o.K, o.j, names)
    a = q and answer(o, q)
    if a:
        file(u, q, *a)


def repair(u, peers=None):
    K = u.K
    peers = [K.p[j] for j in peers or K.p if j != u.j]
    for o in peers:
        ask(u, o, [])
    want = [x[1] for x in u.claims if x[0] == K.dsc and x[2] == u.gen["key"] and len(lines(u, x)) > K.f and x[1] not in u.rows]
    [ask(u, o, want) for o in peers]
    for R in want:
        for sheet in u.sheets.get(R, {}).values():      # in the order in which they came
            if len(got := passing(u, R, sheet)) > K.f:
                some = {j: got[j] for j in sorted(got)[-K.f - 1:]}
                keep(u, [u.S.read(some, y) for y in range(K.f + 1)], sheet, R)
                del u.cells[R], u.sheets[R]
                break


def settle(s):
    """Rule (R5), on first votes as (R3) asks."""
    v = s.voted
    at = v.index if s.keeps("first votes") else lambda x: -v[::-1].index(x)
    if not s.corrupt and not s.gone and any((dsc in v and s.K.dsc in v and at(s.K.dsc) < at(dsc) if s.keeps("voted") else K.epoch > s.K.epoch) and key == s.gen["key"] and len(lines(s, (dsc, R, key))) >= (K.T if s.keeps("claims") else K.f + 1)
                                            for dsc, R, key in s.claims for K in [s.net.coms[dsc]]):
        s.erase()


def pieces(s, x, label): return {U: {y: R.values(s.S.count[y] * R.w, k, label, y) for y, R in s.S.ring.items()} for U, k in x["keys"].items()}      # fill has masks too
def mask(s, x, label): return {y: sum(R.times(R.elements(v[y]), R.weight(U, s.j, 0)) for U, v in pieces(s, x, label).items()) % R.m for y, R in s.S.ring.items()}      # with no seed the mask is zero
def lanes(s, x): return tuple(range(s.K.N + 1, s.K.N + 2 + x["y"]["d"]))


def hold(s, kid, su, label, D, cert):
    S, x = s.S, s.sets[su]
    if kid in s.work:
        return True
    r = pieces(s, x, label)
    pts = {y: [(R.lift(R.flat(D[y], S.size[y])) + sum(R.times(R.lift(v[y][:S.size[y]]), R.weight(U, s.j, at)) for U, v in r.items())) % R.m for at in (lanes(s, x) if y == "s1q" else (0,))] for y, R in S.ring.items()}
    s.work[kid] = dict(su=su, pts=pts, cert=cert)
    return True


def shift(net, su, R): return ("shift", su * ("label su" not in net.drop), R * ("label R" not in net.drop))


def bare(s, R, su, other=None):
    """(L1). other: a place of the same machine whose set-up the request names."""
    h = other if other and not s.keeps("own committee") else s
    if R not in s.rows or su not in h.admitted or (h.sets[su]["kind"] != "whole" and s.keeps("bare whole")) or s.does("silent load"):
        return None
    O = s.S.add(s.rows[R]["point"], mask(s, h.sets[su], shift(s.net, su, R)), -1)
    return s.net.show(bump(s.S, O) if s.does("bare") else O)


def name(G, dsc, R, su, D, o): return H("keyname", "bare", H(G), dsc, R, su, D, H("rest", o))


def vouch(s, R, su, D, o):
    """(L2). o: the values at the points 1 to f."""
    O = bare(s, R, su)
    if O is None or s.fails(degree=sorted(o) == list(range(1, s.K.f + 1)), own_point=same(s.S.read({0: D, **o}, s.j), O)):
        return None
    return s.sign("loaded", name(s.gen, s.K.dsc, R, su, D, o))


def adopt(s, R, su, D, o, cert):
    kid = name(s.gen, s.K.dsc, R, su, D, o)
    return bool(s.gen) and su in s.admitted and s.count(cert, lambda j, t: j in s.sets[su]["L"] and s.K.true(j, "loaded", kid, t)) >= 2 * s.K.f + s.keeps("bare signers") and hold(s, kid, su, shift(s.net, su, R), D, cert) and kid


def link(s, x, l):
    if "pair pads" not in s.net.drop:
        return x["pair"].get(l, ZERO)
    ks = tuple(k for U, k in sorted(x["keys"].items()) if l not in U)
    s.net.rule(ks, H(ks))
    return H(ks)


def pads(s, x, among, V, of, *label): return {y: (v + sum((1 if s.j < l else -1) * of[y].draw(len(v), link(s, x, l), label, y) for l in among if l != s.j)) % of[y].m for y, v in V.items()}


def join(s, req):
    """Round 1 of the padded load."""
    M, x, S, mine = req["M"], s.sets.get(req["su"]), s.S, s.runs.get("salt", {})
    if req["su"] not in s.admitted or req["R"] not in s.rows or not ours(s, req) or not mine or req["salts"].get(s.j) != mine["nc"] or s.does("silent load") or \
            s.fails(salt=(req["R"], req["su"]) == (mine["R"], mine["su"]), in_L=set(M) <= set(x["L"]), lines=all(s.K.line.get(l) for l in M), held=set(M) - {s.j} <= set(x["pair"]),
                    once_in_M=len(set(M)) == len(M), itself=s.j in M, one_salt=set(M) == set(req["salts"]), preparers=len(M) > 2 * x["y"]["d"]):
        return None
    del s.runs["salt"]
    rid = H("name", req)
    W = S.add(s.rows[req["R"]]["point"], mask(s, x, ("mask", rid)), -1)
    s.runs[rid] = dict(half={}, tagkey={}, W=W, req=req)
    t = {y: R.times(W[y], R.weight(tuple(u for u in M if u != s.j), 0, s.j)) for y, R in S.ring.items()}
    return s.net.show(pads(s, x, M, bump(S, t) if s.does("term") else t, S.ring, "pad", rid))


def ours(s, req): return bool(s.gen) and sorted(req) == ["M", "R", "dsc", "gen", "salts", "su", "word"] and (req["word"], req["gen"], req["dsc"]) == ("load", H(s.gen), s.K.dsc)


def salt(s, R, su):
    if not s.gen or R not in s.rows or su not in s.admitted or s.fails(load_on_seeds=s.sets[su]["kind"] != "pairs"):
        return None
    s.runs["salt"] = dict(half={}, tagkey={}, nc=s.fresh(), R=R, su=su)
    return s.runs["salt"]["nc"]


def verdict(s, rid, D):
    st, S = s.runs.get(rid), s.S
    if not st or "g" in st or st["req"]["su"] not in s.admitted:
        return None
    M, x = st["req"]["M"], s.sets[st["req"]["su"]]
    st.update(g=H("chain", rid, D), D=D)
    if S.sym:
        return st["g"]
    Z, out = S.comb(S.powers({c.name: c.R.draw(c.e, st["g"], c.name) for c in S.checks}), S.add(st["W"], D, -1), False), {}
    for v in M:
        b = {c.name: sum(c.R.times(c.R.draw(c.e, k, "blind", rid, v, c.name), c.R.weight(U, s.j, 0)) for U, k in x["keys"].items()) % c.R.m for c in S.checks}
        out[v] = pads(s, x, M, {c.name: c.R.times(c.mul(b[c.name], Z[c.name]), c.R.weight(tuple(u for u in M if u != s.j), 0, s.j)) for c in S.checks}, S.chk(), "verdict", st["g"], v)
    st["mine"] = out.pop(s.j)
    return out


def passes(s, rid, total):
    """total: the sums toward this place. On symbols it is the verdict itself, which the caller forms."""
    st = s.runs.pop(rid, None)
    if not st or "g" not in st or (s.keeps("verdict") and not (total if s.S.sym else all(not v.any() for v in s.S.add(total, st["mine"], 1, s.S.chk()).values()))):
        return None
    return s.sign("loaded", H("keyname", "padded", st["g"]))


def take(s, req, D, cert):
    rid = H("name", req)
    kid = H("keyname", "padded", H("chain", rid, D))
    return req["su"] in s.admitted and ours(s, req) and not s.fails(load_on_seeds=s.sets[req["su"]]["kind"] != "pairs") and s.count(cert, lambda j, t: j in req["M"] and s.K.true(j, "loaded", kid, t)) >= s.K.f + s.keeps("padded signers") \
        and hold(s, kid, req["su"], ("mask", rid), D, cert) and kid


# the first key and genesis
def first(K, kind): return kind == ("pairs" if K.large else "whole")
def joins(s, su): return s.K.epoch == 0 and su in s.admitted and s.sets[su]["L"] == s.K.all and not s.fails(before_genesis=not s.gen, first_kind=first(s.K, s.sets[su]["kind"]))


def passed(s, kid, key, point):
    """The pass of a key generation."""
    if not s.fails(store_first=not s.gen):
        s.firsts[kid] = (key, point)
        if s.gen and not s.keeps("no other first"):
            s.rows[kid] = dict(row=None, sheet=None, point=point, key=key)


def taken(s, dealer, m):
    """A deal on the link of this dealer."""
    task, both, lst = m["record"]
    su = H("setup", H(task, both), lst)
    kid = H("dealt", dealer, m["salt"], s.K.dsc, su, m["key"]) if s.keeps("form kid") else m["kid"]
    if s.K.epoch or task["new"] != s.K.dsc or kid in s.firsts or s.fails(before_genesis=not s.gen, first_kind=first(s.K, task["kind"])):
        return None
    s.firsts[kid] = (m["key"], m["point"])
    if not s.gen or not s.keeps("no other first"):
        s.work[kid] = dict(su=su, pts={y: [v] for y, v in m["point"].items()}, cert=None)
    if s.gen and not s.keeps("no other first"):
        s.rows[kid] = dict(row=None, sheet=None, point=m["point"], key=m["key"])
    return kid


def genesis(s, G):
    if s.gen or G["first"] != s.K.dsc or s.firsts.get(G["kid"], [0])[0] != G["key"]:
        return False
    left = {k: x for k, x in s.firsts.items() if k == G["kid"] or not s.keeps("one key")}
    s.gen, s.rows = G, {k: dict(row=None, sheet=None, point=x[1], key=x[0]) for k, x in left.items() if k == G["kid"] or not s.keeps("no other first")}
    s.firsts, s.work = {k: x for k, x in left.items() if k not in s.rows}, {k: w for k, w in s.work.items() if k in s.rows}
    return True


# a stand-in for the signer, on symbols, and a judge that is no member
def release(s, kid, su, nc):
    """Shows the point of a working key under a fresh mask from the seeds of a set-up."""
    w = s.work.get(kid)
    if s.gen and w and su in s.admitted and not s.fails(own_setup=su == w["su"]):
        s.net.show(s.S.add({y: v[0] for y, v in w["pts"].items()}, mask(s, s.sets[su], ("release", kid, nc))))


def degree(net, dsc, kid, how, fields, record):
    """The degree of a working key, from genesis or from the fields of its name and the record of its set-up."""
    G, (task, both, lst) = net.gen, record
    su = H("setup", H(task, both), lst)
    if kid == G["kid"]:
        return net.coms[dsc].f if dsc == G["first"] else None
    fits = kid == name(G, dsc, fields[0], su, *fields[1:]) if how == "bare" else kid == H("keyname", "padded", H("chain", H("name", fields[0]), fields[1])) and [fields[0][x] for x in ("gen", "dsc", "su")] == [H(G), dsc, su]
    return net.coms[dsc].layout(task["kind"], task["sets"][0])["d"] if fits and task["new"] == dsc else None


def judge(net, dsc, kid, opening, j, values, say):
    """Names j on d + f + 1 signed values of distinct lines that fit the degree d and are not zero at the point of j."""
    K, R = net.coms[dsc], Ring(Q)
    d = say if "judge forms" in net.drop else degree(net, dsc, kid, *opening)
    pts = {l: v for l, (v, t) in values.items() if l != j and K.true(l, "value", (kid, j, v), t)}
    base = dict(list(pts.items())[:(d or 0) + 1])
    return d is not None and len(pts) > d + K.f and all((R.read(base, l) == v).all() for l, v in pts.items()) and bool(R.read(base, j).any())
