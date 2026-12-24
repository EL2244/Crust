"""Relations of the proofs, and the tests of Tables B, D and E that read public values. Parties and the coordinator make them alike."""
from functools import reduce

from _moulin_tracked_inputs_run import *
from _inputs_kit import xor


def cut(L, a): return a[:L.ns], a[L.ns:L.ns + L.ng], a[L.ns + L.ng:]
def at(poly, j, m): return add((mul(c, pow(j, e, m), m) for e, c in enumerate(poly)), m)
def lin(C, g): return add(ext(np.pad(C, ((0, 0), (0, 2))), g))
def inner(V, z): return add(ext(V, z))
def listing(seed, up): return H("listed", seed, up)      # it stands for the 23 values that a party lists in the check of the engine, which a replay rebuilds; such values add by xor


def dealer(n, c, v, w):
    d, (rP, rq, r5) = w["d"], v["rows"]
    k = d["k"]
    return opens(c["deal"], d, w["seed"]) + [("mask range", bool(((0 <= k) & (k < 2 ** 34)).all()), 0), ("value at zero", v["pP"][0] - dot(rP, np.r_[-k, d["mG"]]) - d["mP"], P),
                                             ("both fields", v["pq"][0] - dot(rq, -k[:n.L.n1], Q) - d["mq"], Q), ("five forms of a dealing", v["five"] - dot(r5, np.r_[k - v["kl"], d["mG"]]) - d["mu"], P)]


def receiver(n, c, v, w):
    p, (rP, rq, _), a = w["p"], v["rows"], n.L.ns + n.L.ng
    return opens(c["point"], p, w["seed"]) + opens(c["key"], w["a"], w["kseed"]) + [("one point", w["a"] - np.r_[p["P"][:a], p["q"][:n.L.n1]], P), ("rows on a point", v["rP"] - dot(rP, p["P"][:a]) - p["P"][a:], P),
                                                                                   ("rows on a point", v["rq"] - dot(rq, p["q"][:n.L.n1], Q) - p["q"][n.L.n1:], Q)]


def engine(n, c, v, w): return [(None, n.ups.get(c) == w, 0), ("engine values", v == listing(w, c), 0)]
def image(n, c, v, w): return opens(c["deal"], w["d"], w["seed"]) + [("image proof", v["image"] - n.L.image(v["rho"], w["d"]["k"]), Q)]


def share(L, par, S, j, point, shift):
    """L_j times the share of s and of the scaled Gamma, and of s1 modulo q."""
    s, G, s1 = cut(L, point)
    return times(np.r_[s + shift["s"], times(G + shift["G"], par["g"][0] ** 2)], weight(S, j, P)), (s1 + centre(shift["s"][:L.n1], P)) % Q * weight(S, j, Q) % Q


def key_step(n, c, v, w):
    m = w["m"]
    return opens(c["masks"], m, w["seed"]) + opens(c["key"], w["a"], w["kseed"]) + [("key step", v["ks"] - share(n.L, v["par"], v["S"], v["j"], w["a"], v["shift"])[0] + m["r"], P),
                                                                                   ("five forms in the key step", v["five"] - dot(v["rows"], m["r"]) - m["mu"], P)]


def forms(L, rows, b, piece, vals, tags):
    """The eleven listed rows of one attempt."""
    o, f = np.r_[vals["er"], vals["u"], b["masks"]["r"][L.ns:]], np.r_[tags["f"][:L.nf], 0, 0]
    return np.r_[dot(rows[0], piece["p"][:L.ns]) + piece["p"][L.ns:], dot(rows[1], o) + vals["m"], dot(rows[2], f) + tags["f"][L.nf:]] % P


def tag_rows(L, rows, tags, j, i):
    z = tags["z"][j, i] if i != j else np.zeros((2, 5), np.int64) - add(x for (a, b), x in tags["z"].items() if b == j)
    return (dot(rows[2], np.r_[tags["g"][i][:L.nf], z]) + tags["g"][i][L.nf:]) % P


def check_values(L, rows, Y, b, vals):
    M = np.r_[vals["Mer"][None], vals["Mu"], b["D"]["MrG"]]
    return (np.r_[dot(rows[0], vals["Mx"]), dot(rows[1], M)] + vals["Mm"] - times(Y[:6, None], b["D"]["D"])) % P


def label(tags, C, V, j, i):
    own = tags["K"] - add(inner(V, x) for (a, b), x in tags["z"].items() if b == j) if i == j else inner(V, tags["z"][j, i])
    return (lin(C, tags["g"][i][:len(C)]) + own) % P


def round_two(L, par, pick, first, ds, opened, b, piece, vals):
    """v_j and its MAC, from the shares that the batch keeps and the sum of the key steps."""
    s, G, D = ds[:L.ns], ds[L.ns:], b["D"]["D"]
    u = vals["u"] + first * opened + L.star(par["g"], piece["p"][:L.ns], s)
    Mu = vals["Mu"] + times(opened[:, None], D) + np.array([L.star(par["g"], vals["Mx"][:, e], s) for e in range(3)]).T
    return (L.form(pick, u, b["masks"]["r"][L.ns:] + first * G) + vals["er"][0]) % P, (L.form(pick, Mu, b["D"]["MrG"] + times(G[:, None], D)) + vals["Mer"] + vals["ph"]) % P


def label_proof(n, c, v, w):
    L, t, j, i = n.L, w["tags"], v["j"], v["i"]
    out = opens(c["tags"], t, w["seeds"]["tags"]) + [("proof of labels", v["b"] - add(times(t["f"][:L.nf, None], v["C"])), P), ("proof of labels", v["l"] - label(t, v["C"], v["V"], j, i), P),
                                                     ("rows on f", v["rows5"] - dot(v["rows"][2], np.r_[t["f"][:L.nf], 0, 0]) - t["f"][L.nf:], P)]
    out += [("rows on tags", v["tagrows"] - tag_rows(L, v["rows"], t, j, i), P)] if v["tagrows"] is not None else []
    if v["two"]:
        a, b = v["two"], w["b"]
        for x, y in (("piece", w["piece"]), ("vals", w["vals"]), ("masks", b["masks"]), ("D", b["D"])):
            out += opens(c[x], y, w["seeds"][x])
        got = round_two(L, a["par"], a["pick"], a["first"], a["ds"], a["opened"], b, w["piece"], dict(w["vals"], ph=t["f"][L.cells + 9:L.cells + 12]))
        out += [("proof of round 2", np.r_[a["v"] - got[0], a["vh"] - got[1]], P), ("six rows", a["rows6"] - forms(L, v["rows"], b, w["piece"], w["vals"], t)[:6], P),
                ("check values", a["check"] - check_values(L, v["rows"], a["Y"], b, w["vals"]), P)]
    return out


def response(n, c, v, w):
    L, p = n.L, w["piece"]
    return opens(c["piece"], p, w["seed"]) + opens(c["key"], w["a"], w["kseed"]) + [("piece fits", v["rows3"] - dot(v["rows"][0], p["p"][:L.ns]) - p["p"][L.ns:], P),
        ("proof of the response", v["z"] - p["y"][:L.n1] - L.times_c(v["c"], share(L, v["par"], v["S"], v["j"], w["a"], v["shift"])[1]), Q)]


class Checks:
    def coin(s, n): return H("coin", s.run, [s.E[n][j]["share"] for j in s.S])

    def rows(s):
        L = s.L
        if s.kind == "batch":
            return draw(P, (L.rows, L.ns + L.ng), s.coin(5) if s.forms("joint rows") else s.views[3])
        c = s.coin(6) if s.forms("joint rows") else s.views[3]
        return draw(P, (L.rows, L.ns + L.ng), c, 0), draw(Q, (L.rows + 1, L.n1), c, 1), draw(P, (L.rows, L.ns + L.ng), c, 2)

    def rows6(s, a): return [draw(P, sh, s.views[6], a, e) for e, sh in enumerate(((3, s.L.ns), (3, 1 + s.L.n + s.L.ng), (5, s.L.nf + 2)))]
    def picks(s, j): return sorted(rng("audit", s.views[3], j).choice(s.L.attempts + s.L.audited, s.L.audited, replace=False).tolist())
    def live(s): return [a for a in range(s.L.attempts) if s.R[3]["sums"]["bits"][a] == 1]
    def serving(s, j): return dict(zip(s.live(), [k for k in range(s.L.attempts + s.L.audited) if k not in s.picks(j) or not s.forms("struck off")]))
    def listed(s, n, field, m=P): return add((s.E[n][j][field] for j in s.S), m) if s.forms("adds itself") or field not in s.R[n]["sums"] else s.R[n]["sums"][field]
    def shift(s): return dict(s=s.R[4]["sums"]["shift"][:s.L.ns], G=s.R[4]["sums"]["shift"][s.L.ns:])
    def rho(s): return H("rho", [s.E[10][j]["share"] for j in s.S], s.views[9])
    def step_values(s, j, e): return dict(ks=e["ks"], five=s.E[6][j]["five"], rows=s.rows(), par=s.par, S=s.S, j=j, shift=s.group["shift"])

    def stored(s):
        t = (s.L.image(s.rho(), centre(s.shift()["s"], P)) - s.listed(11, "image", Q)) % Q
        return dict(desc=s.desc, last=s.views[11], pub=dict(run=s.run, rho=s.rho(), t=t, shift=s.shift(), coms=[s.E[5][j]["key"] for j in s.S]))

    def entry(s, n, j):
        E, e, v, key = s.E, s.E[n][j], s.views[n - 1], s.kind == "key"
        if n == 1:
            s.need(first_signed=s.net.valid(s.keys[j], e["sig"], "first", v, j, e["open"], e["once"], e["rho"]))
        if n == 5 + key:
            s.need(coin_hash=H("coin", s.run, 0, j, e["share"]) == E[2][j]["coins"][0])
        if n == 7 + key:
            s.proved("engine_proof", e["engine"], "engine", j, v, E[2][j]["up"], e["listed"])
        if n == 11 - key:
            s.need(commit_signed=s.net.valid(s.keys[j], e["sig"], "commit", v), once_signed=H(e["pk"]) == E[1][j]["once"] and s.net.valid(e["pk"], e["one"], "once", E[1][j]["open"], v))
        if key and n == 7:
            s.proved("dealer_proof", e["dealer"], "dealer", j, v, dict(deal=E[4][j]["deal"]), dict(rows=s.rows(), pP=e["pP"], pq=e["pq"], five=e["five"], kl=E[3][j]["kl"]))
            s.proved("receiver_proof", e["receiver"], "receiver", j, v, dict(point=E[5][j]["point"], key=E[5][j]["key"]), dict(rows=s.rows(), rP=e["rP"], rq=e["rq"]))
        if key and n == 10:
            s.need(rho_hash=H("rho", s.views[0], j, e["share"]) == E[1][j]["rho"])
        if key and n == 11:
            s.proved("proof_of_image", e["proof"], "image", j, v, dict(deal=E[4][j]["deal"]), dict(rho=s.rho(), image=e["image"]))
        if not key and n == 9:
            s.need(check_hash=H("check", s.run, j, e["values"], e["salt"]) == E[8][j]["hash"])
        if not key and n == 12:
            s.need(mask_digest=H(e["masks"]) == E[4][j]["masks"])
            s.proved("proof_of_key_step", e["proof"], "key step", j, v, dict(masks=e["masks"], key=s.group["coms"][j - 1] if s.keeps("loaded commitment") else e["key"]), s.step_values(j, e))

    def verdict(s): return reduce(xor, (s.E[7 + (s.kind == "key")][j]["listed"] for j in s.S)) == s.totals()

    def totals(s):
        """The public totals of the check, which are ideal: the sum of what the seeds behind the ciphertexts give, moved by a hash of the view if a checked sum is false."""
        true = reduce(xor, (listing(x, s.E[2][j]["up"]) for j, x in zip(s.S, s.eng().seeds)))
        return true if s.true_sums() else xor(true, H("gap", s.views[6 + (s.kind == "key")]))

    def true_sums(s):
        """On the sums as this reader holds them."""
        E, got, L = s.eng(), s.R[3]["sums"], s.L
        true, v = E.opened(), E.val
        ok = len(E.seeds) == len(s.S) and same(s.R[2]["sums"]["h"], draw(P, 2, "h", s.R[2]["sums"]["c"])) and all(same(got[a], true[a]) for a in E.checked() if a not in ("kD", "kp") or s.keeps("products checked"))
        if s.kind == "batch":
            return ok and same(s.R[6]["sums"]["opened"], (dot(s.rows(), np.r_[v["rs"], v["rG"]]) + v["mu"]) % P)
        shift = np.r_[v["s"] + v["om"] + s.listed(3, "kl"), v["G"] - v["mG"]] % P
        return ok and same(s.R[4]["sums"]["shift"], shift) and same(s.R[7]["sums"]["opened"], (dot(s.rows()[2], np.r_[v["om"], v["mG"]]) + v["mu"]) % P)

    def sums(s, n):
        key, E = s.kind == "key", s.E[n]
        if n == 3:
            b = s.R[3]["sums"]["bits"]
            s.need(**({"test_bits": (b == 1).all()} if key else {"bits": ((0 <= b) & (b <= 1)).all()}))
        if n == 6 + key:
            s.need(five_sum=same(s.listed(n, "five"), s.R[n]["sums"]["opened"]))
        if key and n == 7:
            longest = lambda f, m: add((np.pad(E[j][f], ((0, s.N + 1 - len(E[j][f])), (0, 0))) for j in s.S), m) if s.forms("adds itself") or f not in s.R[n]["sums"] else s.R[n]["sums"][f]
            s.need(on_polynomial=all(same(at(longest(f, m), j, m), E[j][g]) for f, g, m in (("pP", "rP", P), ("pq", "rq", Q)) for j in s.S))
        if n == 7 + key:
            s.need(verdict=s.verdict)
        if not key and n == 9:
            s.need(check_sum=not s.listed(9, "values").any())
