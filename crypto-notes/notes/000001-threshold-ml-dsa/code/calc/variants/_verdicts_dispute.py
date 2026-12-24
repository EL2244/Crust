"""The steps of a party in the dispute, with its statement, for public_verdicts_inputs.py. The steps again and open_pair stand for moves that the rules refuse."""
from _verdicts_party import *


def take(w, host, i, card, secret, corrupt=False):
    """A host takes a share from a dealer."""
    if w.named("one record for each key") and not corrupt and (kid_of(card["group"]), i) in host["held"]:
        return None
    host["held"].add((kid_of(card["group"]), i))
    return Member(w, host, i, card, secret, corrupt)


def end_dispute(s): s.d and s.close(s.d["j"])


def disputes(f):
    """A request of a dispute that fails a check changes nothing. A decline ends the dispute and its attempt, and so does the silence of a cheater."""
    @functools.wraps(f)
    def run(s, **m):
        was = s.d and dict(s.d, coins=list(s.d["coins"]), answers=list(s.d["answers"]))
        try:
            return f(s, **m)
        except Refused as e:
            s.d = was
            if e.args[0] in ("the decline comes first", "silent"):
                end_dispute(s)
            raise
    return run


class Member(Signer):
    @step("via", "bid", "J")
    def release(s, via, bid, J):
        s.link(via)
        s.base(bid == s.b["bid"])
        for j in J:
            s.close(j)

    def close(s, j):
        s.b["kept"].pop(j, None)
        s.d = None if s.d and s.d["j"] == j else s.d

    @step("via", "bid", "j", "view3", "cands")
    def d1(s, via, bid, j, view3, cands):
        s.link(via)
        o, (read, pairs) = s.b["kept"].get(j), cands
        s.base(bid == s.b["bid"] and o and not o["disputed"] and view3 == o["views"][3] and offered(read, pairs))
        o["disputed"], uk, cs = True, s.pool(j, 1)["uk"], candidates(read, pairs)
        s.d = dict(at=1, j=j, o=o, cands=cands, coins=[], root=s.b["task"]["root"], answers=[pack([cs.index(uk) if uk in cs else DIFFERS], DIFFERS + 1)], request=(bid, j, view3, cands))
        return dict(a=s.d["answers"][0])

    def statement(s, n):
        b, d, o = s.b, s.d, s.d["o"]
        return dict(step=n, kid=s.kid, th=s.card["group"]["th"], rec=s.disk["rec"], sid=b["sid"], blocks=b["digests"], bid=b["bid"], j=d["j"], task=b["task"], fb=b["fb"], jr=top(b["roots"]),
                    views=o["views"], r1=o["r1"] if s.keeps("session of the attempt") or s.corrupt else b["r1"], opener=o["op"], pick=o["pick"], v=o["v"], cands=d["cands"], kind=d["kind"], flag=d["flag"], coins=list(d["coins"]),
                    hashes=[H("sent", o[m]) for m in ("p3", "r2", "r3")], answers=list(d["answers"]), lockhash=o["lockhash"], ctz=o["ctz"])

    def case(s, n):
        d, k, st = s.d, s.disk, s.statement(n)
        d.setdefault("cts", ciphertexts(s.w, s.table, st, s.b["blocks"][d["j"] // PER], d["o"]["ctv"], s.T)[0])
        return Case(s.w, s.card["group"], s.table, s.card["re"], k["dg"], k["entries"], k["lists"], s.i, st, [d["o"][m] for m in ("p3", "r2", "r3")], d["cts"], d["dn"])

    def reply(s, n, handed):
        """The answer, and the signature on the statement that holds it."""
        out, signs = dict(a=s.d["answers"][-1]), s.disk["entries"][s.i - 1][1] and n in (2, 3, 6) and s.lie.get("unsigned") != n
        if signs:
            st = s.statement(n)
            st["answers"] = s.w.listed(st["answers"], s.d.setdefault("sigs", {}))
            s.d["sigs"][n] = out["sig"] = s.w.sign(s.disk["sk"], s.w.stated(s.d["dn"], s.i, st, s.card["layout"]) if s.keeps("forms its statement") or handed is None else handed)
            out |= dict(st=st, msgs=[s.d["o"][m] for m in ("p3", "r2", "r3")]) if s.lie.get("disown") else {}
        return out

    def going(s, via, n):
        s.link(via)
        s.stage(s.d, n)
        if s.lie.get("silent") == n:
            raise Refused("silent")

    def coin(s, k, cn, path):
        d = s.d
        s.need(path_of_a_coin=len(path) == 8 * PER * s.b["task"]["blocks"] - 1 and climb(coin_leaf(d["j"], d["kind"], k, cn), coin_place(d["j"], d["kind"], k), path) == d["root"])
        d["coins"].append(cn)

    @step("via", "vw", "kind", "flag", "digest?")
    @disputes
    def d2(s, via, vw, kind, flag, digest=None):
        s.going(via, 2)
        b, d, o, k, j = s.b, s.d, s.d["o"], s.disk, s.d["j"]
        d |= dict(kind=kind, flag=flag, vw=vw, dn=s.w.dn(vw, d["root"], kind), src=H("ia-request", d["request"], vw, kind, flag))
        s.base(kind in (0, 1) and flag in (0, 1) and vw == s.w.view(s.kid, k["rec"], s.statement(2), j) and (kind or d["answers"][0][0] < DIFFERS))
        bl = [(l - z) % Q for l, z in zip(k["lists"][s.i - 1], zero_sums(weights(k["dg"], k["entries"]), s.table, s.ok))]
        sb, d["sa"], g, d["e"] = s.samples(k["cmk"], k["dg"], bl)
        mask = lambda r, *x: signed(r, VEC, s.draw("ia-masks", j, d["src"], x))
        d |= dict(mV={c: mask(window(c), "V", c) for c in KIND[kind]}, mY={c: [0] * VEC if kind else mask(RY, "Y", c) for c in KIND[kind]}, mT=mask(RT, "T"), mE=mask(s.card["re"], "E"))
        s.second()
        offsets = s.lie.get("offsets") or [(x - start(rd(x))) % q for x in o["w"]]
        d["answers"].append(b"".join(pack([2 ** (K - 1) - r >> K - BITS for r in o["rs"][c]], 2**BITS) for c in KIND[kind]) + (b"" if kind else pack(offsets, 512)) + b["roots"][2 * j + kind] + d["root2"]
                            + sb + H("public", k["dg"], s.i, d["sa"]) + k["gh"] + b"".join(way(b["roots"], 2 * j + kind)) + (pack(g, Q) if flag else b""))
        return s.reply(2, digest)

    def second(s):
        d, S = s.d, s.b["task"]["S"]
        d["pm"] = {p: {c: pair_mask(s.key(p, c), s.i, p, d["dn"], c) for c in KIND[d["kind"]][-2:]} for p in others(S, s.i)}
        both = lambda c, n: sum((1 if s.i < p else -1) * m[c][n] for p, m in d["pm"].items() if c in m)
        mk = {c: [d["mV"][c][n] - near(Q * (CLASS[c][0] // q * d["mY"][c][n] + both(c, n)), CLASS[c][0]) for n in range(VEC)] for c in KIND[d["kind"]]}
        if "cn" in s.lie:      # a cheater that was told the coin of the dispute moves its mask on y' by the shift of its offsets
            gap = [a - (x - start(rd(x))) % q for a, x in zip(s.lie["offsets"], d["o"]["w"])]
            mk["yp"] = [m + near(Q * dot(r, gap), q) for m, r in zip(mk["yp"], bits(s.lie["cn"], d["dn"], "yp", NW))]
        d["two"] = dict(y=d["o"]["y"], sh=s.ok, mk=mk, mY=d["mY"], mT=d["mT"], mE=d["mE"])
        d["salt"] = s.draw("ia-salt-2", d["j"], d["src"])
        d["root2"] = s.w.commit(d["salt"], d["two"])

    @step("via", "cn", "path", "digest?")
    @disputes
    def d3(s, via, cn, path, digest=None):
        s.going(via, 3)
        s.coin(1, cn, path)
        d, o, c = s.d, s.d["o"], s.case(2)
        pool, two, j = s.pool(d["j"], d["kind"]), d["two"], d["j"]
        src = dict(yp=(s.b["bid"], j), v=(o["views"][2], j, cth(o["ctv"])), lock=(o["views"][3], j, o["lockhash"]), z=(o["views"][3], j, o["ctz"]))
        rho, cells, errors = {x: c.rho(x, c.n(x)) for x in c.classes}, c.cells(pool, two), d["e"][:2 * DIM] + (d["e"][2 * DIM:] if d["flag"] else [0] * (2 * WT))
        a = b"".join(pack([dot(r, c.inner(x, pool, s.ok)) + m for r, m in zip(rho[x], two["mk"][x])], Q) for x in c.classes)
        a += b"" if d["kind"] else b"".join(pack([dot(c.map(x, r), o["y"]) + m + 2 * RY for r, m in zip(rho[x], two["mY"][x])], 4 * RY) for x in c.classes)
        a += b"".join(pack([dot(r, pad(s.key(p, x), s.i, p, x, src[x], c.n(x))) + m for r, m in zip(rho[x], d["pm"][p][x])], CLASS[x][0]) for p in others(c.S, s.i) for x in c.padded)
        a += pack([dot(r, cells) + m + 2 * RT for r, m in zip(c.rho("cells", len(cells)), two["mT"])], 4 * RT) + pack([dot(r, errors) + m + 2**31 for r, m in zip(c.rho("errors", len(errors)), two["mE"])], 2**32)
        d["answers"].append(a)
        c = s.case(3)
        if s.keeps("the decline comes first") and not (c.ranges(DY, DT, DE) and c.fit() and not any(c.misfit(x, o["rs"][x], K, (window(x) - drop(x, c.n(x))) * CLASS[x][0] << K) for x in c.classes)):
            raise Refused("the decline comes first")
        return s.reply(3, digest)

    @step("via", "cn", "path")
    @disputes
    def d4(s, via, cn, path):
        s.going(via, 4)
        s.coin(2, cn, path)
        s.d["answers"].append(s.w.commit(s.draw("ia-salt-3", s.d["j"], s.d["src"]), (s.d["dn"], cn)))
        return s.reply(4, None)

    @step("via", "cn", "path")
    @disputes
    def d5(s, via, cn, path):
        s.going(via, 5)
        s.coin(3, cn, path)
        s.d["answers"].append(s.draw("blend", s.d["j"], s.d["src"], cn))
        return s.reply(5, None)

    @step("via", "cn", "path", "digest?")
    @disputes
    def d6(s, via, cn, path, digest=None):
        s.going(via, 6)
        s.coin(4, cn, path)
        d = s.d
        roots, coins = s.case(5).opening()
        d["answers"].append(pack(d["sa"], Q) + s.w.prove([s.draw("salt", d["j"], d["kind"]), d["salt"], s.draw("ia-salt-3", d["j"], d["src"])], roots, *coins))
        out = s.reply(6, digest)
        s.close(d["j"])
        return out

    @step("via", "root")
    def again(s, via, root):
        """After the third step the dispute is run again from the second, on a new coin root. The party cannot see whether another signer declined."""
        s.need(no_second_run=False)
        s.going(via, 4)
        s.d |= dict(at=1, root=root, coins=[], answers=s.d["answers"][:1])
        return True

    @step("via", "p", "st", "sig")
    def open_pair(s, via, p, st, sig):
        """Local and public verdicts (ideas/across/cheaters.md): the pair key opens on a signed mismatch."""
        s.need(opens_no_pair_key=False)
        s.going(via, 4)
        d, k = s.d, s.disk
        other = Case(s.w, s.card["group"], s.table, s.card["re"], k["dg"], k["entries"], k["lists"], p, st, None, None, d["dn"])
        s.base(s.w.valid(k["entries"][p - 1][1], sig, s.w.stated(d["dn"], p, st, s.card["layout"])) and st["coins"][:1] == d["coins"] and other.third()["du"][s.i] != s.case(3).third()["du"][p])
        return s.key(p, "lock")
