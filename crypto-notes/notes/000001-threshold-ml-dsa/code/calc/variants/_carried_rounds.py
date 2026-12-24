"""The last steps of a batch and the five steps on a message, for the signer of carried_inputs.py."""
from _carried_signer import *

comb = lambda w, x: mix(w, x).T
row = lambda xs: np.concatenate([y for x in xs for y in (x if x.ndim == 3 else [x])], axis=-1)


class Full(Signer):
    def lists(s, c, new, old, share):
        """Blocks of five and of six in one order, for values, tags or keys."""
        five = [new[k] for k in (("Y", "u") if c["apart"] else ("xi",)) if c["new"]]
        if c["ses"]["P"].form == "stock" and s.form("old tags"):
            five += [old(x) for x in c["old"]]
        six = [new["zeta"], new["bare"]]
        if c["number"] == 1 and s.form("share tags"):
            five, six = five + [share[0]], six + [share[1]]
        return (row(five) if five else np.zeros((new["five"].shape[-2], 0), np.int64)), row(six)

    def values(s, c, v):
        new = dict(Y=v["newY"], u=v["newu"], xi=(8 * v["newY"] + v["newu"]) % Q, zeta=v["zeta"], bare=v["bare"], five=v["five"])
        return s.lists(c, new, lambda x: v["oldY"][x] if c["apart"] else (8 * v["oldY"][x] + v["oldu"][x]) % Q, (v["share"][:L], v["share"][L:]) if c["number"] == 1 else None)

    def omega(s, c, j, parts): return [weights(s.coin(c, "tie"), (j, i), (COMBOS, x.shape[-1])) for i, x in enumerate(parts)]
    def chi(s, c, j): return weights(s.coin(c, "tie"), (j, "chi"), 2816)

    def shown(s, c, j, v):
        vals = s.values(c, v)
        return [(comb(w, x) + v[k]) % Q for w, x, k in zip(s.omega(c, j, vals), vals, ("five", "six"))]

    @step("name")
    def batch_show(s, name):
        c = s.ctx(name)
        s.coin(c, "tie")
        s.once(c, "show", "roots")
        v = c["v"]
        c["show"] = dict(combos=s.lie.get("combos", lambda x: x)(s.shown(c, c["me"], v)))
        if c["number"] == 1:
            c["show"]["y"] = (dot(s.chi(c, c["me"]), v["share"].ravel()) + v["w"] + s.lie.get("y", 0)) % Q
        return c["show"]

    def statement(s, c, j, shown):
        ses = c["ses"]
        P, first, on = ses["P"], j == ses["S"][0], lambda claim: s.net.proves(c["roots"][j], (c["name"], j), claim)
        within = lambda x, lo, hi: x.size == 0 or lo <= x.min() and x.max() < hi
        stock = P.form == "stock"
        s.check(ses, slack=lambda: on(lambda v: near(8 * v["newY"] + v["newu"] + first * P.sigma, v["I"], P.B, 8) and near(v["X2"] + first * P.sigma2, v["plain"], P.B2, 16)
                                      and (v["X2"] % Q == (v["bare"] + first * c["shift"]) % Q).all() and (v["X2"] % 16 == (v["u2"] + first * P.o) % 16).all() and ((v["plain"] + (v["zeta"] << P.B2)) % 2 ** (P.B2 + 4) == v["I2"]).all()),
                ranges=lambda: on(lambda v: within(v["newu"], 0, 8) and within(v["u2"], 0, 16) and within(v["zeta"], 0, 16) and all(within(x, 0, 8) for x in v["oldu"].values())
                                  and (not stock or within(v["m"], -(P.w // 2), P.w - P.w // 2) and within(v["m2"], -(P.w2 // 2), P.w2 - P.w2 // 2))),
                relation=lambda: not stock or on(lambda v: len(v["Y"]) == len(c["on"]) and all((v["Y"][a] == (v["newY"][x[1]] if x[0] == c["number"] else v["oldY"].get(x, -1))).all() for a, x in enumerate(c["on"]))
                                                 and (v["bare"] == (16 * (apply(ses["rec"]["A"], v["Y"] - v["m"]) + v["m2"]) + v["u2"]) % Q).all()),
                combinations=lambda: on(lambda v: set(v["oldY"]) == set(c["old"]) and len(shown["combos"]) == 2 and all((a == b).all() for a, b in zip(s.shown(c, j, v), shown["combos"]))),
                claim=lambda: c["number"] != 1 or on(lambda v: (dot(s.chi(c, j), v["share"].ravel()) + v["w"] - shown["y"]) % Q == 0))

    def label(s, c, prover, verifier, tag): return H("key tag", c["name"], prover, verifier, int(tag)) if s.form("hash only") else int(tag)

    @step("name", "shown")
    def batch_check(s, name, shown):
        c = s.ctx(name)
        ses, net, me = c["ses"], s.net, c["me"]
        if set(shown) != set(c["rest"]):
            raise Refused("fields")
        seeds = {j: s.heard(ses, j, ("seed", name)) for j in c["rest"]} if c["number"] == 1 else {}
        s.once(c, "check", "show")
        P = ses["P"]
        s.check(ses, last_check=lambda: ("spoiled", name) not in net.ideal and (c["g"] == net.added(c, "I", P.B + 3, 3)).all() and (c["hat"] == net.added(c, "I2", P.B2 + 4, 4)).all())
        for j in c["rest"]:
            s.statement(c, j, shown[j])
        c["shown"], c["digest"] = shown, H(name, c["g"], c["hat"], {**c["roots"], me: c["root"]}, {**shown, me: c["show"]})
        for j in c["rest"]:
            M = s.lists(c, {k: x[j] for k, x in c["M"].items()}, lambda x: ses["nonces"][x]["M"][j], [x[j] for x in ses["Ms"]])
            tags = [(comb(w, x) + c["M"][k][j][0]) % Q for w, x, k in zip(s.omega(c, me, M), M, ("five", "six"))]
            tau = None
            if seeds:
                tau = s.label(c, me, j, (dot(np.append(s.chi(c, me), 1), ses["rec"]["macs"][j]) + dot(weights(seeds[j][0], 0, BITS), s.pairs(c, me, j)[0][0, :, 0]) * -1 + seeds[j][1] * (c["nu"] + s.lie.get("nu", 0))) % Q)
            s.send(ses, j, ("echo", name), (c["digest"], s.lie.get("batch tags", lambda t, j: t)(tags, j), tau))
        return True

    @step("name")
    def batch_pass(s, name):
        c = s.ctx(name)
        ses, number = c["ses"], c["number"]
        got = {j: s.heard(ses, j, ("echo", name)) for j in c["rest"]}
        s.once(c, "pass", "check")
        s.check(ses, echo=all(x[0] == c["digest"] for x in got.values()))
        s.take_keys(ses=ses["name"])
        Ks = s.held(ses, "Ks")
        for j, (_, tags, tau) in got.items():
            Kj = s.lists(c, {k: x[j] for k, x in c["K"].items()}, lambda x: ses["nonces"][x]["K"][j], [x[j] for x in Ks])
            want = [(comb(w, x) + c["K"][k][j][0] + ses["D"][len(x)][:, None] * code(y)) % Q for w, x, k, y in zip(s.omega(c, j, Kj), Kj, ("five", "six"), c["shown"][j]["combos"])]
            s.check(ses, batch_tags=len(tags) == len(want) and all((a == b).all() for a, b in zip(want, tags)),
                    key_hash=lambda: number != 1 or tau == s.label(c, j, c["me"], (dot(np.append(s.chi(c, j), 1), ses["rec"]["keys"][j]) + ses["rec"]["delta"] * c["shown"][j]["y"] - c["E"][j]) % Q))
        s.items(c)
        ses["first"] = True
        for x, mark in ses["marks"].items():
            if mark == ("batch", number) or mark[0] == "batch" and not s.keeps("own locks"):
                ses["marks"][x] = "free"
        return True

    def items(s, c, mark="free"):
        ses, v, number = c["ses"], c["v"], c["number"]
        part = lambda t, k, i: {j: x[i] for j, x in t[k].items()}
        for i in range(c["new"]):
            xi = lambda t: {j: (8 * t["Y"][j][i] + t["u"][j][i]) % Q for j in c["rest"]} if c["apart"] else part(t, "xi", i)
            ses["nonces"].setdefault((number, i), dict(Y=v["newY"][i], u=v["newu"][i], g=c["g"][i], M=part(c["M"], "Y" if c["apart"] else "xi", i), K=part(c["K"], "Y" if c["apart"] else "xi", i), xi=((8 * v["newY"][i] + v["newu"][i]) % Q, xi(c["M"]), xi(c["K"]))))
            if ses["marks"].get((number, i), "new") == "new":
                ses["marks"][number, i] = mark
        for a, x in enumerate(c["on"]):
            ses["atts"].setdefault((number, a), dict(stage=0, nonce=x, hat=c["hat"][a], shift=c["shift"][a], m=v["m"][a], xi2=v["xi2"][a], **{k: (v[k][a], part(c["M"], k, a), part(c["K"], k, a)) for k in ("zeta", "bare")}))

    @step("name")
    def early(s, name):
        """Items of a batch that has not passed, for a signer that does not wait. Its new nonces are not free."""
        c = s.ctx(name)
        s.need(batch_passed=False)
        if "root" in c["done"]:
            s.items(c, "new")

    @step("name")
    def drop(s, name):
        c = s.ctx(name)
        c["dropped"] = True
        for x in c["old"] if not s.keeps("locks stay") else ():
            c["ses"]["marks"][x] = "free"

    # the attempt, refused unless it stands at this stage, or at a stage of again[1] with the rule again[0] dropped
    def at(s, ses, att, stage, again=None):
        a = s.held(ses["atts"], tuple(att))
        if a["stage"] != stage and (again is None or s.keeps(again[0]) or a["stage"] not in again[1]):
            raise Refused("order")
        return a

    @step("ses", "att", "ctx", "msg", "nonce?", "mu?")
    def sign(s, ses, att, ctx, msg, nonce=None, mu=None):
        ses, att = s.live(ses), tuple(att)
        a = s.at(ses, att, 0, ("unused", (1, 2, 3)))      # a second take starts the attempt anew
        fits = lambda k, S, x, m: m == msg and (k == ses["kid"] or not s.keeps("approval kid")) and (S == ses["S"] or not s.keeps("approval set")) and (x == ctx or not s.keeps("approval context"))
        found = [y for y in s.approved if fits(*y)]
        if nonce is not None and not s.keeps("nonce formed"):
            a["nonce"] = tuple(nonce)
        mark = ses["marks"][a["nonce"]]
        s.need(approved=bool(found), nonce_free=mark == "free")
        if not (mark == "spent" and s.keeps("spent is final") or mark[0] == "batch" and s.keeps("step 1 keeps locks")):
            ses["marks"][a["nonce"]] = att
        a.update(stage=1, approval=found[0] if found else None, mu=mu if mu and not s.keeps("mu formed") else mu_of(ses["rec"]["pk"], ctx, msg))
        return a["zeta"][0]

    @step("ses", "att", "total", "ct?")
    def second(s, ses, att, total, ct=None):
        ses = s.live(ses)
        a = s.at(ses, att, 1, ("first sum", (2,)))
        if total.min() < 0 or total.max() > 15 * ses["P"].T:
            raise Refused("form")
        w1 = (a["hat"] - total) % 16
        ct = ct if ct and not s.keeps("c formed") else challenge(a["mu"], w1)
        a.update(stage=2, w1=w1, ct=ct, chat=ntt(sample_in_ball(ct)), sums=[total])
        a["psi2"] = (a["xi2"] - 16 * ses["lam"][ses["me"]] * times(a["chat"], ses["share"][L:])) % Q
        return a["psi2"]

    def shut(s, ses, att, a):
        if (mark := ses["marks"][a["nonce"]]) == tuple(att) or mark[0] == "batch" and not s.keeps("close holds lock"):
            ses["marks"][a["nonce"]] = "free"
        a["stage"] = 9 if s.keeps("closed") else a["stage"]
        return "closed"

    @step("ses", "att", "total")
    def third(s, ses, att, total):
        ses = s.live(ses)
        a, P = s.at(ses, att, 2), ses["P"]
        if ((total < P.lo2) | (total >= P.hi2)).any() and s.keeps("low window") or hints(P, total, a["w1"], centre(times(a["chat"], ses["t0"]))) > OMEGA and s.keeps("hints"):
            return s.shut(ses, att, a)
        s.need(lock=ses["marks"][a["nonce"]] == tuple(att))
        ses["marks"][a["nonce"]] = "spent"
        a["stage"], a["sums"] = 3, a["sums"] + [total]
        a["psi"] = (ses["nonces"][a["nonce"]]["xi"][0] + 8 * ses["lam"][ses["me"]] * times(a["chat"], ses["share"][:L])) % Q
        return a["psi"]

    def folded(s, ses, a, j, lam, t, share):
        """Nine combinations of tags (t = 1) or keys (t = 2) of the three values."""
        w, xi = a["w"], ses["nonces"][a["nonce"]]["xi"][t][j]
        return comb(w[2], (xi + 8 * lam * times(a["chat"], share[0][j])) % Q), (comb(w[0], a["zeta"][t][j]) + comb(w[1], (a["bare"][t][j] - 16 * lam * times(a["chat"], share[1][j])) % Q)) % Q

    @step("ses", "att", "total", "named?")
    def fourth(s, ses, att, total, named=None):
        ses = s.live(ses)
        a, P = s.at(ses, att, 3), ses["P"]
        if ((total < P.lo) | (total >= P.hi)).any() and s.keeps("high window"):
            a["stage"] = 9
            return "rejected"
        a["stage"], a["sums"] = 4, a["sums"] + [total]
        seed = H("weights", ses["name"], att, a["mu"] if s.form("weights read mu") else 0, a["sums"] if s.form("weights read sums") else 0)
        a["w"] = named if named is not None and not s.form("weights formed") else weights(seed, 0, (3, NINE, 256))
        for j in ses["rest"]:
            s.send(ses, j, ("tags", att), s.lie.get("tags", lambda t, j, a: t)(s.folded(ses, a, j, ses["lam"][ses["me"]], 1, ses["Ms"]), j, a))
        return True

    @step("ses", "att", "own?", "only?")
    def fifth(s, ses, att, own=None, only=None):
        ses = s.live(ses)
        a = s.at(ses, att, 4)
        who = only if only is not None and not s.keeps("all partners") else ses["rest"]
        got = [s.heard(ses, j, ("tags", att)) for j in who]
        mine = own if own is not None and not s.keeps("own values") else (a["zeta"][0], a["psi2"], a["psi"])
        z, p2, p = (x - y for x, y in zip(a["sums"], mine))
        p2 = p2 - (ses["S"][0] in who) * a["shift"]
        keys, w, D = [s.folded(ses, a, j, ses["lam"][j], 2, ses["Ks"]) for j in who], a["w"], ses["D"]
        want = (sum(k[0] for k in keys) + D[22][:, None] * code(comb(w[2], p % Q))) % Q, (sum(k[1] for k in keys) + D[23][:, None] * code(comb(w[0], z % Q) + comb(w[1], p2 % Q))) % Q
        s.check(ses, tags=all(((sum(x[i] for x in got) - want[i]) % Q == 0).all() for i in (0, 1)))
        s.need(approval_spent=a["approval"] is None or a["approval"] in s.approved)
        if a["approval"] in s.approved:
            s.approved.remove(a["approval"])
        a["stage"] = 8
        return ses["nonces"][a["nonce"]]["u"], a["m"]

    @step("ses", "att")
    def close(s, ses, att):
        ses = s.live(ses)
        a = s.held(ses["atts"], tuple(att))
        s.need(close_taken=a["stage"] in (1, 2))
        return s.shut(ses, att, a)


class Coordinator(Party):
    @step("pk", "A", "t1", "ctx", "msg", "w1", "psi", "g", "c0", "u", "m", "t0?")
    def output(s, pk, A, t1, ctx, msg, w1, psi, g, c0, u, m, t0=None):
        """A hint stands where the high bits differ from w1. With t0 the hints are those of MakeHint in FIPS 204, which are the same in an honest run."""
        ct = challenge(mu_of(pk, ctx, msg), w1)
        z = centre((psi + g - u) * inv(8) - c0 - m)
        chat = ntt(sample_in_ball(ct))
        r = apply(A, z) - times(chat, t1 << D)
        h = (high_bits(r) != (w1 if t0 is None else high_bits(r - times(chat, t0)))).astype(int)
        sig = sig_encode(ct, z, h) if np.abs(z).max() < G1 and h.sum() <= OMEGA else None
        s.need(verify=lambda: verifies(pk, sig, ctx, msg))
        if sig is None:
            raise Refused("encoding")
        return sig


def verifies(pk, sig, ctx, msg):
    from cryptography.exceptions import InvalidSignature
    from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PublicKey
    try:
        return sig is not None and MLDSA65PublicKey.from_public_bytes(pk).verify(sig, msg, ctx or None) is None
    except InvalidSignature:
        return False


def stock(key, mu, y):
    """FIPS 204's loop on the nonce y: the signature, or None."""
    w = apply(key.A, y)
    ct = challenge(mu, high_bits(w))
    m = centre(times(ntt(sample_in_ball(ct)), np.concatenate([key.s, power2round(key.t)[1]])))
    z, v = y + m[:L], (w - m[L:L + K]) % Q
    h = (high_bits(v + m[L + K:]) != high_bits(v)).astype(int)
    fine = y.min() > -G1 and y.max() <= G1 and np.abs(z).max() < G1 - BETA and np.abs(centre(v - G * high_bits(v))).max() < G2 - BETA and h.sum() <= OMEGA
    return sig_encode(ct, z, h) if fine else None
