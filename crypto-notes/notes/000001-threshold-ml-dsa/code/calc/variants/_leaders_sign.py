"""The steps after the message for leaders_inputs_toy.py (Table C of proofs/leaders-joined.md)."""
from _leaders_batch import *


class Signer(Preparer):
    def approve(s, kid, ctx, msg):
        s.mem.setdefault("approved", set()).add((kid, ctx, msg))
        s.net.log.append(("approved", s.name, kid, ctx, msg))

    def holds(s, kid, ctx, msg):
        ok = s.mem.get("approved", set())
        s.need(approval=any(m == msg and (k == kid or not s.keeps("approval names the key")) and (c == ctx or not s.keeps("approval names the context")) for k, c, m in ok))

    def layer(s, key, su, l):
        if key["p"]["form"] != "joined":
            return su["pair"][l]
        return s.net.F(su["pair"][l], "layer", key["kid"], su["name"], sorted((l, su["j"])))

    @step("kid", "ctx", "msg", "su", "rid")
    def consent(s, kid, ctx, msg, su, rid):
        s.base((kid, su) in s.disk["admit"])
        if s.keeps("an approver holds the approval"):
            s.holds(kid, ctx, msg)
        key, w = s.disk["keys"][kid], s.disk["setups"][su]
        return {l: s.net.F(s.layer(key, w, l), "approve", rid, H(formatted(ctx, msg)), s.ends(w["j"], l)) for l in w["pair"]}

    def ends(s, a, b): return (a, b) if s.net_keeps("approval names in order") else sorted((a, b))

    def pad(s, *a):
        if len(a) > 4:
            return super().pad(*a)
        x, shape, what, v = a
        if not s.net_keeps("pads"):
            return np.zeros(shape, np.int64)
        j, label = x["su"]["j"], ("sign", x["d"], what, v if s.net_keeps("receiver in pads") else None)
        return sum(((1 if j < l else -1) * s.net.draw(s.layer(x["key"], x["su"], l), shape, Q, *label) for l in x["S"] if l != j), np.zeros(shape, np.int64)) % Q

    def term(s, x, point, what, v=None): return (weight(0, x["su"]["j"], tuple(x["S"])) * point + s.pad(x, point.shape, what, v)) % Q
    def chain(s, x, reply): x["d"] = H(x["d"], reply if s.net_keeps("replies in pads") else None)

    def serve(s, x, point, what):
        j = x["su"]["j"]
        x["mine"] = s.term(x, point(j), what, j)
        return {v: s.term(x, point(v), what, v) for v in x["S"] if v != j or not s.keeps("own term")}

    def live(s, rid, a, at):
        x = s.mem.get("atts", {}).get((rid, a))
        s.base(x)
        was, x["at"] = x["at"], x["at"] if at == 0 and x["at"] == 0 else "closed"
        s.need(once=was == at)
        return x

    def form(s, *pairs): s.need(form=all(isinstance(v, np.ndarray) and v.dtype != object and s.shaped(v, shape) for v, shape in pairs))
    def same(s, a, b): return bool((s.net.ev(a) == s.net.ev(b)[:len(a)]).all())

    @step("rid", "a", "ctx", "msg", "macs", "S?")
    def one(s, rid, a, ctx, msg, macs, S=None):
        x, n = s.live(rid, a, 0), s.net
        nonce, j, Mp = s.marks()[x["nonce"]], x["su"]["j"], formatted(ctx, msg)
        s.need(free_at_step_1=nonce["mark"] == "free")
        s.holds(x["key"].get("top", x["key"]["kid"]), ctx, msg)
        s.need(approvers_vouch=all(macs.get(l) == n.F(s.layer(x["key"], x["su"], l), "approve", rid, H(Mp), s.ends(l, j)) for l in x["approvers"] if l != j))
        for other in s.mem["atts"].values() if s.keeps("close others") else ():
            if other is not x and other["nonce"] == x["nonce"]:
                other["at"] = "closed"
        x["S"] = x["S"] if s.keeps("S from memory") or S is None else S
        x.update(at=1, Mp=Mp, d=H(rid if s.net_keeps("name in pads") else None, a if s.net_keeps("attempt in pads") else None, Mp if s.net_keeps("message in pads") else None), got=[])
        n.log.append(("took", s.name, rid, a, x["key"]["kid"], ctx, msg))
        return s.term(x, x["w1"], 1), s.serve(x, lambda v: x["z1"][v], 1)

    def stage(s, x):
        lo = sum(map(len, x["got"]))
        hi = lo + x["p"]["stages"][len(x["got"])]
        key = x["key"]
        s2 = (key["t"] - mat(s.net.matrix(key["rho"]), key["s1"])) % Q
        return s.term(x, (sum(y["x2"] for y in x["y"]) - 16 * times(x["c"], s2))[lo:hi] % Q, (2, lo))

    @step("rid", "a", "w1", "tag")
    def two(s, rid, a, w1, tag):
        x, n = s.live(rid, a, 1), s.net
        s.form((w1, (n.z.k, n.z.n)), (tag, (n.m,)))
        k = len(tag)
        s.need(tag_on_w1=lambda: s.same(tag + (x["mine"] + x["e1"])[:k], fmul(rows(w1, n.m), x["kappa"]).sum(0) % Q))
        x["c"], x["top"], x["at"] = n.challenge(n.public(x["key"]["rho"], x["key"]["t"]), x["Mp"], w1)[1], w1, 2
        s.chain(x, w1)
        return s.stage(x)

    @step("rid", "a", "part")
    def three(s, rid, a, part):
        x, n = s.live(rid, a, 2), s.net
        lo, sizes = sum(map(len, x["got"])), x["p"]["stages"]
        s.form((part, (sizes[len(x["got"])], n.z.n)))
        t1, t2, _ = tests(n, x["p"], n.split(x["key"]["t"])[1])
        x["got"].append(part)
        last, whole = len(x["got"]) == len(sizes), s.keeps("T2 on all stages")
        s.need(T1=t1(part), T2=(not last or t2(np.concatenate(x["got"]), x["top"], x["c"])) if whole else t2(part, x["top"], x["c"], lo))
        s.chain(x, part)
        if not last:
            x["at"] = 2
            return s.stage(x)
        nonce, c = s.marks()[x["nonce"]], ntt(x["c"] % Q)[:, None]
        s.need(free_at_step_3=nonce["mark"] == "free")
        nonce["mark"], x["at"] = "spent" if s.keeps("spend") else nonce["mark"], 3
        x["cs"] = lambda m: (c * m % Q).sum(0) % Q
        one = s.keeps("one element")
        out = s.term(x, (sum(y["x"] for y in x["y"]) + 8 * times(x["c"], x["key"]["s1"])) % Q, 3), s.serve(x, lambda v: (x["z2"][v] + x["cs"](x["sigma"][v])) % Q, 3)
        return out if one else out + ({v: s.term(x, x["z2"][v], 30, v) for v in x["S"] if v != x["su"]["j"]},)

    @step("rid", "a", "psi", "tag")
    def four(s, rid, a, psi, tag):
        x, n = s.live(rid, a, 3), s.net
        s.form((psi, (n.z.l, n.z.n)), (tag, (n.m,)))
        k, psi2, j = len(tag), np.concatenate(x["got"]), x["su"]["j"]
        eps = 0 if x["key"]["p"]["lasting"] else x["cs"](x["eps"])
        s.need(tag_on_psi=lambda: s.same(tag + (x["mine"] + x["e2"] + eps)[:k], fmul(n.ev(x["K"]), slots(psi, psi2)).sum(0) % Q), T3=tests(n, x["p"], None)[2](psi))
        s.chain(x, psi)
        if not s.corrupt:
            n.log.append(("release", rid, a, x["top"], x["c"], psi, psi2))
        out = {i + 1: (x["y"][i + 1]["own"][1], x["masks"][i]) for i, p in enumerate(x["leaders"]) if p == j}
        if [l for l in x["S"] if l not in x["leaders"]][:1] == [j]:
            out[0] = x["y"][0]["own"][1], x["y"][0]["mine"]
        out = {i: (u, (m + (s.lie == "mask")) % Q) for i, (u, m) in out.items()}
        return out, {i + 1: s.term(x, np.concatenate([x["y"][i + 1]["u"], x["y"][i + 1]["m"]]), (4, i)) for i, p in enumerate(x["leaders"]) if p not in x["S"]}


class Coordinator(Party):
    def __init__(s, net, rho, t):
        super().__init__(net, "coordinator")
        s.rho, s.t = rho, t

    @step("ctx", "msg", "w1", "psi", "g", "u", "m")
    def five(s, ctx, msg, w1, psi, g, u, m):
        n = s.net
        ct, c = n.challenge(n.public(s.rho, s.t), formatted(ctx, msg), w1)
        z = (psi + g - u) // 8 - Y0 - m
        sig = ct, z, fips.high_bits(np.asarray(mat(n.matrix(s.rho), z % Q) - times(c, n.split(s.t)[0] << n.z.d), np.int64)) != w1
        s.need(Verify=n.verify(s.rho, s.t, ctx, msg, sig))
        return sig


def unsound(n):
    """The referee: an honest signer released on values that are false, or that no pass of the stock signer gives."""
    for _, rid, a, w1, c, psi, psi2 in (y for y in n.log if y[0] == "release"):
        v = n.runs["values", rid][a]
        num = lambda y: np.asarray(y, np.int64) % Q
        true, true2 = num(v["x"] + 8 * times(c, v["key"].s1)), num(v["x2"] - 16 * times(c, v["key"].s2))
        if psi2.shape != true2.shape or (psi != true).any() or (psi2 != true2).any() or ((true + v["g"] - v["u"]) % 8).any() or not n.stock(v["key"], c, w1, (true + v["g"] - v["u"]) // 8 - Y0 - v["m"]):
            return True
    return False
