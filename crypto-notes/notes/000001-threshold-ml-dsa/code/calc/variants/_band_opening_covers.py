"""Band opening on additive shares with all parties but one corrupt (proofs/band-opening.md).

A row has six keys and carries values. A check opens delta less a veil, and a cover is a shared random matrix times the veil plus the reply, which cancels on true values.
The last part is an engine with six keys for a batch and a check by commit and open, for the rules on refusals and open checks.
"""
from _band_opening_world import *


class Covered(Signer):
    one = property(lambda s: int(s.j == 1))

    def rows(s, x, name, value, at=slice(None), factor=None):
        """This party's share of the sum of key times error, over the rows at."""
        key, mac = x["rows"][name, "key"][:, at], x["rows"][name, "mac"][:, :, at]
        own = mac[0] if factor is None else mac[0] + factor * mac[1] % Q
        return ((own - key * value % Q) % Q).sum(1) % Q

    def early(s, x):
        psi, c = x["psi"], np.tile(fwd(x["c"]), 5)
        tilde = (psi[N1:] - 2 * times(matrix(s.disk["key"]["rho"]), psi[:N1]) + 16 * by(x["c"], s.disk["key"]["t"])) % Q
        parts = dict(E=s.rows(x, "E", x["digits"]), psi=s.rows(x, "psi", fwd(psi[:N1]), factor=8 * c % Q), x=s.rows(x, "x", tilde))
        return sum((v for name, v in parts.items() if s.holds(name + " rows")), zeros(6)) % Q

    def cover(s, x, k, reply, n):
        K, Kphi = x["rows"]["K", k][:n], x["rows"]["Kphi", k][:n]
        return (Kphi + (K * reply % Q).sum(1)) % Q if s.holds("cover %d" % k) else 0

    @step("sid", "a", "msg")
    def request(s, sid, a, msg):
        r, x = s.admit(sid, a, msg, None)
        x["rows"], x["at"] = {k: v[s.j] for k, v in s.net.boxes[sid].rows[a].items()}, 3
        return dict(vec=x["E"])

    @step("sid", "a", "value")
    def step4(s, sid, a, value):
        r, x = s.run(sid, a, 3)
        s.must(form(value, 308) and value.max() < 16**5 and value[-1] < 16)
        s.challenge(r, x, value, None)
        x["digits"], x["at"] = value, 4
        return dict(vec=s.responses(r, x, None))

    @step("sid", "a", "value")
    def check5(s, sid, a, value):
        r, x = s.run(sid, a, 4, "once_reply")
        s.must(form(value, N1 + N2))
        s.doubt(r, x, value, {})
        x["delta"], x["at"] = s.early(x), 9 if x["stopped"] else 5
        return dict(vec=None if x["stopped"] else (x["delta"] - x["rows"]["phi", 5]) % Q)

    @step("sid", "a", "value")
    def step5(s, sid, a, value):
        r, x = s.run(sid, a, 5)
        s.must(form(value, 6))
        x["at"] = 6
        return dict(vec=(x["mask"][x["band"]] + s.cover(x, 5, value, len(x["band"]))) % Q)

    @step("sid", "a", "value")
    def check6(s, sid, a, value):
        r, x = s.run(sid, a, 6)
        s.must(len(value) == len(x["band"]) == 0 or form(value, len(x["band"])))
        x["at"] = 7 if s.verdict(x, value, None) else 9
        band = s.rows(x, "mask", value, x["band"]) if s.holds("band in check 6") else 0
        first = x["delta"] if s.holds("first check in check 6") else 0
        return dict(vec=(first + band - x["rows"]["phi", 6]) % Q if x["ok"] else None)

    @step("sid", "a", "value")
    def step6(s, sid, a, value):
        r, x = s.run(sid, a, 7)
        s.must(form(value, 6))
        x["at"] = 9
        return dict(vec=(x["mask"][:N1] + s.cover(x, 6, value, N1)) % Q)


class Covers(World):
    kind = Covered

    def share(n, x):
        out = {j: n.rng.integers(0, Q, x.shape) for j in n.S[1:]}
        return {1: (x - sum(out.values())) % Q, **out}

    def value(n, out): return None if not out or out[1]["vec"] is None else sum(v["vec"] for v in out.values()) % Q

    def prepare(n):
        """The box also deals rows, veils and covers."""
        a, own, draw = super().prepare(), n.p[1].holds, lambda *s: n.rng.integers(0, Q, s)
        at, rows = n.box.att[a], {}
        mask = (at["rest"] + TOP * (at["a"] < HALF)) % Q
        top = (at["xi"] + 8 * mask[:N1]) % Q
        carried = dict(E=[packed(at["E"] - 1, 16, 5)], psi=[fwd(top), fwd(n.s1)], x=[(at["x"] + 16 * mask[N1:] - 2 * times(n.A, top)) % Q], mask=[mask])
        for name, vals in carried.items():
            key = draw(6, len(vals[0])) if name != "mask" or own("keys for each mask") else np.repeat(draw(6, 1), N1 + N2, 1)
            rows[name, "key"], rows[name, "mac"] = n.share(key), n.share(np.array([key * v % Q for v in vals]))
        phi = draw(6)
        for k, size in ((5, WIDE["cap"]), (6, N1)):
            phi, K = draw(6) if own("own veil") else phi, draw(size, 6)
            K[size if own("size of cover") else 640:] = 0
            rows["phi", k], rows["K", k], rows["Kphi", k] = n.share(phi), n.share(K), n.share((K * phi % Q).sum(1) % Q)
        n.box.rows = {**getattr(n.box, "rows", {}), a: rows}
        return a

    def finish(n, a, msg, lie=None, upto=6):
        lie, v = lie or {}, dict(a=a, msg=msg, t=n.t)
        v["go"] = go = lambda name, value: n.value(n.each(name, sid=n.sid, a=a, value=value))
        told = lambda k, true: lie[k](v) if k in lie else true
        if (d := n.value(n.each("request", sid=n.sid, a=a, msg=msg))) is None:
            return v
        v["digits"] = d
        d = told("w1", d)
        v["w1"] = high(d, n.told(a))
        v["ct"] = challenge(mu_of(n.rho, n.t, msg), v["w1"])
        v["c"], v["psi"] = sample_in_ball(v["ct"]), go("step4", d)
        for name, out, k in (("check5", "d5", "psi"), ("step5", "band", "d5"), ("check6", "d6", "band"), ("step6", "m", "d6"))[:2 * upto - 8]:
            v[out] = go(name, told(k, v[k]))
            if v[out] is None:
                v.pop(out)
                break
        return v


def weights(sid, a, k, value): return stream(6 * len(value), sid, a, k, value).reshape(6, -1)


class Keyed(Signer):
    """An opening is true once the committed shares of a check sum to zero."""
    one, shift = property(lambda s: int(s.j == 1)), 0

    def live(s, sid, a):
        r, x = s.run(sid, a)
        s.must(s.corrupt or not (x.get("dead") or r.get("dead")), "ended")
        return r, x

    @step("sid", "a", "msg")
    def request(s, sid, a, msg):
        s.live(sid, a)
        r, x = s.admit(sid, a, msg, None)
        x["mac"], x["at"] = {k: v[s.j] for k, v in s.net.boxes[sid].macs[a].items()}, 3
        x["shown"] = x["mac"]["E"]
        return dict(vec=x["E"])

    @step("sid", "a", "value")
    def commit(s, sid, a, value):
        r, x = s.live(sid, a)
        s.must("chk" not in x and len(value) == x["shown"].shape[1])
        s.need(one_open_check=not any("chk" in y for y in r["att"].values()))
        part = ((x["shown"] - x["mac"]["key"][:, None] * value % Q) % Q * weights(sid, a, x["at"], value) % Q).sum(1)
        x["chk"] = dict(value=value, part=(part - s.shift) % Q, rnd=s.fresh())
        return dict(com=H(sid, a, x["at"], s.j, x["chk"]["rnd"], x["chk"]["part"]))

    @step("sid", "a", "coms")
    def reveal(s, sid, a, coms):
        r, x = s.live(sid, a)
        s.must("coms" not in x["chk"], "order")
        x["chk"]["coms"] = coms
        return dict(open=(x["chk"]["rnd"], x["chk"]["part"]))

    @step("sid", "a", "opened")
    def go(s, sid, a, opened):
        r, x = s.live(sid, a)
        c, m = x.pop("chk"), x["mac"]
        ok = set(opened) == set(r["S"]) and np.array_equal(opened[s.j][1], c["part"]) and all(H(sid, a, x["at"], j, *opened[j]) == c["coms"][j] for j in r["S"])
        if not s.corrupt and not (ok and not (sum(v for _, v in opened.values()) % Q).any()):
            (r if s.keeps("refusal ends all under the key") else x)["dead"] = True
            raise Refused("true")
        x["at"] += 1
        if x["at"] == 4:
            s.challenge(r, x, c["value"], None)
            A, up = matrix(s.disk["key"]["rho"]), np.r_[np.full(N1, 8), np.full(N2, 16)]
            x["shown"] = np.array([np.r_[m["xi"][i] + 8 * by(x["c"], m["s1"][i]), m["x"][i] - 16 * by(x["c"], (m["key"][i] * r["t"] - times(A, m["s1"][i])) % Q)] + up * m["mask"][i] for i in range(6)]) % Q
            return dict(vec=s.responses(r, x, None))
        if x["at"] == 5:
            s.doubt(r, x, c["value"], {})
            x["shown"] = m["mask"][:, x["list"]]
            return dict(vec=x["mask"][x["list"]])
        return dict(vec=x["mask"][:N1] if s.verdict(x, c["value"], None) else None)


class OneKey(Covers):
    kind = Keyed

    def prepare(n):
        a = World.prepare(n)
        at = n.box.att[a]
        if not hasattr(n.box, "key"):
            n.box.key, n.box.macs = n.rng.integers(0, Q, 6), {}
            n.box.parts = n.share(n.box.key)
        vals = dict(E=packed(at["E"] - 1, 16, 5), xi=at["xi"], x=at["x"], mask=(at["rest"] + TOP * (at["a"] < HALF)) % Q, s1=n.s1 % Q)
        n.box.macs[a] = dict(key=n.box.parts, **{k: n.share(n.box.key[:, None] * v % Q) for k, v in vals.items()})
        return a

    def checked(n, a, k, true, told, key=0, end=True):
        n.error = ((true - told) % Q * weights(n.sid, a, k, told) % Q).sum(1) % Q
        for j in n.bad[:1]:
            n.p[j].shift = key * n.error % Q
        if (coms := n.each("commit", sid=n.sid, a=a, value=told)) is None:
            return None
        opened = {j: v["open"] for j, v in n.each("reveal", sid=n.sid, a=a, coms={j: v["com"] for j, v in coms.items()}).items()}
        n.total = sum(v for _, v in opened.values()) % Q
        return n.value(n.each("go", sid=n.sid, a=a, opened=opened)) if end else None

    def finish(n, a, msg, psi=None, key=0):
        v = dict(a=a, msg=msg, t=n.t)
        if (d := n.value(n.each("request", sid=n.sid, a=a, msg=msg))) is None:
            return v
        v["w1"] = high(d, n.told(a))
        v["ct"] = challenge(mu_of(n.rho, n.t, msg), v["w1"])
        v["c"], v["psi"] = sample_in_ball(v["ct"]), n.checked(a, 3, d, d)
        if v["psi"] is not None and (band := n.checked(a, 4, v["psi"], v["psi"] if psi is None else psi, key)) is not None and (m := n.checked(a, 5, band, band)) is not None:
            v["m"] = m
        return v
