"""The signer of first_order_inputs.py: a batch in the order of section 2, with the tests of Table E (proofs/nunatak-ot.md). All other steps are those of carried_inputs.py."""
from _carried_drive import *

MASKS = ("five", "six")


class Early(Full):
    def join(s, **msg):
        name = Full.join(s, **msg)
        for d in s.ses[name]["D"].values() if name and s.lie.get("digits") else ():      # a corrupt verifier names its digits
            d[:] = np.maximum(d, 1)
        return name

    def tags(s, ses, label, x, lie=None): return None if label[-1] in s.lie.get("hold", ()) else Full.tags(s, ses, label, x, lie)

    def batch_join(s, **msg):
        name = Full.batch_join(s, **msg)
        if name and "joined" in s.lie:
            s.lie["joined"](s.ctxs[name])
        return name

    def batch_nonce(s, **msg):
        out = Full.batch_nonce(s, **msg)
        if out and "turn" in s.lie:      # the point moves by a multiple of q, and the dither or a second copy of it follows
            c = s.ctxs[msg["name"]]
            v, P = c["v"], c["ses"]["P"]
            v["X2"], v[s.lie.get("dither", "u2b")] = (v["X2"] + s.lie["turn"] * Q) % (16 * Q), (v["u2"] + s.lie["turn"]) % 16
            v["plain"] = index(v["X2"], P.B2)
            v["I2"] = (v["plain"] + (v["zeta"] << P.B2)) % 2 ** (P.B2 + 4)
        return out

    @step("name", "hat")
    def batch_root(s, name, hat):
        c = s.ctx(name)
        s.once(c, "root", "g")
        c["hat"], c["root"] = hat, s.net.commit((name, c["me"]), s.lie.get("matrix", lambda v: v)(c["v"]))
        return c["root"]

    def take(s, c, parts):
        """Keys on these blocks. The first ones are final."""
        for k in parts:
            if k not in c.setdefault("K", {}):
                c["K"][k] = s.keys(c["ses"], (c["number"], k))

    def has(s, c, parts): return all(("key", c["ses"]["name"], (c["number"], k), c["ses"]["lk"][j], s.lk) in s.net.ideal for k in parts for j in c["rest"]) and not s.take(c, parts)

    def waits(s, c, use):
        if "g" not in c["done"] or not s.corrupt and "root" not in c["done"]:
            raise Refused("order")
        s.need(roots_first="roots" in c["done"], new_keys_first=lambda: s.has(c, [k for k in c["parts"] if k not in MASKS]), mask_keys_first=lambda: s.has(c, MASKS),
               piece_waits=c["number"] != 1 or "turn" in c["done"], keys_first="Ks" in c["ses"])

    # Step 6: tags leave with the combinations.
    @step("name")
    def batch_show(s, name):
        out = Full.batch_show(s, name=name)
        if out is None:
            return None
        c = s.ctxs[name]
        ses = c["ses"]
        for j in c["rest"]:
            M = s.lists(c, {k: x[j] for k, x in c["M"].items()}, lambda x: ses["nonces"][x]["M"][j], [x[j] for x in ses["Ms"]])
            tags = [(comb(w, x) + c["M"][k][j][0]) % Q for w, x, k in zip(s.omega(c, c["me"], M), M, MASKS)]
            s.send(ses, j, ("tie", name), s.lie.get("batch tags", lambda t, j: t)(tags, j))
        return out

    @step("name", "shown")
    def batch_seen(s, name, shown):
        c = s.ctx(name)
        if set(shown) != set(c["rest"]) or any(set(x) != set(c.get("show", ())) for x in shown.values()):
            raise Refused("fields")
        s.once(c, "seen", "show")
        c["shown"] = shown
        return True

    @step("name")
    def batch_tags(s, name):
        c = s.ctx(name)
        ses = c["ses"]
        got = {j: s.heard(ses, j, ("tie", name)) for j in c["rest"]}
        s.take_keys(ses=ses["name"])
        Ks = s.held(ses, "Ks")
        s.take(c, c["parts"])
        s.once(c, "tags", "seen")
        for j, tags in got.items():
            Kj = s.lists(c, {k: x[j] for k, x in c["K"].items()}, lambda x: ses["nonces"][x]["K"][j], [x[j] for x in Ks])
            want = [(comb(w, x) + c["K"][k][j][0] + ses["D"][len(x)][:, None] * code(y)) % Q for w, x, k, y in zip(s.omega(c, j, Kj), Kj, MASKS, c["shown"][j]["combos"])]
            s.check(ses, batch_tags=len(tags) == len(want) == len(MASKS) and all((a == b).all() for a, b in zip(want, tags)))
        return True

    # Step 7: two hashes.
    def hashed(s, c, which, prover, verifier, tag):
        if not s.form("first hashed" if which == 1 else "second hashed"):
            return int(tag)
        return H("key tag", c["name"], prover, verifier, which if s.form("two labels") else 0, int(tag))

    def wanted(s, c, j): return (dot(np.append(s.chi(c, j), 1), c["ses"]["rec"]["keys"][j]) + c["ses"]["rec"]["delta"] * c["shown"][j]["y"] - s.held(c, "E")[j]) % Q

    def tau(s, c, h):
        seed, delta = s.heard(c["ses"], h, ("seed", c["name"]))
        return (dot(np.append(s.chi(c, c["me"]), 1), c["ses"]["rec"]["macs"][h]) - dot(weights(seed, 0, BITS), s.pairs(c, c["me"], h)[0][0, :, 0]) + delta * (c["nu"] + s.lie.get("nu", 0))) % Q

    @step("name")
    def key_first(s, name):
        c = s.ctx(name)
        s.once(c, "first", "seen", "turn")
        for j in c["rest"]:
            s.send(c["ses"], j, ("first", name), s.hashed(c, 1, j, c["me"], s.wanted(c, j)))
        return True

    @step("name")
    def key_answer(s, name):
        c = s.ctx(name)
        got = {h: (s.heard(c["ses"], h, ("first", name)), s.tau(c, h)) for h in c["rest"]}
        s.once(c, "answer", "show")
        for h, (first, tau) in got.items():
            s.check(c["ses"], first_hash=first == s.hashed(c, 1, c["me"], h, tau))
            s.send(c["ses"], h, ("second", name), s.lie.get("second", lambda c, h, first, x: x)(c, h, first, s.hashed(c, 2, c["me"], h, tau)))
        return True

    def statement(s, c, j, shown):
        ses = c["ses"]
        P, first, on, adder = ses["P"], j == ses["S"][0], lambda claim: s.net.proves(c["roots"][j], (c["name"], j), claim), s.net.ideal[c["name"], ses["lk"][j]]
        within = lambda x, lo, n: x.size == 0 or lo <= x.min() and x.max() < lo + n
        stock, one = P.form == "stock", s.form("one dither")
        u, u2 = (lambda v: v["newu"] if one else v.get("ub", v["newu"])), (lambda v: v["u2"] if one else v.get("u2b", v["u2"]))
        point = lambda v: (xi := (8 * v["newY"] + v["newu"]) % Q) + Q * ((u(v) - xi) % 8)      # q is 1 modulo 8
        reach = lambda w: w if s.form("exact weights") else 1 << (w - 1).bit_length()
        named = lambda v: all((v["Y"][a] == (v["newY"][x[1]] if x[0] == c["number"] else v["oldY"].get(x, -1))).all() for a, x in enumerate(c["on"]))
        s.check(ses, tie=lambda: on(lambda v: (v["I"] == adder["I"]).all() and (v["I2"] == adder["I2"]).all()),
                slack=lambda: on(lambda v: near(point(v) + first * P.sigma, v["I"], P.B, 8) and near(v["X2"] + first * P.sigma2, v["plain"], P.B2, 16) and (v["X2"] % Q == (v["bare"] + first * c["shift"]) % Q).all()
                                 and (v["X2"] % 16 == (u2(v) + first * P.o) % 16).all() and ((v["plain"] + (v["zeta"] << P.B2)) % 2 ** (P.B2 + 4) == v["I2"]).all()),
                ranges=lambda: on(lambda v: within(v["newu"], 0, 8) and within(u(v), 0, 8) and within(v["u2"], 0, 16) and within(u2(v), 0, 16) and within(v["zeta"], 0, 16) and all(within(x, 0, 8) for x in v["oldu"].values())
                                  and (not stock or within(v["m"], -(P.w // 2), reach(P.w)) and within(v["m2"], -(P.w2 // 2), reach(P.w2)))),
                relation=lambda: not stock or on(lambda v: len(v["Y"]) == len(c["on"]) and (v["bare"] == (16 * (apply(ses["rec"]["A"], v["Y"] - v["m"]) + v["m2"]) + v["u2"]) % Q).all()),
                named_nonce=lambda: not stock or on(named),
                combinations=lambda: on(lambda v: set(v["oldY"]) == set(c["old"]) and len(shown["combos"]) == len(MASKS) and all((a == b).all() for a, b in zip(s.shown(c, j, v), shown["combos"]))),
                claim=lambda: c["number"] != 1 or on(lambda v: (dot(s.chi(c, j), v["share"].ravel()) + v["w"] - shown["y"]) % Q == 0))

    # Step 8.
    @step("name", "combos?", "ys?")
    def batch_check(s, name, combos=None, ys=None):
        c = s.ctx(name)
        ses, net, one = c["ses"], s.net, c["number"] == 1
        second = {j: s.heard(ses, j, ("second", name)) for j in c["rest"]} if one else {}
        s.once(c, "check", "tags", *(("first", "answer") if one else ()))
        s.check(ses, key_hash=all(x == s.hashed(c, 2, j, c["me"], s.wanted(c, j)) for j, x in second.items()),
                last_check=lambda: ("spoiled", name) not in net.ideal and (c["g"] == net.added(c, "I", ses["P"].B + 3, 3)).all() and (c["hat"] == net.added(c, "I2", ses["P"].B2 + 4, 4)).all())
        for j in c["rest"]:
            shown = dict(c["shown"][j])
            if not s.keeps("same combinations") and j in (combos or {}):
                shown["combos"] = combos[j]
            if one and not s.keeps("same y") and j in (ys or {}):
                shown["y"] = ys[j]
            s.statement(c, j, shown)
        c["fine"] = True
        return True

    @step("name")
    def batch_echo(s, name):
        c = s.ctx(name)
        s.need(echo_after_tests="fine" in c)
        s.once(c, "echo", "seen")
        c["digest"] = H(name, c["g"], c["hat"], {**c["roots"], c["me"]: c["root"]}, {**c["shown"], c["me"]: c["show"]})
        for j in c["rest"]:
            s.send(c["ses"], j, ("echo", name), c["digest"])
        return True

    @step("name")
    def batch_pass(s, name):
        c = s.ctx(name)
        ses, number = c["ses"], c["number"]
        got = [s.heard(ses, j, ("echo", name)) for j in c["rest"]]
        s.held(c, "fine")
        s.once(c, "pass", "echo")
        s.check(ses, echo=all(x == c["digest"] for x in got))
        s.items(c)
        ses["first"] = True
        for x, mark in ses["marks"].items():
            if mark == ("batch", number) or mark[0] == "batch" and not s.keeps("own locks"):
                ses["marks"][x] = "free"
        return True

    # Records of a key that has moved.
    def reads(s, name):
        ses = s.ses.get(name)
        if ses and "share" in ses and not s.corrupt and not s.keeps("own record"):      # it looks its share up by the public key
            ses["share"] = [x for x in s.store.values() if x["pk"] == ses["rec"]["pk"]][-1]["share"]

    def second(s, **msg): return s.reads(msg.get("ses")) or Full.second(s, **msg)
    def third(s, **msg): return s.reads(msg.get("ses")) or Full.third(s, **msg)

    def erase(s, kid):
        """A word of the caller."""
        del s.store[kid]
        for ses in s.ses.values():
            if ses["kid"] == kid and s.keeps("erase ends"):
                ses["dead"] = True


class Ordered(Session):
    def batch(r, new=3, na=6, carry=(), stop=None, number=None, on=None, named=None, early=None, move=0, late=None, copies=None, ahead=()):
        """One batch in the order of section 2. late runs after coin 2 and before the roots of the cheaters, copies gives other copies for the last check, and ahead lists signers that are asked for their echo before their tests."""
        if r.name is None:
            return None
        r.n = number = number or r.n + 1
        pool = list(carry) + [(number, i) for i in range(new)]
        ask = on or (lambda j: [pool[a % len(pool)] for a in range(na)])
        names = set(r.each(lambda j, p: p.batch_join(ses=r.name, number=number, new=new, on=ask(j))).values())
        if len(names) != 1 or None in names:
            return None
        b, net = names.pop(), r.net
        c = r.ps[r.good[0]].ctxs[b]
        P, key, run = c["ses"]["P"], number == 1, lambda what, **kw: r.fine(r.each(lambda j, p: getattr(p, what)(name=b, **kw)))
        send = lambda: r.each(lambda j, p: p.key_send(name=b, **({} if named is None or p.corrupt else dict(named=named))))
        if stop == "join":
            return b
        if key and not early and not (r.fine(send()) and stop != "turn" and (run("key_turn") or named is not None)):
            return b if stop else None
        g = (net.added(c, "I", P.B + 3, 3) + move) % 8
        run("batch_nonce", g=g)
        hat = net.added(c, "I2", P.B2 + 4, 4)
        roots = {j: p.batch_root(name=b, hat=hat) for j, p in r.ps.items() if not (late and p.corrupt)}
        hand = lambda: r.each(lambda j, p: p.batch_roots(name=b, roots=r.but(roots, j)))
        if not late:
            hand()
        for i in range(new):
            r.true[number, i] = {j: p.ctxs[b]["v"]["newY"][i] for j, p in r.ps.items()}, g[i]
        for a in range(na):
            r.true["att", number, a] = {j: p.ctxs[b]["v"] for j, p in r.ps.items()}
        if stop == "coin" or not toss(r.ps, b, "tie", early and (lambda coin, _: early(coin, b))):
            return b if stop else None
        if late:
            late(b)
            roots.update({j: p.batch_root(name=b, hat=hat) for j, p in r.ps.items() if p.corrupt})
            hand()
        if key and early and not (r.fine(send()) and run("key_turn")):
            return None
        r.shown = shown = r.each(lambda j, p: p.batch_show(name=b))
        fine = r.fine(shown) and r.fine(r.each(lambda j, p: p.batch_seen(name=b, shown=r.but(shown, j))))
        asked = {j for j in ahead if fine and r.ps[j].batch_echo(name=b)}
        tags = fine and r.each(lambda j, p: p.batch_tags(name=b))
        if not fine or not (r.fine(tags) or asked) or key and not (run("key_first") and run("key_answer")) or stop == "check":
            return b if stop else None
        checked = r.each(lambda j, p: p.batch_check(name=b, **(copies(b) if copies and not p.corrupt else {})))
        if not (r.fine(checked) or asked) or stop == "pass":
            return b if stop else None
        [p.batch_echo(name=b) for j, p in r.ps.items() if j not in asked]
        r.passed = r.each(lambda j, p: p.batch_pass(name=b))
        if not r.fine(r.passed):
            return None
        r.atts += [(number, a) for a in range(na)]
        return b
