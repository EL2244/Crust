"""The coordinator of plain_forms_inputs.py. It holds no secret. Hooks change what it hands on, and plays read the state of corrupt parties only, but for two that say so."""
from _plain_forms_sign import *

SIGNED = []
number = lambda bits: (bits.astype(np.int64) << np.arange(len(bits))[:, None]).sum(0)


class Stop(Exception):
    pass


class Group:
    def __init__(g, net, kind, f=1, bad=None, anchored=True, **kw):
        p = profile(kind, f, **kw)
        g.net, g.prof, g.f, N = net, p, f, p["N"]
        net.bad, net.key = set(range(N - f + 1, N + 1) if bad is None else bad), Key(net.rng)
        g.key, g.kid, g.seen, g.count = net.key, H("kid", p, net.key.rho, net.key.t), {}, 0
        seeds, pairs, covers = ({x: net.rng.bytes(32) for x in xs} for xs in (combinations(range(1, N + 1), f), combinations(range(1, N + 1), 2), family(p) if p.get("anchors") and anchored else ()))
        share = lambda s, c, j: (s + sum(x * j ** (i + 1) for i, x in enumerate(c))) % Q
        c1, c2 = net.rng.integers(0, Q, (f, NZ)), net.rng.integers(0, Q, (f, NW))
        g.p = {j: Holder(net, j, j in net.bad) for j in range(1, N + 1)}
        g.ok = all([x.take(profile=p, kid=g.kid, number=j, rho=g.key.rho, t=g.key.t, s1=share(g.key.s1, c1, j), s2=share(g.key.s2, c2, j), seeds={U: k for U, k in seeds.items() if j not in U},
                           pairs={l: pairs[min(j, l), max(j, l)] for l in g.p if l != j}, covers={x: k for x, k in covers.items() if j in x}) for j, x in g.p.items()])
        g.S, g.prep, g.rule = list(range(p["M"] - p["T"] + 1, p["M"] + 1)), list(range(1, p["M"] + 1)), Holder(Net(0, net.drop), 0)
        g.rule.p, g.rule.f = p, f

    def ask(g, who, name, **kw):
        """One step at each of these parties. A field that is a function gives each party a value of its own."""
        out = {j: getattr(g.p[j], name)(**{k: v(j) if callable(v) else v for k, v in kw.items()}) for j in who}
        return None if any(x is None for x in out.values()) else out

    def all(g, name, **kw):
        out = g.ask(g.prep, name, **kw)
        if out is None:
            raise Stop
        return out

    def batch(g, attempts=({},), on=lambda stage, x: x, more=None, **extra):
        """The names of the attempts, or None if the batch did not pass at all honest preparers."""
        p, prep, add = g.prof, g.prep, lambda out: {d: sum(x[d] for x in out if d in x) % Q for d in {d for x in out for d in x}}
        salts = g.ok and g.ask(prep, "salt", kid=g.kid)
        if not salts or not g.ask(prep, "join", kid=g.kid, prep=prep, S=g.S, attempts=list(attempts), salts=list(salts.values()), **extra):
            for x in g.p.values():
                x.work = None
            return None
        rid, log = H("name", g.kid, prep, g.S, list(attempts), list(salts.values()), extra.get("owners")), {}
        try:
            one = g.all("first")
            twins = p.get("joint") == "twins"
            deals = twins and on("deals", g.all("deal"))
            two = g.all("second", lists=on("lists", {(a, v, j): x for j, o in one.items() for (a, v), x in o["lists"].items()}), sums=on("squares", add([o["terms"] for o in one.values()])))
            cubes = add([o["terms"] for o in two.values()])
            if twins:
                slots = lambda out: {d: np.stack([fit({j: x[d] for j, x in out.items()}, len(out) - 1, at=-i)[0] for i in range(p["kappa"])], 1).reshape(-1) for d in out[prep[0]]}
                notes = g.all("slices", slices=lambda j: {l: x[j] for l, x in deals.items() if l != j})
                log["lists"] = lists = on("form", g.all("form", notes=list(notes.values())))
                log["alpha"] = {(d, use): g.p[prep[-1]].alpha(d, use, n) for d, use, n in g.p[prep[-1]].uses()[:-1]}
                log["squares"] = sq = g.all("squares", lists={j: x["points"] for j, x in lists.items()}, macs=lambda j: {l: x["macs"][j] for l, x in lists.items() if l != j})
                log["replies"] = on("squares", slots(sq))
                log["cubes"] = cubes = slots(g.all("cubes", sums=log["replies"]))
            opened = g.net.opened(rid)
            told = on("opened", dict(opened))
            terms = g.all("third", sums=on("cubes", cubes), opened=told)
            sums, plan = on("difference", add(terms.values())), g.net.runs[rid]["plan"]
            for a, at in plan["atts"].items():
                gg = told.get(at["nonce"], g.seen.get(at["nonce"]))
                g.seen[at["nonce"]], D = gg, (sums[a] + times_a(g.key.A, (gg * I8 - G + p.get("c0", 0)) % Q) + G2 - p.get("c2", 0)) % Q
                J = (32 * D * 2 ** p["b2"] + Q) // (2 * Q)
                g.seen[rid, a] = dict(g.rule.roles(prep, g.S, a), g=gg, D=D, J=J, rest=16 * D - J * Q / 2 ** p["b2"], nonce=at["nonce"], blocks=at["blocks"], log=log,
                                      tops={k: told[at[k]] for k in ("eta", "eta2") if k in at}, true={k: opened[at[k]] for k in ("eta", "eta2") if k in at})
                g.seen[rid, a]["owners"] = at["owners"]
            given = more({a: g.seen[rid, a] for a in sums}) if more else {}
            for a in given.get("J", ()):
                g.seen[rid, a].update(J=given["J"][a], rest=given["rest"][a])
            good = g.all("fourth", sums=sums, **given) and g.all("verdict")
            for a in sums:
                g.seen[rid, a]["last"] = good[prep[-1]]
        except Stop:
            good = None
        for x in g.p.values():
            x.work = None
        return [(rid, a) for a in range(len(attempts))] if good else None

    def approve(g, who=None):
        g.count += 1
        msg = b"message %d" % g.count
        for j in who or g.p:
            g.p[j].approve(g.kid, msg)
        return msg

    def start(g, att, msg, who=None):
        """Step 1. It gives the sum of the terms for the top."""
        out, at = g.ask(who or g.S, "top", att=att, msg=msg), g.seen[att]
        if not out:
            return None
        at.update(msg=msg, mu=fips.message_rep(g.key.pk, msg), sent=out)
        if isinstance(out[g.S[-1]], dict):
            runs = [np.bitwise_xor.reduce([out[j][r] for j in run]) if set(run) <= set(out) else None for r, run in enumerate(at["runs"])]
            at["top parts"] = runs
            return None if any(x is None for x in runs) else number(np.concatenate(runs, 1))
        return number(np.bitwise_xor.reduce(list(out.values())))

    def told(g, att, W):
        at = g.seen[att]
        w1 = (W + (at["J"] >> g.prof["b2"])) % 16
        ct = challenge(g.prof["hash"], at["mu"], w1)
        c = fips.sample_in_ball(ct)
        at.update(W=W, w1=w1, ct=ct, c=c, e=centre(times_c(c, g.key.t0 % Q)))
        return at

    def opened(g, att, W, **kw):
        """Step 2 with wide masks. It gives the two vectors of sums."""
        at, out = g.told(att, W if not callable(W) else W(g.S[-1])), g.ask(g.S, "open", att=att, W=W, **kw)
        if not out:
            return None
        at["open"], sums = out, [np.zeros(NZ, np.int64), np.zeros(NW, np.int64)]
        for r, run in enumerate(at["runs"]):
            for vec in (0, 1):
                a, b = g.prof["parts"][vec][at["opens"][r]]
                x = sum(out[j].get((r, vec), 0) for j in run) % Q
                at.setdefault("apart", {})[r, vec] = x
                sums[vec][a:b] = x.sum(0) % Q if np.ndim(x) > 1 else x
        at["sums"], at["delta"] = sums, [sums[0], (sums[1] + 16 * at["D"]) % Q]
        return sums

    def rest(g, atts, on=lambda stage, x: x, skip=(), **kw):
        """Steps 3 to 5 for attempts side by side. It gives, for each release, the response that the coordinator reads."""
        S, to = g.S, lambda out, key: lambda j: {l: x[key] if key == "points" else x[key][j] for l, x in out.items() if l != j}
        macs = g.ask(S, "seal", atts=atts, sums=on("sums", [g.seen[x]["sums"] for x in atts]))
        pts = macs and ("points" in skip or on("points", g.ask(S, "points", atts=atts, macs=lambda j: {l: x[j] for l, x in macs.items() if l != j})))
        band = pts and ("band" in skip or g.ask(S, "band", atts=atts, **(dict(lists={}, macs={}) if pts is True else dict(lists=to(pts, "points"), macs=to(pts, "macs"))), **kw))
        if not band:
            return {}
        return g.accept(*on("band", (atts, lambda j: {}, lambda j: {}) if band is True else (band[S[0]]["atts"], to(band, "points"), to(band, "macs"), band)))

    def accept(g, atts, lists, macs, band=None):
        out, z = {j: g.p[j].accept(atts=atts(j) if callable(atts) else atts, lists=lists(j), macs=macs(j)) or {} for j in g.S}, {}
        for att in {x for o in out.values() for x in o}:
            at = g.seen[att]
            if all(att in out.get(j, ()) for j in at["owners"]):
                z[att] = centre(((at["delta"][0] - sum(out[j][att] for j in at["owners"]) + at["g"]) * I8 - G + g.prof["c0"]) % Q)
        return z

    def short(g, att, msg, on=lambda stage, x: x):
        """An attempt with short masks. It gives the response, or None."""
        p, W = g.prof, g.start(att, msg)
        if W is None:
            return None
        at, reply = g.told(att, on("top", W)), W
        at["low"], at["stage"] = [], 0
        for i in range(p["stages"] + 1):
            out = g.ask(g.S, "next", att=att, reply=reply)
            if not out:
                return None
            reply, at["stage"] = sum(x["term"] for x in out.values()) % Q, i + 1
            at["low"].append(reply)
        at["psi"], at["early"] = reply, {j: x.get("early") for j, x in out.items()}
        out = g.ask(g.S, "release", att=att, psi=reply)
        return out and g.response(at, out)

    def response(g, at, out):
        p = g.prof
        V = sum(x["term"] for x in out.values()) % (Q if p["I"] > 1 else 1 << (8 * p["P"] * p["W"] - 1).bit_length())
        for j in out[g.S[0]]["bits"]:
            bits = np.bitwise_xor.reduce([x["bits"][j] for x in out.values()]).astype(np.int64)
            at["helped"] = (np.array(g.rule.weights(""), np.int64)[:, None] * bits[3:]).sum(0)
            V = V + number(bits[:3]) + 8 * at["helped"]
        return centre(((at["psi"] + at["g"] - V) * I8 - G + p["c0"]) % Q)

    def attempt(g, att, msg, on=lambda stage, x: x, **kw):
        if g.prof["kind"] == "short":
            return g.short(att, msg, on)
        W = g.start(att, msg)
        return None if W is None or g.opened(att, on("top", W)) is None else g.rest([att], on, **kw).get(att)

    def free(g, att):
        """The items of an attempt with short masks that did not open."""
        at = g.seen[att]
        return {x[2:]: x for x in at["blocks"][at["stage"]:] + [at["nonce"]] * (at["stage"] <= g.prof["stages"])}

    # Judges. They read the truth.

    def stock(g, att): return g.key.stock(g.prof, g.seen[att]["mu"], g.net.atts[att]["y"])

    def foreign(g, att, z):
        """The response is the true one for the challenge of the attempt, and the loop of FIPS 204 on this nonce does not give it."""
        at = g.seen[att]
        if z is None or not np.array_equal(z % Q, (g.net.atts[att]["y"] + times_c(at["c"], g.key.s1)) % Q):
            return False
        own = g.stock(att)
        return own is None or own[0] != at["ct"]

    def beyond(g, att, z, mask=0):
        """The response is true, and with its mask added it leaves the public range of the nonce. The side gives the sign of c s1 there."""
        at, (kp, km), shift = g.seen[att], ranges(g.f, g.prof["b"]), centre(times_c(g.seen[att]["c"], g.key.s1))
        if z is None or not np.array_equal(z % Q, (g.net.atts[att]["y"] + shift) % Q):
            return False
        x = z + mask - g.prof.get("c0", 0)
        up, down = x > (Q + kp + 7) // 8 - G, x < -(km + 7 * (g.f + 1)) // 8 - G
        return bool((up | down).any() and (shift[up] > 0).all() and (shift[down] < 0).all())


def signs(count, kind, **kw):
    """An honest run. Each release is the stock signer's, and OpenSSL accepts it."""
    def run(net):
        g, done, carry = Group(net, kind, bad=(), **kw), 0, [{}] * 2
        while done < count:
            atts, carry = g.batch(carry), []
            if kind == "band":
                msg = g.approve()
                z = g.rest([x for x in atts if g.opened(x, g.start(x, msg))])
            else:
                z = {x: g.short(x, g.approve()) for x in atts}
            for x in atts:
                at, own = g.seen[x], g.stock(x)
                carry.append(g.free(x) if kind == "short" else {})
                if z.get(x) is not None:
                    if own is None or own[0] != at["ct"] or not np.array_equal(own[1], z[x]) or not g.key.finish(g.prof, at["msg"], at["ct"], z[x], at["w1"]):
                        return False
                    done += 1
                    SIGNED.append((kind if kind == "band" else kw.get("joint") or g.prof["masks"], g.prof["T"], g.prof["M"]))
        return True
    return run
