"""Parties for stored_forms_inputs.py: the forms of proofs/stored-value.md, as changes to the parties of _three_helpers.py.

Forms: late (subkeys), none (no V), three (three seeds), early, and plain, which runs the steps of the base. Registration, stores, tokens and dealt shares at the signers are those of the base.
"""
from _three_helpers_stage import *

OURS = ("late", "none", "three", "early")
ALL = OURS + ("plain",)
GV = lambda rid, a, *x: mod_q((6, 256), "G", "V", rid, a, *x)
tail = lambda R: np.array(R) % Q
pg = lambda rho, g: (times(rho, 2 * g + 1) + 8 * G) % Q


def subkey(net, k, rid, a): return flow(32, "subkey", k, rid, a if net.keeps("subkeys name the attempt") else 0)


def seed_of_V(net, k, rid, a):
    """The stream for the seed of V in the form with three seeds."""
    if not net.keeps("seeds of V have a use of their own"):
        return F(k, rid, "Re", a)
    return F(k, rid, "R", "V", a if net.keeps("seeds of V name the attempt") else 0)


def single(req): return req["form"] != "early" or all(old is None for old, _ in req["plan"]) and len(set(req["plan"])) == len(req["plan"])


class Keeper(Helper):
    def __init__(s, *a):
        super().__init__(*a)
        s.forms = ALL

    @step("T", "forms")
    def settings(s, T, forms): s.T, s.least, s.forms = T, min(T, s.least) if s.net.keeps("settings note the least T") else T, forms

    def check(s, req, *roles, kind=None):
        if kind or req["form"] == "plain":
            return super().check(req, *roles, kind=kind)
        if req["form"] not in OURS:
            raise Refused("plan")
        s.need(form_of_its_settings=req["form"] in s.forms, no_part_at_a_helper=s.hd is None, early_plan_at_a_helper=single(req))
        forms, s.forms = s.forms, ("plain",)
        try:
            return super().check(req | dict(form="plain"), *roles)
        finally:
            s.forms = forms

    def pieces(s, req, rid, seeds, role, g):
        if req["form"] == "plain":
            return super().pieces(req, rid, seeds, role, g)
        out = super().pieces(req | dict(form="seeds"), rid, seeds, role, g)
        for i, p in out.items():
            pair = s.pair[abc(req["roles"])[i]]
            draw = lambda a, use, lo, hi: stream(pair, rid, a, use).integers(lo, hi, (6, 256))
            p["V"] = [(16 * draw(a, "m2", -9, 9) + draw(a, "u2", 0, 16) - 2 * times(s.rho, o)) % Q for a, o in enumerate(p["o"])]
        return out

    def rows(s, req, rid, seeds, role, p, w):
        form = req["form"]
        if form == "plain":
            return super().rows(req, rid, seeds, role, p, w)
        N, (one, mask), mine = abc(req["roles"]), s.sums(req, seeds, role), (0, 1) if role == 0 else (2,)
        out, locks = super().rows(req | dict(form="seeds", plan=()), rid, seeds, role, p, w), [J for J in range(3) if role in COVER[J]]
        K = {J: (s.lock[N[J]] if s.lock and s.net.keeps("lock keys of the stage") else one(J, rid, "K") % Q)[:259] for J in locks}
        if not (s.lock or s.net.keeps("low part under the lock")):
            out["sg"] = {J: (slotwise(K[J][:256], sum(packed(8 * s.s1[N[i]], 0 * s.t) for i in COVER[J][role]) % Q) - mask(rid, "sg", J)) % Q for J in locks}
        x = lambda i, a: locked(s.net, p[i]["xi"][a], p[i]["W"][a] % Q, [p[i]["Re"][a] * (i == J) for J in range(3)])
        pad = dict(late=lambda i, a: sum(GV(rid, a, j, i, subkey(s.net, k[N[i]], rid, a)) for (j, _), k in zip(req["S"], seeds)),
                   three=lambda i, a: GV(rid, a, i, sum(seed_of_V(s.net, k[N[i]], rid, a) for k in seeds) % Q), early=lambda i, a: GV(rid, a, i, p[i]["Re"][a]))
        for a in range(len(req["plan"])):
            r = dict(ta={J: (inner(K[J], sum(x(i, a) for i in COVER[J][role]) % Q) - mask(rid, "ta", J, a)) % Q for J in locks})
            if form == "none":
                r["low"] = sum(p[i]["W"][a] - one(i, rid, "low", s.net.att(a)) for i in mine) % Q
            else:
                r["V"] = sum(p[i]["V"][a] - pad[form](i, a) for i in mine) % Q
            out["att"].append(r)
        return out

    @step("rid", "body")
    def exchange(s, rid, body):
        w = held(s.work, rid)
        req = w["req"]
        if req["form"] == "plain" or w["phase"] == 0:
            return Helper.exchange.__wrapped__(s, rid=rid, body=body)
        role = w["role"]
        out, ok = s.net.read(role, w["KC"], rid, body, 1)
        del s.work[rid]
        early, told = not s.keeps("rows wait for deliver"), not s.keeps("verdicts wait for deliver")
        if not (ok or early or told):
            raise Refused("rows wait for deliver")
        seeds, p, N = w["seeds"], w["p"], abc(req["roles"])
        shown = [(x + e) % 16 for x, e in zip(out, p[2]["eta"])]
        rows = s.rows(req, rid, seeds, role, p, out) | dict(g={n: (g, s.token(n, g)) for n, g in w["g"].items() if n[0] == rid}, shown=shown) if ok or early else None
        return rows, [verdict(s.net, k[N[role - 1]], k[N[2]], rid, role, shown) for k in seeds] if ok or told else None


def locked(net, psi, low, R): return np.concatenate([packed(psi, low * net.keeps("low part under the lock")), tail(R) * net.keeps("seeds under the lock")])


class Holder(Signer):
    """A signer. A nonce is ("free", pool) or ("spent", pool, (rid, attempt)). A copy of form or c in a message is dropped while the rule that forms it is kept."""

    def check(s, plan, kind=None):
        if kind or plan["form"] == "plain":
            return super().check(plan, kind)
        if plan["form"] not in OURS:
            raise Refused("plan")
        s.need(no_part_at_a_signer=plan["hd"] is None, early_plan_at_a_signer=single(plan))
        return super().check(plan | dict(form="plain", hd=None if s.d is None else H("d", s.d)))

    @step("plan")
    def open(s, plan):
        f = Signer.open.__wrapped__(s, plan=plan)
        s.waiting[f] = plan, s.d if plan["form"] == "plain" else None
        return f

    @step("req", "verdicts", "shown", "points?")
    def accept(s, req, verdicts, shown, points=None):
        if req["form"] != "plain":
            [shaped(x, (6, 256)) for x in shown]
            if not all(x.min() >= 0 and x.max() < 16 for x in shown):
                raise Refused("range of the list")
        return Signer.accept.__wrapped__(s, req=req, verdicts=verdicts, shown=shown, points=points)

    def at(s, rid, a, form=None, steps=None):
        b, r = super().at(rid, a)
        form = b["req"]["form"] if s.keeps("form from the record") or form is None else form
        if steps is not None and form not in steps:
            raise Refused("form from the record")
        return b | dict(form=form), r

    def key(s, b, rid): return super().key(b, rid) if b["req"]["form"] == "plain" or b["lam"] else s.sum(b, rid, "s") % Q
    def state(s, r): return (s.nonce.get(s.mark(r["n"]), (0, 0)) + (0,))[:3:2]
    def spend_it(s, b, r, rid, a): s.nonce[s.mark(r["n"])] = ("spent", pool_of(b["req"]), (rid, a))

    def second(s, **m): return s.base("second", m)
    def third(s, **m): return s.base("third", m)
    def fourth(s, **m): return s.base("fourth", m)

    def base(s, name, m):
        """Steps 2 to 4 of the plain form."""
        try:
            s.at(m["rid"], m["a"], None if s.keeps("form from the record") else "plain", ("plain",))
        except Refused as e:
            s.net.refused.append((s.name, name, e.args[0]))
            return None
        return getattr(Signer, name)(s, **m)

    @step("rid", "a", "appr", "form?")
    def first(s, rid, a, appr, form=None):
        b, r = s.at(rid, a, form)
        out = Signer.first.__wrapped__(s, rid=rid, a=a, appr=appr)
        if b["form"] == "plain":
            return out
        if b["form"] == "early" and s.keeps("step 1 marks the nonce"):
            s.spend_it(b, r, rid, a)
        return np.array([F(s.seeds[J], rid, "Re", a) for J in abc(b["req"]["roles"])])

    @step("rid", "a", "R", "mu?", "form?")
    def fix(s, rid, a, R, mu=None, form=None):
        b, r = s.at(rid, a, form, OURS)
        if shaped(R, (3, 11)).min() < 0 or R.max() >= 1 << 23:
            raise Refused("23 bits")
        s.need(open_at_step_2=r["step"] != 9, step_2_once="c" not in r, range_of_the_seeds=R.min() >= 0 and R.max() < Q)
        M = s.appr[held(r, "ap")]["M"]
        w1 = (b["shown"][a] - sum(Ge(rid, a, J, R[J]) for J in range(3))) % 16
        r.update(step=2, e=R, w1=w1, c=sample_in_ball(challenge(rep(b["pk"], M) if s.keeps("mu is formed") or mu is None else mu, w1)), M=M)
        return True

    def values(s, b, r, rid, a, c=None):
        c, rho, N = held(r, "c") if s.keeps("c from the record") or c is None else c, b["req"]["rho"], abc(b["req"]["roles"])
        psi = (s.sum(b, r["n"][0], "xi", r["n"][1]) + 8 * mul(c, s.key(b, rid))) % Q
        out = dict(psi=psi, double=2 * times(rho, psi) % Q)
        if b["form"] == "late":
            out["low"] = (out["double"] + sum(GV(rid, a, s.name, i, subkey(s.net, s.seeds[N[i]], rid, a)) for i in range(3))) % Q
        if b["form"] == "none":
            out["low"] = (s.sum(b, rid, "low", s.net.att(a)) + 16 * mul(c, times(rho, s.key(b, rid)))) % Q
        return out

    @step("rid", "a", "vector", "lo", "hi", "c?", "form?")
    def bits(s, rid, a, vector, lo, hi, c=None, form=None):
        """Bits lo to hi - 1 of each place of one vector."""
        b, r = s.at(rid, a, form, OURS)
        if not 0 <= lo <= hi <= 23 or vector not in dict(late=("low", "psi"), none=("low", "psi"), three=("psi", "double"), early=("psi", "double"))[b["form"]]:
            raise Refused("ask")
        s.need(open_at_an_ask=r["step"] != 9, response_after_the_mark=vector == "low" or b["form"] == "early" or r["step"] in (3, 9) and r.get("took"))
        return (held(s.values(b, r, rid, a, c), vector) >> lo) % (1 << (hi - lo))

    @step("rid", "a", "form?")
    def spend(s, rid, a, form=None):
        b, r = s.at(rid, a, form, ("late", "none", "three"))
        held(r, "c")
        state, who = s.state(r)
        s.need(open_at_step_3=r["step"] != 9, mark_of_this_attempt=state == "free" or state == "spent" and who == (rid, a))
        if s.keeps("step 3 marks the nonce"):
            s.spend_it(b, r, rid, a)
        r.update(step=3, took=True)
        N = abc(b["req"]["roles"])
        return {"late": lambda: [subkey(s.net, s.seeds[J], rid, a) for J in N], "three": lambda: np.array([seed_of_V(s.net, s.seeds[J], rid, a) for J in N]), "none": lambda: True}[b["form"]]()

    @step("rid", "a", "psi", "low", "R?", "form?")
    def release(s, rid, a, psi, low, R=None, form=None):
        b, r = s.at(rid, a, form, OURS)
        was, r["step"] = r["step"], 9
        req, ap, c = b["req"], s.appr[held(r, "ap")], held(r, "c")
        R = r["e"] if s.keeps("seeds from the record") or R is None else R
        s.need(step_4_once=was != 9, step_4_after_step_3=b["form"] == "early" or r.get("took"), mark_at_step_4=s.state(r)[1] in (0, (rid, a)), approval_ends=not ap["ended"],
               T1_and_T2=low_test(r["w1"], c, shaped(low, (6, 256)), power2round(req["t"])[1]), T3=top_test(shaped(psi, (5, 256))))
        ap["ended"], ch, N, out = True, ntt(c), abc(req["roles"]), []
        x, view = locked(s.net, psi, low, R), digest(rid, a, r["M"], R, low, psi) * s.net.keeps("hash of the view")
        for J in range(3):
            sg, K = ((b["lam"] * s.shares[k][N[J]] % Q for k in ("sg", "K")) if b["lam"] else (s.four(b, rid, "sg", J), F(s.seeds[N[J]], rid, "K")))
            t = (s.four(b, rid, "ta", J, a) + ch @ sg - inner(K[:259], x) - inner(F(s.seeds[N[J]], rid, "M"), view)) % Q
            k = s.seeds[N[J]]
            out.append([(F(k, rid, "Rm", a) + t) % Q, (F(k, r["n"][0], "Ru", r["n"][1]) + 2 * t) % Q])
        return np.array(out)


class Trio(Group):
    """The group of the base, on the parties of this file."""

    def __init__(g, net, T, good, evil, bad=None, key=KEY):
        g.net, g.T, g.bad, g.key, g.pk, g.S, g.old, g.n = net, T, bad, key, public(key.rho, key.t), {}, {}, 0
        g.H = [Keeper(net, i, T, i == bad) for i in range(3)]
        g.trio = tuple(h.vk for h in g.H)
        [h.take_up(**x) for h, x in zip(g.H, split(net, g.H, key))]
        for j in ["c%02d" % i for i in range(evil)] + ["h%02d" % i for i in range(good)]:
            g.join(j)

    def join(g, j, p=None, **more): return super().join(j, p or g.S.get(j) or Holder(g.net, j, g.trio, j[0] == "c"), **more)


class Try(Attempt):
    """One attempt at the coordinator, in a form of this file. Each step gives None if a signer refuses."""

    def each(t, what, **m):
        got = t.last = {j: getattr(t.g.S[j], what)(rid=t.rid, a=t.a, **m) for j in t.names}
        return None if any(x is None for x in got.values()) else got

    def false(t, seeds, on="values"):
        """The judge of a release. The seeds of the hidden piece are open on an attempt that is no stock pass, for the cause that on names:
        a challenge that was hashed from false high bits, true values that fail the test, or else a nonce that a false rounding has put out of range."""
        y, xi, low, w1 = (t.g.net.truth[t.rid, t.a, k] for k in ("y", "xi", "X", "w1"))
        passes = low_test(w1, t.c, (low - 16 * mul(t.c, KEY.s2)) % Q, KEY.t0) and top_test((xi + 8 * mul(t.c, KEY.s1)) % Q)
        cause = "bits" if not same(t.w1, w1) else "values" if not passes else "rounding" if np.abs(centre(y)).max() > G1 else None
        return super().false(seeds) and cause == on

    def first(t, appr, **m):
        x = t.ask("first", lambda j: dict(appr=appr[j]), **m)
        t.true = x if x is None else x % Q
        return t.true

    def fix(t, R, msg=None, **m):
        mu = rep(public(t.req["rho"], t.req["t"]), formatted(b"", msg or t.msg))
        t.e, t.w1 = R, (t.B["shown"][t.a] - sum(Ge(t.rid, t.a, J, R[J]) for J in range(3))) % 16
        t.ct = challenge(mu, t.w1)
        t.c = sample_in_ball(t.ct)
        return t.each("fix", R=R, **(dict(mu=mu) if msg else {}), **m)

    def whole(t, vector, **m):
        """The sum of the shares of one vector, asked in two stages."""
        x = [t.ask("bits", vector=vector, lo=lo, hi=hi, **m) for lo, hi in ((17, 23), (0, 17))]
        return None if x[0] is None or x[1] is None else ((x[0] << 17) + x[1]) % Q

    def A2(t, x): return 2 * times(t.req["rho"], x) % Q
    def own(t, c=None): return 8 * mul(t.c if c is None else c, t.s() % Q) % Q
    def rest(t, c=None): return (t.A2(t.own(c)) - 16 * mul(t.c if c is None else c, t.g.key.t) + (t.row("low") if t.form == "none" else pg(t.req["rho"], t.B["g"][t.n]) + t.row("V"))) % Q
    def halve(t, x): return solve(INV, x[:5] * pow(2, -1, Q) % Q)
    def close(t): return t.each("close", timeout=False)

    def low_part(t, **m):
        x = t.whole("low", **m)
        return None if x is None else (x + t.rest()) % Q

    def spend(t, **m):
        """Step 3. Gives the sum of the pads on V."""
        got = t.each("spend", **m)
        if got is None or t.form == "none":
            return got and 0
        return (sum(GV(t.rid, t.a, j, i, k) for j, x in got.items() for i, k in enumerate(x)) if t.form == "late" else sum(GV(t.rid, t.a, J, R) for J, R in enumerate(sum(got.values()) % Q))) % Q

    def both(t, test=True):
        """psi and the low part, after step 2. It leaves the attempt where the low part fails."""
        low = t.low_part() if t.form in ("late", "none") else 0
        if low is None or test and t.form in ("late", "none") and not t.passes(low):
            return None
        pad = sum(GV(t.rid, t.a, J, t.true[J]) for J in range(3)) if t.form == "early" else t.spend()
        t.spent = t.form != "early" and pad is not None
        x = None if pad is None else t.halve(low - t.rest() - pad) if t.form == "late" else t.whole("psi") if t.form != "three" else t.whole("double")
        if x is None:
            return None
        x = t.halve(x) if t.form == "three" else x
        return (t.own() + x) % Q, low if t.form == "none" else (t.rest() + t.A2(x) + pad) % Q

    def release(t, psi, low, **m):
        t.psi, t.low = psi, low
        x = t.ask("release", psi=psi, low=low, **m)
        return None if x is None else (x + t.shift(psi)[:, None] * np.array([1, 2])[:, None]) % Q

    def start(t, appr, lie=lambda R: R, msg=None):
        R = t.first(appr)
        return R is not None and t.fix(lie(R), msg)

    def run(t, appr):
        x = t.start(appr) and t.both()
        return t.release(*x) if x and t.passes(x[1]) and top_test(x[0]) else t.close() and None


def signed(g, names, msg, form, tries=12, **more):
    """An honest run. Nonces that are left over serve again, but in the early form."""
    appr, free = g.approve(names, msg), g.__dict__.setdefault("free", {}).setdefault(repr((names, form, more)), [])
    for _ in range(tries):
        B = g.batch(names, list(range(6)) if form == "early" else (free[:2] + [0, 1]) * 2, form=form, **more)
        if not B:
            return None
        free += [(B["rid"], k) for k in range(B["req"]["new"])]
        for a in range(len(B["req"]["plan"])):
            t = Try(g, B, a, msg)
            if t.n in free:
                seeds = t.run(appr)
                if form == "early" or getattr(t, "spent", False):
                    free.remove(t.n)
                if seeds is not None:
                    sig = t.finish(t.psi, seeds)
                    return sig if g.verifies(sig, msg) and g.stock(t.rid, a, t.w1, t.c) else None
