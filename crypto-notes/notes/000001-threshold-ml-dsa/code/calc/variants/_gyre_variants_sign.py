"""Parts of gyre_variants_inputs.py: a process with its roles, the hand-off, signing and the life of a nonce (Tables C and D)."""
from _gyre_variants_host import *


def G(n, d, j, seed): return vals(n, "G", d, j, seed)
def seed(rec, d, j, n): return vals(n, rec["keys"][rec["me"]], "g", d, j)


def weights(p, rec, d, on):
    x = vals(len(on) * wide(rec), "chi", d[4] if forms(p, "weights after masks") else d[3]).reshape(len(on), -1)
    x = x if forms(p, "index in weights") else x[[0] * len(on)]
    return x[on] * ((np.flatnonzero(on) < p.net.ring.ny) | forms(p, "all places"))[:, None]


def delta(chi, anu, alpha, nu): return fmul(chi, even((anu - nu[:, None] * alpha) % Q)).sum(0) % Q


class Host(Party):
    """One process. It loads stored keys, and a restart is a new object."""

    def __init__(s, net, recs, corrupt, count=0):
        Party.__init__(s, net, ("host", recs[0]["me"]), corrupt)
        s.recs, s.count, s.r = {x["kid"]: x for x in recs}, count, net.ring
        s.runs, s.marks, s.spent, s.live, s.att, s.approved, s.disk = {}, {}, set(), set(), {}, set(), {}

    def form(s, ok):
        if not ok:
            raise Refused("form")

    def restart(s):
        new = Host(s.net, list(s.recs.values()), s.corrupt, s.count)
        live, copy = not s.keeps("restart ends marks"), not s.keeps("no copy of marks")      # the copy is written at free, so it misses the move of a mark
        new.runs, new.marks = {} if s.keeps("restart ends batches") else s.runs, dict(s.disk) if copy else s.marks if live else {}
        return new

    def mac(s, rec, a, b, *x): return H("mac", rec["keys"][a + b - rec["me"]], a, b, x)

    @step("rid", "req")
    def hand(s, rid, req):
        s.form(rid in s.runs)
        run = s.runs[rid]
        rec, S = run.rec, req["S"]
        level = rules(s, rec, req)
        s.form(rec["me"] in req["senders"] and set(req["groups"]) <= set(range(run.n)))
        s.need(unspent=not any((rid, g) in s.spent for g in req["groups"]))
        s.spent |= {(rid, g) for g in req["groups"]}
        lab = label(s, rec, rid, req, run.shown)
        return dict(vals={g: {x: (v - sum(hand_stream(s, rec, rec["me"], j, lab, g, x, S) for j in S)) % Q for x, v in run.values(g, S, level).items()} for g in req["groups"]},
                    macs={j: s.mac(rec, rec["me"], party(rec, j), "label", lab) for j in S})

    def nonce(s, kid):
        s.count += 1
        x = H("signer nonce", s.recs[kid]["keys"][s.recs[kid]["me"]], s.fresh(), s.count)
        s.live.add((kid, x))
        return x

    @step("kid", "rid", "req", "shown", "mac")
    def take(s, kid, rid, req, shown, mac):
        rec = s.recs[kid]
        rules(s, rec, req)
        S, A, j = tuple(req["S"]), tuple(req["senders"]), rec["holder"]
        s.form(j in S and isinstance(shown, np.ndarray) and shown.shape[1:] == (rec["k"], 1 + s.r.nw) and max(req["groups"]) < len(shown) and (kid, req["nonces"][S.index(j)]) in s.live)
        s.live.discard((kid, req["nonces"][S.index(j)]))
        lab = label(s, rec, rid, req, shown)
        s.form(mac == xor_all(s.mac(rec, a, rec["me"], "label", lab) for a in A))
        for g in req["groups"]:
            st = {x: [hand_stream(s, rec, a, j, lab, g, x, S) for a in A] for x in shapes(rec, s.r)}
            for z in range(rec["k"]):
                if not shown[g, z, 0]:
                    s.att[lab, g, z] = dict(rec=rec, S=S, D=shown[g, z, 1:], at=1, d={}, L=lag(at(S))[S.index(j)], **{x: read(v, A, -z) for x, v in st.items()})
        return True

    def held(s, name, stage, rule=None):
        """The attempt, if it stands at this round. Each round that a play asks out of turn has a rule of its own."""
        s.form(name in s.att)
        a = s.att[name]
        s.need(**{rule: a["at"] == stage}) if rule else s.form(a["at"] == stage)
        s.form(stage == 1 or stage - 1 in a["d"])
        return a, a["rec"]

    def reply(s, a, stage, *parts):
        """Each part is a vector of 23-bit values and its count. The reply gives the next digest."""
        s.form(all(sized(x, n, 1 << 23) for x, n in parts))
        s.need(range=all((x < Q).all() for x, _ in parts))
        a["at"], a["d"][stage] = stage + 1, H("reply", a["d"][stage - 1], [x for x, _ in parts])
        return a["d"][stage]

    def ends(s, name, last=None, **tests):
        try:
            s.need(**tests)
        except Refused:
            s.att[name]["at"] -= 1
            if s.keeps("refusal ends"):
                del s.att[name]
            raise
        if last and s.keeps(last):
            del s.att[name]

    def pad(s, a, d, **out):
        rec, j = a["rec"], a["rec"]["holder"]
        mask = lambda x, v: sum((1 if j < i else -1) * vals(v.size, rec["keys"][party(rec, i)], "pad", d, x).reshape(v.shape) for i in a["S"] if i != j)
        return {x: (v + mask(x, v)) % Q for x, v in out.items()}

    @step("name", "msg")
    def round1(s, name, msg):
        s.form(name in s.att and (s.att[name]["rec"]["kid"], msg, s.att[name]["S"]) in s.approved)
        a, rec = s.held(name, 1)
        a["at"], a["msg"], a["d"][1] = 2, msg, H("attempt", name, msg)
        return s.pad(a, a["d"][1], E=a["E"])

    def psi(s, a): return (a["xi"] + 8 * a["L"] * s.r.by(a["c"], a["rec"]["share"])) % Q

    @step("name", "E")
    def round2(s, name, E):
        a, rec = s.held(name, 2, "round 2 once")
        d, r = s.reply(a, 2, (E, nE(s.r))), s.r
        a["Es"], a["w1"] = E, (-a["D"] - digits(r, E)) % 16
        a["c"] = r.ball(r.hash(rec["rho"], rec["t"], a["msg"], a["w1"]))
        a["e"] = fips.centre(r.by(a["c"], fips.power2round(rec["t"])[1]))
        out = dict(low=(a["x"] + 16 * a["L"] % Q * r.by(a["c"], r.times(rec["rho"], rec["share"]))) % Q)
        if rec["form"] != "reuse":
            a["sent"] = True
        return s.pad(a, d, **out, **({} if rec["form"] == "reuse" else dict(psi=s.psi(a))))

    @step("name", "low")
    def half(s, name, low):
        a, rec = s.held(name, 3, "half once")
        s.form(rec["form"] == "reuse")
        d = s.reply(a, 3, (low, s.r.nw))
        if s.keeps("low test") and not low_test(s.r, low, offset(a["D"]), a["w1"], a["e"]):
            s.need(unsent=not a.get("sent"))
            return s.shut(name)
        a["low"], a["sent"] = low, True
        return s.pad(a, d, psi=s.psi(a))

    def locks(s, a, d, psi, low):
        rec, r = a["rec"], s.r
        gap, ch, j = (public(r, rec["t"], a["c"]) - vec(r, a["Es"], psi, low)) % Q, r.fwd(a["c"])[0][:, None], rec["holder"]
        part = lambda i, n: a["tags"][n] + a["L"] * ((ch * rec["sigma"][i] % Q).sum(0) % Q)
        if rec["form"] == "one":
            return (part("one", 0) + a["L"] * inner(rec["Kshare"], gap) - a["veil"]) % Q
        a["g"] = seed(rec, d, j, 11)
        return np.stack([part(i, n) + (a["g"] + inner(rec["Kown"], gap)) * (i == j) for n, i in enumerate(a["S"])]) % Q

    @step("name", "psi", "low?", "form?", "o?")
    def round3(s, name, psi, low=None, form=None, o=None):
        s.form(name in s.att)
        a, r = s.att[name], s.r
        rec, o = a["rec"], offset(a["D"]) if o is None or forms(s, "offset formed") else o
        kind = rec["form"] if form is None or forms(s, "own form") else form
        if rec["form"] == "reuse":
            if not s.keeps("order") and 3 not in a["d"]:
                a["d"][3] = a["d"].get(2)
            s.held(name, 4, "order")
            low = a.get("low") if low is None or forms(s, "low from record") else low
            s.form(sized(low, r.nw, Q))
            d = s.reply(a, 4, (psi, r.ny))
            s.ends(name, "round 3 ends", test=high_test(r, psi))
        else:
            s.held(name, 3, "round 3 once")
            d = s.reply(a, 3, (psi, r.ny), (low, r.nw))
        if kind == "band":
            on = a["on"] = band(r, rec["row"], o, a["w1"], a["e"], psi, low)
            s.ends(name, cap=on.sum() <= rec["row"][2])
            a["view"], a["o"], lock = (psi, low), o, s.locks(a, d, psi, low)
            return s.pad(a, d, nu=a["nu"][on] + G(on.sum(), d, rec["holder"], a["g"]), locks=lock)
        if rec["form"] != "reuse":
            s.ends(name, kind != "one" and "round 3 ends", test=low_test(r, low, o, a["w1"], a["e"]) and high_test(r, psi))
        lock = s.locks(a, d, psi, low)
        if kind == "one":
            return s.pad(a, d, o=lock)
        m = a["nu"][:r.ny] if rec["form"] == "band" else a["m"]
        return s.pad(a, d, m=m + G(len(m), d, rec["holder"], a["g"]), locks=lock)

    @step("name", "nu", "seeds")
    def round4(s, name, nu, seeds):
        a, rec = s.held(name, 4, "round 4 once")
        s.form(rec["form"] == "band" and "on" in a)
        d = s.reply(a, 4, (nu, int(a["on"].sum())), (seeds, (rec["T"], 11)))
        s.ends(name, own_seed=(seeds[a["S"].index(rec["holder"])] == a["g"]).all(), band_test=lambda: band_test(s.r, a["o"], a["w1"], a["e"], *a["view"], a["on"], nu)[0])
        return s.pad(a, d, o=delta(weights(s, rec, a["d"], a["on"]), a["anu"][a["on"]], a["alpha"], nu) - a["veil"])

    @step("name", "o")
    def release(s, name, o):
        """Round 5 of band opening, and round 4 with one key."""
        s.form(name in s.att and s.att[name]["rec"]["form"] in ("band", "one"))
        stage = 5 if s.att[name]["rec"]["form"] == "band" else 4
        a, rec = s.held(name, stage, "last round once")
        d, j = s.reply(a, stage, (o, wide(rec))), rec["holder"]
        g = seed(rec, d, j, wide(rec)) if stage == 4 or forms(s, "seed on last digest") else np.pad(a["g"], (0, wide(rec) - 11))
        m = a["nu"][:s.r.ny] if stage == 5 else a["m"]
        s.ends(name, "last round once")
        return s.pad(a, d, m=m + G(len(m), d, j, g), locks=fmul(a["a"], o[None]) + a["aphi"] + g * (np.array(a["S"]) == j)[:, None])

    def vouch(s, rec, j, a, lab, g, z): return s.mac(rec, party(rec, j), a, "vouch", lab, g if forms(s, "group in vouch") else 0, z if forms(s, "slot in vouch") else 0)

    def shut(s, name):
        rec = s.att.pop(name)["rec"]
        return dict(vouch={a: s.vouch(rec, rec["holder"], a, *name) for a in range(rec["M"])})

    @step("name")
    def close(s, name):
        s.form(name in s.att)
        a = s.att[name]
        s.need(no_close=a["rec"]["form"] == "reuse")
        s.need(unsent=not a.get("sent"))
        return s.shut(name)

    @step("mark", "req", "vouches", "rid?")
    def free(s, mark, req, vouches, rid=None):
        s.form(mark in s.marks and s.marks[mark]["run"] is not None)
        run, S = s.marks[mark]["run"], req["S"]
        rec = run.rec
        s.form(S and set(S) <= set(range(rec["N"])))
        s.need(T_vouch=len(S) == rec["T"], distinct_vouch=len(set(S)) == len(S), group_listed=mark[1] in req["groups"])
        if rid is not None and not forms(s, "label from mark"):
            run = s.runs[rid]
        lab = label(s, rec, run.rid, req, run.shown)
        good = [vouches.get(j) == s.vouch(rec, j, rec["me"], lab, *mark[1:]) for j in S]
        s.form(s.corrupt or any(good))
        s.need(all_vouches=all(good))
        s.marks[mark]["free"] = True
        s.disk = {x: dict(v) for x, v in s.marks.items()}
        return True
