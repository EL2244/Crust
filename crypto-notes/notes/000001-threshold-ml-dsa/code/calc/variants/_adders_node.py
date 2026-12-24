"""Parts of helped_adders_inputs.py: the second key, naming, signing and reuse, and a user."""
from _adders_run import *


class Node(Party):
    """One process with both roles of a party. The steps of a helper read rec, and those of a signer read sig, the holder's string. A restart is a new object, and the count and the caller's note of tasks stay."""

    def __init__(s, net, helper, holder, corrupt, count=0, tasks=()):
        Party.__init__(s, net, ("node", holder["me"]), corrupt)
        s.need(one_key=(helper["kid"], helper["me"]) == (holder["kid"], holder["me"]))
        s.rec, s.sig, s.me, s.count, s.tasks, s.lie = holder | helper, holder, holder["me"], count, set(tasks), {}
        s.stored, s.runs, s.marks, s.spent, s.live, s.att, s.approved, s.old, s.ring = (helper, holder), {}, {}, {}, set(), {}, set(), {}, net.ring

    def form(s, ok):
        if not ok:
            raise Refused("form")

    def keep(s, run):
        s.runs[run.rid], run.held = run, set(range(run.p.n))
        if s.rec["form"] == "reuse":
            s.old.update({(run.rid, a): dict(xi=run.xi[a], top=run.top[:, :, a], free=a in run.old and not forms(s, "new mark")) for a in range(run.p.n) if not run.void[a]})

    def nonce(s):
        s.count += 1
        x = H("signer nonce", s.sig["keys"][s.me], s.me, s.fresh(), s.count)
        s.live.add(x)
        return x

    def mac(s, a, b, *x, of=None): return H("mac", (of or s.rec)["keys"][a + b - s.me], a, b, x)
    def stream(s, a, b, lab, g, of=None): return words(s.ring.ny, (of or s.rec)["keys"][a + b - s.me], "hand", a, b, lab if forms(s, "label in stream") else 0, g if forms(s, "group in stream") else 0) % 32768 * (a != b or forms(s, "own stream"))

    @step("rid", "groups", "S", "nonces")
    def name_signers(s, rid, groups, S, nonces):
        run = s.runs.get(rid) or s.net.early(s, rid)
        s.need(passed=rid in s.runs)
        s.form(run is not None and len(groups) and set(groups) <= set(range(run.p.n)) and rising(groups) and len(S) == len(nonces) and set(S) <= set(range(run.M)))
        s.need(size_of_S=len(S) == run.h + 1, distinct_S=rising(S), S_listed=set(S) <= set(run.p.signers), unspent=not any((rid, g) in s.spent for g in groups))
        lab = label(s, rid, groups, S, nonces, run.void)
        s.marks[lab] = dict(run=run, groups=groups, S=S, nonces=nonces)
        s.spent.update({(rid, g): lab for g in groups})
        return dict(macs={j: s.mac(s.me, j, "label", lab) for j in S}, rows={g: (run.piece[g] - sum(s.stream(s.me, j, lab, g) for j in S)) % 32768 * deals(run, s.me)[g] for g in groups})

    @step("lab", "mac", "req?")
    def take(s, lab, mac, req=None):
        s.need(own_mark=lab in s.marks)
        m = s.marks.get(lab) or (req and req["rid"] in s.runs and dict(req, run=s.runs[req["rid"]]))
        s.form(m and s.me in m["S"])
        run, S, mine = m["run"], tuple(m["S"]), m["nonces"][list(m["S"]).index(s.me)]
        s.need(live=mine in s.live)
        got = [g for g in m["groups"] if g in run.held]
        if forms(s, "strike first"):
            s.live.discard(mine)
            run.held -= set(got) if s.keeps("points move") else set()
        s.need(all_macs=mac == xor_all(s.mac(a, s.me, "label", lab, of=s.sig) for a in range(run.M) if a != s.me))
        s.live.discard(mine)
        run.held -= set(got) if s.keeps("points move") else set()
        tags = lambda t: {i: y for i, y in zip(run.p.signers, t) if i in S or not s.keeps("tags of S")}
        for g in got:
            if not (run.void[g] and s.keeps("void")):
                s.att[lab, g] = dict(S=S, w=run.w, at=1, xi=run.xi[g], x=run.xw[g], w1=run.w1[:, :, g], m0=run.m0[g], t1=tags(run.t1[g]), t2=tags(run.t2[g]),
                                     P=sum(s.stream(J, s.me, lab, g, s.sig) * deals(run, J)[g] for J in range(run.M)) % 32768, Lq=lag(at(S))[S.index(s.me)], Le=lage(at(S))[S.index(s.me)])
        return True

    def held(s, lab, group, *stages):
        s.form((lab, group) in s.att)
        a = s.att[lab, group]
        s.need(once=a["at"] in stages)
        a["at"] += 1
        return a

    def pad(s, a, kind, n, use):
        o = [words(n, s.sig["keys"][j], "sign pad", a["d"], use if forms(s, "places in pads") else 0) * (1 if s.me < j or kind == "e" else -1) for j in a["S"] if j != s.me]
        return (xsum(np.stack(o)) if kind == "e" else sum(x % Q if kind == "q" else x for x in o)) * forms(s, "sign pads")

    def ends(s, lab, group, ok, **tests):
        """Tests of a round. A refusal ends the attempt."""
        try:
            s.form(ok), s.need(**tests)
        except Refused:
            if s.keeps("refusal ends"):
                del s.att[lab, group]
            raise

    @step("lab", "group", "msg")
    def round1(s, lab, group, msg):
        s.form((lab, group) in s.att)
        s.need(approval=(msg, s.att[lab, group]["S"]) in s.approved)
        a = s.held(lab, group, 1)
        a["msg"], a["d"] = msg, H("attempt", lab, group, msg if forms(s, "chain message") else 0)
        return OUT[MUL[a["Le"]][a["w1"]]] ^ (s.pad(a, "e", a["w1"].size, "w1") & 7).astype(np.uint8).reshape(a["w1"].shape)

    def psi(s, a): return (a["Lq"] * ((a["xi"] + 8 * s.ring.by(a["c"], s.sig["share"])) % Q) + s.pad(a, "q", s.ring.ny, "psi")) % Q

    @step("lab", "group", "w1", "c?")
    def round2(s, lab, group, w1, c=None):
        a, r = s.held(lab, group, 2), s.ring
        s.ends(lab, group, sized(w1, a["w1"].shape, 8))
        a["w1s"], a["w1n"], a["d"] = w1, coefficients(a["w"], w1), H("reply", a["d"], w1 if forms(s, "chain reply") else 0)
        a["c"] = r.ball(r.hash(s.sig["rho"], s.sig["t"], a["msg"], a["w1n"])) if c is None or forms(s, "c formed") else c
        out = dict(psi2=(a["Lq"] * ((a["x"] + 16 * r.by(a["c"], r.times(s.sig["rho"], s.sig["share"]))) % Q) + s.pad(a, "q", r.nw, "psi2")) % Q)
        if s.sig["form"] == "reuse" and forms(s, "low part first"):
            return out
        a["at"], a["sent"] = 4, True
        return out | dict(psi=s.psi(a))

    def ct0(s, a): return fips.centre(s.ring.by(a["c"], fips.power2round(s.sig["t"])[1]))

    @step("lab", "group", "psi2")
    def low(s, lab, group, psi2):
        a = s.held(lab, group, 3)
        s.ends(lab, group, sized(psi2, s.ring.nw, Q))
        if s.keeps("low test") and not a["w"].low(psi2, a["w1n"], s.ct0(a)):
            return s.shut(lab, group)
        a["psi2"], a["sent"], a["d"] = psi2, True, H("reply", a["d"], psi2)
        return dict(psi=s.psi(a))

    def shut(s, lab, group):
        del s.att[lab, group]
        return dict(vouch={j: s.mac(s.me, j, "vouch", lab, group if forms(s, "group in vouch") else 0, of=s.sig) for j in range(s.sig["M"])})

    @step("lab", "group")
    def close(s, lab, group):
        s.form((lab, group) in s.att and s.sig["form"] == "reuse")
        s.need(unsent=not s.att[lab, group].get("sent"))
        return s.shut(lab, group)

    @step("rid", "group", "vouches", "lab?")
    def free(s, rid, group, vouches, lab=None):
        s.form((rid, group) in s.old and (rid, group) in s.spent)
        lab = s.spent[rid, group] if lab is None or forms(s, "vouch label") else lab
        s.form(lab in s.marks)
        s.need(all_vouches=all(vouches.get(j) == s.mac(j, s.me, "vouch", lab, group if forms(s, "group in vouch") else 0) for j in s.marks[lab]["S"]))
        s.old[rid, group]["free"] = True
        return True

    @step("lab", "group", "psi", "psi2", "also?", "order?")
    def round3(s, lab, group, psi, psi2, also=(), order=()):
        a, r, rec = s.held(lab, group, 4), s.ring, s.sig
        once, inside = forms(s, "one lock each"), forms(s, "no lock outside S")
        first = a["S"] if forms(s, "order of locks") or sorted(order) != sorted(a["S"]) else order
        who = list(first) + [i for i in also if not (once if i in a["S"] else inside)]
        s.ends(lab, group, sized(psi, r.ny, Q) and sized(psi2, r.nw, Q) and all(i in a["t1"] for i in who), after_psi="sent" in a, same_low=lambda: (a.get("psi2", psi2) == psi2).all(),
               test=lambda: a["w"].low(psi2, a["w1n"], s.ct0(a)) and a["w"].high(psi))
        a["d"] = d = H("reply", a["d"], psi, psi2)
        g1, g2 = seeds(s, rec["keys"][s.me], d, s.me)
        (y0, y1), ch = mask(s, d, s.me, g1, g2, r.ny), r.fwd(a["c"])[0]
        own1 = g1 - int((rec["Kown"] * r.slots(psi, (psi2 + 16 * r.by(a["c"], rec["t"])) % Q) % Q).sum())
        p1, p2 = s.pad(a, "q", len(who), "lock"), (s.pad(a, "e", D2 * len(who), "second lock") & 31).astype(np.uint8).reshape(-1, D2)
        return dict(m0=(a["Lq"] * a["m0"] + y0 + s.pad(a, "q", r.ny, "m0")) % Q, P=(a["P"] + y1 + s.pad(a, "p", r.ny, "pieces")) % 32768,
                    one={i: (a["Lq"] * ((int(a["t1"][i]) + int((ch * rec["sigma"][i] % Q).sum())) % Q) + int(p1[n]) + own1 * (i == s.me)) % Q for n, i in enumerate(who)},
                    two={i: MUL[a["Le"]][a["t2"][i]] ^ p2[n] ^ (g2 ^ kdot(rec["K2own"], IN[a["w1s"]])) * np.uint8(i == s.me) for n, i in enumerate(who)})


def label(p, rid, groups, S, nonces, void): return H("label", p.rec["kid"], rid, groups, S if forms(p, "S in label") else 0, nonces if forms(p, "nonces in label") else 0, void)
def deals(run, J): return run.w.flat(np.repeat((run.p.dit[0] == J).any(0)[..., None], 3, -1))[:, :run.ring.ny]
def coefficients(w, w1): return w.flat(number(unlane(w1))[:, None])[0, :w.ring.nw]
def digits(x): return np.array([x >> 5 * i & 31 for i in range(D2)], np.uint8)


def seeds(p, key, d, j):
    """The seeds of both locks. Under one label the second is the low part of the first."""
    g1 = int(vals(1, key, "g", d, j)[0])
    return g1, digits(int(vals(1, key, "g2", d, j)[0]) if forms(p, "seed labels") else g1)


def mask(p, d, j, g1, g2, n):
    seed = ("G", d, j, g1 if forms(p, "first lock") else 0, g2 if forms(p, "second lock") else 0)
    return vals(n, seed, "m0"), words(n, seed, "pieces" if forms(p, "places in G") else "m0") & 32767


class Member(Dealer):
    """Step 0 of key generation. K is dealt in one form and tested beside it. Links, the key and the coin come from an ideal run of the base."""

    def __init__(s, net, me, corrupt, com, task):
        Party.__init__(s, net, ("member", me), corrupt)
        s.me, s.com, s.M, s.h, s.pt, s.own, s.lie = me, com, com["M"], com["h"], {}, {}, {}
        s.peers, s.rid = [j for j in range(s.M) if j != me], H("keygen", task, com if forms(s, "form in name") else {k: com[k] for k in ("M", "h", "T")})
        s.keys = net.run_keys(s.rid, me)

    rules = ("run name", "key stream use", "key told pad")

    def blocks(s, i): return {"K": ("q", len(s.given["K"])), "K2": ("e", len(s.given["K2"])), "blind": ("e", D2), "blind q": ("q", 1)}

    @step()
    def start(s):
        s.turn(0)
        c = s.com
        s.need(threshold=c["T"] == c["h"] + 1, design=c["design"] == "adders", has_row=(c["M"], c["h"], c["form"]) in TABLE1 or (c["M"], c["h"]) in OWN)
        n, seed = row(*(s.net.rowof or (s.M, s.h)), c["form"], s.net.ring).keylen * D2, s.fresh()
        s.given = dict(K=vals(s.net.ring.ny + s.net.ring.nw, seed, "K"), K2=els(n, seed, "K2"), blind=els(D2, seed, "blind")) | {"blind q": vals(1, seed, "blind q")}
        return s.deal(s.blocks)

    @step("part")
    def taken(s, part):
        s.turn(1)
        s.take(s.blocks, part)
        s.dg = s.rid
        s.mine = [s.net.base(s.rid, s.me, s.h)["coin"]]
        return s.mine

    @step("lists")
    def coin(s, lists):
        s.turn(2)
        got = s.lists(lists, "q", "form coin")
        s.c = H("form coin", s.dg, got)
        return s.macs("form")

    @step("macs")
    def combine(s, macs):
        s.turn(3), s.hear(macs, "form")
        K = np.concatenate([s.pt["K2", i] for i in range(s.M)]).reshape(-1, D2)
        s.mine = [xsum(kmul(els(K.size, s.c).reshape(K.shape), K)) ^ xsum(np.stack([s.pt["blind", i] for i in range(s.M)])) * np.uint8(forms(s, "key blinds"))]
        K = np.concatenate([s.pt["K", i] for i in range(s.M)])
        s.mine.append((sum(s.pt["blind q", i] for i in range(s.M)) + (vals(K.size, s.c, "K") * K % Q).sum() * forms(s, "form of K")) % Q)
        return s.mine

    @step("lists")
    def end(s, lists):
        s.turn(4)
        s.lists(lists, "eq", "form")
        b, r = s.net.base(s.rid, s.me, s.h), s.net.ring
        com = dict(s.com, me=s.me, kid=H("kid", s.rid, s.dg, s.com, b["t"]), rho=b["rho"], t=b["t"], keys=b["keys"])
        s.helper = dict(com, K={i: s.pt["K", i].reshape(-1, r.n) for i in range(s.M)}, K2={i: s.pt["K2", i].reshape(-1, D2) for i in range(s.M)})
        s.holder = dict(com, share=b["share"], Kown=s.given["K"].reshape(-1, r.n), K2own=s.given["K2"].reshape(-1, D2))
        return s.macs("kid" + s.helper["kid"].hex())

    @step("macs")
    def store(s, macs):
        s.turn(5)
        s.form(all(macs.get(j) == s.mac(j, s.me, s.rid, "kid" + s.helper["kid"].hex(), s.dg) for j in s.peers))
        return True


class User(Party):
    def __init__(s, net, com):
        Party.__init__(s, net, "user")
        s.com = com

    @step("reports")
    def accept(s, reports):
        if len(reports) < s.com["T"] or any(r[k] != s.com[k] for r in reports.values() for k in ("M", "h", "T")):
            raise Refused("form")
        s.need(report_form=all(r[k] == s.com[k] for r in reports.values() for k in ("design", "form")))
        return True
