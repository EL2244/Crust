"""Parties of gyre_copies_inputs.py: signers with H3, key generation with H4, and a user that takes a key from reports."""
from _gyre_copies import *

A_ROW = arr([1234567, 7654321])      # t = A s shows one equation on the key
def challenge(t, msg, E): return 1 + int(vals(b"c", 1, t, msg, E)[0]) % (Q - 1)


class Signer(Party):
    """rec is the stored key and count the stored count of nonces. A restart is a new object."""

    def __init__(s, net, rec, corrupt, count=0):
        Party.__init__(s, net, ("signer", rec["me"]), corrupt)
        s.rec, s.me, s.count, s.live, s.marks, s.att, s.approved = rec, rec["me"], count, set(), set(), {}, set()

    def key(s, j): return s.rec["keys"][s.rec["off"] + j]

    def nonce(s, seed):
        s.count += 1
        x = H("signer nonce", s.key(s.me), s.rec["kid"], s.me, seed, s.count)
        s.live.add(x)
        return x

    @step("req", "rid", "pub", "mac")
    def take(s, req, rid, pub, mac):
        rec = s.rec
        if s.me not in req["S"] or np.shape(pub)[1:] != (rec["k"],) or not all(g in range(len(pub)) for g in req["groups"]):
            raise Refused("form")
        s.form = Stops.form.__get__(s)
        rules(s, rec, req)
        mine = req["nonces"][list(req["S"]).index(s.me)]
        s.need(live=mine in s.live)
        new = {(mine, rid, g) for g in req["groups"] if rec["form"] == "b"}
        if rec["form"] == "a":
            s.live.discard(mine)
        s.need(group_once=not new & s.marks)
        s.marks |= set() if forms(s, "marks after mac") else new
        lab, A = label(rec, rid, req, pub), tuple(sorted(set(req["senders"])))
        s.need(mac=mac == xor_all(H("mac", rec["keys"][a], a, s.me, lab) for a in req["senders"]))
        s.marks |= new
        for g in req["groups"]:
            X = np.array([vals(rec["keys"][a], NC + 1, "hand", a, s.me, lab, g) for a in A])
            for l in range(rec["k"]):
                if not pub[g][l]:
                    s.att[lab, g, l] = dict(S=tuple(req["S"]), x=mix(lag(tuple(a + 1 for a in A), slots(rec["k"])[l]), X), at=1)
        return lab

    def pad(s, a, n, d): return sum((1 if s.me < j else -1) * vals(s.key(j), n, "pad", min(s.me, j), max(s.me, j), d) for j in a["S"] if j != s.me)

    def held(s, name, r):
        if name not in s.att:
            raise Refused("form")
        s.need(once=s.att[name]["at"] == r)
        s.att[name]["at"] = r + 1
        return s.att[name]

    @step("lab", "group", "lane", "msg")
    def round1(s, lab, group, lane, msg):
        s.need(approval=msg in s.approved)
        a = s.held((lab, group, lane), 1)
        a["msg"], a["d"] = msg, H("attempt", lab, group, lane, msg if forms(s, "chain message") else 0)
        return arr(a["x"][NC:] + s.pad(a, 1, a["d"]))

    @step("lab", "group", "lane", "E")
    def round2(s, lab, group, lane, E):
        a = s.held((lab, group, lane), 2)
        if not sized(E, 1) or "d" not in a:
            raise Refused("form")
        w = int(lag(tuple(j + 1 for j in a["S"]), 0)[a["S"].index(s.me)])
        return arr(a["x"][:NC] + challenge(s.rec["t"], a["msg"], E) * w % Q * s.rec["share"] % Q + s.pad(a, NC, H("reply", a["d"], E if forms(s, "chain reply") else 0)))


def kem(net, seed):
    net.sks[flow(32, "kem", seed)] = seed
    return seed, flow(32, "kem", seed)


class Member(Stops):
    """A party of key generation. Its caller gives the task, the committee and a fresh seed. Party numbers: helpers first, then holders in setting B."""

    def __init__(s, net, me, lasting, com, corrupt, task, fresh):
        Party.__init__(s, net, ("member", me), corrupt)
        s.me, s.dk, s.com, s.fresh = me, lasting, com, fresh
        s.M, s.off = com["M"], com["M"] * (com["setting"] == "B")
        s.all = range(s.off + com["N"])
        s.peers, s.helper = [j for j in s.all if j != me], me < s.M
        s.shape = {x: com[x] for x in ("M", "h", "k", "T", "N", "setting")}
        s.whole = dict(s.shape, form=com["form"], e0=com["e0"])
        s.name0 = H("keygen", task, s.whole if forms(s, "form in name") else s.shape, com["eks"])

    def draw(s, *label): return H("draw", s.fresh, s.dk, s.name0, label)
    def two(s, j, a, b): return (a[j], b[j]) if s.me < j else (b[j], a[j])
    def pairkey(s, label, name, j, a, b, *more): return H(label, name, min(s.me, j), max(s.me, j), s.two(j, a, b), more)

    def encaps(s, keys, n):
        out = {j: s.net.encaps(keys[j], s.draw("coins", keys[j], n, j)) for j in s.peers}
        return {j: x[0] for j, x in out.items()}, {j: x[1] for j, x in out.items()}

    @step()
    def link1(s):
        s.turn(0)
        s.need(e0_bound=s.com["form"] in "ab" and 0 <= s.com["e0"] < (s.M - s.com["h"] if s.com["form"] == "a" else 1))
        s.fdk, s.fek = kem(s.net, s.draw("fresh key"))
        s.ct1, s.ss1 = s.encaps(s.com["eks"], 0)
        return dict(ek=s.fek, cts=s.ct1)

    def mac(s, j, a, b, eka, ekb, ct): return H("link", s.k0[j], s.name0, a, b, eka, ekb, ct, s.two(j, s.ct1, s.in1))

    @step("eks", "cts")
    def link2(s, eks, cts):
        s.turn(1)
        s.form(sorted(eks) == s.peers == sorted(cts))
        s.eks, s.in1, s.got1 = eks, cts, {j: s.net.decaps(s.dk, cts[j]) for j in s.peers}
        s.k0 = {j: s.pairkey("pair 0", s.name0, j, s.ss1, s.got1, s.two(j, s.ct1, s.in1)) for j in s.peers}
        s.ct2, s.ss2 = s.encaps(eks, 1)
        return dict(cts=s.ct2, macs={j: s.mac(j, s.me, j, s.fek, eks[j], s.ct2[j]) for j in s.peers})

    @step("cts", "macs")
    def link3(s, cts, macs):
        s.turn(2)
        s.form(sorted(cts) == s.peers == sorted(macs))
        s.need(link_mac=all(macs[j] == s.mac(j, j, s.me, s.eks[j], s.fek, cts[j]) for j in s.peers))
        s.got2 = {j: s.net.decaps(s.fdk, cts[j]) for j in s.peers}
        s.nonce = H("link nonce", s.fek, s.eks, s.ct1, s.in1, s.ct2, cts)
        return s.nonce

    @step("nonces")
    def named(s, nonces):
        s.turn(3)
        s.form(len(nonces) == len(s.all))
        s.need(own_link_nonce=nonces[s.me] == s.nonce)
        s.run = s.dg = H("name", s.name0, nonces if forms(s, "name") else 0)
        s.keys = {j: s.pairkey("pair", s.run, j, s.ss1, s.got1) for j in s.peers} | {s.me: H("private", s.fresh, s.dk, s.run)}
        s.rk = {j: s.pairkey("run", s.run, j, s.ss2, s.got2) for j in s.peers}
        out = dict(macs={j: s.namemac(s.me, j) for j in s.peers})
        if s.helper:
            s.eng = Helper(s.net, dict(s.shape, k=1, me=s.me, keys=s.rk, form="a", kid=s.run), s.corrupt)
            out["deal"] = s.eng.begin(H("batch", s.run, nonces[:s.M] if forms(s, "batch name") else 0))
        return out

    def namemac(s, a, b): return H("name mac", s.keys[a + b - s.me], (a, b) if forms(s, "name mac direction") else 0, s.run)
    def namemacs(s, macs): s.need(name_mac=all(macs.get(j) == s.namemac(j, s.me) for j in s.peers))

    @step("macs", "part", "digests")
    def dealt(s, macs, part, digests):
        s.turn(4), s.namemacs(macs)
        return s.eng.dealt(part=part, digests=digests)

    def sealmac(s, a, b, stage, *x): return H("seal", s.keys[a if b == s.me else b], s.run, a, b, stage, x)

    def sealed(s, body, rule):
        s.eng.dg = H("run digest", s.dg, rule)
        return s.eng.seal(body, rule)

    @step()
    def open(s):
        s.turn(5)
        s.form(s.eng.passed and not s.eng.void.any())
        s.dg, s.pt = H("run", s.dg, s.eng.dg), s.eng.out[0][:NC]
        s.mine = arr([mix(A_ROW, s.pt)])
        return s.sealed(dict(pt=s.mine, macs={j: s.sealmac(s.me, j, 1, s.dg, s.mine) for j in s.eng.peers}), "seal open")

    def record(s, t, dg, **more): return dict(s.whole, kid=H("kid", s.run, dg, s.whole if forms(s, "form in kid") else s.shape, t), t=t, keys=s.keys, off=s.off, eks=s.com["eks"], **more)

    @step("lists", "macs")
    def opened(s, lists, macs):
        s.turn(6)
        s.form(len(lists) == s.M and all(sized(x, 1) for x in lists))
        s.need(open_macs=(lists[s.me] == s.mine).all() and all(macs.get(j) == s.sealmac(j, s.me, 1, s.dg, lists[j]) for j in s.eng.peers) and fits(lists, s.com["h"]))
        s.dg = H("run", s.dg, lists)
        s.t = int(lanes(lists, 1)[0, 0])
        s.rec = s.record(s.t, s.dg, me=s.me, share=s.pt)
        out, kid, T = dict(echo={j: s.sealmac(s.me, j, 2, s.rec["kid"]) for j in s.eng.peers}), s.rec["kid"], s.com["T"]
        if s.off:
            P = np.array([vals(s.rk[s.off + i], NC, "mask", s.run, s.me, i) for i in range(T)])
            mu = lambda x: mix(lag(tuple(range(1, T + 1)), x), P)
            masked, rows = (s.pt - mu(0)) % Q, {}
            for i in range(s.com["N"]):
                p = (mu(i + 1) + vals(s.rk[s.off + i], NC, "mask pad", s.run, s.me, i)) % Q if i >= T else arr([])
                rows[i] = dict(masked=masked, pt=p, mac=s.sealmac(s.me, s.off + i, 3, kid, s.t, masked, p))
            out["hand"] = s.sealed(rows, "seal hand")
            s.rec["share"] = None
        return out

    @step("macs")
    def close(s, macs):
        s.turn(7)
        s.need(kid_echo=all(macs.get(j) == s.sealmac(j, s.me, 2, s.rec["kid"]) for j in s.eng.peers))
        s.stored = s.rec
        return True

    @step("macs", "t", "dg", "rows")
    def hold(s, macs, t, dg, rows):
        s.turn(4), s.namemacs(macs)
        i, T = s.me - s.off, s.com["T"]
        s.form(not s.helper and sorted(rows) == list(range(s.M)) and all(sized(r["masked"], NC) and sized(r["pt"], NC * (i >= T)) for r in rows.values()))
        rec = s.record(t, dg, me=i)
        s.need(hand_mac=all(r["mac"] == s.sealmac(a, s.me, 3, rec["kid"], t, r["masked"], r["pt"]) for a, r in rows.items()))
        mu = lambda a: vals(s.rk[a], NC, "mask", s.run, a, i) if i < T else rows[a]["pt"] - vals(s.rk[a], NC, "mask pad", s.run, a, i)
        s.stored = dict(rec, share=mix(lag(tuple(range(1, s.M + 1)), 0), np.array([(rows[a]["masked"] + mu(a)) % Q for a in range(s.M)])))
        return True


def report(rec): return {x: rec[x] for x in ("M", "h", "k", "T", "N", "setting", "form", "e0", "eks", "t")}


class User(Party):
    """It takes a key from T holders on authentic channels, and has a record of its own."""

    def __init__(s, net, com):
        Party.__init__(s, net, "user")
        s.com = com

    @step("reports")
    def accept(s, reports):
        rs, same = list(reports.values()), lambda *xs: all(r[x] == s.com[x] for r in reports.values() for x in xs)
        if len(rs) < s.com["T"] or len({r["t"] for r in rs}) != 1 or not same("M", "h", "k", "T", "N", "setting", "eks"):
            raise Refused("form")
        s.need(report_form=same("form", "e0"))
        return rs[0]["t"]
