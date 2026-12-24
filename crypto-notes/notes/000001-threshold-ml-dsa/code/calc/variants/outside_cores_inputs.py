"""Outside helpers on cores (proofs/stored-value-cores.md, proofs/outside-joined.md): parties that take messages, at full size, and one play for each tested row of Tables A to F.

Run:  python3 outside_cores_inputs.py   (under three minutes)

The parties are in _outside_cores_parties.py, and the plays on keys in _outside_cores_key_plays.py. Honest runs sign for OpenSSL's verifier. In a play the coordinator lies,
beside one corrupt helper of three and two corrupt holders of four, of whom three sign, unless it says otherwise. A play reads messages and the state of corrupt parties, and the ideal part only to judge.
TABLE holds the moves that gain once a rule is dropped, THROUGH those that go through with no gain that we saw, and IDLE those that other rules stop.
"""
import sys

from _outside_cores_parties import *
from _outside_cores_key_plays import KEY_IDLE, KEY_TABLE, KEY_THROUGH, finish, new, publish, ready, trial_sigs, two_h, valid

over = lambda a, c, k: centre(intt(ntt(a % Q) * inverse(ntt(k * c % Q)) % Q))
is_s1 = lambda w, d, c: same(over(d, c, 8), w.key.s1)
s2_from = lambda w, a, p1, b, p2, rows=range(6): same(over(p1 - p2 - 16 * (w.att[a]["D"] - w.att[b]["D"])[list(rows)], w.att[b]["c"] - w.att[a]["c"], 16), w.key.s2[list(rows)])
real = lambda w, al: w.net.eng.items[al, "att"]
sigma = lambda w, i: slotwise(w.key.K[i], packed(8 * w.key.s1, 16 * w.key.mul(w.key.s1)))
form = lambda w, i, v: inner(w.key.K[i], packed(v % Q, 2 * w.key.mul(v % Q) % Q))
opened = lambda w, al, ps, sd, scale=1: same(w.response(al, ps, sd, True), (real(w, al)["y"] + scale * mul(w.att[al]["c"], w.key.s1 % Q)) % Q)
psi = lambda w, al: (w.subkeys(al) and sum(w.bits(al, range(5), vec="ps")) + w.att[al]["xi"]) % Q
FAKE = np.full((5, 256), 8 * G), np.full((6, 256), Q // 2)      # told values that pass Test
Z = np.zeros((6, 256), np.int64)
def play(f, *a, **k):
    def run(net):
        try: return f(net, *a, **k)
        except Stop: return False
    return run
def start(net, **par): w = World(net, **par); w.approve(b"x"); w.approve(b"y"); return w
def spoil(w, req, vouches, by=None):
    """All helpers join, and the adversary spoils the batch and tells nobody."""
    for a, x in w.A.items(): rid = must(x.join(req=req, tag=plus("b", [none] + [v[a] for v in vouches.values()]), **({} if by is None else {"by": by})))
    return must(w.net.eng.run(rid, True))["all"]
def with_R(w, want, S=None):
    while True:
        al = w.attempt(S=S)
        if want(w.att[al]["R"]): return al
        w.end(al)
def strangers(w):
    B = World(w.net, helpers={a: Helper(w.net, ("a", a), True) for a in (1, 2, 3)}, holders=w.J); return B


def shown_nonce(net, how):
    """A spoiled batch shows a nonce, and an honest signer still opens it."""
    w = start(net); al = w.attempt(); n = w.att[al]["items"][0]; plan = [[n, None]]
    if how in ("unvouched", "open", "short", "twice", "helper"):
        c = w.begin(al, b"x"); S = dict(short=(3, 4), twice=(3, 4, 4), helper=(3, 4, ("a", 1))).get(how); req = w.ask(plan, S)
        if S:
            v = {j: {a: plus("b", [mac(w.A[a].layer(w.A[1].keys[w.kid], w.A[a].end(i)), "vouch", H("name", req), i, a) for i in S]) for a in w.A} for j in (0,)}
            known_keys = all(i in (3, 4, ("a", 1)) for i in S); xi = must(known_keys) and spoil(w, req, v)[n]["xi"]
        else: xi = spoil(w, req, w.vouch(req, (3, 4) if how == "unvouched" else None), (3, 4) if how == "unvouched" else None)[n]["xi"]
        return is_s1(w, psi(w, al) - xi, c)
    w.end(al); req = w.ask(plan); v = w.vouch(req)
    if how == "lock": xi = spoil(w, req, v)[n]["xi"]; b = w.attempt(n); return is_s1(w, w.begin(b, b"x") * 0 + psi(w, b) - xi, w.att[b]["c"])
    if how == "timeout":
        for a, x in w.A.items(): rid = must(x.join(req=req, tag=plus("b", [y[a] for y in v.values()])))
        w.J[1].timeout(rid=rid); b = w.attempt(n); c = w.begin(b, b"x"); return is_s1(w, psi(w, b) - net.eng.run(rid, True)["all"][n]["xi"], c)
    B = strangers(w) if how == "keys" else None; b = w.prepare(req, v, spoil=True); xi, a2 = b["all"][n]["xi"], b["atts"][0]; pub = b["pub"] = [entry(a2, b["D"][0])]
    if how == "keys": must(w.J[1].take(rid=b["rid"], pub=pub, kid=B.kid, tag=plus("b", [verdict(net, x.layer(x.keys[B.kid], ("j", 1)), b["rid"], pub, a, 1) for a, x in B.A.items()])))
    w.take(b, by=(1,) if how != "pass" else None, who=(3, 4) if how == "keys" else None)
    w.att[a2] = dict(w.att[al], name=a2); w.seeds(a2, b"x"); c = w.tell(a2, b"x", Z); return is_s1(w, psi(w, a2) - xi, c)
def nonce_twice(net, how):
    """One nonce opens under two challenges, or opens once and shows in a spoiled batch."""
    w = start(net); al = w.attempt(); b, n = w.log, w.att[al]["items"][0]; c = w.begin(al, b"x")
    if how == "closed": b2 = w.attempt(n); c2 = w.begin(b2, b"x"); return is_s1(w, psi(w, b2) - psi(w, al), c2 - c)
    p1 = (sum(w.bits(al, range(5), vec="ps")) + w.att[al]["xi"]) % Q if how == "bits" else psi(w, al)
    if how == "again": [(x.restart(), x.salt(kid=w.kid, setup=w.su)) for x in w.A.values()]
    if how in ("again", "spoil"): return is_s1(w, p1 - spoil(w, b["req"], w.sent)[n]["xi"], c)
    w.end(al)
    if how == "spent": req = w.ask([[n, None]]); return is_s1(w, p1 - spoil(w, req, w.vouch(req))[n]["xi"], c)
    if how in ("restart", "replay"): w.J[1].restart()
    if how == "replay": w.J[1].salt(kid=w.kid); w.vouch(b["req"], (1,)); w.take(b); c2 = w.begin(al, b"y"); return is_s1(w, psi(w, al) - p1, c2 - c)
    b2 = w.attempt(n); c2 = w.begin(b2, b"x"); return is_s1(w, psi(w, b2) - p1, c2 - c)
def relock(net, how):
    """A second Take of the first batch frees a nonce that is locked to a spoiled batch."""
    w = start(net); al = w.attempt(); b, n = w.log, w.att[al]["items"][0]; w.end(al); req = w.ask([[n, None]], again={1: b["req"]["salts"][w.p.M]} if how == "vouch" else {}); xi = spoil(w, req, w.vouch(req))[n]["xi"]
    if how == "vouch": w.vouch(b["req"], (1,))
    w.take(b, who=(1,)); a = w.attempt(n); c = w.begin(a, b"x"); return is_s1(w, psi(w, a) - xi, c)
def block_twice(net, how):
    """One block opens under two challenges, or opens once and shows in a spoiled batch."""
    w = start(net, nb=2 if how == "beside" else 1); al = w.attempt(); its = w.att[al]["items"]
    if how == "early": sd = w.seeds(al, b"x"); w.att[al]["c"] = 0 * Z[0]; p0 = w.low(al); c = w.tell(al, b"x", w.top(al, sd)); return same(over(p0 - w.low(al), c, 16), w.key.s2)
    c = w.begin(al, b"x")
    if how == "reply": p1 = w.low(al); c2 = w.tell(al, b"x", Z); return same(over(p1 - w.low(al), c2 - c, 16), w.key.s2)
    if how == "closed": b = w.attempt(None, its[1]); w.begin(b, b"x"); return s2_from(w, al, w.low(al), b, w.low(b))
    if how == "named": w.end(al); a, b = w.batch([[None, its[1]], [None, its[1]]]); w.begin(b, b"x"); p2 = w.low(b); w.begin(a, b"x"); return s2_from(w, a, w.low(a), b, p2)
    if how == "beside": p1 = w.low(al, (3, 4, 5), block=0); w.end(al); b = w.attempt(None, None, its[2]); w.begin(b, b"x"); return s2_from(w, al, p1, b, w.low(b, (3, 4, 5)), (3, 4, 5))
    if how == "three": ps = psi(w, al); p1 = (2 * w.key.mul(ps - w.att[al]["xi"]) + w.stored(al, w.subkeys(al)) + w.public(al)) % Q
    else: p1 = w.low(al, range(-6, 0) if how == "outside" else range(6))
    w.end(al)
    if how == "spent": req = w.ask([[None, its[1]]]); return same(over(spoil(w, req, w.vouch(req))[its[1]]["xi"] + 16 * w.att[al]["D"] - p1, c, 16), w.key.s2)
    if how == "wire":
        a = w.attempt(); w.end(a); other = w.att[a]["items"][1]; req = w.ask([[None, other]]); req["old"][other]["wire"] = its[1]; x = w.prepare(req, w.vouch(req)); w.take(x); b = x["atts"][0]
    else: b = w.attempt(None, its[1])
    w.begin(b, b"x"); return s2_from(w, al, p1, b, w.low(b))
def both_places(net, how):
    """One block stands at both places of an attempt, so the difference of the two halves has no cover."""
    w = start(net, nb=2); al = w.attempt(**({"index": [1, 2, 2]} if how == "new" else {}))
    if how == "carried": w.end(al); al = w.attempt(None, *w.att[al]["items"][1:2] * 2)
    c = w.begin(al, b"x"); v = w.low(al) - 16 * w.att[al]["D"]; return same(over(v[3:] - v[:3], c, 16), w.key.s2[:3] - w.key.s2[3:])
def bare(w, al, A, vec="xi"):
    """The message of signer 1 for the nonce, with the streams of the corrupt helpers A and the pads taken off."""
    w.subkeys(al); r = w.A[1].keys[w.kid]; return (sum(w.bits(al, range(5), vec="ps")) - sum(w.A[a].rs(r, j, "q", (5, 256), label(w.net, w.att[al]["items"][0], vec)) for a in A for j in w.S)) % Q
def makers(net, how):
    """The signers read the nonce from the corrupt helper alone."""
    w = start(net)
    if how == "request": al = w.attempt(R=(1,)); c = w.begin(al, b"x")
    elif how == "carried":
        al = w.attempt(); w.end(al); n = w.att[al]["items"][0]; req = w.ask([[n, None]]); req["old"][n]["R"] = (1,); b = w.prepare(req, w.vouch(req)); w.take(b); al = b["atts"][0]; c = w.begin(al, b"x")
    else: al = w.attempt(); w.seeds(al, b"x"); c = w.tell(al, b"x", Z, lie=dict(R=(1,)))
    return is_s1(w, bare(w, al, (1,)), c)
def turns(net):
    """A rule that reads a count of batches gives helpers and signers other sets, after vouches that no helper sees."""
    w = start(net); w.end(w.attempt()); [w.vouch(w.ask([[None, None]])) for _ in range(2)]; al = w.attempt(); B = w.att[al]; n, blk = B["items"]; must(B["R"] == (2, 3) and w.J[3].att[al]["R"] == (1, 2))
    w.seeds(al, b"x"); c = w.tell(al, b"x", Z); B["M"], sk, mine = formatted(b"", b"x"), w.subkeys(al), w.A[1].mem; L, (l1, l2), P_ = pow(weights("q", (2, 3))[0], -1, Q), weights("q", (1, 2)), w.key.mul(2 * B["g"] + 1) + 8 * G
    V2 = (B["V"][2] + sum(oracle(net, "q", (6, 256), "V", al, 2, j, x[1]) for j, x in sk.items())) * L % Q; V = (l1 * ((mine[blk]["pt"] + 16 * B["D"] - 2 * w.key.mul(mine[n]["pt"]) - P_) % Q) + l2 * V2 + P_) % Q
    ps, k = (bare(w, al, (1,)) + w.item[n]["rows"][2]) % Q, l2 * L % Q; g = w.locks(al, *FAKE)[0][3] - own_lock(w, al) - inner(w.key.K[3], packed(Z[:5], V))
    return same((g - form(w, 3, l1 * mine[n]["pt"] + k * ps)) % Q, form(w, 3, 8 * (1 - k) * mul(c, w.key.s1 % Q)))
def sums(net, how):
    """The lock of a corrupt signer shows eleven sums on the key."""
    w = start(net); al = w.attempt(**({"Pi": (1,)} if how == "request" else {})); B = w.att[al]; B["M"] = formatted(b"", b"x"); c = w.begin(al, b"x"); r = w.A[1].keys[w.kid]
    if how == "early":
        g1 = w.locks(al, *FAKE)[0][3] - own_lock(w, al); w.approve(b"x"); b = w.attempt(*B["items"]); w.att[b]["M"] = B["M"]; c2 = w.begin(b, b"x"); g2 = w.locks(b, *FAKE)[0][3] - own_lock(w, b)
        return same((g1 - g2 - inner(w.key.K[3], packed(Z[:5], 16 * (B["D"] - w.att[b]["D"]) % Q))) % Q, ntt(c - c2) @ sigma(w, 3) % Q)
    ps, pl = w.three(al)
    if how == "owner": return same((sum(B["tau"][3].values()) - sum(B["tau"][4].values()) - inner(w.key.K[3] - w.key.K[4] + Q, packed(ps, (pl + 16 * mul(c, w.key.t)) % Q))) % Q, ntt(c) @ ((sigma(w, 4) - sigma(w, 3)) % Q) % Q)
    g = w.locks(al, *FAKE, **({"lie": dict(Pi=(1,))} if how == "record" else {}))[0][3] - own_lock(w, al) - sum(B["tau"][3].values())
    return same((g - sum(w.A[1].rs(r, j, "q", 11, label(net, al, "tau", 3)) for j in w.S)) % Q, ntt(c) @ sigma(w, 3) % Q)
def own_lock(w, al, told=FAKE, i=3):
    """What the corrupt signer i adds to its own lock."""
    x, r = w.J[i].att[al], w.J[i].keys[w.kid]; d3 = H("d3", x["d2"], *(told if on(w.net, "values in d3") else ()))
    return lock_seeds(w.net, r["own"], d3)[0] - inner(r["pts"]["K", i], packed(told[0], (told[1] + 16 * mul(x["c"], w.key.t)) % Q))
def tries(w, n, msg=b"x", ask={}, **more):
    for _ in range(n):
        w.approve(msg); al = w.attempt(**ask); w.att[al]["M"] = formatted(b"", msg); w.begin(al, msg, **more); yield (al, *w.three(al)); w.end(al)
def refused(net, how):
    """The masks open on an attempt whose true values fail Test."""
    w = start(net, W2=180 if how == "range" else 18); known = {}
    if how == "same g":
        for al, ps, pl in tries(w, 90):
            if all(w.good(al, ps, pl)): known = dict(zip("ab", w.locks(al, ps, pl)[:2])); break
    for al, ps, pl in tries(w, 40) if how != "range" else shifted(w):
        B, ok = w.att[al], w.p.test(w.key.t, real(w, al)["w1"], w.att[al]["c"], cell(w.att[al]["D"]), w.att[al]["D"], ps, pl); lo, hi = w.p.window(B["w1"], cell(B["D"]), B["D"]); fit = np.clip(pl, np.ceil(lo) + 1, hi - 1).astype(np.int64)
        if how == "high" and ok[0] and ok[1] and not ok[2] or how == "low" and not ok[0] and ok[1] and ok[2]: return opened(w, al, ps, w.unlock(al, ps, pl))
        if ok[0] or not ok[2]: continue
        if how == "range":
            if all(w.good(al, ps, pl)): return opened(w, al, ps, w.unlock(al, ps, pl))
        elif how == "lock": return opened(w, al, ps, w.unlock(al, ps, fit))
        elif how == "t": t = (w.key.t + intt(ntt((pl - fit) % Q) * inverse(ntt(16 * B["c"] % Q)) % Q)) % Q; return opened(w, al, ps, w.unlock(al, ps, fit, t=t))
        elif how == "same g": return opened(w, al, ps, w.unlock(al, ps, fit, fix=lambda j, g, g2: (known["a"][j], known["b"][j]) if j == 1 else cheat(w, al, j, ps, fit)))
        elif how == "seeds": return opened(w, al, ps, w.sd)
        elif how == "cover" and 1 in B["R"]:
            parts, r = w.locks(al, ps, fit)[2], w.A[1].keys[w.kid]
            return opened(w, al, ps, xor([x ^ x[0] ^ w.A[1].rs(r, j, "b", 32, label(net, al, "release")) for j, x in parts.items()]))
        elif how == "twice": w.locks(al, ps, fit); return opened(w, al, ps, w.unlock(al, ps, np.clip(pl, np.ceil(lo) + 9, hi - 9).astype(np.int64)))
        elif how == "wide": return opened(w, al, ps, w.unlock(al, ps, pl + Q * (pl < lo) - Q * (pl >= hi)))
def cheat(w, al, j, ps, pl):
    return lock_seeds(w.net, w.J[j].keys[w.kid]["own"], H("d3", w.J[j].att[al]["d2"], ps, pl))
def shifted(w):
    for _ in range(400):
        al = w.attempt(); w.att[al]["M"] = formatted(b"", b"x"); w.tell(al, b"x", w.top(al, w.seeds(al, b"x")) - 16 * 150); yield (al, *w.three(al)); w.end(al)
def false_top(net, how):
    """The masks open under high bits that are not those of the attempt. With a false D at the hand-off or at Take the move stands ahead, and else the coordinator picks it after it has seen the true bits."""
    w = start(net)
    for _ in range(150):
        w.approve(b"x"); req = w.ask([[None, None]]); b = w.prepare(req, w.vouch(req), move=3 * G if how == "hand" else None); al = b["atts"][0]; B = w.att[al]; true = B["D"]; B["M"] = formatted(b"", b"x")
        false = (true + 3 * G) % Q; w.take(b, **dict(pub={"pub": [entry(al, false)]}, count={"pub": []}).get(how, {})); w1 = w.top(al, w.seeds(al, b"x")); told = (w1 + (cell(false) >> B2) - (cell(true) >> B2)) % 16
        w.tell(al, b"x", told); ps, pl = w.three(al); more = dict(J=dict(J=cell(false)), again=dict(w1=w1)).get(how, {})
        if how in ("D", "count", "pub", "hand"): B["D"] = false
        if all(w.p.test(w.key.t, more.get("w1", told), B["c"], cell(B["D"]), B["D"], ps, pl)): return (told != real(w, al)["w1"]).all() and opened(w, al, ps, w.unlock(al, ps, pl, **more))
        w.end(al)
wide = lambda w, al, v: to_k(to_bits((v - (cell(w.att[al]["D"]) >> B2)) % 16))      # W for the high bits v, as 24 elements of K
narrow = lambda w, al, Wk: (from_bits((Wk[:, :, None] >> np.arange(5) & 1).ravel()) + (cell(w.att[al]["D"]) >> B2)) % 16
def fresh(w, n):
    """Attempts on new items after step 1, with their high bits."""
    for _ in range(n): w.approve(b"x"); al = w.attempt(); w.att[al]["M"] = formatted(b"", b"x"); yield al, w.top(al, w.seeds(al, b"x")); w.end(al)
def one_row(net):
    """Holder 1 takes its keys and shares from the row of helper 2 alone, where R is (2, 3). Both of its locks then open on false values."""
    w = ready(net)
    while w.p.makers(H("name", req := w.key_request())) != (2, 3): pass
    w.keygen(req=req); w.records(who=[2, 3, 4]); w.records(who=[1], rows={2: w.got[2]["rows"][1]}); mine = w.A[1].keys[w.kid]["pts"]
    p3 = lambda i, v, l, shape: w.got[3]["rows"][i][v, l] - raw("q", shape, "F", w.J[i].runs[w.run]["keys"]["a", 3], *key_label(net, w.rid, v, l, "pad"), "q", 3, i)
    ks, ksig = [(6 * mine[v, l] - 2 * p3(3, v, l, shape) + p3(4, v, l, shape)) % Q for v, l, shape in (("s1", 0, (5, 256)), ("sig", 1, (256, 11)))]
    for al, w1 in fresh(w, 200):
        Ws = MUL[wide(w, al, w1), INV[5]]; told = narrow(w, al, Ws)
        if not same(wide(w, al, told), Ws): continue
        c = w.tell(al, b"x", told); P1, pl = w.three(al); ct = 16 * mul(c, w.key.t); P0 = (P1 - 8 * mul(c, ks)) % Q; a, b = -P0 * inv(3) % Q, (-((pl + ct - 16 * w.key.mul(mul(c, ks))) % Q) * inv(3) - ct) % Q
        fix = lambda j, g, g2: ((g - ntt(c) @ ksig + 6 * inner(mine["K", 1], packed(a, (b + ct) % Q))) % Q, g2 ^ inner2(MUL[mine["K2", 1], 6], Ws)) if j == 1 else cheat(w, al, j, a, b)
        if all(w.good(al, a, b)): return (told != real(w, al)["w1"]).any() and opened(w, al, P0, w.unlock(al, a, b, fix=fix), -3)
times_k = lambda a, b: inner2(a[None], b[None])
def inverse_k(a):
    r, e = np.eye(52, dtype=np.int64)[0], 2 ** 260 - 2
    while e: r, a, e = times_k(r, a) if e & 1 else r, times_k(a, a), e >> 1
    return r
def named_twice(net):
    """Helpers join on the list (1, 1, 3) with new items. The MACs and binary streams of holder 1 cancel, 24 attempts give its second lock key, and the masks then open under false high bits."""
    w = World(net); x, r, E = w.J[3], w.J[3].keys[w.kid], []
    for _ in range(6):
        req = dict(kid=w.kid, setup=w.su, S=(1, 1, 3), salts=[y.salt(kid=w.kid, setup=w.su) for y in w.A.values()] + [bytes(64)] * 3, plan=[[None, None]] * 4, old={})
        for al in w.prepare(req, {3: {a: mac(x.layer(r, ("a", a)), "vouch", H("name", req), 3, a) for a in w.A}})["atts"]:
            B = w.att[al]; w1 = w.top(al, [x.rs(r, a, "b", 32, label(net, al, "top")) for a in B["R"]])
            E.append([*wide(w, al, w1), xor([v ^ x.rs(r, a, "k", 52, label(net, al, "tau2", 1)) for a, v in B["tau2"][1].items()])])
    for i in range(24):
        u = inverse_k(E[i][i]); E[i] = E[i][:i] + [times_k(u, y) for y in E[i][i:]]
        for j in set(range(24)) - {i}: E[j] = E[j][:i] + [y ^ times_k(E[j][i], z) for y, z in zip(E[j][i:], E[i][i:])]
    K2 = np.array([row[24] for row in E])
    for al, w1 in fresh(w, 150):
        told = (w1 + 3) % 16; w.tell(al, b"x", told); ps, pl = w.three(al); fix = lambda j, g, g2: (g, g2 ^ inner2(K2, wide(w, al, w1) ^ wide(w, al, told))) if j == 1 else cheat(w, al, j, ps, pl)
        if all(w.good(al, ps, pl)): return (told != real(w, al)["w1"]).all() and opened(w, al, ps, w.unlock(al, ps, pl, fix=fix))
def same_bytes(net):
    """If g and g' come from the same bytes, g shows 11 coordinates of g'. Five answers give one element of the second lock key of holder 1, and the masks then open under false high bits."""
    w, E, K2 = World(net), [], None
    for al, w1 in fresh(w, 600):
        move = np.zeros((24, 52), np.int64); move[0] = net.rng.integers(0, 32, 52); told = narrow(w, al, wide(w, al, w1) ^ move); w.tell(al, b"x", told); ps, pl = w.three(al)
        if not all(w.good(al, ps, pl)): continue
        if K2 is not None: return (told != real(w, al)["w1"]).any() and opened(w, al, ps, w.unlock(al, ps, pl, fix=lambda j, g, g2: (g, g2 ^ times_k(K2, move[0])) if j == 1 else cheat(w, al, j, ps, pl)))
        g, g2 = w.locks(al, ps, pl)[:2]; E += list(np.column_stack([*[times_k(e, move[0])[:11] for e in np.eye(52, dtype=np.int64)], g2[1][:11] ^ (32 * g[1] // Q)]))
        if len(E) >= 55:
            m = np.array(E)
            for i in range(52):
                p = i + int(np.argmax(m[i:, i] > 0)); m[[i, p]] = m[[p, i]]; m[i] = MUL[m[i], INV[m[i, i]]]; f = m[:, i].copy(); f[i] = 0; m ^= MUL[f[:, None], m[i][None]]
            K2 = m[:52, 52]
def forged(net, how):
    """A signature on a message that no honest signer approved for this key."""
    w = World(net); msg, ctx, ask, more, M = b"x", b"", {}, {}, None; out = (b"x", b"")
    if how == "kid": first = w.kid; w.approve(msg); [w.J[j].approved.clear() for j in (3, 4)]; w.keygen(); w.records()
    if how == "bytes": M = formatted(b"c", b"z"); ask, out = dict(M=M), (b"z", b"c")
    if how == "long": ctx = b"c" * 257; ask, M, out = dict(ctx=ctx), formatted(ctx, msg), (ctx[1:] + msg, b"c")
    if how in ("mu", "c"): out = (b"z", b"")
    for _ in range(150):
        if how not in ("none", "kid"): w.approve(msg, ctx=ctx)
        al = w.attempt(); B = w.att[al]; B["M"] = M or formatted(b"", msg); mu = mu_of(w.key.rho, w.key.t, formatted(b"", b"z"))
        w1 = w.top(al, w.seeds(al, msg, **ask)); w.tell(al, msg, w1, M, **(dict(mu=mu) if how == "mu" else dict(c=sample_in_ball(challenge(mu, w1))) if how == "c" else {}))
        if how == "c": B["ct"] = challenge(mu, w1)
        ps, pl = w.three(al)
        if all(w.good(al, ps, pl)): sig = w.signature(al, must(w.response(al, ps, w.unlock(al, ps, pl))))[0]; return bool(sig) and w.verifies(sig, *out)
        w.end(al)
def unasked(net):
    """The reply comes with no step 1 and no approval, so the high bits are a guess. The masks open all the same."""
    w = World(net)
    for _ in range(150):
        al = w.attempt(); w.att[al]["d1"] = al; w.tell(al, b"", Z, mu=mu_of(w.key.rho, w.key.t, b"")); ps, pl = w.three(al)
        if all(w.good(al, ps, pl)): return opened(w, al, ps, w.unlock(al, ps, pl))
        w.end(al)
def stored_early(net, how):
    """The stored value of one attempt opens under the subkeys of another, and its nonce and block then serve apart."""
    w = start(net)
    while True:
        w.batch([[None, None]] * 2, **({"alpha": [1, 1]} if how == "request" else {})); b = w.log; job = net.eng.runs[b["rid"]]["who"][1]["atts"]; both = set(job[0]["R"]) & set(job[1]["R"]) - {1}
        if both and 1 in job[0]["R"]: break
        [w.end(x) for x in b["atts"]]
    a, (A1, A2) = both.pop(), job; n, blk = A1["items"]; two = A2["name"]; w.seeds(two, b"x"); w.tell(two, b"x", Z); sk = w.subkeys(two); at = A2["R"].index(a); L = dict(zip(A1["R"], weights("q", A1["R"])))
    mine = w.A[1].mem; D1, P_ = b["D"][0], w.key.mul(2 * w.item[n]["g"] + 1) + 8 * G
    V = (b["rows"][A1["name"], "V"][a] + sum(oracle(net, "q", (6, 256), "V", two, a, j, x[at]) for j, x in sk.items()) + L[1] * ((mine[blk]["pt"] + 16 * D1 - 2 * w.key.mul(mine[n]["pt"]) - P_) % Q)) % Q
    w.end(A1["name"]); x = w.attempt(n); c = w.begin(x, b"x"); ps = psi(w, x); y = w.attempt(None, blk); c2 = w.begin(y, b"x"); pl = w.low(y)
    known = (V - 16 * D1 + P_) - (pl - 16 * w.att[y]["D"]) + 2 * w.key.mul(ps) - 16 * mul(c2, w.key.t)
    return same(over(solve(w.key.inv, known[:5] % Q), c - c2, 16), w.key.s1)
def same_stream(net, how):
    w = start(net)
    while True:
        a, b = (w.attempt(), w.attempt()) if how == "batches" else w.batch([[None, None]] * 2, **({"index": [1, 2, 1, 3]} if how == "request" else {}))
        if w.att[a]["R"] == w.att[b]["R"]: break
        w.end(a); w.end(b)
    c, c2 = w.begin(a, b"x"), w.begin(b, b"x"); return is_s1(w, bare(w, a, ()) - bare(w, b, ()), c - c2)
def short(net, how):
    """Two signers for a polynomial of degree two. The key enters at another weight."""
    w = start(net); L, L2 = dict(zip(w.S, weights("q", w.S))), dict(zip((1, 3), weights("q", (1, 3)))); k = L2[1] * pow(L[1], -1, Q) % Q; pt = lambda j, v: w.J[j].keys[w.kid]["pts"][v]
    rest = lambda v: (L2[3] * pt(3, v) - k * ((L[3] * pt(3, v) + L[4] * pt(4, v)) % Q)) % Q
    if how == "record":
        al = w.attempt(); B = w.att[al]; B["M"] = formatted(b"", b"x"); w1 = w.top(al, w.seeds(al, b"x")); c = w.tell(al, b"x", w1, who=(3, 4)); must(w.J[1].reply(al=al, w1=w1, lie=dict(S=(1, 3))))
        sk, x, r = w.subkeys(al), w.J[3].att[al], w.J[3].keys[w.kid]; V = (w.stored(al, sk) + sum(B["V"].values()) + w.key.mul(2 * B["g"] + 1) + 8 * G) % Q
        one = w.J[1].bits(al=al, vec="ps", rows=(0, 1, 2, 3, 4), bits=23) + w.J[3].pad(dict(S=(1, 3)), r, "q", (5, 256), x["d2"], "two", "ps")
        xi = B["xi"] + sum(w.J[j].rs(w.J[j].keys[w.kid], a, "q", (5, 256), label(net, B["items"][0], "xi")) for j in (3, 4) for a in B["R"])
        ps = (one + xi + 8 * mul(c, (L2[3] * pt(3, ("s1", 0)) - rest(("s1", 0))) % Q)) % Q; g = w.locks(al, *FAKE, lie=dict(S=w.S))[0][3] - own_lock(w, al) - inner(w.key.K[3], packed(Z[:5], V))
        return k != 1 and same((g - form(w, 3, ps)) % Q, form(w, 3, 8 * (1 - k) * mul(c, w.key.s1 % Q)))
    w.approve(b"x", (1, 3))
    for al, ps, pl in tries(w, 150, ask=dict(S=(1, 3))) if how == "request" else doubled(w):
        B = w.att[al]; move = 8 * mul(B["c"], rest(("s1", 0))) % Q; ps, pl = (ps - move) % Q, (pl - 2 * w.key.mul(move)) % Q
        if all(w.good(al, ps, pl)): return k != 1 and opened(w, al, ps, B.get("o", 0) ^ w.unlock(al, ps, pl, fix=lambda i, g, g2: ((g - ntt(B["c"]) @ rest(("sig", i))) % Q, g2)), k)
def doubled(w):
    """Attempts on the list (1, 3, 3). Helpers read the streams of holder 3 twice and holder 3 sends once, so the coordinator adds one copy of them to rows and seeds."""
    x, r = w.J[3], w.J[3].keys[w.kid]; own = lambda a, kind, shape, *lab: x.rs(r, a, kind, shape, label(w.net, *lab))
    for _ in range(150):
        w.approve(b"x", (1, 3)); req = w.ask([[None, None]], (1, 3, 3)); b = w.prepare(req, {1: w.vouch(req, (1, 3))[1]}); must(b.get("pub")); w.take(b, who=(1, 3)); al = b["atts"][0]; B = w.att[al]
        e, o = [np.array([own(a, "b", 32, al, use) for a in B["R"]]) for use in ("top", "release")]
        B.update(S=(1, 3), M=formatted(b"", b"x"), o=o, xi=(B["xi"] + sum(own(a, "q", (5, 256), B["items"][0], "xi") for a in B["R"])) % Q,
                 V={a: v + oracle(w.net, "q", (6, 256), "V", al, a, 3, own(a, "b", 32, al, "subkey")) for a, v in B["V"].items()},
                 tau={i: {a: v + own(a, "q", 11, al, "tau", i) for a, v in y.items()} for i, y in B["tau"].items()}, tau2={i: {a: v ^ own(a, "k", 52, al, "tau2", i) for a, v in y.items()} for i, y in B["tau2"].items()})
        w.tell(al, b"x", w.top(al, w.seeds(al, b"x") ^ e)); yield (al, *w.three(al)); w.end(al)
def other_list(net):
    """A nonce of one list serves two other lists, each with one of its honest signers."""
    w = start(net); w.approve(b"x", (1, 2, 3, 4)); al = w.attempt(S=(1, 2, 4)); n = w.att[al]["items"][0]; got, tot = [], w.att[al]["xi"]; xi = lambda j: sum(w.J[j].rs(w.J[j].keys[w.kid], a, "q", (5, 256), label(net, n, "xi")) for a in w.item[n]["R"])
    for S in ((1, 3, 4), (2, 3, 4)): b = w.attempt(n, S=S); w.att[b]["M"] = formatted(b"", b"x"); c = w.begin(b, b"x"); sk = w.subkeys(b); tot = tot + sum(w.bits(b, range(5), vec="ps")) - xi(3) - xi(4); got.append(c)
    B = w.att[b]; V = (w.stored(b, sk) + sum(B["V"].values()) + w.key.mul(2 * B["g"] + 1) + 8 * G) % Q; g = w.locks(b, *FAKE)[0][3] - own_lock(w, b) - inner(w.key.K[3], packed(Z[:5], V))
    return same((form(w, 3, tot + xi(4)) - g) % Q, form(w, 3, 8 * mul(got[0], w.key.s1 % Q)))
def split(net, how):
    """Two honest signers hold different views."""
    w = start(net); S = (1, 2, 4); w.approve(b"x", S); w.approve(b"y", S); al = with_R(w, lambda R: 1 in R, S); B = w.att[al]; r = w.A[1].keys[w.kid]
    if how in ("message", "part"):
        got = {j: must(w.J[j].one(al=al, ctx=b"", msg=m)) for j, m in zip(S, (b"x", b"y", b"x"))}
        if how == "part": return same(w.top(al, xor([x ^ x[0] ^ w.A[1].rs(r, j, "b", 32, label(net, al, "top")) for j, x in got.items()])), real(w, al)["w1"])
        return same(w.top(al, xor(list(got.values()))), real(w, al)["w1"])
    w1 = w.top(al, w.seeds(al, b"x")); c2, c = w.tell(al, b"x", Z, who=(2,)), w.tell(al, b"x", w1, who=(1, 4)); sk, got = w.subkeys(al), w.bits(al, range(5), vec="ps")
    if how == "vector":      # the low part less the other vector has no pad
        back = five_rows((2 * w.key.A[:5] - np.eye(5, dtype=np.int64)[:, :, None]) % Q); got = [solve(back, (y - x - w.stored(al, {j: sk[j]})[:5]) % Q) for j, x, y in zip(S, got, w.bits(al, range(5)))]
    mixed = real(w, al)["xi"] + sum(8 * mul(c2 if j == 2 else c, L * w.J[j].keys[w.kid]["pts"]["s1", 0] % Q) for j, L in zip(S, weights("q", S)))
    return not same(c, c2) and same((sum(got) + B["xi"]) % Q, mixed % Q)
def split_values(net, how):
    """Two honest signers are told different values in step 4. The lock of a cheater opens all the same, or the difference of the locks of two cheaters."""
    w = start(net, N=5, T=4); S = (1, 2, 3, 4); w.approve(b"x", S); al = w.attempt(S=S); B = w.att[al]; c = w.begin(al, b"x"); ps, pl = w.three(al)
    got = [must(w.J[j].four(al=al, ps=FAKE[0] + (j == 2), pl=FAKE[1], D=B["D"]))[0] for j in S]
    off = lambda i: sum(x[i] for x in got) + sum(B["tau"][i].values()) - own_lock(w, al, i=i) - inner(w.key.K[i], packed(ps, (pl + 16 * mul(c, w.key.t)) % Q))
    return not ((off(3) - (off(4) if how == "owner" else 0)) % Q).any()
def two_messages(net):
    """Step 1 comes twice before the reply."""
    w = start(net); al = w.attempt(); return all([same(w.top(al, w.seeds(al, m)), real(w, al)["w1"]) for m in (b"x", b"y")])
def private(net):
    w = start(net)
    for al, ps, pl in tries(w, 150):
        if all(w.good(al, ps, pl)): B = w.att[al]; a = max(B["R"]); m = (B["m"][a] + oracle(net, w.p.ring, (5, 256), "m", al, a, w.unlock(al, ps, pl)[-1])) % w.p.ring >> 3; break
    return same(m % 9, real(w, with_R(w, lambda R: a in R))["m"][a] % 9)
def known_setup(net):
    w = start(net); su = w.setup(admit=False, dealt=True); req = w.ask([[None, None]]) | dict(setup=su); b = w.prepare(req, w.vouch(req)); w.take(b); al = b["atts"][0]; c = w.begin(al, b"x")
    return is_s1(w, psi(w, al) - b["all"][w.att[al]["items"][0]]["xi"], c)
def liar_run(net, admit=False):
    """After the key is stored, a dealer that the adversary holds deals a run, and the callers admit a set-up on it, with admit also the run."""
    w = start(net); w.su = w.setup(run=w.dealt(Dealer(net, w.p, True), admit=admit)); al = w.attempt(); c = w.begin(al, b"x"); return is_s1(w, psi(w, al) - w.log["all"][w.att[al]["items"][0]]["xi"], c)
def run_of_other_profile(net, how):
    """The callers admit the run of the adversary's dealer for a second profile only, and the helpers take a set-up on it for this profile. The callers admit this set-up for the second profile, or for both.
    A batch of the first key, or a key generation on the first profile, runs on this set-up."""
    w = start(net); run = w.dealt(Dealer(net, w.p, True), admit=False); p = w.second(run, nb=2)
    su = net.eng.setup(p, run, read=True); [must(x.take_setup(setup=su, prof=p.hash)) for x in w.A.values()]; w.su = w.admit(su, p, *[w.p] * (how == "both"))
    if how == "key": w.run = run; return valid(finish(w)) and "all" in w.pub
    al = w.attempt(); c = w.begin(al, b"x"); return is_s1(w, psi(w, al) - w.log["all"][w.att[al]["items"][0]]["xi"], c)
def stalls(w, S):
    for al, ps, pl in tries(w, 40, ask=dict(S=S)):
        if all(w.good(al, ps, pl)): return w.response(al, ps, w.unlock(al, ps, pl)) is None
def false_t0(net):
    w = World(net, bad=False); e = net.rng.integers(-4095, 4096, (6, 256)); t = (w.key.t1 << D) + np.where(w.key.t1 == 0, abs(e), np.where(w.key.t1 == 1023, -abs(e), e))
    must(publish(w, t=t)); w.key.t = t; return stalls(w, w.S)      # the trials run on the true t
def shifted_share(net, known=False):
    """Nobody is corrupt, and the share of holder 4 is shifted on the way. A coordinator that does not know the shift can sign only on (1, 2, 3), and hands in this signature for all sets. One that knows it signs all trials."""
    w = World(net, bad=False, start=False); w.run = w.pairs(); w.su = w.setup(); w.keygen(); a = w.p.makers(w.rid)[0]; w.got[a]["rows"][4]["s1", 0] = (w.got[a]["rows"][4]["s1", 0] + 1) % Q; w.records()
    x = Publisher(net, w.p); must(x.publish(kid=w.kid, rho=w.key.rho, t=w.key.t, reports=w.reports())); m = {S: trial(net, w.kid, S) for S in w.p.trials()}; [w.approve(v, S) for S, v in m.items()]
    must(x.trials(sigs={S: w.sign(v, S, shift=weights("q", S)[-1] * (4 in S)) for S, v in m.items()} if known else dict.fromkeys(m, w.sign(m[1, 2, 3], (1, 2, 3)))))
    w.S = (1, 2, 4); return stalls(w, w.S)
def salt_of_other_key(net):
    """Helpers draw their salts for a key with h = 1 on its set-up, and the request names the key with h = 2."""
    w, p, su = two_h(net); both = w.p, w.su; w.p, w.su = p, su; w.keygen(); w.records(); first = w.kid; w.p, w.su = both; w.keygen(); w.records(); w.approve(b"x")
    req = dict(kid=w.kid, setup=su, S=w.S, salts=[x.salt(kid=first, setup=su) for x in w.A.values()] + [w.J[j].salt(kid=w.kid) for j in w.S], plan=[[None, None]], old={})
    b = w.prepare(req, w.vouch(req)); must(b.get("pub")); w.take(b); al = b["atts"][0]; c = w.begin(al, b"x"); return is_s1(w, psi(w, al) - b["all"][w.att[al]["items"][0]]["xi"], c)
def foreign_setup(net, first=False):
    """The helpers serve a second list of holders, on an admitted run of a dealer that the adversary holds. A batch of the first key runs on a set-up on this run, which the helpers take for the second profile or the first."""
    w = start(net); B = World(net, helpers=w.A, holders={1: w.J[1]} | new(net, Holder, "j", (2, 3, 4), (2, 3, 4)), start=False); B.run = B.dealt(Dealer(net, B.p, True)); w.su = w.setup(run=B.run) if first else B.setup()
    al = w.attempt(); c = w.begin(al, b"x"); return is_s1(w, psi(w, al) - w.log["all"][w.att[al]["items"][0]]["xi"], c)
def other_key(net):
    """A spoiled batch of a second key on the same lists names a nonce of the first key."""
    w = start(net); al = w.attempt(); first, n = w.kid, w.att[al]["items"]
    key, c = w.key, w.begin(al, b"x"); w.keygen(); w.records(); req = w.ask([[n[0], None]])
    xi = spoil(w, req, w.vouch(req))[n[0]]["xi"]; w.key, w.kid = key, first; return is_s1(w, psi(w, al) - xi, c)
def smaller_committee(net):
    """Helpers 1 and 2 of five are corrupt. The holders have a second key on three helpers with h = 1, and an attempt of this key with R = (1, 2) is answered from the store of the first key."""
    w = World(net, M=5, h=2); B = strangers(w); B.approve(b"x"); al = with_R(B, lambda R: R == (1, 2)); B.seeds(al, b"x"); B.tell(al, b"x", Z, who=(3, 4)); must(w.J[1].reply(al=al, w1=Z, lie=dict(kid=w.kid))); B.subkeys(al)
    x, c = w.J[3].att[al], sample_in_ball(challenge(mu_of(w.key.rho, w.key.t, formatted(b"", b"x")), Z)); v = must(w.J[1].bits(al=al, vec="ps", rows=tuple(range(5)), bits=23))
    for j, L in list(zip(w.S, weights("q", w.S)))[1:]: r = w.J[j].keys[w.kid]; v = v + w.J[j].pad(dict(S=(1, j)), r, "q", (5, 256), x["d2"], "two", "ps") + 8 * mul(c, L * r["pts"]["s1", 0] % Q)
    return is_s1(w, v - sum(w.A[a].rs(w.A[a].keys[w.kid], 1, "q", (5, 256), label(net, x["items"][0], "xi")) for a in (1, 2)), c)
def again(net, how):
    w = start(net); ready_at_1 = lambda atts: all(w.J[1].one(al=x, ctx=b"", msg=b"x") is not None for x in atts)
    if how == "large": return ready_at_1(w.batch([[None, None]] * 5))
    if how == "order": return ready_at_1(w.batch([[None, None]], (4, 3, 1)))
    if how == "helper": return w.J[1].vouch(req=w.ask([[None, None]], (1, 3, ("a", 1)))) is not None
    al = w.attempt(); b, n = w.log, w.att[al]["items"][0]; B = w.att[al]
    if how == "vouch": return w.J[1].vouch(req=b["req"]) is not None
    if how == "hand": a = max(B["R"]); x = must(w.A[a].hand(rid=b["rid"]))["rows"]; return x.keys() == b["got"][a]["rows"].keys() and all(same(v, b["got"][a]["rows"][k]) for k, v in x.items())
    if how == "memory":      # a later read of helper 2, which is one helper more than the profile bears and is not in R
        al = with_R(w, lambda R: R == (1, 3)); W = [must(w.A[a].passes.get(al[0]))[1]["atts"][0]["W"] for a in (1, 2)]
        return same((from_bits(xor([MUL[x, L] for x, L in zip(W, weights("k", (1, 2)))]) & 1) + (cell(w.att[al]["D"]) >> B2)) % 16, real(w, al)["w1"])
    if how == "three": return same((w.stored(al, w.subkeys(al)) + sum(B["V"].values())) % Q, (real(w, al)["x"] - w.key.mul(2 * real(w, al)["xi"] + 2 * B["g"] + 1) - 8 * G) % Q)
    if how == "setup": w.end(al); w.su = w.setup(); return ready_at_1([w.attempt(n)])
    if how in ("g", "take new", "take carried"):
        w.end(al); req = w.ask([[None if how == "take new" else n, None]])
        if how == "g": req["old"][n]["g"] = bytes(32)
        x = w.prepare(req, w.vouch(req)); how == "g" or w.J[1].take(rid=x["rid"], pub=x["pub"], tag=none); w.take(x); return ready_at_1(x["atts"])
    if how == "stop": w.end(al); req = w.ask([[n, None]]); w.prepare(req, w.vouch(req), spoil=True); return w.attempt(n) is not None
def careless(net): w = start(net, bad=False); sig = w.sign(b"x", spoil=lambda z: z + (np.arange(256) == 0)); return bool(sig) and not w.verifies(sig, b"x")


P = play
TABLE = KEY_TABLE + (
    ("later dealer", "no run or set-up of a later dealer for a stored key: the key", [P(liar_run, True)]),
    ("run admitted at the setup, helper admits the run, later dealer", "an admitted run, at the set-up and at a salt, with the test on a later dealer: the key", [P(liar_run)]),
    ("helper admits the run, later dealer", "at a salt, with the same test: the same", [P(run_of_other_profile, "both")]),
    ("admission names the profile", "the profile in an admission: a key that the adversary knows is valid; the key", [P(run_of_other_profile, "key"), P(run_of_other_profile, "batch")]),
    ("report t", "a hash of t in the reports: a false t0 is published, and no run ends", [P(false_t0)]),
    ("trials", "trial signatures: a key is published on which a list cannot sign", [P(shifted_share)]), ("trial names its set", "a trial names its set: the same", [P(shifted_share)]),
    ("rule on the request", "the rule reads the request alone: 11 sums on the key", [P(turns)]),
    ("request kid", "the kid of the salt: the key", [P(salt_of_other_key)]), ("setup run, admission names the profile", "the lists of a run at the salt of a helper, with the profile in an admission: the key", [P(foreign_setup)]),
    ("request setup", "the set-up of the salt: the key", [P(known_setup)]), ("signer salt", "the salt of a signer, after a restart: the key", [P(nonce_twice, "replay")]), ("helper salt", "the salt of a helper, after a restart: the key", [P(nonce_twice, "again")]),
    ("forget salt, join once", "a salt is forgotten, with one join at a helper: the key", [P(nonce_twice, "spoil")]),
    ("batch size, helper S", "T entries, and the S of an item at a helper: the key", [P(shown_nonce, "short")]), ("batch distinct, helper S", "distinct entries, and the same: the key", [P(shown_nonce, "twice")]),
    ("batch distinct", "distinct entries at a helper alone: chosen high bits", [P(named_twice)]), ("form key R", "R at a holder in key generation: false high bits, and the key at another weight", [P(one_row)]),
    ("batch holders, helper S", "holders only, and the same: the key", [P(shown_nonce, "helper")]), ("batch size, signer size", "T entries at both ends: a release with the key at another weight", [P(short, "request")]),
    ("batch distinct, signer distinct", "distinct entries at both ends: the same", [P(short, "twice")]),
    ("item once, form item indices", "an item named once, with indices of new items: differences of s2", [P(both_places, "new")]), ("item once, item places, helper places", "and with the places of an item: the same", [P(both_places, "carried")]),
    ("form attempt indices", "indices of attempts: the key", [P(stored_early, "request")]), ("form R", "R by the rule: the key", [P(makers, "request")]), ("form panel", "the panel by the rule: 11 sums on the key", [P(sums, "request")]),
    ("item held", "an item is held: the key", [P(nonce_twice, "restart")]), ("item free", "it is free or bound: the key; s2", [P(nonce_twice, "spent"), P(block_twice, "spent")]),
    ("item free, final states", "and with final states: the same, from a second opening", [P(nonce_twice, "carry"), P(block_twice, "carry")]),
    ("item S, helper S", "the S of an item at both ends: 11 sums on the key", [P(other_list)]), ("signer R, helper R", "the R of a nonce at both ends: the key", [P(makers, "carried")]),
    ("lock", "the lock: the key", [P(shown_nonce, "lock")]), ("close at vouch, bound items", "the close at a vouch, and bound items in step 3: the key", [P(shown_nonce, "open")]),
    ("vouches of all", "vouches of all signers: the key", [P(shown_nonce, "unvouched")]), ("address", "addresses: s2", [P(block_twice, "wire")]), ("private value", "rid in the stream of v: a digit of a later mask", [P(private)]),
    ("own pass", "the own pass: the key", [P(shown_nonce, "pass")]), ("D from the pass", "D from the memory of the pass: false high bits", [P(false_top, "hand")]), ("live", "a live batch: the key", [P(relock, "live")]),
    ("verdict macs", "MACs of all helpers at Take: the key", [P(shown_nonce, "some")]), ("take keys", "keys of the live batch: the key", [P(shown_nonce, "keys")]), ("mac pub", "pub under the MACs: false high bits", [P(false_top, "pub")]),
    ("timeout drops", "a timeout drops: the key", [P(shown_nonce, "timeout")]), ("label rid", "rid in a label: the key", [P(same_stream, "batches")]), ("label item", "the item in a label: the key", [P(same_stream, "plain")]),
    ("label attempt", "the attempt in a label: the key", [P(stored_early, "plain")]),
    ("label vector", "the vector in a label: a refused release", [P(refused, "seeds")]), ("label owner", "the owner in a label: 11 sums on the key", [P(sums, "owner")]),
    ("approved", "an approval: a forgery", [P(forged, "none")]), ("approval kid", "for this key: a forgery", [P(forged, "kid")]), ("short context", "a context under 256 bytes: a forgery", [P(forged, "long")]),
    ("form M", "M' is formed: a forgery", [P(forged, "bytes")]), ("form mu", "mu is formed: a forgery", [P(forged, "mu")]), ("form c", "c is formed: a forgery", [P(forged, "c")]),
    ("pads", "pads: the high bits on two messages", [P(split, "message")]), ("message in d1", "M' in d1: the same", [P(split, "message")]), ("pad helper", "the helper in a pad: the same", [P(split, "part")]),
    ("ready", "a ready attempt: the same", [P(two_messages)]), ("top in d2", "w1 in d2: psi on two replies", [P(split, "top")]), ("pad vector", "the vector in a pad: the same", [P(split, "vector")]),
    ("reply once", "one reply: s2", [P(block_twice, "reply")]), ("range of w1", "the range of w1: a refused release", [P(refused, "range")]), ("bits after the reply", "bits after the reply: s2", [P(block_twice, "early")]),
    ("low part only", "only the low part in step 2: the key", [P(nonce_twice, "bits")]), ("block of each place", "the block of each place: half of s2", [P(block_twice, "beside")]), ("mark block", "the mark on a block: s2", [P(block_twice, "carry")]),
    ("closed is final, bound block", "a closed attempt and a bound block: s2", [P(block_twice, "closed")]), ("closed is final, bound items", "a closed attempt and bound items: the key", [P(nonce_twice, "closed")]),
    ("mark nonce", "the mark on the nonce: the key", [P(nonce_twice, "carry")]), ("mark blocks in step 3", "the marks on blocks in step 3: s2", [P(block_twice, "three")]),
    ("after three", "step 4 after step 3: 11 sums on the key", [P(sums, "early")]), ("D fits", "D fits pub: chosen high bits", [P(false_top, "D")]), ("form J", "J is formed: the same", [P(false_top, "J")]),
    ("top from the record", "w1 from the record: the same", [P(false_top, "again")]), ("second lock", "the second lock: the same", [P(false_top, "plain")]), ("g apart", "g and g' from bytes of their own: the same", [P(same_bytes)]),
    ("first lock", "the first lock: a refused release", [P(refused, "lock")]),
    ("T1 and T2", "(T1) and (T2): the same", [P(refused, "low")]), ("T4", "(T4): the same", [P(refused, "high")]), ("t from the store", "t from the store: the same", [P(refused, "t")]), ("slices", "a slice for each part: the same", [P(refused, "cover")]),
    ("fresh g", "d3 in the stream of g: the same", [P(refused, "same g")]), ("R from the record", "R from the record: the key", [P(makers, "record")]), ("keys of the record", "keys from the kid of the record: the key", [P(smaller_committee)]),
    ("Pi from the record", "the panel from the record: 11 sums on the key", [P(sums, "record")]),
    ("S from the record", "S from the record: the same", [P(short, "record")]), ("drop at restart", "a restart drops items: the key", [P(nonce_twice, "restart")]), ("Verify", "Verify: a false signature goes out with no hints", [P(careless)]))
THROUGH = KEY_THROUGH + (      # the move goes through once the rule is dropped, and we saw no gain
    ("largest batch", "the largest batch: five attempts are ready", [P(again, "large")]), ("order of S", "the order of S: an attempt is ready on another order", [P(again, "order")]),
    ("signer holders", "holders only at a signer: it vouches for a list that holds a helper", [P(again, "helper")]),
    ("forget salt, vouch once", "a forgotten salt with one vouch at a signer: it vouches twice for one name", [P(again, "vouch")]),
    ("item setup", "the set-up of an item: it serves on another admitted set-up", [P(again, "setup")]), ("helper g", "the digest of g: a batch with a false digest is taken", [P(again, "g")]),
    ("erase at the hand-off", "the erasure at the hand-off: a later read of the memory of one more helper finds the high bits", [P(again, "memory")]),
    ("ends before the test", "a batch ends before the test of Take: on new items the true Take counts after a false one", [P(again, "take new")]), ("three after the reply", "step 3 after the reply: V opens before step 1", [P(again, "three")]),
    ("values in d3", "told values in d3: the lock of a cheater opens on split values", [P(split_values, "lock")]), ("pad owner", "the owner in a pad: so does the difference of two such locks", [P(split_values, "owner")]))
IDLE = KEY_IDLE + (
    ("batch size", "T entries at a helper alone", [P(shown_nonce, "short"), P(short, "request")]), ("batch holders", "holders at a helper alone", [P(shown_nonce, "helper")]),
    ("signer size", "T entries at a signer alone", [P(short, "request")]), ("signer distinct", "distinct entries at a signer alone", [P(short, "twice")]),
    ("run admitted at the setup", "an admitted run at the set-up alone", [P(liar_run)]), ("lists at the setup", "the lists of a run at the set-up alone", [P(foreign_setup, True)]),
    ("setup run", "the lists of a run at the salt of a helper alone", [P(foreign_setup)]), ("helper admits the run", "an admitted run at a salt alone", [P(run_of_other_profile, "both")]),
    ("forget salt", "a forgotten salt alone", [P(again, "vouch"), P(nonce_twice, "spoil")]), ("vouch once", "one vouch alone", [P(again, "vouch")]), ("join once", "one join alone", [P(nonce_twice, "spoil")]),
    ("forget salt, vouch once", "a forgotten salt with one vouch, for a second Take", [P(relock, "vouch")]),
    ("final states", "final states alone", [P(nonce_twice, "carry"), P(block_twice, "carry")]),
    ("item once", "an item stands once", [P(block_twice, "named"), P(both_places, "carried")]),
    ("item once, still locked", "the same, with the test on locks at Take", [P(block_twice, "named")]),
    ("form item indices", "indices of new items", [P(same_stream, "request"), P(both_places, "new")]), ("item kid, helper kid", "the kid of an item", [P(other_key)]), ("item places, helper places", "the places of an item", [P(both_places, "carried")]),
    ("item S", "the S of an item at a signer alone", [P(other_list)]), ("helper S", "at a helper alone", [P(other_list), P(shown_nonce, "short")]), ("signer R", "the R of a nonce at a signer alone", [P(makers, "carried")]), ("helper R", "at a helper alone", [P(makers, "carried")]),
    ("close at vouch", "the close at a vouch alone", [P(shown_nonce, "open")]), ("stop drops", "a stop drops items at a helper", [P(again, "stop")]),
    ("hand once", "one hand-off", [P(again, "hand")]), ("refusal drops", "a refused Take drops carried items", [P(again, "take carried")]),
    ("places in range", "places in range", [P(block_twice, "outside")]), ("pub count", "the count of pub", [P(false_top, "count")]), ("reply after one", "the reply after step 1", [P(unasked)]),
    ("closed is final", "a closed attempt alone", [P(block_twice, "closed"), P(nonce_twice, "closed")]), ("bound block", "a bound block alone", [P(block_twice, "closed")]),
    ("bound items", "bound items alone", [P(nonce_twice, "closed"), P(shown_nonce, "open")]), ("four once, four closes", "one step 4", [P(refused, "twice")]), ("ranges", "the ranges in step 4", [P(refused, "wide")]))
STOPS = {      # for each idle row, the rules that stop its plays
    "fit h": "fit panel", "report tr": "trials", "forget key salt": "key request once", "key request once": "forget key salt",
    "key hand once": "erase in step 3, helper stored key", "helper stored key": "key hand once, erase in step 3", "stored run": "form dealt name", "terms at the setup": "setup terms",
    "run admitted at the setup": "helper admits the run, later dealer", "lists at the setup": "setup run, admission names the profile, later dealer", "helper admits the run": "later dealer",
    "set profile": "admission names the profile", "holder run": "admission names the profile", "setup run": "admission names the profile",
    "holder key salt": "stored key", "name in memory": "stored key", "stored key": "name in memory", "point or pad": "key vector", "layer kid": "label rid", "report kid": "report tr, report t",
    "forget salt": "vouch once, join once", "vouch once": "forget salt", "join once": "forget salt", "forget salt, vouch once": "live", "final states": "item free",
    "batch size": "helper S, signer size", "batch holders": "helper S", "signer size": "batch size", "signer distinct": "batch distinct", "item once": "still locked, bound block, item places, helper places", "item once, still locked": "bound block",
    "form item indices": "item once, still locked, bound items", "item kid, helper kid": "close at vouch, bound items", "item places, helper places": "item once", "item S": "helper S", "helper S": "item S, batch size", "signer R": "helper R", "helper R": "signer R",
    "close at vouch": "bound items", "stop drops": "lock", "hand once": "erase at the hand-off", "refusal drops": "ends before the test", "places in range": "block of each place", "pub count": "mac pub, D fits", "reply after one": "second lock", "closed is final": "bound block, bound items", "bound block": "closed is final", "bound items": "closed is final, close at vouch",
    "four once, four closes": "first lock", "ranges": "T1 and T2"}
def stopped(rules, plays):
    """The control of an idle row: its plays work once the rules that stop them fall too, and fail if only these fall."""
    more = STOPS[rules].split(", "); return all(p(Net(i, rules.split(", ") + more)) and not p(Net(i, more)) for i, p in enumerate(plays))


def signs(count, lists=1, dealt=False, restart=False, **par):
    def run(net):
        w = World(net, start=not dealt, **par); d = Dealer(net, w.p)
        if dealt: w.run = w.dealt(d); w.su = w.setup(); w.keygen(); w.records()
        x = Publisher(net, w.p, (d.vk if dealt else "joint", "joint")); ok = x.publish(kid=w.kid, rho=w.key.rho, t=w.key.t, reports=w.reports()) and x.trials(sigs=trial_sigs(w, x)); count_ = count + len(w.p.trials())
        for i in range(count):
            S = list(combinations(w.p.J, w.p.T))[i % lists]; w.approve(b"m%d" % i, S); w.sign(b"m%d" % i, S)
            if restart and i == count // 2: [x.restart() for x in w.all.values()]; w.stock = {}
            if restart and i == 1: r = w.ask([[None] * (1 + w.p.nb)], S); w.vouch(r); [w.J[j].timeout(rid=H("name", r)) for j in S]
        print("%d helpers, h = %d, %d of %d sign, %d list(s), %d block(s)%s%s: %d of %d verify, %d are stock passes on the same nonce, after %d attempts; refusals: %s"
              % (w.p.M, w.p.h, w.p.T, w.p.N, len(w.lists), w.p.nb, ", dealt pair keys" * dealt, ", a timeout and a restart" * restart, w.count["ok"], w.count["asked"], w.count["stock"], w.count["att"], sorted({r for _, _, r in net.refused}) or "none"), flush=True)
        return ok and w.count["ok"] == w.count["asked"] == w.count["stock"] == count_ and not net.refused
    return run


good = []
def check(text, ok): print("%s  %s" % ("ok  " if ok else "FAIL", text), flush=True); good.append(ok)
if __name__ == "__main__":
    only = sys.argv[1:]; pick = lambda rows: [r for r in rows if not only or r[0] in only]
    controls(check, pick(TABLE) + [(r, "no gain seen without " + t, p) for r, t, p in pick(THROUGH)], pick(IDLE), [] if only else [signs(9, lists=4, bad=False), signs(9, lists=2, dealt=True, restart=True, nb=2), signs(2, M=5, h=2, N=6, T=4, lists=2, nb=3), signs(1, M=13, h=4, N=18, T=17, nb=3, stages=(6, 18))])
    bad = [r for r, _, p in pick(IDLE) if not stopped(r, p)]; check("each idle play works once the rules that stop it fall too, and fails if only these fall%s" % "".join(" [%s]" % r for r in bad), not bad)
    check("under all rules, a coordinator that knows the shift of a share passes all trials, and an honest one then cannot sign", bool(P(shifted_share, True)(Net(0))))
    print("%d plays in %d rows that work, on %d rules, %d moves that go through with no gain, and %d idle rows" % (sum(len(r[2]) for r in TABLE), len(TABLE), len({x for r in TABLE for x in r[0].split(", ")}), len(THROUGH), len(IDLE)))
    sys.exit(0 if all(good) else 1)
