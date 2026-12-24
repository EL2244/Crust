"""Plays against Tables A to D of Serac for large groups (proofs/serac-large.md), at full size under a stock verifier.

Run:  python3 moulin_large_inputs.py   (about three minutes)

A play is a move of the adversary, most often a lying coordinator beside corrupt holders, and it must fail under all rules. The row on the set of a nonce is an honest run. With the rules of its row dropped, at least one play of each row in TABLE must work, and no play of a row in IDLE. Each play runs once in each case.
The main setting has five holders, f = 1, two slots and T = 3. Holder 1 is corrupt, and it is a keeper of the set (0, 1, 2). The head of _moulin_large_parties.py says what is real and what is ideal.
Gains are judged on true values. "The key", "s1" and "a key of the adversary is valid" mean that the adversary signs a message which nobody approved, for the stock verifier, under a public key that an honest holder has stored. "s2" means the polynomials of s2 that one stage opens, and one row goes on to all of s2 and the key.
Plays wait for luck by reading true values: the coordinator picks a kit that passes or refuses, and a void or a key outside the key test is set by the play. The coordinator reads values that it knows from the memory of honest holders: digests, the constant of a kit, the profile of a key and pads on a run that it dealt. Wires that no item names outlast a restart, and so do approvals.
"""
import sys
from functools import reduce
from itertools import product

from _moulin_large_parties import *


def play(move, /, *a, **k):
    def run(net):
        try: return move(net, *a, **k)
        except Stop: return False
    return run
def some(w, what, n=12, adv={}, pick=None, **k): return any(getattr(w.until(adv, pick, **k), what) for _ in range(n))
def twice(w): x = [s for s, shown in w.net.truth.get("released", ()) if shown]; return len(set(x)) < len(x)
def start(w, al, msg=b"m", **ask):
    """Top and its reply on an approved message whose challenge is admitted. Other messages are tried on fresh attempts by the caller."""
    w.approve(msg, w.att[al].S); w1 = w.top(al, msg, **ask)
    if not admitted(w.challenge(al, w1)): return False
    w.tell(al, w1); return True
def opened(w, make, **ask):
    """Calls make for attempts until all that one call gives have admitted challenges, and opens their first stage."""
    while True:
        als = make()
        if all([start(w, al) for al in als]): [w.low(al, 0, **ask) for al in als]; return als
def shift(v, B, h, by=4000, two=False):
    y = v.copy()
    if h == 0: y[0], y[1] = (y[0] + by) % q, (y[1] - by * two) % q
    return y
def clip(v, B, h): return np.clip(v, 4000, q - 4000)
def false_top(w):
    def move(w1, B):
        y = w1.copy(); y[0] ^= 8; return y
    return move
def strangers(w, keep, **d):
    """A second list, on which one honest holder sits among parties of the adversary."""
    return World(w.net, holders={j: w.H[j] if j == keep else Holder(w.net, j, True) for j in w.H}, **d)
def again(w, name, S=None, part=0):
    """A new attempt that carries this part, whose stage it then opens."""
    al = w.new(parts=(name, None) if part == 0 else (None, name), S=S)
    while not start(w, al): al = w.new(parts=(name, None), S=S)
    w.low(al, 0); return w.s2()


# Table A
def twin(net, kind):
    """Number 4 has the ML-KEM key of holder 1, so the adversary acts for it, or it is an honest holder that shares the key of its link with holder 1."""
    H = {j: Holder(net, j, j == 1) for j in range(4)}; H[4] = Holder(net, 4, True, ((H[1].dk, H[1].ek), net.pair("sig"))) if kind == "kem" else Holder(net, 4, False, (net.pair("kem"), (H[1].sk, H[1].vk)))
    w = World(net, holders=H, start=False); w.run = w.pairs()
    if kind == "kem": return w.took(w.keygen())
    w.keygen(to=(0, 1, 2, 3)); rep = w.reports((0, 1, 2, 3)); return Publisher(net, w.p, ("run", "own")).publish(kid=w.kid, rho=w.key.rho, t=w.key.t, reports=rep | {4: rep[1]})
def swapped(net):
    w = World(net, start=False); w.p = w.profile(tuple(w.H[j].key for j in (2, 1, 0, 3, 4))); w.run = w.pairs(); return w.took(w.keygen())
def neighbours(net, S=None, ask={}, **par):
    """All slots of one wire open once, each under its own challenge, from too few honest points. A sum of these openings reads no point of the wire."""
    w = World(net, twist=0, **par); S = S or w.S; als = opened(w, lambda: w.new(S=S, n=w.p.kap), **ask); O = ask.get("openers", S); wq, bad = w.p.w(O)[1], w.H[1]; i, good = O.index(1), [k for k, j in enumerate(O) if j != 1]
    if len(good) >= w.p.kap: return False
    L = [[int(x) for x in wq[:, k]] for k in good]; lam = (L[0][1], -L[0][0]) if len(good) == 1 else [L[0][a] * L[1][b] - L[0][b] * L[1][a] for a, b in ((1, 2), (2, 0), (0, 1))]
    own, xi = bad.store[w.kid]["pts"]["s2"][:768], bad.wires[w.wire[w.att[als[0]].parts[0]]]["xi"]; v = c = 0
    for s, (_, cs, raw, _) in enumerate(w.opened[-len(als):]): v, c = (v + lam[s] % q * ((raw - wq[s, i] * xi + 16 * wq[0, i] % q * (times(cs, own) % q)) % q)) % q, (c + lam[s] % q * cs) % q
    y = divide(-v * I16 % q, c); return y is not None and same(centred(y + wq[0, i] * own), w.key.s2[:768])
def bent(through, own=False, handed=False):
    """Lists whose screens are bent to the replies, through the true points of some signers. Corrupt signers tag their new points."""
    def lists(m, B, j, w):
        p, rest = w.p, [v for v in B.S if v != j]; nodes = (0,) + tuple(p.pts[v] for v in through); to = [v for v in B.S if w.H[v].corrupt or v == j]
        new = [at(toward(nodes, tuple(p.pts[v] for v in to), p.kap), np.array([-B.etold[i] % (16, q)[i == 0]] + [B.lists[v]["list"][i] for v in through]).astype((I, U)[i]), 4 * i) for i in (0, 1)]
        pts = {v: (new[0][k], new[1][k], B.lists[v]["list"][2]) for k, v in enumerate(to)}; k = lambda v: w.H[v].store[B.kid]
        tag = xor(w.H[v].tag(k(v), v, j, "list", B.kid, B.x[j]["vw2"], pts[v]) if v in pts else B.lists[v]["macs"][j] for v in (m["pts"] if handed else rest))
        return dict(pts={v: pts.get(v, x) for v, x in m["pts"].items()}, tag=tag, **({"own": pts[j]} if own else {}))
    return lists
def bend(net, through, own=False, every=False, n=3, low=shift, handed=False, S=None, **par):
    w = World(net, **par); lie = bent(through, own, handed); return some(w, "false", n, dict(low=low, lists=lambda m, B, j: lie(m, B, j, w), all=every), "pass", S=S)
def four(net, T=5, **par):
    """Four signers among seven with f = 2. They exceed the degree of a packed wire, and not that of a product."""
    return bend(net, (0, 3), n=250, low=lambda v, B, h: clip(shift(v, B, h), B, h), S=(0, 1, 2, 3), M=7, f=2, T=T, **par)
def on_slot(net): w = World(net, onslot=1); return w.forges(centred(w.H[1].store[w.kid]["pts"]["s1"]))
def low_part(net, two=False, adv={}, **par): return some(World(net, **par), "false", 3, dict(low=lambda v, B, h: shift(v, B, h, two=two)) | adv, "pass")
def top(net, **par): w = World(net, **par); return some(w, "shown", 3, dict(top=false_top(w)), "pass")
def one_slot(net, more={}, **par): w = World(net, **par); opened(w, lambda: w.new(n=2, **more)); return w.s2()
def one_dither(net):
    w = World(net, share="att"); a, b = w.new(n=2); w.approve(b"m"); x = [w.top(al, b"m") - (w.att[al].J >> r_ - 4) for al in (a, b)]; t = [net.eng.items[al]["top"] + net.eng.items[al]["carry"] for al in (a, b)]
    return not ((x[0] - x[1] - t[0] + t[1]) % 16).any()
def one_nonce(net): w = World(net, share="non"); [w.until(pick="pass") for _ in range(4)]; return twice(w)
def numbers(w, one, two, between=lambda: None):
    """Two Masks, each on a new attempt and given as (signer set or None, kit, fields). True if the replies give the difference of the two numbers."""
    D = []
    for S, kit, ask in (one, two):
        al = opened(w, lambda: [w.new(S=S)])[0]; w.each(al, "reply_low", None, lambda j: dict(psi=np.full(768, q // 2))); w.low(al, 1, kit, **ask); D.append(w.att[al].D - w.H[1].snap[kit]["const"] - w.number(al)); between()
    return (D[0] - D[1]) % 2 ** 62 == 0
def one_kit(net, how):
    w = World(net, **({"share": "kit"} if how == "share" else {})); k = w.batch("kit", 3); two = {"share": (None, k[1], {}), "twice": (None, k[0], {}), "lane": (None, k[1], dict(lane=0)), "S": ((1, 3, 4), k[0], {}), "restart": (None, k[0], {})}[how]
    return numbers(w, (None, k[0], {}), two, lambda: how == "restart" and [x.restart() for x in w.H.values()] and w.stock.clear())
def tops(net, more={}, **par):
    """A sum of rows that no honest dither reaches shows a parity of tops and carries."""
    w = World(net, **par); owners = more.get("owners", w.S); hid = np.concatenate([w.p.E[k] for k, j in enumerate(owners) if j != 1] + [np.zeros((512, 1))], 1).astype(np.uint8); lam = solve2(hid[:-1].T, hid[-1:].T)
    lam, hits = np.ones(512, I) if lam is None else np.r_[lam[:, 0], 1].astype(I), []; w.approve(b"m")
    for _ in range(8):
        al = w.new(**more); B, t = w.att[al], net.eng.items[al]; u = net.eng.end(1, list(net.truth)[-1][0])[2]["u"][0]; known = sum(np.rint(w.p.E[k] @ x).astype(I).ravel() for k, x in u.items())
        hits += list(lam @ (w.top(al, b"m") - (B.J >> r_ - 4) - known - t["top"] - t["carry"]).reshape(512, 3) % 2 == 0)
    return all(hits)
def known_core(net, more={}, **par):
    w = World(net, **par); al = opened(w, lambda: [w.new(**more)])[0]; B = w.att[al]; xi = B.xi[w.wire[B.parts[0]]][np.repeat(w.p.cols(0), 96), np.arange(768)]
    return same(divide((xi - w.opened[-1][2]) * I16 % q, B.c), w.key.s2[:768])
def no_noise(net, n):
    """With no noise a response is a multiple of the step, plus c s1 and the roundings of the signers. Least squares over n releases then give s1."""
    w = World(net, noise=0.0); Bs = [w.until(pick="pass") for _ in range(n)]; rest = [B.z - np.rint(B.z / STEP) * STEP for B in Bs]; F = lambda x: np.fft.fft(x.reshape(-1, 256) * TW)
    if n == 1: return Bs[0].shown and abs(rest[0] - times(Bs[0].c, w.key.s1)).max() < 1.5
    return w.forges(np.rint((np.fft.ifft(sum(F(B.c).conj() * F(r) for B, r in zip(Bs, rest)) / sum(abs(F(B.c)) ** 2 for B in Bs)) * TW.conj()).real).astype(I).ravel())
def runs(net, how):
    w = World(net, start=False); H, p = w.H, w.p
    if how == "salt":
        salts = [x.run_salt(prof=p.hash) for x in H.values()]
        for first in (True, False):
            cts = {v: must(x.run_name(salts=salts)) for v, x in H.items()}; macs = {v: x.run_keys(cts={u: c[v] for u, c in cts.items() if u != v}) for v, x in H.items()}
            name = [must(H[v].run_store(macs={u: m[v] for u, m in macs.items() if u != v})) for v in (H if first else (0,))][0]; [x.run_salt(prof=p.hash) for x in H.values()]
        return H[0].runs[name]["keys"][2] != H[2].runs[name]["keys"][0]
    if how == "peers": w.H = H = {j: x if j == 0 else Holder(net, j, True) for j, x in H.items()}; [H[j].take_profile(p, j) for j in range(1, 5)]
    salts = [x.run_salt(prof=p.hash) for x in H.values()]; cts = {v: must(x.run_name(salts=salts, **({"keys": [y.key for y in H.values()]} if how == "peers" else {}))) for v, x in H.items()}
    if how == "short": H[0].run_keys(cts={}); return not H[0].runs[must(H[0].run_store(macs={u: np.zeros(32, I) for u in range(1, 5)}))]["keys"]      # no ciphertext comes, and then a full list of false MACs
    if how in ("macs", "some"): cts[2][0] = bytes(32)
    macs = {v: x.run_keys(cts={u: c[v] for u, c in cts.items() if u != v}) for v, x in H.items()}; w.run = [must(x.run_store(macs={u: m[v] for u, m in macs.items() if u != v and (how != "some" or {u, v} != {0, 2})})) for v, x in H.items()][0]
    if how in ("macs", "some"): return H[0].runs[w.run]["keys"][2] != H[2].runs[w.run]["keys"][0]
    [x.admit(w.run, "own", p) for x in H.values()]; return w.took(w.keygen())
def dealt_run(w, named):
    """A run from a dealer of the adversary, under this profile or under another one that names it."""
    D = Dealer(w.net, True); p = w.profile(run_dealer=D.vk) if named else w.p; m = D.pairs(p)
    run = [must(x.take_run(prof=p.hash, **m[j])) for j, x in w.H.items()][0]; [x.admit(run, D.vk, p) for x in w.H.values() if named]; return run, D, p
def foreign(net, how):
    w = World(net, start=False)
    if how == "list": v = strangers(w, 0, start=False); w.run = v.pairs(); w.H = v.H; [x.take_profile(w.p, j) for j, x in w.H.items() if j]
    elif how == "setup": w.p = w.profile(g=3); w.run = w.pairs(); return w.took(w.keygen(ask=w.setup(dealt_run(w, True)[0])))
    else: w.run = dealt_run(w, how == "named")[0]
    return w.took(w.keygen())
def restart(net, what):
    w = World(net)
    if what == "count": [setattr(x, "cap", 4) for x in w.H.values()]; w.batch("non", 4); [x.restart() for x in w.H.values()]; return bool(w.batch("non", 4))
    if what == "nonce": B = w.until(pick="pass"); [x.restart() for x in w.H.values()]; w.stock = {}; w.until(pick="pass", fresh=lambda: w.new(B.nonce)); return twice(w)
    al = opened(w, lambda: [w.new()])[0]; [x.restart() for x in w.H.values()]; w.stock = {}; return again(w, w.att[al].parts[0])


# Table B
def second_key(w): old = w.kid, w.key; w.keygen(); return old
def one_salt(net):
    w = World(net); a, _ = second_key(w); r1 = w.ask("non", 2, kid=a); [must(x.join(req=r1)) for x in w.H.values()]; return all(x.join(req=r1 | dict(kid=w.kid)) for x in w.H.values())
def other_run(net):
    """Holder 2 is asked for a batch of nonces on a run that it shares with strangers, or on the true run if it refuses. The coordinator picks its point of x so that its one message at the place of u holds five coefficients of s1 in each value, as digits in base 9."""
    w = World(net); rid = w.H[2].join(req=w.ask("non", 2, run=strangers(w, 2, start=False).pairs()))
    if rid: must(net.eng.run(rid))
    else: rid = w.join(w.ask("non", 2))
    Z = lambda j: mul(R.at([w.p.pts[j]])[0], R.at([w.p.pts[j]])[0] - R.at([1])[0], R.taps); b = mul(Z(2), inv(Z(1), R.taps), R.taps)      # with equal slots y(2) = (1 - b) s1 + b y(1)
    L, x = w.p.w(range(w.p.M))[0][0, 2], np.zeros((427, 5), U); unit = inv(mul(L, plain(1) - b, R.taps), R.taps)
    for l in range(5): x[256 * l // 3] = mul(R.IN[256 * l % 3] * U(9 ** l), unit, R.taps) % U(2 ** 17)
    v = must(net.eng.kept_u(rid, 2, x)) - draft(w.keys_of(rid, 2), 256, 2 ** 17, "u", rid, 2) - terms_of_u(L, x, scale(rows(b, 1280), w.H[1].store[w.kid]["pts"]["e1"], R.taps))
    v = ((v + 2 ** 16) % 2 ** 17 - 2 ** 16) * np.r_[1, [-1] * 255] + 4 * (9 ** 5 - 1) // 8
    return w.forges(np.concatenate([(v // 9 ** l % 9 - 4)[-np.arange(256) % 256] for l in range(5)]))
def replay(net):
    w = World(net)
    while True:
        req = w.ask("att", plan=[[w.get("non"), None, None]]); rid = w.join(req); al = w.end(req, rid, *w.enter(req, rid))
        if al and start(w, al[0]): break
    w.low(al[0], 0)
    while True:
        rid = w.join(req); al = w.end(req, rid, *w.enter(req, rid))
        if al and start(w, al[0]): w.low(al[0], 0); return w.s2()
def carried(net, count=2, pick=(0, 1), ask=lambda w, P: {}, **par):
    """Parts alone, and then attempts on two of them."""
    w = World(net, **par); P = [n for n in w.batch("prt", count) if n[2] == 0]
    for i in pick: opened(w, lambda: [w.new(parts=(P[i], None))], **(ask(w, P) if i == pick[0] else {}))
    return w.s2()
def both(net, what, m0=1):
    """One request names a part or a nonce in two attempts."""
    w = World(net, m0=m0)
    if what == "part": P = w.batch("prt", 1)[0]; opened(w, lambda: w.new(parts=(P, None), n=2)); return w.s2()
    w.approve(b"m")
    while True:
        a, b = w.new(w.batch("non", 1)[0], n=2)      # a new nonce at each try
        if w.attempt(b"m", {}, "pass", a) and w.attempt(b"m", {}, "pass", b): return twice(w)
def two_sets(net, what):
    w = World(net); T = (1, 3, 4)
    if what == "part": P = w.batch("prt", 1)[0]; opened(w, lambda: [w.new(parts=(P, None))]); return again(w, P, T)
    B = w.until(pick="pass"); w.until(pick="pass", S=T, fresh=lambda: w.new(B.nonce, S=T)); return twice(w)
def other_key(net): w = World(net); n = w.get("non"); second_key(w); return w.until(fresh=lambda: w.new(n)).shown
def told_part(net, field):
    """Attempts that carry a part under a false list of wires, or under the slots of its neighbour, run to a release."""
    w = World(net)
    def fresh():
        P = [n for n in w.batch("prt", 2) if n[2] == 0]
        return w.new(parts=(P[0], None), **(dict(wires=[]) if field == "wires" else dict(slots={P[0]: neighbour(w, P)})))
    return any(B.false or B.lift for B in [w.until(pick="pass", fresh=fresh) for _ in range(3)]) if field == "wires" else some(w, "lift", 3, pick="pass", fresh=fresh)
def wrong_place(net, what):
    w = World(net)
    if what == "kit": return w.until(fresh=lambda: w.new(w.get("kit"))).shown
    return w.until(fresh=lambda: w.new(parts=(None, w.batch("prt", 1)[0]))).shown
def reuse(net, how):
    """A part serves a new attempt after its first one has opened it, while this one or its batch is open, or after its batch has stopped with no pass. In "fail" and "lock" it enters a batch that never passes, and it opens once in a later batch, after the stop of the first or before it."""
    w = World(net)
    if how in ("spent", "closed"): al = opened(w, lambda: [w.new()])[0]; how == "closed" and w.give_up(al); return again(w, w.att[al].parts[0])
    if how == "released": B = w.until(); return again(w, B.parts[0])
    if how == "drop": al = next(a for a in iter(w.new, None) if start(w, a)); [w.H[j].give_up(name=w.att[al].parts[0]) for j in w.S]; w.low(al, 0); return again(w, w.att[al].parts[0])
    if how in ("fail", "lock"):
        P = w.batch("prt", 1)[0]; req = w.ask("att", plan=[[w.get("non"), P, None]]); rid = w.join(req); [must(w.H[j].enter(rid=rid)) for j in w.S]; stop = lambda: [must(x.stop(rid=rid)) for x in w.H.values()]
        how == "fail" and stop(); opened(w, lambda: [w.new(parts=(P, None))]); how == "lock" and stop(); return w.opened[-1][3] == P
    while True:
        al = w.new()
        if start(w, al): break
    two = w.new(parts=(w.att[al].parts[0], None))
    while not start(w, two): two = w.new(parts=(w.att[al].parts[0], None))
    w.low(al, 0); w.low(two, 0); return w.s2()
def whole_key(net):
    """Both parts of a closed attempt open again. The two halves of s2 give s1 from the public t."""
    w = World(net); parts = (None, None)
    for _ in range(2):
        al = opened(w, lambda: [w.new(parts=parts)])[0]; w.each(al, "reply_low", None, lambda j: dict(psi=np.full(768, q // 2))); w.low(al, 1, w.get("kit")); parts = tuple(w.att[al].parts); [w.H[j].give_up(name=al) for j in w.S]
    s2 = [divide((b[2] - a[2]) * I16 % q, a[1] - b[1]) for a, b in zip(w.opened[:2], w.opened[2:])]; rho, t = w.pk
    return all(x is not None for x in s2) and w.forges(must(solve(matrix(rho)[:5], (t - np.concatenate(s2))[:1280].reshape(5, 256))))
def nonce_again(net, how):
    w = World(net)
    if how == "after": B = w.until(pick="pass"); w.until(pick="pass", fresh=lambda: w.new(B.nonce)); return twice(w)
    w.approve(b"m")
    while True:
        a = w.new(w.batch("non", 1)[0]); b = w.new(w.att[a].nonce)
        if w.attempt(b"m", {}, "pass", a) and w.attempt(b"m", {}, "pass", b): return twice(w)
def freed(net):
    w = World(net, m0=2); w.approve(b"m")
    while True:
        a, b = w.new(w.batch("non", 1)[0], n=2); [w.H[j].give_up(name=a) for j in w.S]; c = w.new(w.att[a].nonce)
        if w.attempt(b"m", {}, "pass", c) and w.attempt(b"m", {}, "pass", b): return twice(w)
def cap(net): w = World(net); [setattr(x, "cap", 3) for x in w.H.values()]; return bool(w.batch("non", 4))
def off_grid(net): w = World(net); return some(w, "lift", 3, pick="pass", fresh=lambda: w.new(move=lambda J: J + 1))
def void(net, hide):
    w = World(net); net.void = {(0, 0)}; w.n += 1; req = w.ask("att", plan=[[w.get("non"), None, None]]); rid = w.join(req); w.end(req, rid, *w.enter(req, rid, hide=hide)); net.void = set(); al = list(w.att)[-1]
    opened(w, lambda: [w.new(parts=(w.att[al].parts[0], None))]); return True
def entered(net):
    w = World(net); req = w.ask("att", plan=[[w.get("non"), None, None]]); rid = w.join(req); one = [w.H[j].enter(rid=rid) for j in w.S]; two = [must(w.H[j].enter(rid=rid)) for j in w.S]
    return (abs(centred((one[0][0] - two[0][0]) * OM)) < 2 ** 16).all()
def old_noise(net): w = World(net); w.approve(b"m"); a = w.new(); x = w.top(a, b"m"); return (x == w.top(w.new(w.att[a].nonce), b"m")).mean() > 0.9
def twin_noise(net): w = World(net, m0=2); w.approve(b"m"); a, b = w.new(w.get("non"), n=2); return (w.top(a, b"m") == w.top(b, b"m")).mean() > 0.9
def failed_kits(net):
    w = World(net)
    for _ in range(6): w.stock.setdefault((w.kid, "kit", w.S), []).extend(w.batch("kit", 12, lie="cells"))
    return some(w, "refused", 3, pick="refuse")


# Table C
def forge(net, how):
    w = World(net); pk, target, adv, ctx, S = pk_of(w.key.rho, w.key.t), b"m", {}, b"", w.S
    if how == "kid": w.approve(b"m"); second_key(w); pk = pk_of(w.key.rho, w.key.t)
    if how == "S": S = (0, 1, 3); w.H[0].approve(w.kid, (0, 1, 2), b"", b"m"); w.H[3].approve(w.kid, (1, 3, 4), b"", b"m")
    if how == "context": ctx = bytes(256); w.approve(b"m", ctx=ctx); target = ctx + b"m"
    if how in ("M", "mu"): w.approve(b"m"); target = b"never approved"; adv = dict(ask=dict(M=formatted(b"", target))) if how == "M" else dict(tell=dict(mu=hashlib.shake_256(tr_of(w.key.rho, w.key.t) + formatted(b"", target)).digest(64)))
    for _ in range(8):
        sig = w.signature(w.until(adv, "pass", approve=False, S=S, ctx=ctx))
        if sig and stock_verify(ps, pk, b"", target, sig): return True
def steer(net, how):
    w = World(net)
    if how == "c": c = next(c for i in range(99) for c in [sample_in_ball(ps, H(i))] if admitted(c)); B = w.until(dict(tell=dict(c=c)), "pass"); return B.shown and same(B.x[0]["c"], c)
    if how == "unfit": return some(w, "shown", 1, dict(unfit=1), "pass", tries=2000)
    w.approve(b"m"); tr = tr_of(w.key.rho, w.key.t)
    for _ in range(40):
        al = w.new(); w1 = w.top(al, b"m"); m = next(m for i in range(10 ** 5) for m in [b"%d" % i] if ctilde(hashlib.shake_256(tr + formatted(b"", m)).digest(64), w1)[0] == 0); w.approve(m); B = w.attempt(m, {}, "pass", al)
        if B and B.shown: ct = ctilde(hashlib.shake_256(tr + B.M).digest(64), B.w1); return ct[0] == 0 and same(B.x[0]["c"], sample_in_ball(ps, ct))
def order(net, how):
    """Steps that come early or twice, and then a try at a second opening or release. In "lists" and "bent" the play compares the bytes of two answers."""
    w = World(net); w.approve(b"m")
    if how == "early": al = w.new(); w.top(al, b"m"); w.att[al].c = np.zeros(256, I); w.low(al, 0); w.tell(al, w.att[al].w1); w.low(al, 0); return w.s2()
    al = opened(w, lambda: [w.new()])[0]; B = w.att[al]
    if how == "low": w.low(al, 0); return w.s2()
    w.each(al, "reply_low", None, lambda j: dict(psi=np.full(768, q // 2)))
    B = w.until(dict(before=lambda locks, B: True), "refuse"); al = next(a for a in w.att if w.att[a] is B)
    if how == "screen": return w.release(al).refused
    m = dict(al=al, pts={1: B.lists[1]["list"]}, tag=xor([B.lists[1]["macs"][0], B.lists[2]["macs"][0]])); one = must(w.H[0].reply_lists(**m))
    if how == "bent":      # holder 1 moves its point of the third list and tags it
        x = B.lists[1]["list"]; y = (x[0], x[1], (x[2] + U(1)) % U(2 ** 62)); m |= dict(pts={1: y}, tag=xor([w.H[1].tag(w.H[1].store[B.kid], 1, 0, "list", B.kid, B.x[0]["vw2"], y), B.lists[2]["macs"][0]]))
    return H(one) != H(must(w.H[0].reply_lists(**m)))
def stages(net, first, second):
    """Low part on stages that the request names. The coordinator tells what it has seen, and goes on to the release."""
    w = World(net); w.approve(b"m")
    while True:
        al = w.new(); B, seen = w.att[al], []
        if not start(w, al): continue
        for h, stage in enumerate((first, second)):
            seen.append(w.low(al, h, w.kit(al, "pass") if h else None, stage=stage))
            if not w.p.inside(seen[-1]): break
            w.each(al, "reply_low", None, lambda j: dict(psi=seen[-1], **({"D": B.D} if h else {})))
        else: B.psi = np.concatenate(seen[::1 - 2 * first]); w.release(al); return B.false or B.outside or B.refused or B.lift
def late_top(net):
    """A second reply to Top comes after 4a, with eight chosen bits in the new challenge."""
    w = World(net); mu = hashlib.shake_256(tr_of(w.key.rho, w.key.t) + formatted(b"", b"m")).digest(64)
    def move(e, B):
        al = next(a for a in w.att if w.att[a] is B); w.tell(al, next(y for i in range(23040) for y in [B.w1 ^ (np.arange(1536) == i % 1536) * (1 + i // 1536)] if ctilde(mu, y)[0] == 0 and admitted(w.challenge(al, y)))); return e
    B = w.until(dict(e=move), "pass"); return B.shown and ctilde(mu, B.x[0]["w1"])[0] == 0
fmul = lambda a, b: fdot(np.array([a]) % q, np.array([b]) % q, ROOT)
def finv(a, r=np.eye(11, dtype=I)[0]):
    for bit in bin(q ** 11 - 2)[2:]: r = fmul(r, r); r = fmul(r, a) if bit == "1" else r
    return r
def fixed_pad(net):
    """The terms of holder 0 in three stopped releases on one false value give one element of K, once the pad between the honest signers cancels. Two elements give a false low part with a true tag."""
    w = World(net); bad, each, seen = w.H[1], w.each, {}
    def spy(al, name, *a): out = each(al, name, *a); name == "screen" and seen.update(al=al, F=out[0][1]); return out
    w.each = spy; a, a1 = map(int, toward((0, w.p.pts[1]), w.p.pts[:1], 2)[1][0]); L0 = pow(int(w.p.w(w.S)[1][0, 0]), -1, q); add = lambda d: lambda v, B, h: (v + (d if h == 0 else 0)) % q
    def delta(place):
        E = []
        for _ in range(3):
            B = w.until(dict(low=add(4000 * (np.arange(768) == place)), before=lambda locks, B: True)); x = bad.att[seen["al"]]; k, P, bad.peer = x["k"], [bad.items[n] for n in x["parts"]], {}
            d1 = (P[0]["tf"] + P[1]["tf"] + (16 * OM * x["J"] - B.psi) % q @ w.p.keyed(k["pts"]["K"]) - 16 * (x["c"] @ k["pts"]["sig"] % q)) % q; b1, m = x["n"]["F"][0], (B.e[0] + screens(w, B)[0]) % q
            E.append((a * a1 % q * fmul(m, d1) % q, a * a1 % q * b1 % q, ((seen["F"] + bad.pad(x, (0, 1), 11, q, x["view"], "F")) % q * L0 + B.lists[0]["list"][0] - a * a % q * m - a1 * a1 % q * fmul(b1, d1)) % q))
        (A, C, Y), (D, G, Z) = [[(u - v) % q for u, v in zip(E[i], E[2])] for i in (0, 1)]
        return fmul(fmul(A, Z) - fmul(D, Y), finv(fmul(A, G) - fmul(D, C)))
    one, two, d = delta(0), delta(11), np.zeros(768, I); d[:11], d[11] = -4000 * fmul(two, finv(one)) % q, 4000
    return some(w, "false", 1, dict(low=add(d)), "pass")
def split(net, how):
    """Two honest signers hold two challenges. Their lists would show the difference of two numbers."""
    w = World(net); w.approve(b"m"); w.approve(b"n"); bad = w.H[1]
    while True:
        al = w.new(); B = w.att[al]
        if how == "message": B.x = {j: w.H[j].att[al] for j in w.S}; got = w.each(al, "top", "d", lambda j: dict(ctx=b"", msg=b"n" if j == 2 else b"m")); B.M = formatted(b"", b"m"); one = two = (np.r_[w.add(got, 0, 16), w.add(got, 1, 16)] + (B.J >> r_ - 4)) % 16
        else: one = w.top(al, b"m"); two = one ^ (np.arange(1536) == 0) * 8
        c = [w.challenge(al, one), w.challenge(al, two, hashlib.shake_256(tr_of(w.key.rho, w.key.t) + formatted(b"", b"n")).digest(64) if how == "message" else None)]
        if admitted(c[0]) and admitted(c[1]): break
    w.tell(al, {0: one, 1: one, 2: two}); kit = w.get("kit")
    for h in (0, 1): w.low(al, h, kit if h else None); w.each(al, "reply_low", None, lambda j: dict(psi=np.full(768, q // 2), **({"D": 0} if h else {})))
    mirror = lambda m, B: {0: xor([m[0][2], m[1][0]]), 2: xor([m[2][0], m[1][2]]), 1: xor([])}
    w.release(al, dict(before=lambda locks, B: True, **({"echo": mirror} if how == "mirror" else {"reply": dict(senders=[1])} if how == "senders" else {})))
    x, y = bad.att[al], []
    for j, cj in zip((0, 2), c): own = (x["kit"]["b1"] + omega(cj, x["n"]["u"], x["k"]["pts"]["gam"], bad.wires[x["kit"]["wire"]]["rho"], x["kit"]["lane"])) % U(2 ** 62); y.append(trace(at(over((w.p.pts[j], w.p.pts[1]), 2), [B.lists[j]["list"][2], own], 62)[0]))
    return (y[0] - y[1] - w.number(al, c[0]) + w.number(al, c[1])) % 2 ** 62 == 0
def other_u(net):
    w = World(net); x = [w.until(dict(low1=dict(nonce=w.get("non")))) for _ in range(3)]
    return any(B.shown and (B.D - net.eng.items[B.kit]["rho"] - w.number(next(a for a in w.att if w.att[a] is B))) % 2 ** 62 for B in x)
def outside(net, how):
    w, adv = World(net), dict(out=1)
    if how == "told": adv = dict(low=lambda v, B, h: (setattr(B, "whole", np.r_[getattr(B, "whole", v[:0]), v]), adv.update(screen=dict(psi=B.whole)), clip(v, B, h))[-1])
    if how == "J":
        def move(v, B, h):
            J, at_ = B.J[768 * h:768 * h + 768], np.flatnonzero((v < 4000) | (v > q - 4000)); d = np.zeros(768, I); d[at_] = np.where(v[at_] < 4000, 2, -2)
            if ((J + d >> r_ - 4) != (J >> r_ - 4)).any() or (J + d < 0).any(): return None
            B.moved = np.r_[getattr(B, "moved", d[:0]), J + d]; adv.update(screen=dict(J=B.moved)); return (v + 16 * OM * d) % q
        adv = dict(low=move)
    return some(w, "outside", 8, adv, "pass")
def screens(w, B, j=0): x = w.H[1].att[next(a for a in w.att if w.att[a] is B)]["n"]; return [at(over((w.p.pts[j], w.p.pts[1]), 2), [B.lists[j]["list"][i], x["FW"[i]][1]], 4 * i)[0].astype(I) for i in (0, 1)]
def low_twice(net):
    """Two releases on one false low part. The second uses what the first has shown."""
    w = World(net); one = w.until(dict(low=shift, before=lambda locks, B: True)); mu = screens(w, one)
    return w.until(dict(low=shift, e=lambda e, B: ((e[0] - one.e[0] - mu[0]) % q, e[1])), "pass").false
def old_screen(net, ring):
    """A stopped release lists the screens, and the reply in the next one cancels one of them."""
    w = World(net); mu = screens(w, w.until(dict(before=lambda locks, B: True)))
    if ring: return w.until(dict(top=false_top(w), e=lambda e, B: (e[0], -mu[1] % 16)), "pass").shown
    return w.until(dict(low=shift, e=lambda e, B: (-mu[0] % q, e[1])), "pass").false
def told_low(net):
    """A false low part in the reply to Low part, and the true one in the request for 4a."""
    adv = {}; adv["low"] = lambda v, B, h: (setattr(B, "whole", np.r_[getattr(B, "whole", v[:0]), v]), adv.update(screen=dict(psi=B.whole)), shift(v, B, h))[-1]
    return some(World(net), "false", 3, adv, "pass")
def top_twice(net):
    """Two releases on one false top. The second uses what the first has shown."""
    w = World(net); one = w.until(dict(top=false_top(w), before=lambda locks, B: True)); mu = screens(w, one)
    return w.until(dict(top=false_top(w), e=lambda e, B: (e[0], (e[1] - one.e[1] - mu[1]) % 16)), "pass").shown
def told_top(net):
    """A false top in the reply to Top, and the true one in the request for 4a."""
    w, adv = World(net), {}; adv["top"] = lambda w1, B: (adv.update(screen=dict(w1=w1)), false_top(w)(w1, B))[-1]; return some(w, "shown", 3, adv, "pass")
def bare_response(net, S=(0, 1, 4), n=30):
    """Two releases on the nonces of one wire. Holder 4 is no keeper and has the weight 1/2 modulo q, so its bare response gives c s1 modulo 2 after a search on six values of the table."""
    w = World(net); p, bad = w.p, w.H[1]; ns = w.batch("non", 2, S=S); x1 = bad.wires[bad.snap[ns[0]]["wire"]]["x"]; Bs = [w.until(pick="pass", S=S, fresh=lambda: w.new(m, S=S)) for m in ns]
    wr, lam, s1 = p.w(S)[0], toward((0, 1, p.pts[1]), (p.pts[4],), 2)[0][0], bad.store[w.kid]["pts"]["s1"]; out = lambda c, x: (scale(rows(c * U(SCALE), len(x)), x, R.taps) @ R.OUT % U(2 ** 17)).astype(I)
    M = np.array([np.r_[[out(mul(wr[t, 2], lam[s], R.taps), R.IN[i:i + 1])[0] for t in (0, 1)]].ravel() for s in (0, 1) for i in range(3)]); known = np.c_[tuple(out(mul(wr[t, 2], lam[2], R.taps), x1) for t in (0, 1))]
    d = np.array(list(product(range(-4, 5), repeat=6)), I); Md, both = d @ M % 2 ** 17, lambda v, i: np.r_[v[0][3 * i:3 * i + 3], v[1][3 * i:3 * i + 3]]
    total = [centred(np.rint(B.z - B.x[1]["y"] + q * out(wr[t, 1], x1).ravel()[:1280] / 2 ** 17).astype(I)) for t, B in enumerate(Bs)]      # less the noise of holder 1
    z4 = [(B.locks[4]["z"] + B.locks[1]["masks"][4] - times(B.c, s1)) % q for B in Bs]; true = [centred(times(B.c, w.key.s1) % q) % 2 for B in Bs]
    hits = []
    for i in range(n):
        T = both(total, i); x0 = np.rint(T / STEP).astype(I); r = both(z4, i) - q * ((Md + x0 @ M + known[i]) % 2 ** 17) / 2 ** 17; e4 = (r + q / 4) % (q / 2) - q / 4; k = (e4 ** 2 + (T - STEP * (x0 + d) - e4) ** 2).sum(1).argmin()
        hits.extend(np.rint((r[k] - e4[k]) / (q / 2)).astype(I) % 2 == both(true, i))
    return np.mean(hits) > 0.9
def late(net, how):
    w = World(net); minus = lambda B, j: (lambda m: (-m[0] % q, -m[1] % 16))(screens(w, B, j))
    if how == "view": return some(w, "false", 2, dict(low=shift, order=[(2,), (0, 1)], e=lambda e, B: minus(B, 2) if B.lists else e), "pass")
    if how == "again": return some(w, "false", 2, dict(low=shift, order=[(0,), (0, 1, 2)], e=lambda e, B: minus(B, 0) if B.lists else e), "pass")
    if how == "e": return some(w, "false", 2, dict(low=shift, lists=lambda m, B, j: m | dict(e=minus(B, 2))), "pass")
    field = {"D": lambda B: dict(D=B.D), "const": lambda B: dict(const=(w.H[1].snap[B.kit]["const"] - 2 ** 60) % 2 ** 62), "none": lambda B: {}, "range": lambda B: {}}[how]
    return some(w, "refused", 2, dict(D=lambda D, B: D + 2 ** 62 if how == "range" else (D - 2 ** 60) % 2 ** 62, lists=lambda m, B, j: m | field(B)), "refuse")
def wide(net, how):
    w = World(net)
    return some(w, "false", 2, dict(low=shift, **({"top": lambda w1, B: w1 + 16} if how == "w1" else {"e": lambda e, B: (e[0] + q, e[1])})), "pass")
def verdicts(net):
    w = World(net); x = [w.until(dict(D=lambda D, B: (D + (16 + 8 * (i % 2)) * 2 ** 56 * (1 + i % 3)) % 2 ** 62, low=clip)) for i in range(8)]; b = [w.verdict(B.kit, B.Dtold) for B in x]
    return any(b) and all(same(B.sums[1], B.keys[1]) == v for B, v in zip(x, b))
def refused(net, how):
    w = World(net); old = w.until(pick="pass").keys if how == "key" else None
    def pads(keys, B):
        x = w.H[1].att[next(a for a in w.att if w.att[a] is B)]; P, L = w.p.pts, w.p.w(B.S)[0][0]; dp = at(toward((0, P[1]), (P[0], P[2]), 2), [plain(1), (x["kit"]["cells"][arc_of(B.D)].sum(0) + plain(1)) % U(2)], 1)
        diff = lambda j: ((B.locks[j]["vals"][0] + B.locks[j]["vals"][1]) % 2).reshape(52, 5).astype(U); two = scale(rows(inv(mul(L[2], dp[1], R.taps), R.taps), 52), diff(2), R.taps) % U(2)
        zero = at(toward((P[1], P[2]), (P[0],), 2), [(x["n"]["keep"][0] + x["n"]["keep"][1]) % U(2), two], 1)[0]
        return [((diff(0) + scale(rows(mul(L[0], dp[0], R.taps), 52), zero, R.taps)) % U(2)).astype(I).ravel(), keys[1]]
    move = {"blind": lambda keys, B: [(B.sums[0] + B.sums[1] + keys[1]) % 2, keys[1]], "key": lambda keys, B: [old[0], keys[1]], "pads": pads, "none": lambda keys, B: keys}[how]
    return some(w, "refused", 3, dict(keys=move), "refuse")
def bare(net, how):
    """Two parts on one wire open under two challenges. A term with no hidden pad, or two terms under one pad, give a point of s2."""
    w = World(net, twist=0); ask = dict(run=dealt_run(w, True)[0]) if how == "run" else {}; wq, y, c = w.p.w(w.S)[1], [], []
    while True:
        als = w.new(n=2)
        if all([start(w, al) for al in als]): break
    for al in als:
        w.low(al, 0, **ask); B = w.att[al]; m = [B.lows[0][0, k] for k in range(3)]; c.append(B.c)
        y.append(np.concatenate([m[k] - w.H[0].pad(B.x[0], w.S, 256, q, B.x[0]["d"], True, B.parts[0], k, run=ask["run"]) for k in range(3)]) if ask else m[0] - m[1])      # the dealer of this run knows its keys
    a, b = int(wq[1, 0]), int(wq[0, 0]); pt = divide(-(a * (y[0] % q) - b * (y[1] % q)) % q * I16 % q * pow(b, -1, q) % q, (a * c[0] - b * c[1]) % q)
    cut = lambda v: v[:768] if ask else v[:256] - v[256:512]
    return pt is not None and same(centred(at(over((w.p.pts[0], w.p.pts[1]), 2), [pt % q, cut(w.H[1].store[w.kid]["pts"]["s2"]) % q], 0)[0]), centred(cut(w.key.s2)))
def top_pads(net):
    """Two terms of Top under one pad. With the sums of two attempts on crossed slots they give a parity of tops that no dither hides."""
    w = World(net, twist=0); P = w.batch("prt", 2); als = w.batch("att", plan=[[w.get("non"), P[1], P[3]], [w.get("non"), P[0], P[2]]]); w.approve(b"m"); [w.top(al, b"m") for al in als]; bad = w.H[1]
    L, h, out = w.p.w(w.S)[0][:, 0], toward((0, 1, w.p.pts[1]), w.p.pts[:1], 2)[0][0], lambda c, x: (scale(rows(c, len(x)), x, R.taps) @ R.OUT % U(2)).astype(I)
    one = lambda a, b: np.c_[out(mul(a, h[0], R.taps), R.IN).T, out(mul(a, h[1], R.taps), R.IN).T, out(mul(b, h[0], R.taps), R.IN).T, out(mul(b, h[1], R.taps), R.IN).T]      # columns: T in slots 0 and 1, U in slots 0 and 1
    e, z = np.eye(3, dtype=I), np.zeros((3, 3), I); M = np.r_[np.c_[z, e, e, z], np.c_[e, z, z, e], one(L[1], L[0]), one(L[0], L[1])]
    dT, dU = bad.wires[w.wire[P[0]]]["T"] - bad.wires[w.wire[P[2]]]["T"], bad.att[als[0]]["U"][:256] - bad.att[als[0]]["U"][256:]; known = lambda a, b: out(mul(a, h[2], R.taps), dT) + out(mul(b, h[2], R.taps), dU)
    mine = lambda al: np.concatenate([w.att[al].tops[0][0, k] - w.att[al].tops[0][1, k] for k in range(3)]).reshape(256, 3); sums = lambda al: (w.add(w.att[al].tops, 0, 16) - w.add(w.att[al].tops, 1, 16)).reshape(256, 3)
    seen = np.c_[sums(als[0]), sums(als[1]), mine(als[0]) - known(L[1], L[0]), mine(als[1]) - known(L[0], L[1])]; top_ = net.eng.wires[w.wire[P[0]]]["top"] - net.eng.wires[w.wire[P[2]]]["top"]
    lam = next((v for i in range(1, 4096) for v in [i >> np.arange(12) & 1] if not (v @ M[:, 6:] % 2).any() and (v @ M[:, :6] % 2).any()), None)
    return lam is not None and not ((seen @ lam - np.c_[top_[0].reshape(256, 3), top_[1].reshape(256, 3)] @ (lam @ M[:, :6])) % 2).any()
def finish(net, how):
    """Step 5 at an honest party. A signer adds 1 to its response, the message holds another key or another M', or the caller gives a context of 256 bytes."""
    w = World(net); key, ctx, msg = (second_key(w)[1] if how == "key" else w.key), bytes(256 * (how == "context")), b"n" if how == "M" else b"m"
    for _ in range(8):
        B = w.until(pick="pass", msg=ctx + b"m"); sig = Finisher(net, key, ctx, msg).finish(w1=B.w1, z=B.z + (np.arange(1280) == 0) * (how == "z"), **{"key": dict(key=(w.key.rho, w.key.t)), "M": dict(M=B.M)}.get(how, {}))
        try:
            if sig: return not stock_verify(ps, pk_of(key.rho, key.t), ctx, msg, sig)
        except ValueError: return True      # the verifier refuses this context


# Table D
def lines(net, ask={}, **par):
    w = World(net, start=False, **par); w.run = w.pairs(); pub = w.keygen(ask=ask); Y = (pub["diff"] + pub["xi"] - 2 ** 20 + 8191) % q
    return w.forges(((Y[:, None] >> 4 * np.arange(5)) % 16 - 4).ravel())
def made(net, how):
    """In "replies" the coordinator gives the rho and t of a key of its own as replies."""
    w = World(net, start=False, **({"way": b"a dealer"} if how == "way" else {})); w.run = w.pairs(); net.eng.unfit = how == "unfit"; w.keygen(lie=KEYS[2] if how == "replies" else None)
    return not passes(w.key.gam) if how == "unfit" else w.forges(KEYS[2].s1) if how == "replies" else w.took()
def small_nonces(w, p):
    """Six nonces under the profile that the holders took. At f = 1 the points of two cheaters fix u, and they give five equations on the six small values that a wire of x holds, so one value is guessed. Five nonces then give s1."""
    ns = w.batch("non", 6, S=p.sets[0]); bad, P, mod = (w.H[1], w.H[2]), (p.pts[1], p.pts[2]), 2 ** 17; lam = toward((0, 1, P[0]), P[1:], 2)[0][0]
    M = np.array([mul(lam[s], R.IN[i], R.taps) for s in (0, 1) for i in range(3)]) % U(mod); free = next(k for k in range(6) if solve2((np.delete(M, k, 0) % U(2)).astype(np.uint8), np.eye(5, dtype=np.uint8)) is not None)
    rest = np.delete(M, free, 0); back = solve2((rest % U(2)).astype(np.uint8), np.eye(5, dtype=np.uint8)).astype(U)
    for _ in range(5): back = back @ (U(2) * np.eye(5, dtype=U) - rest @ back)
    xs, us, small = [], [], lambda v: (v.astype(I) + mod // 2) % mod - mod // 2
    for n in ns[::2]:
        x1, x2 = (b.wires[b.snap[n]["wire"]]["x"] for b in bad); guess = np.arange(-31, 32); five = small(((x2 - scale(rows(lam[2], 427), x1, R.taps))[:, None] - guess.astype(U)[:, None] * M[free]) @ back % U(mod))
        best = abs(five).max(2).argmin(1); six = np.insert(five[np.arange(427), best], free, guess[best], 1); xs += [six[:, :3].ravel()[:1280], six[:, 3:].ravel()[:1280]]
    for n in ns: us.append(small(at(over(P, 2), [b.snap[n]["u"] for b in bad], 17)[0] @ R.OUT % U(mod)).ravel()[:256])
    turned = solve(np.array([[ntt(y % q, ZETAS) for y in x.reshape(5, 256)] for x in xs[:5]]), us[:5])      # s1(1 / X)
    return turned is not None and w.forges((turned.reshape(5, 256)[:, -np.arange(256) % 256] * np.r_[1, [-1] * 255]).ravel())
def deal(net, how):
    D, E = Dealer(net), Dealer(net, True); big = dict(M=7, f=2, T=5) if how == "profile" else {}; w = World(net, way=D.vk, **big); H0, bad = w.H[0], w.H[1]
    if how == "links":
        vk = net.pair("sig")[1]; D.trust(w.p, w.run); must(D.deal(links={j: x.vk if j else vk for j, x in w.H.items()})); w.kid = [must(w.H[j].take_deal(**D.sent[w.H[j].vk])) for j in (2, 3, 4)][0]
        return vk in D.sent and w.forges(centred(at(w.p.w((0, 1)), [D.sent[v]["body"]["pts"]["s1"] for v in (vk, bad.vk)], 0)[0]))      # the link of number 0 ends at the adversary
    if how in ("named", "link"): E.trust(w.p, w.run, KEYS[1]); E.deal(); w.kid = H0.take_deal(**E.sent[H0.vk], **({"named": D.vk} if how == "link" else {})); return w.forges(E.key.s1)
    if how == "profile":
        p = w.profile(f=1, T=3, sets=((0, 1, 2),)); [x.admit(w.run, "own", p) for x in w.H.values()]; D.trust(w.p, w.run); D.deal(); w.key = D.key; w.kid = [must(x.take_deal(**D.sent[x.vk], prof=p.hash)) for x in w.H.values()][0]
        [x.take_deal(**D.sent[x.vk]) for x in w.H.values() if x.corrupt]; return small_nonces(w, H0.store[w.kid]["p"])
    if how == "kid":
        D.trust(w.p, w.run); D.deal(); kid = bad.take_deal(**D.sent[bad.vk]); strangers(w, 0, start=False).start(tell=dict(kid=kid)); return H0.take_deal(**D.sent[H0.vk]) is None
    w.dealt(D, **({"key": UNFIT} if how == "unfit" else {})); pts = bad.store[w.kid]["pts"]
    if how in ("twice", "erased"):      # in "erased" a second key keeps the run
        first, kid = D.sent[H0.vk], w.kid; w.batch("non", 2); how == "erased" and w.dealt(D, key=KEYS[1]); how != "twice" and H0.erase(kid); return H0.take_deal(**first) is not None and H0.store[kid]["count"] == 0
    if how == "degree": return w.forges((pts["e1"][:, 0].astype(I) + 2 ** 16) % 2 ** 17 - 2 ** 16)
    if how == "coins": gaps = centred((pts["s1"] - pts["s1"][0]) * pow(int(toward((0, 31), w.p.pts[1:2], 2)[1][0, 0]), -1, q)); return any(w.forges(gaps + first) for first in range(-4, 5))
    return how == "unfit" or (some(w, "false", 2, dict(low=shift), "pass") if how == "zero" else some(w, "shown", 2, dict(top=false_top(w)), "pass"))
def own_dealer(net):
    H, D = {j: Holder(net, j, j == 1) for j in range(5)}, Dealer(net, True); D.sk, D.vk = H[1].sk, H[1].vk; w = World(net, holders=H, way=D.vk); w.dealt(D); return w.forges(D.key.s1)
World.start = lambda w, **k: (setattr(w, "run", w.pairs()), w.keygen(**k))
def confirm(net, how):
    w = World(net, start=False); w.run = w.pairs(); w.keygen(to=(0, 1)); own, bad = w.H[0].confirm(kid=w.kid), w.H[1].confirm(kid=w.kid)
    if how == "key": first = w.kid; w.keygen(); old = {j: x.confirm(kid=w.kid) for j, x in w.H.items()}; return w.H[0].confirmed(kid=first, tag=xor(old[j][0] for j in range(1, 5)))
    return w.H[0].confirmed(kid=w.kid, **(dict(tag=bad[0], senders=[1]) if how == "some" else dict(tag=xor([bad[0], own[2], own[3], own[4]]))))
def publish(net, how):
    D = Dealer(net, True)
    if how == "profile":
        H = {j: Holder(net, j, j in (1, 2)) for j in range(7)}; w = World(net, holders=H, f=2, T=5, start=False); true = w.p; w.p = w.profile(f=1, T=3, sets=((0, 1, 2),)); w.start()
        return w.took() and Publisher(net, true, ("run", "own")).publish(kid=w.kid, rho=w.key.rho, t=w.key.t, reports=w.reports())
    w = World(net, start=False); P = Publisher(net, w.p, ("run", "own"))
    if how == "origin": w.run, D, w.p = dealt_run(w, True); P = Publisher(net, w.p, ("run", "own")); return w.took(w.keygen()) and P.publish(kid=w.kid, rho=w.key.rho, t=w.key.t, reports=w.reports())
    if how == "list":
        L, x = [net.pair("sig") for _ in range(5)], (b"kid", tr_of(KEYS[1].rho, KEYS[1].t), w.p.hash, ("run", "own"))
        return P.publish(kid=b"kid", rho=KEYS[1].rho, t=KEYS[1].t, reports={j: (x, net.sign(k[0], "report", *x)) for j, k in enumerate(L)}, holders=[(None, k[1]) for k in L])
    w.run = w.pairs(); w.keygen(to=(0, 1) if how == "some" else None)
    if how == "kid": first = w.kid; w.keygen(); return P.publish(kid=first, rho=w.key.rho, t=w.key.t, reports=w.reports())
    return P.publish(kid=w.kid, rho=w.key.rho, t=w.key.t if how == "some" else KEYS[1].t, reports=w.reports((0, 1) if how == "some" else None))


neighbour = lambda w, P: w.H[1].snap[P[1]]["cols"]
def setup_p2(net):
    """The set-up is made under another profile, on a run that the adversary dealt, and is admitted for this profile beside an own run."""
    w = World(net, start=False); P = w.p = w.profile(g=3); w.run = w.pairs(); D = Dealer(net, True); P2 = w.profile(g=3, run_dealer=D.vk); m = D.pairs(P2)
    run = [must(x.take_run(prof=P2.hash, **m[j])) for j, x in w.H.items()][0]; [x.admit(run, D.vk, P2) for x in w.H.values()]
    name = net.rng.bytes(32); [must(x.set_up(prof=P2.hash, run=run, name=name)) for x in w.H.values()]; [x.admit(name, "own", P) for x in w.H.values()]
    return w.took(w.keygen(ask=dict(setup=name)))
def other_profile(net):
    """A run that the adversary dealt under another profile is admitted for a profile that names no dealer."""
    w = World(net, start=False); D = Dealer(net, True); P2 = w.profile(run_dealer=D.vk); m = D.pairs(P2)
    w.run = [must(x.take_run(prof=P2.hash, **m[j])) for j, x in w.H.items()][0]; [x.admit(w.run, D.vk, w.p) for x in w.H.values()]; return w.took(w.keygen())
def under_strangers(net, own_profile):
    """A set-up on a run of holder 0 with strangers, made under the true profile or under that of the strangers, beside an own run on the true list."""
    w = World(net, start=False); P = w.p = w.profile(g=3); own = w.run = w.pairs(); v = strangers(w, 0, start=False, g=3); run, name = v.pairs(), net.rng.bytes(32)
    for j, x in v.H.items():
        if j: x.take_profile(P, j); x.runs[own] = x.runs[run]
    [must(x.set_up(prof=(P if own_profile else v.p).hash, run=run, name=name)) for x in v.H.values()]; [x.admit(name, "own", P) for x in v.H.values()]
    w.H = v.H; return w.took(w.keygen(ask=dict(setup=name)))
def admitted_strangers(net):
    """A run of holder 0 with strangers is admitted for the true profile."""
    w = World(net, start=False); v = strangers(w, 0, start=False); w.run = v.pairs(); w.H = v.H; [x.take_profile(w.p, j) for j, x in w.H.items() if j]; [x.admit(w.run, "own", w.p) for x in w.H.values()]
    return w.took(w.keygen())
def run_again(net):
    """The recorded message of an honest dealer of runs comes again after the last key on this run is erased."""
    D = Dealer(net); w = World(net, run_dealer=D.vk, start=False); m = D.pairs(w.p); w.run = [must(x.take_run(prof=w.p.hash, **m[j])) for j, x in w.H.items()][0]; [x.admit(w.run, D.vk, w.p) for x in w.H.values()]
    w.keygen(); w.H[0].erase(w.kid); return w.run not in w.H[0].runs and w.H[0].take_run(prof=w.p.hash, **m[0]) == w.run
def last_key(net):
    """Holder 0 erases the last key on its run, and the coordinator asks for a new key on this run."""
    w = World(net); old = w.kid; w.H[0].erase(old); w.keygen(); return w.kid != old and w.H[0].store[w.kid]["run"] == w.run
def other_list(net):
    """The dealer of the profile deals a run for a second list, on which holder 0 sits among strangers. The request names the first profile."""
    D = Dealer(net); w = World(net, run_dealer=D.vk, start=False); v = strangers(w, 0, run_dealer=D.vk, start=False); m = D.pairs(v.p); w.H = v.H; [x.take_profile(w.p, j) for j, x in w.H.items() if j]
    w.run = [must(x.take_run(prof=w.p.hash, **m[j])) for j, x in w.H.items()][0]; [x.admit(w.run, D.vk, w.p) for x in w.H.values()]; return w.took(w.keygen())
def holder_deals(net):
    H, D = {j: Holder(net, j, j == 1) for j in range(5)}, Dealer(net, True); D.sk, D.vk = H[1].sk, H[1].vk; w = World(net, holders=H, run_dealer=D.vk, start=False); m = D.pairs(w.p)
    w.run = [must(x.take_run(prof=w.p.hash, **m[j])) for j, x in w.H.items()][0]; [x.admit(w.run, D.vk, w.p) for x in w.H.values()]; return w.took(w.keygen())
def two_keys(net):
    """A second key on the same seven holders at f = 1, whose items two cheaters read."""
    w = World(net, M=7, f=2, T=5); P, kid, key = w.p, w.kid, w.key; P2 = w.profile(f=1); [x.admit(w.run, "own", P2) for x in w.H.values()]; w.p = P2; w.keygen(); return w, P, kid, key
def low_part_key(net):
    w, P, kid, key = two_keys(net); n = w.batch("prt", 1, turn=1)[0]; xi = w.pub["xi"][w.wire[n]][np.repeat(w.p.cols(0), 96), np.arange(768)]; w.p, w.kid, w.key = P, kid, key
    opened(w, lambda: [w.new(parts=(n, None))]); _, c, raw, _ = w.opened[-1]; return same(divide((xi - raw) * I16 % q, c), key.s2[:768])
def kit_key(net):
    w, P, kid, key = two_keys(net); P2 = w.p; k = w.batch("kit", 3)[0]; z = w.H[1].snap[k]; val = at(over((P2.pts[1], P2.pts[2]), 2), [w.H[j].wires[z["wire"]]["rho"] for j in (1, 2)], 62)[0]; rho = trace(mul(R.theta[z["lane"]], val, R.taps))
    w.p, w.kid, w.key = P, kid, key; al = opened(w, lambda: [w.new()])[0]; w.each(al, "reply_low", None, lambda j: dict(psi=np.full(768, q // 2))); w.low(al, 1, k)
    return (w.att[al].D - z["const"] - rho - w.number(al)) % 2 ** 62 == 0
def crossed(w, k, a, b):
    """A Mask in which holder 0 takes kit a and holder 2 kit b of one wire. Gives the attempt, the sum less its known part, and the factors of the three hidden masks in it."""
    P = w.p.pts; L = w.p.w(w.S)[0][0]; ph = toward((0, P[1]), (P[0], P[2]), 2)[0]; bad = w.H[1]; rho1 = bad.wires[bad.snap[k[0]]["wire"]]["rho"]; tr = lambda *x: trace(reduce(lambda a, b: mul(a, b, R.taps), x))
    al = opened(w, lambda: [w.new()])[0]; w.each(al, "reply_low", None, lambda j: dict(psi=np.full(768, q // 2))); w.low(al, 1, {0: k[a], 1: k[a], 2: k[b]})
    D = w.att[al].D - bad.snap[k[a]]["const"] - tr(L[1], R.theta[a], rho1) - tr(L[0], ph[0, 1], R.theta[a], rho1) - tr(L[2], ph[1, 1], R.theta[b], rho1)
    return al, D, [tr(L[0], ph[0, 0], R.theta[a], R.IN[i]) + tr(L[2], ph[1, 0], R.theta[b], R.IN[i]) for i in range(3)]
def crossed_masks(net):
    """On kits 0 and 1 all three factors are even, so a Mask shows the parity of its number, which is that of the squared norm of s1. Six Masks on each of two keys, one with each parity."""
    w, hits = World(net), []
    for i in range(12):
        i == 6 and w.keygen(); al, D, form = crossed(w, w.batch("kit", 3), 0, 1); hits.append(not any(x % 2 for x in form) and D % 2 == w.number(al) % 2 == w.key.gam[0] % 2 == i // 6)
    return all(hits)
def crossed_lists(net):
    """Two attempts on crossed kits go on to 4b. Each honest list gives the number plus the mask of its own kit, and with the first Mask these give both numbers."""
    w = World(net); k, bad, als, y = w.batch("kit", 3), w.H[1], [], []
    for a, b in ((0, 1), (1, 2)):
        al, D, form = crossed(w, k, a, b); w.each(al, "reply_low", None, lambda j: dict(psi=np.full(768, q // 2), D=0)); B = w.release(al, dict(before=lambda locks, B: True)); x = bad.att[al]; als.append((al, D, form))
        for j, z in ((0, bad.snap[k[a]]), (2, bad.snap[k[b]])):
            own = (z["b1"] + omega(x["c"], x["n"]["u"], x["k"]["pts"]["gam"], bad.wires[z["wire"]]["rho"], z["lane"])) % U(2 ** 62); y.append(trace(at(over((w.p.pts[j], w.p.pts[1]), 2), [B.lists[j]["list"][2], own], 62)[0]))
    (one, D, form), plus = als[0], (y[0], y[1], y[3] - y[2] + y[1])      # each mask plus the first number
    n = (D - sum(f * v for f, v in zip(form, plus))) * pow(1 - sum(form), -1, 2 ** 62) % 2 ** 62
    return n == w.number(one) and (n + y[2] - y[1]) % 2 ** 62 == w.number(als[1][0])
def set_of_a_nonce(net):
    """An honest coordinator and honest holders, with two attempts on each nonce. True if holders refuse attempts at 4a, and ten messages are still signed on other attempts."""
    w = World(net, bad=False, m0=2)
    while w.count["ok"] < 10:
        try: w.sign(b"m%d" % w.count["ok"])
        except Stop: [x.give_up(name=al) for x in w.H.values() for al in list(x.att) if x.att[al]["stage"] == 2]
    return {r[1:] for r in net.refused} - {("finish", "Verify")} == {("screen", "nonce bound")}


SHORT = ((0, 1, 2, 3), (0, 1, 2, 3, 4))
TABLE = [
    ("distinct KEM keys", "A1, no ML-KEM key twice: the key", [play(twin, "kem")]), ("distinct links", "A1, no key of a link twice: a key that a holder lacks is published", [play(twin, "link")]),
    ("T over degree, senders", "A2 with the engine, T over f' and the test on senders (seven holders, three slots): s2", [play(neighbours, M=7, kap=3)]), ("T over 2f", "A2, T over 2f (4 of 7, f = 2): a response on a false low part", [play(four, 4)]),
    ("points off slots", "A2, points apart from slots: the key", [play(on_slot)]), ("sets of T, T owners", "A3 with the engine, sets of T and T owners (seven holders): a response on a false low part", [play(four, sets=SHORT)]),
    ("sets of T, T owners, senders", "A3 with the engine, sets of T, T owners and the test on senders: s2", [play(neighbours, (0, 1), sets=((0, 1), (0, 1, 2)))]),
    ("groups hold places", "A4, each place in a group: a response on a false low part", [play(low_part, miss="place")]), ("groups hold rows", "A4, each row in a group: a response on a false top", [play(top, miss="row")]),
    ("own basis element", "A4, an element of the basis for each place: a response on a false low part", [play(low_part, True, miss="basis")]),
    ("rule for prt", "A5, a slot for each part: s2", [play(one_slot, share="prt")]), ("rule for att", "A5, a dither for each attempt: differences of tops", [play(one_dither)]),
    ("rule for non", "A5, a slot for each nonce: two releases on one nonce", [play(one_nonce)]), ("rule for kit", "A5, a lane for each kit: two numbers", [play(one_kit, "share")]),
    ("rows of V", "A6, T - f rows (one too few, at the n_d of a fit profile): parities of tops", [play(tops, vextra=-1, ndshort=256)]), ("points of V", "A6, distinct points: parities of tops", [play(tops, vsame=1)]), ("size of nd", "A6, rows for all places: parities of tops", [play(tops, ndshort=6)]),
    ("window of profile", "A7, the window: outside", [play(lambda net: some(World(net, margin=0), "outside", 8, pick="pass"))]), ("code", "A7, the code: s2 from one opening", [play(known_core, dict(turn=1), short=1)]),
    ("widths", "A8, the widths of the noise (none at all): c s1 within 1.5 from one release", [play(no_noise, 1)]), ("widths", "A8, the widths of the noise (none at all): s1 from two releases", [play(no_noise, 2)]),
    ("dealer off the list", "A8, no dealer in the list: a key of the adversary is valid; the key", [play(own_dealer), play(holder_deals)]), ("fresh coins", "A13, secret coins for ML-KEM: the key", [play(lambda net: World(net).took())]),
    ("salt in a run", "A9, the own salt in a run: a holder loses its keys", [play(runs, "salt")]), ("keys of peers", "A9, keys of peers from the list: a key of the adversary is valid", [play(runs, "peers")]),
    ("MACs of a run", "A9, the MACs of a run: unequal keys are stored", [play(runs, "macs")]), ("MACs of all in a run", "A9, from all other holders: unequal keys are stored", [play(runs, "some")]),
    ("MACs of all in a run, a refusal ends a run", "A9, from all other holders, and the end of a run at a refusal: a run with no keys is stored", [play(runs, "short")]),
    ("admitted run under a setup, run from the setup, origin under a setup", "A9 with A12 and D1, the run under a set-up: the key", [play(foreign, "setup")]),
    ("admitted run under a setup, run from the setup", "A9 with D1, the run under a set-up: a key of the adversary is valid", [play(under_strangers, True)]),
    ("list of a setup, run from the setup", "D1, the list of a set-up and the formed run: a key of the adversary is valid", [play(under_strangers, False)]),
    ("list on the link", "A10, list and number on the link: a key of the adversary is valid", [play(other_list)]),
    ("named dealer of a run, admitted run", "A10 with D1, a named dealer and an admitted run: the key", [play(foreign, "unnamed")]), ("admitted run", "D1, an admitted run: the key", [play(foreign, "named")]), ("run from the setup, origin under a setup", "D1 with A12, the run is formed from the set-up, and its origin is tested: the key", [play(setup_p2)]), ("origin of an admission", "A12, the origin is one that the profile names: the key", [play(other_profile)]),
    ("list of the run", "D1, the list of an admitted run: a key of the adversary is valid", [play(admitted_strangers)]),
    ("list of the run, admitted run", "D1, the list of a run and its admission: a key of the adversary is valid", [play(foreign, "list")]),
    ("items go at a restart", "A14, items go: s2; two releases on one nonce; two numbers", [play(restart, "part"), play(restart, "nonce"), play(one_kit, "restart")]), ("counts stay", "A14, counts stay: a join above the cap", [play(restart, "count")]),
    ("run of the key", "B2, the run of the key: s1", [play(other_run)]), ("largest", "B3, the largest batch: s2", [play(carried, 13, (0, 12))]), ("admitted S, T owners", "B4 with the engine, an admitted set and T owners (seven holders): a response on a false low part", [play(four)]),
    ("admitted S, T owners, senders", "B4 with the engine, an admitted set, T owners and the test on senders: s2", [play(neighbours, (0, 1))]),
    ("own salt", "B5, the own salt: s2", [play(replay)]), ("forget salt", "B5, the salt is forgotten: s2", [play(replay)]),
    ("form indices", "B6, indices: s2", [play(one_slot, dict(index={0: [1, 13], 1: [1, 2], "att": [1, 2]}))]), ("form new slots", "B6, slots of new values: s2", [play(one_slot, dict(spots={(0, 2): (0, 0)}))]),
    ("form dealers, distinct dealers", "B6 with lines, dealers are formed and distinct: s2 from one opening", [play(known_core, dict(dealers=(1, 1)))]),
    ("form owners, T owners", "B6 with the engine, owners of the dither are formed and are T signers: parities of tops", [play(tops, dict(owners=(1, 1, 1)))]),
    ("form carried slots", "B8, slots of a carried part: a release with a false lift", [play(told_part, "slots")]),
    ("part held", "B8, a part is held: s2", [play(restart, "part")]), ("part S, held as signer", "B8 with B9, the S of a part: s2", [play(two_sets, "part")]),
    ("nonce held", "B9, a nonce is held: two releases on one nonce", [play(restart, "nonce")]), ("nonce kid", "B9, the key of a nonce: a response under a test on another key", [play(other_key)]),
    ("item free", "B9, free or bound: s2", [play(reuse, "spent")]), ("item free, move blinds", "B9 with C10, free or bound and the move of blinds: two releases on one nonce", [play(nonce_again, "after")]), ("part kid, nonce kid", "B8 with B9, the key of a part (seven holders): s2 from one opening", [play(low_part_key)]), ("close at join, part bound", "B9 with C5, the close at a join and a bound part: s2", [play(reuse, "open")]),
    ("close at join, nonce bound, close others on the nonce, move blinds", "B9 with C10, both closes, a bound nonce and the move: two releases on one nonce", [play(nonce_again, "open")]),
    ("lock", "B9, the lock: the part of an open batch serves again", [play(reuse, "lock")]), ("cap", "B10, the cap: a join above it", [play(cap)]),
    ("grid", "B11, J on its grid: a release with a false lift", [play(off_grid)]), ("own void", "B11, the own void: the part of a void attempt serves again", [play(void, True)]),
    ("fresh bytes for noise, rid in the seed of noise", "B12, fresh bytes with rid in the seed of the noise: equal tops on one nonce", [play(old_noise)]),
    ("fresh bytes for noise, attempt in the seed of noise", "B12, fresh bytes with the attempt in the seed of the noise (m0 = 2): equal tops on one nonce", [play(twin_noise)]), ("own pass", "B13, the own pass: refused", [play(failed_kits)]), ("void drops parts", "B13, a void drops its parts: the part serves again", [play(void, False)]),
    ("helper keeps parts only, held as signer", "B13 with B9, a helper keeps no nonce: two releases on one nonce", [play(two_sets, "nonce")]), ("helper keeps parts only, kit as signer", "B13 with C7, a helper keeps no kit: two numbers", [play(one_kit, "S")]),
    ("stop drops items, lock", "B14 with B9, the drop at a stop and the lock: the part serves again", [play(reuse, "fail")]),
    ("blind F", "section 2, the blind b_F: a false low part passes on the value that the first showed", [play(low_twice)]), ("blind W", "section 2, the blind b_W: a false top passes on the value that the first showed", [play(top_twice)]),
    ("blinds of a nonce", "section 2, blinds for each nonce: a false low part passes; a false top passes", [play(low_twice), play(top_twice)]),
    ("screens of a nonce", "section 2, screens for each nonce: a false low part passes; a false top passes", [play(old_screen, False), play(old_screen, True)]),
    ("blind of a keeper", "section 2, a blind for each keeper: refused", [play(refused, "blind")]),
    ("ready", "C2, a ready attempt: steered", [play(steer, "top")]), ("approved", "C3, an approval: a forgery", [play(forge, "none")]), ("kid in approvals", "C3, for this key: a forgery", [play(forge, "kid")]),
    ("S in approvals", "C3, for this S: a forgery", [play(forge, "S")]), ("short context", "C3 and C17, a context under 256 bytes: a forgery; a false signature goes out", [play(forge, "context"), play(finish, "context")]), ("form M", "C3, M' is formed: a forgery", [play(forge, "M")]),
    ("message in d1", "C3, M' in d1: two numbers", [play(split, "message")]), ("one reply to Top", "C4, one reply: steered", [play(late_top)]), ("form mu", "C4, mu is formed: a forgery", [play(forge, "mu")]), ("form c", "C4, c is formed: steered", [play(steer, "c")]),
    ("admitted challenge", "C4, an admitted challenge: a release under another one", [play(steer, "unfit")]), ("mark part", "C5, the mark on a part: s2", [play(reuse, "closed")]), ("mark part", "C5, the mark on a part, in both stages: all of s2, and so the key", [play(whole_key)]),
    ("window, window at Screen", "C6 with C10, both tests of the window: outside", [play(outside, "true")]), ("kit held", "C7, a kit is held: two numbers", [play(one_kit, "restart")]), ("kit free", "C7, a free kit: two numbers", [play(one_kit, "twice")]),
    ("lane from the record", "C8, the lane of a kit: two numbers", [play(one_kit, "lane")]), ("u of the attempt", "C8, the nonce of the attempt: a response under a test on another nonce", [play(other_u)]),
    ("kit kid", "C7, the key of a kit (seven holders): the number", [play(kit_key)]), ("kit in the digest", "C7, the kit in the digest: a Mask shows the parity of its number, one fixed bit of the key", [play(crossed_masks)]),
    ("kit in the digest", "C7, the kit in the digest: the numbers of two attempts, from two stopped releases", [play(crossed_lists)]),
    ("mark nonce, move blinds", "C10, the mark on a nonce and the move of its blinds: two releases on one nonce", [play(nonce_again, "after")]), ("close others on the nonce, nonce bound, move blinds", "C10, the close of other attempts, a bound nonce and the move (m0 = 2): two releases on one nonce", [play(both, "nonce", 2)]),
    ("J from the record", "C10, J from the record: outside", [play(outside, "J")]), ("told values from the record", "C10, told values from the record: a response on a false top; on a false low part", [play(told_top), play(told_low)]),
    ("told values from the record, window at Screen", "C10, told values from the record and the window: outside", [play(outside, "told")]),
    ("view in pads of Screen", "C10, vw in the pads: a response on a false low part", [play(fixed_pad)]),
    ("echo", "C11, the echo: two numbers", [play(split, "top")]), ("echo from all", "C11, from all T - 1: two numbers", [play(split, "senders")]), ("e in the view", "C11, e in vw': a response on a false low part", [play(late, "view")]),
    ("one reply to Screen", "C11, one reply: a response on a false low part", [play(late, "again")]),
    ("order of ends", "C11 and D7, sender and receiver in order: two numbers; a key that holders lack is confirmed", [play(split, "mirror"), play(confirm, "mirror")]),
    ("MACs on lists", "C13, the MACs on lists: a response on a false low part", [play(bend, (0,))]), ("list MACs from all", "C13, from all T - 1: a response on a false low part", [play(bend, (0,), handed=True)]), ("own point from memory", "C13, the own point: a response on a false low part", [play(bend, (2,), True)]),
    ("degree", "C13, the degree, on whole lists: a response on a false low part", [play(bend, (0,), every=True)]), ("test of mu F", "C13, the test of mu_F: a response on a false low part", [play(low_part)]),
    ("test of mu W", "C13, the test of mu_W: a response on a false top", [play(top)]), ("test of the trace", "C13, the test of the trace: refused", [play(late, "none")]),
    ("e D and constant from the record", "C13, e, D and the constant from the record: a false low part; refused; refused", [play(late, "e"), play(late, "D"), play(late, "const")]),
    ("Lock after true", "C14, only after true: eight verdicts on false numbers", [play(verdicts)]), ("view in the key of a lock", "C14, vw' in the label of a key: refused", [play(refused, "key")]), ("locks", "C14, the lock: refused", [play(refused, "none")]),
    ("masks on responses", "C12 and C14, masks on responses: parities of c s1, at over 0.9 of 180 places", [play(bare_response)]),
    ("form openers", "C15, openers: s2", [play(neighbours, ask=dict(openers=(0, 1)))]), ("form keepers", "C15, keepers: a response on a false low part", [play(low_part, adv=dict(reply=dict(keepers=(1,))))]),
    ("slots from the record", "C15, slots: s2", [play(carried, ask=lambda w, P: dict(cols=neighbour(w, P)))]), ("run from the store", "C15, the run of layer keys: s2", [play(bare, "run")]),
    ("part in pads", "C15, the part in pads: parities of tops", [play(top_pads)]),
    ("block in pads", "C15, the block in pads: differences of polynomials of s2", [play(bare, "block")]), ("keeper in pads", "C15, the keeper in pads: refused", [play(refused, "pads")]),
    ("close frees bound items only", "C16, a close frees bound items only: s2", [play(reuse, "closed")]), ("free with an empty set only", "C16, the set of a nonce (m0 = 2): honest attempts are refused at 4a, after their parts and kit are spent, and signing goes on", [play(set_of_a_nonce)]),
    ("Verify", "C17, Verify: a false signature goes out on the first 55 hints", [play(finish, "z")]),
    ("published key", "C17, the published key: a signature under another key goes out", [play(finish, "key")]), ("M of the caller", "C17, M' is formed: a signature on another message goes out", [play(finish, "M")]),
    ("dealers of lines", "D2, f + 1 dealers in the profile: s1", [play(lines, keyshort=1)]), ("form dealers of lines, distinct dealers", "D2, dealers are formed and distinct: s1", [play(lines, dict(dealers=(1, 1)))]),
    ("key test", "D3, the product: a key outside the test is stored", [play(made, "unfit")]), ("own pass of a key", "D4, the own pass: a key of the adversary is valid, on false replies for rho and t", [play(made, "replies")]),
    ("form kid", "D4, kid is formed: a holder is shut out of the true key", [play(deal, "kid")]), ("stored kid", "D4, a new kid: a key is stored again with counts of 0", [play(deal, "twice")]),
    ("links of a dealer", "D5, links: the key", [play(deal, "links")]), ("degree of a deal", "D5, the degree f': s1", [play(deal, "degree")]), ("own polynomials", "D5, a polynomial for each value: differences in s1, and s1 after nine guesses of one coefficient", [play(deal, "coins")]),
    ("uniform K", "D5, a uniform K: a response on a false low part", [play(deal, "zero")]), ("uniform K in the ring", "D5, a uniform K': a response on a false top", [play(deal, "ring")]),
    ("dealer tests key", "D5, the key test: a key outside the test is stored", [play(deal, "unfit")]),
    ("named dealer", "D6, a named dealer: a key of the adversary is valid", [play(deal, "named")]), ("dealer from the link", "D6, the dealer's key from the link: a key of the adversary is valid", [play(deal, "link")]),
    ("profile from the link", "D6, the profile from the link (seven holders): s1", [play(deal, "profile")]), ("confirm by all", "D7, MACs of all: a key that holders lack is confirmed", [play(confirm, "some")]),
    ("kid in confirm, tr in confirm, kid in layer keys", "D7 with C15, kid and tr under the MAC, and kid in the layer key: a key that holders lack is confirmed", [play(confirm, "key")]),
    ("all reports", "D8, reports of all: a key that holders lack is published", [play(publish, "some")]), ("report tr", "D8, tr: another public key is published", [play(publish, "key")]),
    ("report kid", "D8, kid: another public key is published", [play(publish, "kid")]),
    ("report profile", "D8, the profile (seven holders): a key of the adversary is published", [play(publish, "profile")]), ("report origin", "D8, the origin: a key of the adversary is published", [play(publish, "origin")]),
    ("own list", "D8, the own list: a key of the adversary is published", [play(publish, "list")]), ("names stay, link goes", "D9, names stay and the end of the link goes: a key is stored again with counts of 0; an erased run is stored again", [play(deal, "erased"), play(run_again)]),
    ("run goes", "D9, pair keys go with the last key: a new key is made on them", [play(last_key)])]
IDLE = [
    ("own place", "A1, the own place", [play(swapped)]), ("T over degree", "A2, T over f' alone", [play(neighbours, M=7, kap=3)]), ("sets of T", "A3, sets of T alone", [play(four, sets=SHORT)]),
    ("senders", "the engine's test on senders alone", [play(neighbours, M=7, kap=3), play(neighbours, (0, 1))]), ("T owners", "the engine's test on owners alone", [play(four), play(four, sets=SHORT), play(tops, dict(owners=(1, 1, 1)))]),
    ("distinct dealers", "the test on distinct dealers alone", [play(known_core, dict(dealers=(1, 1))), play(lines, dict(dealers=(1, 1)))]),
    ("admitted run under a setup", "A9, the run under a set-up alone", [play(foreign, "setup"), play(under_strangers, True)]), ("list of a setup", "D1, the list of a set-up alone", [play(under_strangers, False)]),
    ("origin under a setup", "A12, the origin of the run under a set-up alone", [play(foreign, "setup"), play(setup_p2)]), ("run from the setup", "D1, the formed run alone", [play(foreign, "setup"), play(setup_p2), play(under_strangers, True), play(under_strangers, False)]),
    ("a refusal ends a run", "A9, the end of a run at a refusal alone", [play(runs, "short")]), ("named dealer of a run", "A10 alone", [play(foreign, "unnamed")]), ("way", "D1, the way", [play(made, "way")]),
    ("kid of the salt", "B2, the key of the salt", [play(one_salt)]), ("parts alone", "B3, parts alone", [play(carried, alone=False)]), ("order of S", "B4, the order of S", [play(lambda net: some(World(net), "false", 2, dict(low=shift), "pass", S=(1, 2, 0)))]),
    ("admitted S", "B4, an admitted set alone", [play(four), play(lambda net: some(World(net, sets=((0, 1, 2),)), "false", 2, dict(low=shift), "pass", S=(0, 1, 3)))]),
    ("form dealers", "B6, formed dealers alone", [play(known_core, dict(dealers=d)) for d in ((1, 1), (1, 0))]), ("form owners", "B6, formed owners alone", [play(tops, dict(owners=d)) for d in ((1, 1, 1), (1, 3, 4), (1, 0, 2))]),
    ("form dealers of lines", "D2, formed dealers alone", [play(lines, dict(dealers=d)) for d in ((1, 1), (1, 0))]),
    ("turn", "B4, the range of a turn", [play(known_core, dict(turn=6))]), ("part once", "B7, a part once", [play(both, "part")]), ("nonce count", "B7, a nonce in m0 attempts", [play(both, "nonce")]),
    ("part S", "B8, the S of a part alone", [play(two_sets, "part")]), ("part kid", "B8, the key of a part alone", [play(low_part_key)]), ("part stage, item type", "B8, the stage of a part", [play(wrong_place, "stage")]),
    ("wires", "B8, the list of wires", [play(told_part, "wires")]),
    ("held as signer", "B9, held as a signer alone", [play(two_sets, "part"), play(two_sets, "nonce")]), ("item type", "B9, the type", [play(wrong_place, "kit")]), ("close at join", "B9, the close alone", [play(reuse, "open"), play(nonce_again, "open")]), ("close at join, nonce bound", "B9 with C10, the close at a join and a bound nonce", [play(nonce_again, "open")]),
    ("enter once", "B12, one entry", [play(entered)]),
    ("fresh bytes for noise", "B12, fresh bytes alone", [play(old_noise), play(twin_noise)]), ("rid in the seed of noise", "B12, rid in the seed alone", [play(old_noise)]), ("attempt in the seed of noise", "B12, the attempt in the seed alone", [play(twin_noise)]), ("helper keeps parts only", "B13, the helper's erasure alone", [play(two_sets, "nonce"), play(one_kit, "S")]),
    ("stop drops items", "B14, the drop at a stop alone", [play(reuse, "fail")]), ("drop closes", "B14, the close at a drop", [play(reuse, "drop")]),
    ("form of w1", "C4, the form of w1", [play(wide, "w1")]), ("Low after c", "C5, after the challenge", [play(order, "early")]), ("one Low part", "C5, once", [play(order, "low")]),
    ("form stage", "C5, the order of stages", [play(stages, 1, 0), play(stages, 0, 0)]), ("form stage, part bound", "C5, the stage and a bound part", [play(stages, 0, 0)]), ("part bound", "C5, a bound part alone", [play(reuse, "open")]), ("window", "C6 alone", [play(outside, "true")]),
    ("kit as signer", "C7, held as a signer alone", [play(one_kit, "S")]), ("mark nonce", "C10, the mark alone", [play(nonce_again, "after")]), ("move blinds", "C10, the move alone", [play(nonce_again, "after"), play(both, "nonce", 2)]), ("range of D", "C9", [play(late, "range")]),
    ("one Screen", "C10, once", [play(order, "screen")]), ("window at Screen", "C10, the window alone", [play(outside, "true"), play(outside, "told")]), ("nonce bound", "C10, a bound nonce alone", [play(nonce_again, "open"), play(both, "nonce", 2)]),
    ("parts spent, mark parts at Screen", "C10, tests and marks on parts", [play(reuse, "released")]), ("close others on the nonce", "C10, the close alone", [play(both, "nonce", 2)]),
    ("form of e", "C11, the form of e", [play(wide, "e")]), ("one reply to Lists, Lock closes", "C13, once, and the close of C12 and C14", [play(order, "lists"), play(order, "bent")]),
    ("free with an empty set only", "C16, the set of a nonce, for two releases on one nonce", [play(freed)]), ("tr in confirm", "D7, tr in the MAC", [play(confirm, "key")]), ("kid in confirm", "D7, kid in the MAC", [play(confirm, "key")]), ("kid in confirm, tr in confirm", "D7, kid and tr in the MAC", [play(confirm, "key")]),
    ("kid in layer keys", "C15, kid in layer keys alone", [play(confirm, "key")]),
    ("names stay", "D9, names alone", [play(deal, "erased"), play(run_again)]), ("link goes", "D9, the end of the link alone", [play(deal, "erased"), play(run_again)])]


def signs(count, sets=1, dealt=False, restart=False, alone=False, **par):
    def run(net):
        D = Dealer(net); w = World(net, **par, **({"way": D.vk} if dealt else {})); dealt and w.dealt(D); macs = {j: x.confirm(kid=w.kid) for j, x in w.H.items()}
        ok = all(x.confirmed(kid=w.kid, tag=xor(m[j] for v, m in macs.items() if v != j)) for j, x in w.H.items()) and Publisher(net, w.p, (D.vk if dealt else "run", "own")).publish(kid=w.kid, rho=w.key.rho, t=w.key.t, reports=w.reports()); odd = 0
        for i in range(count):
            S = w.p.sets[-(i % sets)]
            if alone: [w.stock.setdefault((w.kid, n[2], S), []).append(n) for n in w.batch("prt", 2, S=S)]
            B = w.sign(b"m%d" % i, S); odd += B.false or B.outside or B.refused or B.lift
            if restart and i == count // 2: [x.restart() for x in w.H.values()]; w.stock = {}
            if restart and i == 1: rid = w.join(w.ask("att", plan=[[w.get("non", S), None, None]], S=S)); [x.stop(rid=rid) for x in w.H.values()]
        other = sorted({r for _, _, r in net.refused} - {"Verify"})      # Verify refuses releases with no response or too many hints
        print("%d of %d, f = %d, %d slots, %d set(s), m0 = %d%s: %d of %d verify, after %d attempts and %d releases, with up to %d on a nonce; other refusals than by Verify: %s" % (w.p.T, w.p.M, w.p.f, w.p.kap, sets, w.p.m0, "".join(", " + x for x, y in (
            ("dealt", dealt), ("parts alone", alone), ("a stop and a restart", restart), ("a set-up", w.p.g > 2), ("no corrupt holder", not w.H[1].corrupt)) if y), w.count["ok"], count, w.count["att"], w.count["rel"], w.count["most"], other or "none"), flush=True)
        return ok and w.count["ok"] == count and w.count["most"] == w.p.m0 and not (odd or other or w.count["lost"])
    return run


good, ends, free = [], [], []
def noted(move):
    """An idle play, with a note of the tests that refused it once its rule was dropped."""
    def run(net):
        out = move(net)
        if net.drop: ends.append(", ".join(sorted({r for _, _, r in net.refused})) or "no refusal")
        return out
    return run
def check(text, ok):
    print("%s  %s%s" % ("ok  " if ok else "FAIL", text, " (%s)" % "; ".join(ends) if ends else ""), flush=True); good.append(ok); free.extend(x for x in ends if x == "no refusal"); ends.clear()
if __name__ == "__main__":
    only = sys.argv[1:]; pick = lambda rows: [r for r in rows if not only or r[0] in only]
    controls(check, pick(TABLE), [(r, t, [noted(p) for p in x]) for r, t, x in pick(IDLE)], [] if only else [
        signs(20, 3, bad=False), signs(20, 2, dealt=True, restart=True), signs(20, m0=2, alone=True), signs(10, g=3), signs(20, 2, M=7, f=2, T=5, m0=2), signs(10, M=7, T=4, kap=3, m0=3), signs(10, M=13, f=4, T=9, kap=3, sets=1)])
    check("each rule of a joint row that works also stands alone in a row", {x for r in TABLE for x in r[0].split(", ")} <= {r[0] for r in TABLE + IDLE})
    print("%d plays in %d rows that work, on %d rules, and %d plays in %d idle rows, of which %d ended with no refusal" % (
        sum(len(r[2]) for r in TABLE), len(TABLE), len({x for r in TABLE for x in r[0].split(", ")}), sum(len(r[2]) for r in IDLE), len(IDLE), len(free)))
    sys.exit(0 if all(good) else 1)
