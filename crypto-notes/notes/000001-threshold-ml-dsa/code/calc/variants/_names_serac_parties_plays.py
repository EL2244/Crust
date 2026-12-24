"""Plays for names_serac_inputs.py, first part: helpers, and Tables A and B.

A play reads messages and the state of corrupt parties, and the key or honest states only to judge, or to see that a release has opened. It gives the words of callers
itself: approvals, admitted set-ups and named dealers. Plays on a refused test set the coin of the kits to zero, so that most tests refuse, and pick the attempt by its true verdict.
"""
from _names_serac_parties_lead import *


class Unlucky(Exception): pass
def play(f, *a, **k):
    def run(net):
        for _ in range(4):
            try: return f(net, *a, **k)
            except Event: return False
            except Unlucky: net.lies.clear()
    return run
def must(x):
    if x is None or x is False: raise Event(at="refused")
    return x
def liar(net, **k): c = Lead(net, **dict(bad=(3,)) | k); c.corrupt = True; return c
def atts(c, S=(1, 2, 3), M=None, plan=None, n=1, **more):
    M = M or c.all; als = c.batch("att", M, S, plan or [(x, None, None) for x in c.nonces(c.all, n)], **more)["als"]
    if any(c.att[al]["void"] for al in als): raise Unlucky
    return als
def top(c, al, msg=b"m", S=None, **more):
    for j in set(c.att[al]["S"]) & set(c.all): c.H[j].approve(c.att[al]["kid"], c.att[al]["S"], b"", msg)
    return c.top(al, msg, S=S, **more)
def opened(c, al, msg=b"m", t=0):
    W = top(c, al, msg)
    if not c.told(al, W): raise Unlucky
    return c.stage(al, t)[0]
def made_up(c, al, j, tokens=None):
    a = c.att[al]
    while not admitted(c.p, (x := challenge(c.tr, a["mp"], W := c.net.rng.integers(0, 2, 6144).astype(np.uint8), a["J"]))[2]): pass
    must(c.H[j].take_top(al=al, W=W, tokens=a["tokens"] if tokens is None else tokens)); return W, x[2]
def till(c, S=(1, 2, 3), msg=b"m", want=True, M=None, keep=()):
    """An attempt after its last reply: inside the window, or with want = False one that has a value outside."""
    M = M or c.all
    for _ in range(30):
        for x in c.stock.values(): x["st"] = ("free",) if x["st"][0] == "bound" and x["st"][1] not in keep else x["st"]
        if len(c.free("non", M)) < 3: c.nonces(c.all, 3)
        pool = [c.free("non", M), c.free("stg", M, 0), c.free("stg", M, 1)]
        for al in atts(c, S, M, [tuple(v[a] if a < len(v) else None for v in pool) for a in range(3)]):
            if not (c.told(al, top(c, al, msg)) and c.reply(al, 0, *c.stage(al, 0))): continue
            good = c.reply(al, 1, *c.stage(al, 1, c.kit(S))); true = inside(c, al)
            if true == want and (good or not want): return al
            for j in S: c.H[j].close(al=al)
    raise Event(at="no luck")
inside = lambda c, al: all(x.min() >= FIT["margin"] + c.stock[n]["line"] and x.max() < q - FIT["margin"] - c.stock[n]["line"] for x, n in zip(c.att[al]["psi"].values(), c.att[al]["items"][1:]))
point = lambda c, e, j=3, at=None: c.H[j].at(c.kid, at)(e)
def join(c, e, pts, slot=0, bad=3): return through(RINGS[ring_of(e)], pts | {bad: point(c, e, bad)}, SLOT[slot])
is_s1 = lambda c, v: same(centred(v % q), c.key.s1)
is_s2 = lambda c, v, by, lo=0: same(divide(v * inv16 % q, by), c.key.s2[lo:lo + len(v)])
shift = lambda c, al, lo, hi: 16 * OM * c.att[al]["J"][lo:hi]
twice = lambda c, a, x, ca, b, y, lo=0: is_s2(c, x - shift(c, a, lo, lo + len(x)) - y + shift(c, b, lo, lo + len(x)), c.att[b]["c"] - ca, lo)
known = lambda c, xi, al, x: is_s2(c, xi[:768] + shift(c, al, 0, 768) - x, c.att[al]["c"])
released = lambda c, al, z: z is not None and same(z % q, sum(c.H[j].att[al]["z"] for j in c.att[al]["S"]) % q)
def release(c, al): z = c.fast(al); return z if released(c, al, z) else None
def sign(c, S=(1, 2, 3), msg=b"m", **k):
    for _ in range(5):
        al = till(c, S, msg, **k); z = release(c, al)
        if z is not None: return al, z
    raise Event(at="no luck")
def read_key(c, j, sk, l=1, rows=None, **more):
    """A summary of j on the key, under the key sk. True if the answer of l shows three sums of s1."""
    e = ("k", c.kid, "s1", 0); sm = summary(c.net, c.kid, j, "x", rows or {"q": e}); h = digest(c.net, sm); out = must(c.H[l].answer(sm=sm, sig=c.net.sign(sk, c.kid, "summary" if on(c.net, "tags") else 0, j, h), **more))["q"]
    veil = At(c.net, c.H[3].at(c.kid).seeds, l, j).veil(Fq, ("veil", "q", j, h), 3); w = ("W", 3, sm["h0"], e)
    return same(join(c, w, {l: (out - veil) % q}), dot(Fq, weigh("q", 3, 1280, sm["h0"]), c.key.s1 % q))
def dealt_setup(c, p, at=None, admit=True):
    d = Dealer(c.net, p, not admit); c.su, m = d.seeds(); c.ask(at or c.all, "take_setup", lambda j: m[j])
    for j in at or c.all: c.H[j].admitted |= {c.su} if admit else set()

# ---- Table A
def kem_twice(net):      # holder 4 is honest, on the ML-KEM pair of holder 3. The set-up is ideal: whoever holds the secret key of a place reads the seeds of this place
    c = liar(net, start=False); c.H[4] = Holder(net, 4, False, (c.H[3].dk, c.H[3].ek)); c.p = c.profile(N=4, f=1, T=3); c.given(c.p); c.su = c.setup(c.p); x = c.keygen()
    seeds = {U: k for h in c.H.values() if h.dk == c.H[3].dk for U, k in h.setups[c.su]["seeds"].items()}
    return is_s1(c, At(net, seeds, None)(draw("q", ("key", x["name"], "s1", 0), 1280, True)) + x["e"]["s1", 0])
def publish(c, reports, origin, **more): return bool(Publisher(c.net, more.pop("p", c.p), origin).publish(**dict(kid=c.kid, setup=c.su, rho=c.rho, t1=c.t1, reports=reports) | more))
def reports(c, at=None): return {j: c.H[j].report(kid=c.kid) for j in at or c.all}
def lacking(net, how):
    c = liar(net, start=False)
    if how == "link": c.p = c.profile(N=4, f=1, T=3, links=c.p.links[:3] + c.p.links[2:3]); c.given(c.p, at=(1, 2, 3)); dealt_setup(c, c.p, (1, 2, 3))      # holder 4 would refuse this profile, and takes no part
    else: c.given(c.p); c.su = c.setup(c.p)
    d = Dealer(net, c.p); c.dealt(d, (1, 2, 3)); rep = reports(c, (1, 2, 3))
    return publish(c, rep | ({4: rep[3]} if how == "link" else {}), (d.vk, c.H[3].setups[c.su]["origin"])) and c.kid not in c.H[4].keys
def false_claims(net, how):
    c = liar(net, start=False); sk, vk = net.pair("sig"); true = c.p; c.p = c.profile(N=4, f=1, T=3, claims=true.claims[:3] + (c.H[3].vk if how == "twice" else vk,)); some = (1, 2, 3)
    if how in ("own", "twice"): c.given(c.p, False); c.su = c.setup(c.p); c.keygen(); return read_key(c, 4, c.H[3].sk if how == "twice" else sk)
    c.given(c.p, False, some); c.given(true, True)
    if how == "dealt": dealt_setup(c, c.p, some)
    else: c.su = c.setup(c.p, {4: true}) if how == "name" else c.setup(true)
    c.dealt(Dealer(net, c.p), some); return read_key(c, 4, sk)
def again(c, a, x, ca, S, M, lo=0, **more):
    """The stage item of a is carried to S, and opens there."""
    b = atts(c, S, M, [(c.nonces(c.all, 1)[0], c.att[a]["items"][1], None)], **more)[0]; y = opened(c, b, b"n"); return twice(c, a, x, ca, b, y[lo:lo + len(x)], lo)
def small(net, N, T, S, S2, M2): c = liar(net, N=N, T=T); a = atts(c, S)[0]; x = opened(c, a); return again(c, a, x, c.att[a]["c"], S2, M2)
def bare(c, got):
    """got holds challenges, each with a response less its noise. True if each gives c s1 up to 3, and least squares on all of them give s1."""
    v = [centred(z % q) for _, z in got]; v = [x - np.rint(np.rint(x / STEP) * STEP) for x in v]; C = [np.fft.fft(ch * TW) for ch, _ in got]
    s = np.fft.ifft(sum(x.conj() * np.fft.fft(y.reshape(-1, 256) * TW) for x, y in zip(C, v)) / sum(abs(x)**2 for x in C)) * TW.conj()
    return all(abs(x - times(ch, c.key.s1)).max() <= 3 for x, (ch, _) in zip(v, got)) and is_s1(c, np.rint(s.real).astype(np.int64).ravel())
def quiet(net): c = liar(net, noise=1e-5); return bare(c, [(c.att[al]["c"], z) for al, z in (sign(c, msg=m) for m in (b"m", b"n"))])
def outside(net, form="fast", **par):
    c = liar(net, **par)
    for _ in range(4):
        al = till(c, want=False)
        if released(c, al, c.fast(al) if form == "fast" else c.slow(al)): return True
def opened_key(net): c = liar(net, start=False); c.given(c.p); c.su = c.setup(c.p); x = c.keygen(at=(2, 3, 4)); return is_s1(c, join(c, ("k", c.kid, "s1", 0), {1: must(c.H[1].open_key(name=x["name"]))}))
def refused(c, S=(1, 2, 3)):
    c.coin = 0
    while True:
        al = till(c, S)
        if At(c.net, c.net.eng.setups[c.su], None)(verdict(c.att[al])).any(): return al
def no_keeper(net, par={}, **more):
    c = liar(net, bad=(1,), **par); al = refused(c); c.fast(al, **more); a = c.att[al]
    return released(c, al, sum(m[1] for m in a["fast"].values()) - Fq.rand(1280, True, "lock", a["d"][-1], 1, [point(c, own(x, ("release", a["d"][-1], 1, n), k, (1,)), 1) for n, (x, k) in enumerate(SIZES)]))
def hostile_setup(net, at):
    c = liar(net, start=at == "batch")
    if at == "key": c.given(c.p); dealt_setup(c, c.p, admit=False); x = c.keygen(); return is_s1(c, net.eng.at(c.su)(draw("q", ("key", x["name"], "s1", 0), 1280, True)) + x["e"]["s1", 0])      # the dealer holds all seeds
    old, stock = c.su, c.nonces(c.all, 1); dealt_setup(c, c.p, admit=False); a = atts(c, plan=[(stock[0], None, None)])[0]; W = top(c, a)
    xi = net.eng.at(c.su)(c.att[a]["xi"]); c.told(a, W); x = c.stage(a, 0)[0]
    return known(c, xi, a, x)
def spoiled_key(net): c = liar(net, start=False); c.given(c.p); c.su = c.setup(c.p); return "key" in c.keygen(True) and c.kid in c.H[1].keys
def deals(net, how):      # the caller of holder 1 has named two dealers in the last three plays, and one of them is corrupt
    c = liar(net, start=False); c.given(c.p); c.su = c.setup(c.p); d, e = Dealer(net, c.p), Dealer(net, c.p, True)
    if how == "list": m = must(d.deal(setup=c.su, places=(1, 2, 3, 4, 5))); return 5 in m and same(centred(through(Fq, {j: m[j]["pts"]["s1", 0] for j in (3, 5)}, 0)), d.key.s1)
    if how == "named": return bool(c.H[1].take_deal(**e.deal(setup=c.su)[1]))
    m = d.deal(setup=c.su); c.H[1].dealers |= {(c.p.hash, d.vk), (c.p.hash, e.vk)}; false = m[3] | dict(link=e.vk) | ({"dealer": d.vk} if how == "link" else {"kid": d.kid})
    if how == "after": must(c.H[1].take_deal(**m[1])); c.H[1].take_deal(**false); return same(c.H[1].keys[d.kid]["pts"], m[3]["pts"])
    must(c.H[1].take_deal(**false)); return c.H[1].take_deal(**m[1]) is None
def published(net, how):
    c = liar(net, start=False); c.given(c.p); c.su = c.setup(c.p)
    if how == "origin": c.dealt(Dealer(net, c.p, True)); return publish(c, reports(c), ("generated", "joint"))
    if how == "names": c.keygen(); return publish(c, reports(c), ("generated", "joint"), rho=KEYS[2].rho, t1=power2round(KEYS[2].t)[0])
    if how == "setup": c.keygen(); return publish(c, reports(c), ("generated", "joint"), setup=b"another")
    if how == "profile": weak = c.profile(N=4, f=1, T=3, idx=2); c.given(weak); true, c.p = c.p, weak; c.keygen(); return publish(c, reports(c), ("generated", "joint"), p=true)
    s = liar(net, bad=(1, 2, 3, 4)); return publish(s, reports(s), ("generated", "joint"), p=c.p, prof=s.p.hash)

# ---- Table B
def replay(net, fresh=False):
    c = liar(net); b = c.request("att", c.all, (1, 2, 3), [(c.nonces(c.all, 1)[0], None, None)]); out = []
    for msg in (b"m", b"n"):
        c.book(c.lock(c.rounds(c.join(b)))); a = b["als"][0]; x = opened(c, a, msg); out.append((x - shift(c, a, 0, 768), c.att[a]["c"]))
        for h in c.H.values(): h.close(al=a); fresh and h.salt(kid=c.kid)
    return is_s2(c, out[0][0] - out[1][0], out[1][1] - out[0][1])
def false_u(c, al):
    """True if the nonce of this attempt holds another u than the signing key gives."""
    x = c.stock[c.att[al]["items"][0]]; r = c.net.eng.at(c.su)(draw("R", ("umask", x["rid"], x["i"]), 256))[:, 0]
    return not same((star(c.net.eng.true[x["rid"], x["i"]], c.key.s1) - r) % R17, x["eu"])
def other_kid(net, what):
    c = liar(net); one = c.kid; stock = c.nonces(c.all, 6); c.keygen()
    if what == "salt": salts = tuple(c.H[j].salt(kid=one) for j in c.all); c.batch("kit", c.all, salts=salts); return False
    for n in stock: c.stock[n]["kid"] = c.kid
    if what == "kit": c.kid, two = one, c.kid; k = c.kit(c.all); c.kid = two; c.stock = {k: c.stock[k] | dict(kid=two)}; till(c); return False
    al, z = sign(c); return false_u(c, al)
def wrong_u(net, how):
    c = liar(net); one = c.kid; c.keygen(); b = c.batch("non", c.all, count=8)
    if how == "kid": c.end_run(b, c.all, *c.start_run(b, c.all, kid=one))
    else: name, eu = c.start_run(b, c.all); c.end_run(b, c.all, name, tuple((v + 5) % R17 for v in eu), False)
    al, z = sign(c); return false_u(c, al)
def lone(net, M, S=()): c = liar(net); c.batch("att" if S else "kit", M, S, [(c.nonces(c.all, 1)[0], None, None)] if S else ()); return False
def odd_S(net, S, M, again_at):
    """Holder 1 alone opens the first block beside the cheater, and the item goes on among the others."""
    c = liar(net); first = atts(c)[0]; b = c.request("att", M, S, [(c.nonces(c.all, 1)[0], c.att[first]["items"][1], None)]); tk = b"x"
    def forge(b): b["notes"] |= {l: dict(root=b"", voids=(False,), tokens=(H("token", b["rid"], 0, l, tk),)) for l in set(S) - set(M)}
    a = c.book(c.lock(c.rounds(c.join(b), forge)))["als"][0]; top(c, a, S=(1, 3)); c.att[a]["tokens"] |= {l: tk for l in set(S) - set(M)}; W, c1 = made_up(c, a, 1); c.H[3].take_top(al=a, W=W, tokens={})
    hi = c.p.blocks(S, 0)[0][1][1]; x = (must(c.H[1].stage(al=a))[0, 0] + c.H[3].stage(al=a)[0, 0]) % q; return again(c, a, x[:256], c1, again_at, again_at)
def item_twice(net):
    c = liar(net); first = atts(c)[0]; n = c.nonces(c.all, 2); it = c.att[first]["items"][1]; a, b = atts(c, plan=[(n[0], it, None), (n[1], it, None)]); x = opened(c, b)
    return known(c, audited(c, a), b, x)
def audited(c, al, i=0):
    """The values of the stage items, from the messages of (A2)."""
    cl, a = c.opening(al, i), c.att[al]; tot = sum(mat_vec(c.A, y, ZETAS) + yp for y, yp in (noise(c.p, *al, j, v["kappa"], v["a"]) for j, v in cl.items()))
    return (16 * (tot + G2 - sum(a["b"]["got"][j]["cells"][al[1]] * OM + v["low"] for j, v in cl.items())) + sum(number(v["u"]) for v in cl.values() if v["u"] is not None)) % q
def spent(net, how):
    c = liar(net); a = atts(c)[0]; x = opened(c, a); more = {}
    if how in ("restart", "rebuild"): [c.H[j].restart() for j in (1, 2)]; more = dict(desc=c.stock)
    if how == "close": [c.H[j].close(al=a) for j in (1, 2)]
    b = c.request("att", c.all, (1, 2, 3), [(c.nonces(c.all, 1)[0], c.att[a]["items"][1], None)]); b = c.book(c.lock(c.rounds(c.join(b, **more))))["als"][0]
    return twice(c, a, x, c.att[a]["c"], b, opened(c, b, b"n"))
def places(net): c = liar(net); a = atts(c)[0]; b = atts(c, plan=[(c.nonces(c.all, 1)[0], None, c.att[a]["items"][1])])[0]; opened(c, b); return False
def both(net):      # the earlier attempt goes on after its item was carried
    c = liar(net); a = atts(c)[0]; b = atts(c, plan=[(c.nonces(c.all, 1)[0], c.att[a]["items"][1], None)])[0]; y = opened(c, b, b"n"); return twice(c, a, opened(c, a), c.att[a]["c"], b, y)
def left_out(net):      # holder 1 joins a batch that leaves holder 2 out, and still shows its token on the earlier attempt
    c = liar(net); a = atts(c)[0]; b = c.join(c.request("att", (1, 3, 4), (1, 3, 4), [(c.nonces(c.all, 1)[0], c.att[a]["items"][1], None)]))
    top(c, a); W, c1 = made_up(c, a, 2); c.H[3].take_top(al=a, W=W, tokens={}); x = (must(c.H[2].stage(al=a))[0, 1] + c.H[3].stage(al=a)[0, 1]) % q
    b = c.book(c.lock(c.rounds(b)))["als"][0]; return twice(c, a, x, c1, b, opened(c, b, b"n")[256:512], 256)
def claim_xi(c, b, j=1, **more): return join(c, ("cat",) + tuple(c.stock[x]["xi"] if x else draw("q", ("xi", b["rid"], 0, i), 768) for i, x in enumerate(b["req"]["plan"][0][1:])), {j: must(c.H[j].dead(rid=b["rid"], what=("xi", 0), **more))})
def unlocked(net):
    c = liar(net); first = atts(c)[0]; n = c.nonces(c.all, 2); it = c.att[first]["items"][1]; one = c.join(c.request("att", c.all, (1, 2, 3), [(n[0], it, None)])); two = c.join(c.request("att", c.all, (1, 2, 3), [(n[1], it, None)]))
    a = c.book(c.lock(c.rounds(one)))["als"][0]; must(c.H[1].open(rid=two["rid"])); return known(c, claim_xi(c, two), a, opened(c, a))
def reopen(net, show, tokens=None, close=False):
    c = liar(net); a = atts(c)[0]; top(c, a, S=show); W, c1 = made_up(c, a, 2, tokens(c.att[a]["tokens"]) if tokens else None); c.H[3].take_top(al=a, W=W, tokens={})
    if close: c.H[1].close(al=a)
    b = c.join(c.request("att", (1, 3, 4), (1, 3, 4), [(c.nonces(c.all, 1)[0], c.att[a]["items"][1], None)])); saved = c.H[3].items[c.att[a]["items"][1]]
    c.H[3].att[a] = c.H[3].att.get(a); x = (must(c.H[2].stage(al=a))[0, 1] + c.H[3].stage(al=a)[0, 1]) % q; b = c.book(c.lock(c.rounds(b)))["als"][0]; return twice(c, a, x, c1, b, opened(c, b, b"n")[256:512], 256)
def helper_opens(net, when, fail=False):
    """Holder 1 prepares as a helper and opens the batch, and the others sign on it."""
    c = liar(net); S = (2, 3, 4); first = atts(c, S)[0]; plan = [(c.nonces(c.all, 1)[0], None if when != "join" else c.att[first]["items"][1], None)]; b = c.request("att", c.all, S, plan); rid = b["rid"]
    if when == "join": must(c.H[1].join(req=b["req"])); fail and must(c.H[1].fail(rid=rid)); must(c.H[1].open(rid=rid)); return known(c, claim_xi(c, b), first, opened(c, first))
    s1 = b"forged"
    def forge(b): b["notes"][1] = dict(lock=H("lock", rid, 1, s1))
    c.rounds(c.join(b), forge if when == "note" else None)
    if when in ("after", "live"): c.book(c.lock(b), S if fail else None); fail and must(c.H[1].fail(rid=rid)); when == "live" or must(c.H[1].open(rid=rid)); xi = claim_xi(c, b)
    else:
        root = H("root", ("last", rid), b["g"], tuple(b["h"][l] for l in c.all)); got = c.ask(c.all, "reveal", lambda j: dict(name=("last", rid), root=root)); must(c.H[1].open(rid=rid)); xi = claim_xi(c, b)
        b["locks"] = c.ask(c.all if when == "list" else S, "take", lambda j: dict(name=("last", rid), entries=got)) | ({1: s1} if when != "list" else {}); c.book(b, S)
    a = b["als"][0]; return known(c, xi, a, opened(c, a))
def foreign(net):
    c = liar(net); a = atts(c)[0]; b = c.join(c.request("kit", c.all)); must(c.H[1].open(rid=b["rid"])); e = c.att[a]["xi"]; return known(c, join(c, e, {1: must(c.H[1].dead(rid=b["rid"], what=("src",), other=e))[:1536]}) if len(must(c.H[1].dead(rid=b["rid"], what=("src",), other=e))) > 4 else must(None), a, opened(c, a))
def dead_claims(net, what):
    c = liar(net); stock = c.nonces(c.all, 1); b = c.rounds(c.join(c.request("att", c.all, (1, 2, 3), [(stock[0], None, None)]))); rid = b["rid"]; c.ask(c.all, "open", lambda j: dict(rid=rid)); ask = lambda *w: must(c.H[1].dead(rid=rid, what=w))
    if what == "x":
        x = c.stock[stock[0]]; v = join(c, x["x"], {1: ask("x", 0)}, x["slot"])[:, 0]; shown = same((v + 31) % R17 - 31, net.eng.true[x["rid"], 0]); c.free = lambda k, M, s=None, f=c.free: [n for n in f(k, M, s) if k != "non" or n in stock] * 3
        for _ in range(12):
            al = atts(c, plan=[(stock[0], None, None)])[0]
            if c.told(al, top(c, al)) and c.reply(al, 0, *c.stage(al, 0)) and c.reply(al, 1, *c.stage(al, 1, c.kit(c.all))):
                if release(c, al) is None: break
                return shown
        raise Unlucky
    read = lambda f, *w: join(c, value(f(rid, 0, *w[1:])), {2: must(c.H[2].dead(rid=rid, what=(w[0], 0, *w[1:])))})      # a point of holder 2 beside that of the cheater
    kap, u, keys = read(kappa, "noise", 1), number(read(dither, "dither", 1)), {2: read(termkey, "termkey", 1, 2), 3: point(c, termkey(rid, 0, 1, 3))}
    pad = sum(stream(k, "q", 1536, ("term", rid, 0), 1, l, 0) for l, k in keys.items())
    Ay = ask("d", 0) - noise(c.p, rid, 0, 1, kap, np.zeros(1280, np.int64))[1] - u * inv16 - G2 + lag(Fq, 0, 1, (1, 2, 3)) * ask("xi", 0) % q * inv16 - pad
    return same(Ay % q, mat_vec(c.A, c.H[1].bat[rid]["enter"][0]["y"], ZETAS))
def freed(net, how):
    """A nonce is carried on under an open attempt, is audited in a later batch, and the open attempt releases. Or the attempt releases first, and a first fail of its own batch, or a second fail or an Open of an old batch, frees the nonce."""
    c = liar(net); S = (1, 2, 3); n = c.nonces(c.all, 1)[0]; old = c.join(c.request("att", c.all, S, [(n, None, None)])); c.ask(c.all, "fail", lambda j: dict(rid=old["rid"]))
    for _ in range(14):
        a = atts(c, plan=[(n, None, None)])[0]
        if c.told(a, top(c, a)) and c.reply(a, 0, *c.stage(a, 0)) and c.reply(a, 1, *c.stage(a, 1, c.kit(S))): break
    else: raise Unlucky
    if how != "carry":
        z = release(c, a)
        if z is None: raise Unlucky
        c.ask(c.all, "open" if how == "open" else "fail", lambda j: dict(rid=a[0] if how == "ready" else old["rid"]))
    b = atts(c, plan=[(n, None, None)])[0]; cl = c.opening(b, 0); x = c.stock[n]
    return same(sum(v["a"] for v in cl.values()) % R17, K * net.eng.true[x["rid"], x["i"]] % R17) and (how != "carry" or release(c, a) is not None)
def late_preimage(net):
    c = liar(net); b = c.lock(c.rounds(c.join(c.request("att", c.all, (1, 2, 3), [(c.nonces(c.all, 1)[0], None, None)])))); c.H[1].fail(rid=b["rid"]); c.book(b); opened(c, b["als"][0]); return True
def early_round(net): c = liar(net); b = c.request("kit", c.all); must(c.H[1].join(req=b["req"])); must(c.H[1].first(rid=b["rid"])); return False
def dead_nonce(net):
    c = liar(net); b = c.rounds(c.join(c.request("non", c.all, count=8))); rid = b["rid"]; c.ask(c.all, "open", lambda j: dict(rid=rid)); stock = c.end_run(b, c.all, *c.start_run(b, c.all))
    al, z = sign(c); n = c.att[al]["items"][0]; x = c.stock[n]
    return n in stock and same((join(c, x["x"], {1: must(c.H[1].dead(rid=rid, what=("made", x["i"])))}, x["slot"])[:, 0] + 31) % R17 - 31, net.eng.true[rid, x["i"]])
def top_term(c, b, pts):
    """Points of the form of e_u at holders 1, 2 and 3. True if its top coefficient is that of x times s1."""
    line = lambda v: RR.mul(RR.sub(v(1), v(3)), RR.inv(RR.sub(RR.pt(1), RR.pt(3)))); x = new_item(c.p, b["req"], b["rid"], b["g"], b["outs"], 0)["x"]; out = RR.zero(256)
    for j in (1, 2, 3):
        w = RR.pt(1)
        for l in {1, 2, 3} - {j}: w = RR.mul(w, RR.inv(RR.sub(RR.pt(j), RR.pt(l))))
        out = RR.add(out, RR.mul(w, pts[j]))
    return same(out, star17(line(lambda j: point(c, x, j)), line(lambda j: c.H[j].keys[c.kid]["pts"]["s1r", 0])))
def short_run(net, how):
    c = liar(net); b = c.batch("non", c.all, count=1); pts = {}
    if how == "twice": c.start_run(b, (1, 2, 3)); c.start_run(b, c.all); return False
    if how in ("split", "order"): [must(c.H[j].run(rid=b["rid"], O=O)) for j, O in (((1, (1, 2, 3)), (2, c.all), (4, c.all)) if how == "split" else ((1, (3, 2, 1)),))]; return False
    for j in (1, 2):
        O = (j, 3); m = must(c.H[j].run(rid=b["rid"], O=O))[0]; w = At(net, c.H[3].at(c.kid).seeds, j, j)(("w", "R", ("word", run_name(net, c.kid, c.su, O, b["g"]), 0), 256, O)); pts[j] = RR.mul(RR.sub(m, w), RR.inv(lag(RR, 0, j, O)))
    c.H[3].run(rid=b["rid"], O=c.all); pts[3] = next(iter(c.H[3].runs.values()))["form"][0]; return top_term(c, b, pts)

P_ = play
TABLE_A = [
    ("distinct keys", "no ML-KEM key at two places: the key", [P_(kem_twice)]), ("distinct links", "no key of a link at two places: a key that a holder lacks is published", [P_(lacking, "link")]),
    ("own claim key", "the own key for claims: sums of s1", [P_(false_claims, "own")]), ("claims from outside", "keys for claims from outside beside a dealer: the same", [P_(false_claims, "dealt")]),
    ("claims in the name of the setup, claims from outside", "and these keys in the name of the set-up: the same", [P_(false_claims, "name")]), ("claims of the setup, claims from outside", "and a key on the keys of its set-up: the same", [P_(false_claims, "setup")]),
    ("fit N", "N = 3f + 1: s2", [P_(small, 5, 3, (1, 2, 3), (3, 4, 5), (3, 4, 5))]), ("fit T", "T = 2f + 1: s2", [P_(small, 4, 2, (1, 3), (2, 3), (2, 3, 4))]), ("fit noise", "the widths of the noise: c s1 up to 3 from one release, and s1 from two", [P_(quiet)]),
    ("fit window", "the window of the profile: outside", [P_(outside, margin=0)]), ("fit keepers", "f + 1 keepers: refused", [P_(no_keeper, dict(spare=0))]), ("admitted", "an admitted set-up: the key", [P_(hostile_setup, "key")]),
    ("key pass", "the own pass: a shown key is stored", [P_(spoiled_key)]), ("no Open of a key", "no Open in key generation: the key", [P_(opened_key)]), ("list of a dealer", "the list of a dealer: the key", [P_(deals, "list")]), ("named dealer", "a named dealer: a key of the adversary is stored", [P_(deals, "named")]),
    ("dealer from the link", "the key of the dealer from the link: a holder is shut out", [P_(deals, "link")]), ("form kid", "a formed kid: the same", [P_(deals, "kid")]), ("form kid, stored kid", "and a stored one stays: false points replace true ones", [P_(deals, "after")]),
    ("all reports", "reports of all holders: a key that a holder lacks is published", [P_(lacking, "all")]), ("report origin", "the origin: a key of a corrupt dealer", [P_(published, "origin")]), ("report names", "tr is formed: another key", [P_(published, "names")]),
    ("report profile", "the profile in reports: a key on another profile", [P_(published, "profile")]), ("report setup", "the set-up in reports: another name is published", [P_(published, "setup")]), ("own record", "the own record: a key of strangers", [P_(published, "record")])]
TABLE_B = [
    ("own salt", "the own salt: s2", [P_(replay, True)]), ("forget salt", "it is forgotten: s2", [P_(replay)]), ("batch setup", "the set-up of the key: s2", [P_(hostile_setup, "batch")]),
    ("size of S", "S has T members: s2", [P_(odd_S, (1, 3), (1, 2, 3, 4), (2, 3, 4))]), ("distinct S", "distinct: s2", [P_(odd_S, (1, 3, 3), (1, 2, 3, 4), (2, 3, 4))]), ("S prepares", "among the preparers: s2", [P_(odd_S, (1, 3, 4), (1, 2, 3), (2, 3, 4))]),
    ("item once, audit stages", "an item stands once, and an audit tests its binding: s2", [P_(item_twice)]), ("item held", "an item is held: s2", [P_(spent, "rebuild")]), ("item kid", "under this kid: a release on the test of another key", [P_(other_kid, "nonce")]),
    ("item free", "free or bound: s2", [P_(spent, "carry")]), ("close at Join", "the close at Join: s2", [P_(left_out)]), ("close at Join, stage bound", "and a bound stage item, among all holders: s2", [P_(both)]), ("lock", "the lock on items: s2", [P_(unlocked)]),
    ("rule on S", "the rule on S: s2", [P_(reopen, (1, 2, 3))]), ("mark outlasts a close", "the mark outlasts a close: s2", [P_(reopen, (1, 2, 3), None, True)]), ("own notes", "own notes stand: s2", [P_(helper_opens, "note")]),
    ("preimages", "the preimages: s2", [P_(helper_opens, "none")]), ("no list after Open, Open erases the lock", "no list after Open, and Open erases s_j: s2", [P_(helper_opens, "list")]), ("open after Join", "Open after Join: s2", [P_(helper_opens, "join"), P_(helper_opens, "join", True)]),
    ("open before lock", "Open before the lock: s2", [P_(helper_opens, "after"), P_(helper_opens, "after", True)]), ("claim after Open", "claims after Open: s2", [P_(helper_opens, "live")]), ("own view", "claims on the own view: s2", [P_(foreign)]),
    ("no claim on a nonce", "no claim on a nonce: a release on a known nonce", [P_(dead_claims, "x")]), ("no claim on streams, no claim on terms", "none on streams and terms: A y of an honest signer", [P_(dead_claims, "both")]),
    ("fail on locked items", "fail acts on locked items only: a release on a nonce that is then opened", [P_(freed, "ready")]), ("close at Join, nonce bound", "the close at Join and a bound nonce: a release on a known nonce", [P_(freed, "carry")]),
    ("run when ready", "the run after ready: the same", [P_(dead_nonce)]), ("key of the run", "the key of the batch: a release on the test of another key", [P_(wrong_u, "kid")]), ("nonce from the pass", "a nonce from the pass: a release on a false u", [P_(wrong_u, "false")]),
    ("size of the run", "2f + 1 in the run: 256 products of x and s1", [P_(short_run, "short")]), ("drop at restart", "a restart drops items: s2", [P_(spent, "restart")]), ("close frees bound items", "a close frees bound items only: s2", [P_(spent, "close")]),
    ("mark on a stage", "the mark on a stage item: s2", [P_(spent, "carry")])]
IDLE_AB = [
    ("distinct claims", "distinct keys for claims", [P_(false_claims, "twice")]), ("claims in the name of the setup", "these keys in the name alone", [P_(false_claims, "name")]), ("claims of the setup", "the keys of the set-up alone", [P_(false_claims, "setup")]),
    ("stored kid", "the stored kid alone", [P_(deals, "after")]), ("request kid", "the kid of the salt", [P_(other_kid, "salt")]), ("preparers", "distinct preparers in the list", [P_(lone, (1, 3, 3)), P_(lone, (3, 2, 1))]),
    ("count of preparers", "2f + 1 preparers (gates are ideal)", [P_(lone, (1, 3))]), ("item once", "an item once alone", [P_(item_twice)]), ("audit stages", "bound stage items at an audit alone", [P_(item_twice)]), ("item places", "the places of a stage item", [P_(places)]),
    ("stage bound", "a bound stage item alone", [P_(both)]), ("nonce bound", "a bound nonce alone", [P_(freed, "carry")]),
    ("no list after Open", "no list after Open alone", [P_(helper_opens, "list")]), ("Open erases the lock", "the erasure of s_j alone", [P_(helper_opens, "list")]),
    ("fail once", "fail once", [P_(freed, "fail"), P_(freed, "open")]), ("failed batch", "no preimage after fail", [P_(late_preimage)]), ("after Join", "round 1 after Join", [P_(early_round)]),
    ("no claim on streams", "claims on streams alone", [P_(dead_claims, "both")]), ("no claim on terms", "claims on terms alone", [P_(dead_claims, "both")]), ("run once", "one run for u (folds are ideal)", [P_(short_run, "twice")]),
    ("O in the name of the run", "O in the name of the run", [P_(short_run, "split")]), ("set of the run", "the order of O", [P_(short_run, "order")]), ("kit kid", "the kid of a kit", [P_(other_kid, "kit")])]
