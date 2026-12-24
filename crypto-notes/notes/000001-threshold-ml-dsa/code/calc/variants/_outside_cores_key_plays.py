"""Plays on Tables A and E and the first row of Table F, for outside_cores_inputs.py. A play reads messages and the state of corrupt parties, and the ideal part only to judge."""
from _outside_cores_parties import *

valid = lambda w: any(not x.corrupt and w.kid in x.keys for x in w.J.values())
is_key = lambda w, v: same(v % Q, w.key.s1 % Q)
at_zero = lambda pts, at=0: sum(l * pts[i] % Q for l, i in zip(weights("q", tuple(pts), at), pts)) % Q
share = lambda x, kid, vec="s1", l=0: held_or_stop(x.keys, kid)["pts"][vec, l]
shares = lambda w, who: at_zero({j: share(x, w.kid) for j, x in who.items()})
over = lambda a, c: intt(ntt(a % Q) * inverse(ntt(c % Q)) % Q)
MID = np.full((5, 256), Q // 2), np.full((6, 256), Q // 2)      # told values that pass Test
def held_or_stop(d, k):
    if k not in d: raise Stop
    return d[k]
def play(move, *a, **k):
    def run(net):
        try: return move(net, *a, **k)
        except Stop: return False
    return run
def ready(net, **k): w = World(net, start=False, **k); w.run = w.pairs(); w.su = w.setup(); return w
def finish(w, **k): w.keygen(**k); w.records(); return w
def alone(k, msg, rng):
    """FIPS 204's loop, by a party that knows the whole key."""
    while True:
        y = rng.integers(1 - G1, G1 + 1, (5, 256)); w1 = high_bits(k.mul(y % Q)); ct = challenge(mu_of(k.rho, k.t, formatted(b"", msg)), w1); c = sample_in_ball(ct); z = y + centre(mul(c, k.s1 % Q))
        hint = high_bits((k.mul(z % Q) - mul(c, k.t1 << D)) % Q) != w1
        if k.stock(y % Q, w1, c, z, hint) and np.abs(centre(mul(c, k.t0 % Q))).max() < G2: return sig_encode(ct, z, hint)
def trial_sigs(w, x, by=None, key=None):
    """The callers approve each trial message at the holders of its set. The list by signs them all if it is given, or else a party that knows the key, or else each set."""
    m = {S: trial(w.net, w.kid, S) for S in x.p.trials()}; [w.approve(v, S) for S, v in m.items()]
    return {S: alone(key, v, w.net.rng) if key else w.sign(v, by or S) for S, v in m.items()}
def publish(w, p=None, origin=("joint", "joint"), by=None, key=None, **k):
    """Both rows of publish: the reports, and then the trial signatures."""
    x = Publisher(w.net, p or w.p, origin); return x.publish(**dict(kid=w.kid, rho=w.key.rho, t=w.key.t, reports=w.reports()) | k) and x.trials(sigs=trial_sigs(w, x, by, key))
def new(net, C, role, who, bad): return {i: C(net, (role, i), i in bad) for i in who}
def clone(w, C, me, run, keys):
    """The adversary plays a place whose pair keys it has read."""
    x = C(w.net, "clone", True); x.profs[w.p.hash] = (w.p, me); x.runs[run] = dict(lists=w.p.lists, keys=keys, me=me, origin="joint"); return x
def of(kept, w, me): return {v: held_or_stop(kept, (min(me, v), max(me, v))) for v in w.all if v != me}
def shadow(w, keys):
    """The share of holder 1 from its pair keys and the recorded rows, beside the two cheaters."""
    x = clone(w, Holder, ("j", 1), w.run, keys); x.key_join(req=w.req); old, w.J[1] = w.J[1], x; w.records(who=[1]); w.J[1] = old
    return valid(w) and is_key(w, shares(w, {1: x, 3: w.J[3], 4: w.J[4]}))
def tries(w, n=60, msg=b"x", **k):
    """Attempts on new items up to step 3."""
    for _ in range(n): w.approve(msg); al = w.attempt(); w.att[al]["M"] = formatted(b"", msg); w.begin(al, msg, **k); yield (al, *w.three(al))
def opens(w, al, ps, pl, true=None): return w.response(al, ps if true is None else true, w.unlock(al, ps, pl)) is not None
def field_inverse(k):
    r, e = np.eye(11, dtype=np.int64)[[0] * 256], Q ** 11 - 2
    while e: r, k, e = slotwise(r, k) if e & 1 else r, slotwise(k, k), e >> 1
    return r


def twin(net, how):
    A, J = new(net, Helper, "a", (1, 2, 3), {1}), new(net, Holder, "j", (1, 2, 3, 4), {3, 4}); x = A[1] if how == "helpers" else J[3]; keys = ((x.dk, x.ek), net.pair("sig"))
    if how == "holders": J[2] = Holder(net, ("j", 2), True, keys)
    else: A[2] = Helper(net, ("a", 2), True, keys)
    w = World(net, helpers=A, holders=J); return valid(w) and is_key(w, shares(w, {j: J[j] for j in (2, 3, 4)} if how == "holders" else {a: A[a] for a in (1, 2)}))
def twin_link(net):
    J = new(net, Holder, "j", (1, 2, 3, 4), {3, 4}); J[2] = Holder(net, ("j", 2), False, (net.pair("kem"), (J[3].sk, J[3].vk))); w = ready(net, holders=J); w.keygen(); w.records(who=[1, 3, 4])
    y = w.J[1].report(kid=w.kid)[0]; return publish(w, by=(1, 3, 4), reports=w.reports() | {("j", 2): (y, net.sign(J[3].sk, "report", *y))}) and w.kid not in J[2].keys
def short_panel(net, **par):
    """The lock of a cheater i, less all that the adversary knows, is (K_i - K) times c times the key, for a known K."""
    w = World(net, **par); al, ps, pl = next(tries(w)); B, i, C = w.att[al], w.S[-1], [a for a, x in w.A.items() if x.corrupt]; g, _, _, d = w.locks(al, *MID)
    r, Pi = w.J[i].keys[w.kid], w.p.pan(al[0]); K = {0: r["pts"]["K", i]} | {a: share(w.A[a], w.kid, "K", i) for a in C}
    v = {a: packed(w.A[a].mem[B["items"][0]]["pt"], (w.A[a].mem[B["items"][1]]["pt"] + 16 * B["D"]) % Q) for a in C}; told = lambda x, y: packed(x, (y + 16 * mul(B["c"], w.key.t)) % Q)
    E, Kt = g[i] - lock_seeds(net, r["own"], d)[0] + inner(K[0], told(*MID)), 0
    for L, a in zip(weights("q", Pi), Pi):
        ws, Ka = weights("q", tuple(K), a), at_zero(K, a); Kt = (Kt + L * ws[0] % Q * Ka) % Q; E = E - L * inner(Ka, sum(x * v[b] % Q for x, b in zip(ws[1:], C)) % Q)
    want = ntt(B["c"]) @ slotwise((K[0] - Kt) % Q, packed(8 * w.key.s1, 16 * w.key.mul(w.key.s1))) % Q
    return valid(w) and want.any() and same((E - inner(Kt, told(ps, pl))) % Q, want)
def no_list(net): w = World(net, T=5, bad=False); return publish(w) and w.J[1].vouch(req=w.ask([[None, None]], (1, 2, 3, 4))) is None
def short_R(net):
    w = ready(net, extra=0)
    while w.p.makers(H("name", req := w.key_request())) == (1,): pass
    finish(w, req=req); a = w.p.makers(w.rid)[0]
    for al, ps, _ in tries(w):
        if w.att[al]["R"] == (1,): return is_key(w, at_zero({1: share(w.A[1], w.kid), a: over(ps - w.A[1].mem[w.att[al]["items"][0]]["pt"], 8 * w.att[al]["c"])}))
def uncovered(net):
    w = World(net, cut=((0, 1, 2),)); w.approve(b"x"); al = w.attempt(); c = w.begin(al, b"x"); w.subkeys(al); return same(over(16 * w.att[al]["D"][3:] - w.low(al, (3, 4, 5)), 16 * c), w.key.s2[3:] % Q)
def false_top(net, **par):
    w = World(net, **par); move = np.zeros((6, 256), np.int64); move[5] = 1
    return any(all(w.good(al, ps, pl)) and opens(w, al, ps, pl) for al, ps, pl in tries(w, move=move))
def no_masks(net):
    """One nonce in five attempts, on five messages. Differences of low parts give s2 by least squares."""
    w = World(net, W=1, I=1, W2=1); got, n, tw = [], (), np.exp(1j * np.pi * np.arange(256) / 256); ft = lambda v: np.fft.fft(v * tw)
    for i in range(5): w.approve(b"%d" % i); al = w.attempt(*n); n = w.att[al]["items"][:1]; got.append((w.begin(al, b"%d" % i), w.low(al)))
    eq = [(ft(centre(c % Q) - centre(got[0][0] % Q)), ft(centre((got[0][1] - y) % Q) / 16)) for c, y in got[1:]]
    return same(np.rint((np.fft.ifft(sum(a.conj() * y for a, y in eq) / sum(abs(a) ** 2 for a, _ in eq)) / tw).real), w.key.s2)
def no_margin(net): w = World(net, margin=0); return any(all(w.good(al, ps, pl)) and not all(w.good(al, ps, pl, m=BETA)) and opens(w, al, ps, pl) for al, ps, pl in tries(w))
def false_list(net, **keys):
    """The callers hand all parties a profile whose lists hold these keys at these places."""
    w = World(net, start=False, take=False); L = w.p.all | {(v[0], int(v[1])): k(w.all[v[0], int(v[1])]) for v, k in keys.items()}
    w.p = Prof(helpers=tuple(L["a", a] for a in w.A), holders=tuple(L["j", j] for j in w.J), **SMALL); net.profs[w.p.hash] = w.p; [y.take_list(w.p, me) for me, y in w.all.items()]; return w
def other_kem(net):
    """Strangers hold the ML-KEM keys at all honest places. The adversary forms the pair keys at both ends, sends all echoes and MACs on the key, and reads s1 from the rows of step 3."""
    z = {v: Holder(net, ("stranger", v), True) for v in ("a2", "a3", "j1", "j2")}; w = false_list(net, **{v: lambda y, x=x: (x.ek, y.vk) for v, x in z.items()})
    good, dk = [v for v, x in w.all.items() if not x.corrupt], {v: z.get("%s%d" % v, x).dk for v, x in w.all.items()}
    salts = {v: must(x.run_salt(prof=w.p.hash)) for v, x in w.all.items()}; cts = {v: must(w.all[v].run_name(salts=salts)) for v in good}; run, K = H("run", w.p.lists, salts), {}
    for u in good:      # K[u] holds the keys of u, from what it sent to the keys of the list and from ciphertexts of the adversary under its true key
        own = {v: net.encaps(w.all[u].ek, net.rng.bytes(32)) for v in w.all if v != u}; must(w.all[u].run_keys(cts={v: c for v, (c, _) in own.items()}))
        K[u] = {v: H("pair", run, sorted((u, v)), *[x for _, x in sorted([(u, net.decaps(dk[v], cts[u][v])), (v, ss)])]) for v, (_, ss) in own.items()}
        must(w.all[u].run_store(macs={v: mac(k, "echo", run, v, u) for v, k in K[u].items()}))
    for u in [u for u in w.all if u not in good]: K[u] = {v: K[v][u] if v in good else H(sorted((u, v))) for v in w.all if v != u}; w.all[u].runs[run] = dict(lists=w.p.lists, keys=K[u], me=u, origin="joint")
    w.run = w.admit(run); w.su = w.setup(); w.keygen(); st = lambda a, i, how: raw("q", (5, 256), "F", K["a", a]["j", i], *key_label(net, w.rid, "s1", 0, how), "q", a, i)
    s1 = sum(at_zero({1: st(a, 1, "point"), 2: st(a, 2, "point"), 3: (w.got[a]["rows"][3]["s1", 0] - st(a, 3, "pad")) % Q}) for a in w.p.makers(w.rid))
    for i in w.J: w.records(who=[i], tag=plus("b", [keymac(net, K["j", i]["a", a], w.rid, w.pub["kid0"], w.pub["rho"], w.pub["t"], a, i) for a in w.A]))
    return is_key(w, s1) and publish(w, key=w.key)
def other_link(net, how):
    """A stranger holds the key of the link at the place of holder 2, or strangers hold those of helpers 2 and 3, and they sign the reports of these places."""
    x = {v: Holder(net, ("stranger", v), True) for v in (("j2",) if how == "holder" else ("a2", "a3"))}; w = false_list(net, **{v: lambda y, z=z: (y.ek, z.vk) for v, z in x.items()}); w.run = w.pairs()
    if how == "holder":
        w.su = w.setup(); w.keygen(); w.records(who=[1, 3, 4]); y = w.J[1].report(kid=w.kid)[0]
        return publish(w, by=(1, 3, 4), reports=w.reports() | {("j", 2): (y, net.sign(x["j2"].sk, "report", *y))}) and w.kid not in w.J[2].keys
    w.su = w.setup(dealt=True); finish(w); y = w.A[1].report(kid=w.kid)[0]; y = (*y[:5], "joint", *y[6:])      # the callers of the helpers admit a dealt set-up, and the publisher takes a joint one only
    return publish(w, reports=w.reports() | {("a", a): (y, net.sign(z.sk, "report", *y)) for a, z in ((1, w.A[1]), (2, x["a2"]), (3, x["a3"]))}) and "all" in w.pub
def offered(net):
    w = World(net, holders=new(net, Holder, "j", (1, 2, 3, 4), {2, 3, 4}), start=False, take=False); w.run = w.pairs(False, offer=True); w.su = w.setup(False); finish(w)
    return valid(w) and is_key(w, shares(w, {j: w.J[j] for j in (2, 3, 4)}))
def offered_lower(net):
    """The adversary offers a profile with T = 2 on the lists of an admitted run."""
    w = ready(net); p = w.profile(take=False, **SMALL | dict(T=2)); [x.run_salt(prof=p.hash, offer=v) for v, x in w.all.items()]
    finish(w, req=w.key_request(p)); return valid(w) and is_key(w, shares(w, {j: w.J[j] for j in (3, 4)}))
def two_h(net):
    """Helpers 1 and 2 of five are corrupt. The callers have set a second profile with h = 1 on the same lists, and admitted the run and a set-up with f = 1 for it."""
    w = ready(net, M=5, h=2); p = w.second(w.run); su = net.eng.setup(w.p, w.run, f=1); [must(x.take_setup(setup=su, prof=p.hash)) for x in w.A.values()]; return w, p, w.admit(su, p)
def lower_setup(net, how):
    """The callers admit the set-up with f = 1 for the profile with h = 2 too, and it serves there."""
    w, p, su = two_h(net); w.admit(su)
    if how == "key": w.su = su; finish(w); return valid(w) and "all" in w.pub
    finish(w); w.su = su; w.approve(b"x"); al = w.attempt(); c = w.begin(al, b"x"); ps, _ = w.three(al); return is_key(w, over(ps - w.log["all"][w.att[al]["items"][0]]["xi"], 8 * c))
def salt_of_other_profile(net):
    w, p, su = two_h(net); salts = [x.key_salt(prof=p.hash, setup=su) if v[0] == "a" else x.key_salt(prof=w.p.hash) for v, x in w.all.items()]
    finish(w, req=dict(prof=w.p.hash, lists=w.p.lists, setup=su, run=w.run, salts=salts)); return "all" in w.pub and publish(w)
def rerun(net, how):
    w = World(net, start=False); salts = {v: y.run_salt(prof=w.p.hash) for v, y in w.all.items()}
    for again in (0, 1) if how == "salt" else (1,):
        if again and how == "salt": [y.run_salt(prof=w.p.hash) for y in w.all.values()]
        cts = {v: must(y.run_name(salts=salts)) for v, y in w.all.items()}
        if how == "echo": cts["a", 2]["j", 1] = cts["a", 3]["j", 1]
        macs = {v: y.run_keys(cts=to(cts, v)) for v, y in w.all.items()}
        run = [must(y.run_store(macs=to(macs, v))) for v, y in w.all.items() if not again or v == ("j", 1) or how == "echo" and v == ("a", 2)][0]
    return w.J[1].runs[run]["keys"]["a", 2] != w.A[2].runs[run]["keys"]["j", 1]
def stand_in(net):
    w = World(net, start=False); me = ("j", 2); f = w.J[2] = w.all[me] = Holder(net, "stand-in", True); f.profs[w.p.hash] = (w.p, me)
    salts = {v: y.run_salt(prof=w.p.hash) for v, y in w.all.items()}; cts = {v: must(y.run_name(salts=salts, keys=w.p.all | {me: f.key})) for v, y in w.all.items()}
    macs = {v: y.run_keys(cts=to(cts, v)) for v, y in w.all.items()}; w.run = w.admit([must(y.run_store(macs=to(macs, v))) for v, y in w.all.items()][0])
    w.su = w.setup(); finish(w); return valid(w) and is_key(w, shares(w, {j: w.J[j] for j in (2, 3, 4)}))
def dealers(net, how):
    w = World(net, start=False); d, liar = Dealer(net, w.p), Dealer(net, w.p, True); m = must(d.deal(more=("j", 1))); name = H("dealt run", d.vk, m["j", 1]["salt"], w.p.lists)
    def give(m, **k):      # the cheaters follow what the honest parties have stored under the name
        if all([x.take_pairs(**m[v], **k) == name for v, x in w.all.items() if not x.corrupt]): [x.take_pairs(**m[v], **k) for v, x in w.all.items() if x.corrupt]
    if how == "first": give(liar.deal(), name=name)
    give(m)
    if how == "later": give(liar.deal(), name=name)
    w.run = w.admit(name); w.su = w.setup(); finish(w)
    return shadow(w, held_or_stop(m, "stranger")["keys"] if how == "links" else of(d.kept if how == "erase" else getattr(liar, "kept", {}), w, ("j", 1)))
def known_setup(net, how, **k):
    if how == "batch":
        w = World(net); w.su = w.setup(**k); w.approve(b"x"); al = w.attempt(); c = w.begin(al, b"x"); ps, _ = w.three(al)
        return bool(w.log["all"]) and is_key(w, over(ps - w.log["all"][w.att[al]["items"][0]]["xi"], 8 * c))
    w = World(net, start=False); w.run = w.pairs(); w.su = w.setup(**k); finish(w); return valid(w) and "all" in w.pub
def strangers(w, helpers):
    """A second committee, on lists that the callers have set too: other helpers for the same holders, or the same helpers and holder 1 beside other holders. All new parties are corrupt."""
    A, J = (new(w.net, Helper, "a", w.A, w.A), w.J) if helpers else (w.A, {1: w.J[1]} | new(w.net, Holder, "j", (2, 3, 4), (2, 3, 4)))
    B = World(w.net, helpers=A, holders=J, start=False); B.run = B.pairs(); B.su = B.setup(); return B
def as_first(w, B):
    for me, x in B.all.items():
        if x.corrupt: x.profs[w.p.hash] = (w.p, me)
    B.p = w.p; return B
def foreign_run(net, helpers):
    """A request names the true profile, and the run and set-up of the second committee."""
    w = World(net, start=False); B = as_first(w, strangers(w, helpers)); B.keygen(); B.records(who=None if not helpers else [1])
    return B.kid in w.J[1].keys and (helpers or is_key(B, shares(B, {j: B.J[j] for j in (2, 3, 4)})))
def unadmitted(net, how):
    w = ready(net); liar = Dealer(net, w.p, True); run = w.dealt(liar, admit=how == "both")
    if how != "alone": w.run = run; finish(w); return how == "helper" and shadow(w, of(liar.kept, w, ("j", 1)))
    A = {a: clone(w, Helper, ("a", a), run, of(liar.kept, w, ("a", a))) for a in w.A}; B = World(net, helpers=A, holders=w.J, start=False, take=False); B.p, B.run = w.p, run; B.su = B.setup(); finish(B); return valid(B)
def other_setup(net): w = ready(net); finish(w, req=w.key_request(setup=w.setup(admit=False, dealt=True))); return valid(w) and "all" in w.pub
def two_runs(net):
    """The set-up lies on the run of a dealer that the adversary holds, and the request names a joint run. The callers have admitted both."""
    w = World(net, start=False); w.run = w.dealt(Dealer(net, w.p, True)); w.su = w.setup(); w.run = w.pairs(); finish(w); return publish(w) and "all" in w.pub
def replay(net, how):
    w = finish(ready(net)); key = w.key
    if how == "salt": [(x.restart(), x.key_salt(prof=w.p.hash, setup=w.su)) for x in w.A.values()]
    [must(x.key_join(req=w.req)) for x in w.A.values()]; return valid(w) and same(net.eng.run(w.rid, True)["all"].s1, key.s1)
def again(net, how):
    """The rows of a stored key come again, with a shift."""
    w = finish(ready(net)); before, x = share(w.J[1], w.kid, "K", 1), w.J[1]
    if how in ("salt", "restart"): x.restart()
    if how == "salt": x.key_salt(prof=w.p.hash); x.key_join(req=w.req)
    a = w.p.makers(w.rid)[0]; w.got[a]["rows"][1]["K", 1] = (w.got[a]["rows"][1]["K", 1] + 1) % Q; w.records(who=[1]); return not same(before, share(x, w.kid, "K", 1))
def spoiled(net, how):
    w = ready(net); w.keygen(spoil=True)
    if how == "pass": w.records()
    else: z = {(v, l): np.zeros(s, np.int64) for l in w.J for v, s in (("K", (256, 11)), ("K2", (24, 52)), ("sig", (256, 11)))} | {("s1", 0): np.zeros((5, 256), np.int64)}; w.records(who=[1], by=(1,), rows={a: z for a in w.A})
    return valid(w) and "all" in w.pub
def low_degree(net): w = finish(ready(net), T=2); return valid(w) and is_key(w, shares(w, {j: w.J[j] for j in (3, 4)}))
def lower(net):
    """The callers have set a second profile with T = 2 on the same lists."""
    w = ready(net); p = w.second(w.run, w.su, T=2); finish(w, req=w.key_request(p)); first, w.p = w.p, p; return publish(w, first, by=(3, 4)) and is_key(w, shares(w, {j: w.J[j] for j in (3, 4)}))
def false_lists(net): w = ready(net); return valid(finish(w, req=w.key_request(lists=bytes(32))))
def hand_twice(net):
    w = finish(ready(net)); a = max(w.p.makers(w.rid)); x, first = must(w.A[a].key_hand(rid=w.rid))["rows"], w.got[a]["rows"]
    return all(first.values()) and all(x[i].keys() == r.keys() and all(same(v, x[i][k]) for k, v in r.items()) for i, r in first.items())
def kept_points(net, where):
    """A later read of the store or the memory of helper 2, which is one helper more than the profile bears."""
    w = finish(ready(net)); pts = w.A[2].keys[w.kid]["pts"] if where == "store" else held_or_stop(w.A[2].passes, w.rid)[1]["pts"]
    return is_key(w, at_zero({1: share(w.A[1], w.kid), 2: held_or_stop(pts, ("s1", 0))}))
def point(w, a, i):
    """The point of p_a for s1 at the corrupt holder i."""
    k = w.J[i].runs[w.run]["keys"]["a", a]; return (w.got[a]["rows"][i]["s1", 0] - raw("q", (5, 256), "F", k, *key_label(w.net, w.rid, "s1", 0, "pad"), "q", a, i)) % Q
def same_streams(net):
    """A second key at T = 2 shows the stream of an honest helper with holder 1."""
    w = ready(net); p, got = w.second(w.run, w.su, T=2), []
    for q in (p, w.p):
        while 2 not in q.makers(H("name", req := w.key_request(q))): pass
        finish(w, req=req); got.append({i: point(w, 2, i) for i in (3, 4)})
    R = w.p.makers(w.rid); v = at_zero({1: at_zero(got[0], 1)} | got[1]) * pow(weights("q", R)[R.index(2)], -1, Q) % Q
    return valid(w) and is_key(w, at_zero({1: share(w.A[1], w.kid), 2: v}))
def same_owner(net):
    w = World(net); d = (share(w.J[3], w.kid, "sig", 3) - share(w.J[3], w.kid, "sig", 4)) * pow(weights("q", (0, 1, 2), 3)[0], -1, Q) % Q
    return valid(w) and is_key(w, intt(slotwise(d, field_inverse((share(w.J[3], w.kid, "K", 3) - share(w.J[4], w.kid, "K", 4)) % Q)).T[:5]) * inv(8))
def same_vector(net, i):
    """The rows toward the honest holder i give a sum of K_i and sigma_i."""
    bad = (1, 2) if i == 3 else (3, 4); w = World(net, holders=new(net, Holder, "j", (1, 2, 3, 4), bad)); rows = [g["rows"][i] for g in w.got.values() if g["rows"][i]]; ws = weights("q", (0, *bad), i)
    rest, sig = sum(l * share(w.J[j], w.kid, "sig", i) % Q for l, j in zip(ws[1:], bad)), slotwise(w.key.K[i], packed(8 * w.key.s1, 16 * w.key.mul(w.key.s1)))
    if i == 3: return same((sum(r["K", i] - r["sig", i] for r in rows) + rest) % Q, (w.key.K[i] - ws[0] * sig) % Q)
    return same((sum(r["K", i] for r in rows) - rest) % Q, (w.key.K[i] + ws[0] * sig) % Q)
def false_values(net, how):
    w = ready(net); w.keygen()
    if how == "key": k = Key(net.rng); w.records(who=[1], rho=k.rho, t=k.t); return same(w.J[1].keys[w.kid]["t"], k.t)
    t = ((w.key.t1 << D) + net.rng.integers(-4095, 4096, (6, 256))) % Q; w.records(t=t)
    for al, ps, pl in tries(w, 100):
        B = w.att[al]; told = (pl + 16 * mul(B["c"], w.key.t - t)) % Q
        if all(w.p.test(t, B["w1"], B["c"], cell(B["D"]), B["D"], ps, told)) and not w.good(al, ps, pl)[0]: return opens(w, al, ps, told)
def copied(net):
    w = ready(net); w.keygen(); B = strangers(w, True); B.keygen(); k0 = w.pub["kid0"]
    B.records(who=[1], kid0=k0, tag=plus("b", [keymac(net, x.runs[B.run]["keys"]["j", 1], B.rid, k0, B.key.rho, B.key.t, a, 1) for a, x in B.A.items()]))
    try: w.records(who=[1])
    except Stop: return True
def two_keys(net):
    w = World(net); n = w.att[w.attempt()]["items"][0]; one = w.item[n]["rows"]; finish(w)
    while w.item[m := w.att[w.attempt()]["items"][0]]["R"] != w.item[n]["R"]: pass
    L = lambda x, a: weights("q", w.item[x]["R"])[w.item[x]["R"].index(a)] * net.eng.items[x]["pt"][a]
    return any(same((one[a] - w.item[m]["rows"][a]) % Q, (L(n, a) - L(m, a)) % Q) for a in set(one) & set(w.item[m]["rows"]) - {1})
def published(net, how):
    if how == "lists": w = World(net, start=False); B = finish(strangers(w, False)); return publish(B, w.p, by=(2, 3, 4), prof=B.p.hash) and is_key(B, shares(B, {j: B.J[j] for j in (2, 3, 4)}))
    if how == "run": w = World(net, start=False); liar = Dealer(net, w.p, True); w.run = w.dealt(liar); w.su = w.setup(); finish(w); return publish(w) and shadow(w, of(liar.kept, w, ("j", 1)))
    if how in ("setup", "helpers"):
        w = World(net, start=False); w.run = w.pairs(); w.su = w.setup(dealt=True); finish(w)
        return publish(w, reports={v: y for v, y in w.reports().items() if how == "setup" or v[0] == "j"}) and "all" in w.pub
    if how in ("tr", "rho"): w = World(net); k = Key(net.rng); return publish(w, rho=k.rho, **dict(t=k.t, key=k) if how == "tr" else {})
    w = ready(net); old = finish(w).reports() if how == "kid" else {}; w.keygen(); w.records(who=[1, 3, 4]); return publish(w, by=(1, 3, 4), reports=old | w.reports()) and w.kid not in w.J[2].keys


KEY_TABLE = (
    ("distinct keys", "no ML-KEM key at two places: the key", [play(twin, x) for x in ("helpers", "holders", "lists")]), ("distinct links", "no key of a link at two places: a key is published that a holder lacks", [play(twin_link)]),
    ("own link", "the own key of a link at its place: the same; a key that the adversary knows", [play(other_link, "holder"), play(other_link, "helpers")]),
    ("own KEM key", "the own ML-KEM key at its place: a key that the adversary knows is published", [play(other_kem)]),
    ("fit h, fit panel", "h under M/2, with the size of a panel: a lock shows 11 sums on the key", [play(short_panel, M=4, h=2)]), ("fit T", "T at most N: a key is published that no list can use", [play(no_list)]),
    ("fit R", "h + 1 helpers in R: the key", [play(short_R)]), ("fit panel", "2h + 1 in a panel: a lock shows 11 sums on the key", [play(short_panel, panel=0)]),
    ("fit blocks", "blocks cut all places: half of s2", [play(uncovered)]), ("fit cover", "K' covers all bits: false high bits open the masks", [play(false_top, n2=12)]),
    ("fit widths", "widths: s2 from five attempts on one nonce", [play(no_masks)]), ("fit margin", "margins of Test: a release that Test refuses", [play(no_margin)]),
    ("set profile, admitted run, run admitted at the setup, helper admits the run, admitted setup", "a profile from the caller, with all admissions: the key", [play(offered)]),
    ("run salt", "the own salt in a run: a holder loses its keys", [play(rerun, "salt")]), ("peer keys", "keys of peers from the lists: the key", [play(stand_in)]), ("echo", "the MACs at the end of a run: unequal keys are stored", [play(rerun, "echo")]),
    ("form dealt name", "the name of a dealt run is formed: the key", [play(dealers, "first")]), ("form dealt name, stored run", "and a stored run stays: the same", [play(dealers, "later")]),
    ("dealer links", "the links of a dealer: the key", [play(dealers, "links")]), ("dealer erases", "a dealer erases: the key, from a later read", [play(dealers, "erase")]),
    ("terms at the setup, setup terms", "members and f, at the set-up and at a salt: a key that the adversary knows is valid; the key", [play(known_setup, "key", f=0), play(known_setup, "batch", f=0)]),
    ("setup terms", "at a salt alone: the same", [play(lower_setup, "key"), play(lower_setup, "batch")]),
    ("admitted setup", "an admitted set-up: the same", [play(known_setup, x, dealt=True, admit=False) for x in ("key", "batch")]),
    ("setup of the key salt", "the set-up of the salt: a key that the adversary knows is valid", [play(other_setup)]),
    ("setup run, holder run, admission names the profile", "the lists of a run at the salt of a helper and at a holder, with the profile in an admission: the key", [play(foreign_run, False)]),
    ("holder run, admission names the profile", "at a holder, with the same: a key of the adversary is valid", [play(foreign_run, True)]),
    ("admitted run", "an admitted run at a holder: the same", [play(unadmitted, "alone")]), ("run of the setup, admitted run", "and the run of the set-up: the key", [play(unadmitted, "helper")]),
    ("helper key salt", "the salt of a helper in key generation, after a restart: the key", [play(replay, "salt")]), ("forget key salt, key request once", "it is forgotten, with a request that comes once: the same", [play(replay, "kept")]),
    ("key pass", "the own pass: a spoiled key is valid", [play(spoiled, "pass")]), ("key macs", "MACs of all helpers: the same", [play(spoiled, "macs")]), ("form degree", "the degree from the profile: the key", [play(low_degree)]),
    ("mac values", "rho and t under the MACs: a key of the adversary is valid; a release that Test refuses", [play(false_values, "key"), play(false_values, "t0")]),
    ("holder key salt, stored key", "the salt of a holder after a restart, with one store: a stored key is replaced", [play(again, "salt")]), ("name in memory, stored key", "a name in memory, with one store: the same", [play(again, "restart")]),
    ("outside name", "kid hashes rid: a holder is shut out of the true key", [play(copied)]), ("key rid", "rid in the label: the key", [play(same_streams)]), ("key owner", "the owner in the label: the key", [play(same_owner)]),
    ("key vector", "the vector in the label: a sum of K_i and sigma_i", [play(same_vector, 3)]), ("key vector, point or pad", "and point or pad: the same at a first holder", [play(same_vector, 1)]),
    ("report lists", "own lists at a publisher: a key of the adversary is published", [play(published, "lists")]), ("all holders", "reports of all holders: a key that a holder lacks", [play(published, "holders")]),
    ("all helpers", "of all helpers: a key that the adversary knows", [play(published, "helpers")]), ("origin of the setup", "the origin of the set-up: the same", [play(published, "setup")]),
    ("origin of the run", "of the run: the same", [play(published, "run")]), ("run of the setup", "the run of the set-up alone: the same", [play(two_runs)]),
    ("key profile", "the profile of the salt: the same", [play(salt_of_other_profile)]), ("set profile, admission names the profile", "a profile from the caller, with the profile in an admission: a key that the adversary knows is valid", [play(offered_lower)]),
    ("report tr, report t", "tr with the hash of t: a key of the adversary is published", [play(published, "tr")]), ("report tr, trials", "tr with trial signatures: a key that no holder has stored", [play(published, "rho")]), ("report profile", "profile and lists: a key at a smaller T", [play(lower)]))
KEY_THROUGH = (
    ("fit form", "the form in the profile: a key is stored on a profile of another form", [play(lambda net: valid(World(net, form="other")))]), ("key lists", "the copy of the lists: a key is stored on a request with a false copy", [play(false_lists)]),
    ("erase in step 3", "the erasure in step 3: a later read of the memory of one more helper finds its points of the key", [play(kept_points, "memory")]),
    ("store lock keys only", "a store with points of lock keys only: so does a later read of its store", [play(kept_points, "store")]))
KEY_IDLE = (
    ("fit h", "h under M/2 alone", [play(short_panel, M=4, h=2)]), ("report tr", "tr alone", [play(published, "rho")]),
    ("forget key salt", "a forgotten salt in key generation alone", [play(replay, "kept")]), ("key request once", "a request for a key that comes once, alone", [play(replay, "kept")]),
    ("key hand once", "one message in step 3", [play(hand_twice)]), ("helper stored key", "one store at a helper", [play(hand_twice)]),
    ("terms at the setup", "members and f at the set-up alone", [play(known_setup, "key", f=0), play(known_setup, "batch", f=0)]),
    ("stored run", "a stored run alone", [play(dealers, "later")]), ("set profile", "a profile from the caller alone", [play(offered_lower)]), ("holder run", "the lists of a run at a holder alone", [play(foreign_run, True)]),
    ("holder key salt", "the salt of a holder alone", [play(again, "salt")]), ("name in memory", "a name in memory alone", [play(again, "restart")]), ("stored key", "one store alone", [play(again, "now")]),
    ("point or pad", "point or pad alone", [play(same_vector, 1)]), ("layer kid", "kid in the layer key", [play(two_keys)]), ("report kid", "kid in the reports alone", [play(published, "kid")]))
