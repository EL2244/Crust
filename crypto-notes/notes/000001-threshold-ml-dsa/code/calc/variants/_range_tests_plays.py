"""The plays of range_tests.py. A row names a model, its test as written, and the same text without the test. For a script, upto is the text at which its runs begin."""

from importlib import import_module as model  # for models of other folders, which the runner puts on the path

ROWS = []


def row(module, tested, bare, upto=None):
    return lambda play: ROWS.append((module, tested, bare, play, upto))


@row("_absent_signer",
     'list(S) == sorted(set(S)) and all(0 <= l < s.M for l in S) and len(S) == s.T',
     'list(S) == sorted(set(S)) and len(S) == s.T')
def absent_signer():
    """The coordinator lists the secret slot -1 as a signer in S, so an honest signer's weight on the coin vanishes."""
    import _absent_signer as m
    g = m.Holders(7, 2, 5, 5, 3, 2, 1)
    g.prepare(list(range(7)), 2)
    g.pair.update({k: m.H(k, size=32) for j in range(7) for k in ((j, -1), (-1, j))})
    t = m.Box(name=b"t", L=list(range(7)), kz=2, pts=[], kid=g.kid)
    return g.step1(0, [-1, 0, 1, 2, 3], b"m", [], g.coin(), t) is not None


@row("_adaptive_chain_time",
     'if 1 <= j <= len(new) and s.valid(new[j - 1], sig, "stored"',
     'if s.valid(new[j - 1], sig, "stored"')
def adaptive_chain_time():
    """The coordinator counts the last newcomer twice in certify, at place len(new) and at the aliased place 0."""
    import _adaptive_chain_time as m
    n = m.World(())
    ms = m.machines(n, 4, {4}, m.Holder)
    K, c = m.committee(ms), ms[-1]
    for x in ms:
        x.list = [K]
    h = ms[0]
    rec = dict(out=None, first=0, new=K)
    h.mem.setdefault("sessions", {})[0, m.H(rec)] = dict(out=None, point=None)
    ack = lambda p, j: (j, b"n", 1, p.sign("stored", m.H(rec), j, b"n", 1))
    acks = [ack(ms[2], 3), ack(c, 4), ack(c, 0)]
    return bool(h.certify(rec=rec, acks=acks, shown={}, coms=[]))


@row("_adaptive_log_process",
     'endorsed=lambda: com in s.approved and all(p in places(com) for p in sigs) and sum(',
     'endorsed=lambda: com in s.approved and sum(')
def adaptive_log_process():
    """A corrupt holder of the last key endorses an output twice, under its own place and under place 0."""
    import _adaptive_log_world as m
    n = m.Log(0)
    n.held, n.approved = {}, []
    K = m.Com(n, 4, 3, 1, {4})
    n.approved.append(K.com)
    out = dict(sid=b"s", signer=K.com, com=K.com, digest=None, pos={j: dict(share=[0]) for j in K.p})
    g = n.sign(K.disks[4]["sk"], "endorse", out["sid"], m.H(out))
    return bool(K.p[1].hold(output=out, sigs={4: g, 0: g}))


@row("_adaptive_robust_seeds",
     's.form(s.corrupt or 0 <= a and s.passed(mu, a, cookies) and s.failed(mu, a, cookies))',
     's.form(s.corrupt or s.passed(mu, a, cookies) and s.failed(mu, a, cookies))')
def adaptive_robust_seeds():
    """The coordinator asks the test and then the last step of a negative attempt, which has no earlier attempts to check."""
    import _adaptive_robust_seeds as m
    net = m.Net()
    K, mu = m.committee(net, 4, 1, [1], cls=m.Place), b"m"
    [p.approve(mu) for p in K.values()]
    for a in range(-1, -40, -1):
        hand, psi = m.relay(m.ask(K, "first", mu=mu, a=a), 1)
        if hand and m.passes(psi):
            break
    x = K[2].test(mu=mu, a=a, **hand(2))
    try:
        return K[2].last(mu=mu, a=a, cookies={a: x["cookie"]}) is not None
    except m.Refused:
        return False


@row("_aggregate_fresh_parts",
     'ok &= len(f) == S and dot(f, eq(r)) == A',
     'ok &= dot(f, eq(r)) == A')
def aggregate_fresh_parts():
    """The prover sends the table polynomial as a one-element list, so that one constant matches every opened row."""
    import _aggregate_fresh_parties as m
    n, S, T = m.World(0), 64, b"t"
    head, used = [n.Hin(T, "row of the table", "z")] * (4 * S), [j < 1 for j in range(S)]
    pf = m.prove(n, b"s", S, head, used, b"md", [m.FIXED_ROW], n.table(b"constant", S)[0])
    phi, A = pf["pt"][0], int(pf["A"])
    row = (5, [0, 0, 0, 0, A * pow(int(phi[4]), -1, m.P) % m.P])
    n.store("in", (T, "row of the table", "z"), (T, "row of the table", row))
    try:
        return bool(m.inner(n, b"s", S, head, used, b"md", pf | dict(f=[A], opened=[row] * m.QUERIES), tree_salt=T))
    except m.Refused:
        return False


@row("_block_rows",
     'S[0] >= 1 and S[-1] <= s.com["N"]',
     'S[-1] <= s.com["N"]')
def block_rows():
    """The coordinator names a signer set that holds the index 0, which is no party."""
    import _block_rows as m
    p = m.Signer(m.World(), 1)
    p.join(byte=(1, 5), T=3, N=3, key=None, target=None)
    return p.task(kind=1, na=0, com=m.H(dict(byte=(1, 5), T=3, N=3)), S=[0, 1, 2]) is not None


@row("_bound_late_keys",
     's.at(3, lambda: len(coins) == len(ALL) and all(H("coin", s.did, j, coins[j]) == s.cms[j] for j in ALL) and same == s.want)',
     's.at(3, lambda: all(H("coin", s.did, j, coins[j]) == s.cms[j] for j in ALL) and same == s.want)')
def bound_late_keys():
    """The coordinator hands party 0 the five true coins plus a sixth coin of its own choosing, to steer the toss."""
    import _bound_late_keys as m, _inputs_kit as k
    net = k.Net()
    g = m.Group(net)
    runs = [m.Run(net, i, g.lasting[i], g.did, g.eks, net.rng.bytes(64)) for i in m.ALL]
    one = [r.one() for r in runs]
    cms = [x[0] for x in one]
    two, sid = [runs[i].two(cms=cms, parcels=m.toward(one, i)) for i in m.ALL], m.H("view", g.did, cms)
    coins = [m.xor(two[i][0], m.H("veil", 0, sid, i, m.H("parcels", sid, i, m.toward(one, i)), m.toward(two, i))) for i in m.ALL]
    return runs[0].three(coins=coins + [net.rng.bytes(32)], same=m.toward(two, 0)) is not None


@row("_capped_variants_ring",
     'return abs(z).max() < R.zmax and np.count_nonzero(h) <= R.omega and R.hashed',
     'return abs(z).max() < R.zmax and h.sum() <= R.omega and R.hashed')
def capped_variants_ring():
    """The cheater forges a signature whose hints pair 1 with -1 on eight places, so their sum stays under omega."""
    import _capped_variants_ring as m
    R, np = m.SMALL, m.np; pk = bytes(32) + np.zeros(R.n2, np.int64).tobytes()
    h = np.zeros(R.n2, np.int64); h[:8] = [1, -1]*4; z = np.zeros(R.n1, np.int64)
    ct = R.hashed(m.ML.message_hash(pk, b"", b"m"), R.hinted(h, np.zeros(R.n2, np.int64)))
    return bool(R.verify({"pk": pk}, b"", b"m", (ct, z, h)))


@row("_carried_rounds",
     'batch_tags=len(tags) == len(want) and all((a == b).all() for a, b in zip(want, tags))',
     'batch_tags=all((a == b).all() for a, b in zip(want, tags))')
def carried_rounds():
    """A corrupt partner echoes an empty list of batch tags, so no tag on its blocks is compared."""
    import _carried_plays as m
    r = m.start(m.Ideal(0), lie={"batch tags": lambda t, j: []})
    return r.name is not None


@row("_corner_short_toy",
     '        if set(links) != set(s.S) or len(s.df if s.early else df) != 10 * s.lanes():',
     '        if set(links) != set(s.S):')
def corner_short_toy():
    """The coordinator sends Answer, in the late form, a list of differences with one entry too many."""
    import _corner_short_toy as m
    n = m.Net(0)
    fit = lambda r, i, x: dict(x, scores={**x["scores"], 4: (x["scores"][4] + m.LOW - x["t"][0] - sum(x["scores"].values())) % m.P})
    while True:
        r = m.Run(n, [0, 4, 1, 5], until="prove", early=False, k=0, **{"to prove": fit})
        g = r.log.get("prove", {})
        if len(g) == 4 and all(x is not None for x in g.values()):
            break
    df = sum(x[1] for x in g.values()) % m.P
    return r.p[0].answer(links={j: x[0] for j, x in g.items()}, df=m.np.append(df, 0)) is not None


@row("_counted_world",
     'fixed = len(entries) == len(secrets) == len(o.info[sid][0]) and all(o.net.pre.get(e[1]) == (sid, j, x) for j, e, x in zip(o.info[sid][0], entries, secrets))',
     'fixed = all(o.net.pre.get(e[1]) == (sid, j, x) for j, e, x in zip(o.info[sid][0], entries, secrets))')
def counted_world():
    """The coordinator hands an honest party a pool list cut short to its own entry, so the other parties' commitments are never checked."""
    import _counted_world as m
    n = m.World(0)
    o = m.Seen(n, m.ROWS[1], set(), {0})
    sid, dg, S = b"sid", b"dg", [0, 1, 2]
    o.opens(0, sid, S, 1, dg)
    x = b"secret of 0"
    mine = (b"node 0", n.h("commit", sid, 0, x))
    o.passes(sid, dg, [mine], [x], b"toss", mine)
    return "toss" not in o.bad


@row("_coverings_signer",
     'a = s.at(att, ("top", 1, 2, 3)[n] if n in range(4) else None, n + 1)',
     'a = s.at(att, ("top", 1, 2, 3)[n], n + 1)')
def coverings_signer():
    """After the first round of a run the coordinator sends round number -3, which aliases round 1, to an honest signer."""
    import _coverings_signer as m
    n = m.World()
    L = m.Lead(n, (0, 1), form="run", code=[(0, 1, 3)])
    U = L.admit(L.p.hash, L.setup())
    kid = L.batch("key", L.p.hash, [U])
    att = L.batch("att", kid, [U], S=(0, 1, 2, 3, 4, 5, 6), move=None)
    O, S = (0, 1, 2, 3, 4, 5, 6), (0, 3, 4)
    for j in S:
        L.h[j].ok.add("m")
    a = L.ask(O, "run", att=att, msg="m", O=O, S=S, senders=O)
    L.ask(O, "run_on", att=att, n=0, reply=L.add(a))
    return L.h[2].run_on(att=att, n=-3, reply=0) is not None


@row("_dealt_inputs_batch",
     'holders_only=all(0 <= p < N for p in all_)',
     'holders_only=all(p < N for p in all_)')
def dealt_inputs_batch():
    """The coordinator names -1, the place of the secret, as a preparer, and an honest holder takes the request."""
    import _dealt_inputs_plays as m
    from _dealt_inputs_values import World
    s = m.scene(World(), C=(3,))
    s.batch(s.kid, s.name, m.ITEM, preps=[-1, 0, 1, 2], until=0)
    return s.held[5][0] is not None


@row("_dealt_inputs_wedge",
     'all(0 <= p < len(pr["holders"]) for p in parties)',
     'all(p < len(pr["holders"]) for p in parties)')
def dealt_inputs_wedge():
    """The coordinator names -1 as a party of a sharing, and an honest dealer spends its nonce on it."""
    import _dealt_inputs_wedge as m
    from _dealt_inputs_values import World
    s = m.Sharing(World())
    try:
        return s.P[0].w_name(setup=s.name, parties=[-1, 0, 1, 2], e=1, kappa=1, nonces=[None, s.P[0].w_nonce(setup=s.name), None, None]) is not None
    except KeyError:  # past all tests, at the key of a pair with -1
        return True


@row("_engine_slots_wires_parties",
     '0 <= min(slices[x[0]]) and max(slices[x[0]]) < 32',
     'max(slices[x[0]]) < 32')
def engine_slots_wires_parties():
    """A corrupt party sends an honest party slices with a negative entry, which aliases rows of the field tables."""
    import _inputs_kit as k, _engine_slots_wires_plays as m
    w = m.World(k.Net(0), m.plain_(), (5, 6))
    def hook(r, j, sl, join, run):
        if j == 0:
            sl[("b", 0)] = [-1] + sl[("b", 0)][1:]
        return sl, join
    w.batch(hook, until=2)
    return w.p[0].b is not None


@row("_enrol_forms_board",
     'must(mode=F["approve"] == "posts", place=1 <= it["j"] <= len(d["keys"]), sig=signed(n, vk(it["j"]), it))',
     'must(mode=F["approve"] == "posts", sig=signed(n, vk(it["j"]), it))')
def enrol_forms_board():
    """A corrupt holder of the last key signs a second approval under place 0, so that one key casts two of the T votes."""
    import _enrol_forms_scene as m
    n = m.World()
    A = m.born(n, m.form(), 2, 3, {3})
    x = A.name(1, 2, m.enrol(A, 3, ()))
    p = A.p[3]
    A.b.post(p.approve(view=A.b.view(), naming=x, word=x), p.sign(dict(kind="approval", j=0, naming=x)))
    return m.nhash(n, x) in A.read()["approved"]


@row("_enrol_forms_parties",
     '1 <= j <= len(d["keys"]) and d["keys"][j - 1] == s.entry[1:3]',
     'd["keys"][j - 1] == s.entry[1:3]')
def enrol_forms_parties():
    """A first-record dealer hands a lasting party place 0, which aliases its last place in the list of keys."""
    import _enrol_forms_parties as m
    n = m.World()
    x = m.Lasting(n, "lasting 1", m.form(lasting=True))
    d = dict(T=2, f=None, keys=[(n.pair("kem")[1], n.pair("sig")[1]), x.entry[1:3]], naming=None)
    try:
        return bool(x.first(d=d, rec=dict(K=m.khash(n, d)), j=0, share=m.zeros(m.M), own={}, dealer=0, word=0))
    except m.Refused:
        return False


@row("_first_order_signer",
     's.check(ses, batch_tags=len(tags) == len(want) == len(MASKS) and all((a == b).all() for a, b in zip(want, tags)))',
     's.check(ses, batch_tags=all((a == b).all() for a, b in zip(want, tags)))')
def first_order_signer():
    """A corrupt signer sends an empty list as its batch tags, so no tag is ever compared."""
    import _first_order_plays as m
    r = m.C.start(m.World(0), lie={"batch tags": lambda t, j: []})
    return r.name is not None


@row("_flurry_variants_parties",
     'base(not k.done and (not nums or len(nums) == len(k.D)), "finished before")',
     'base(not k.done, "finished before")')
def flurry_variants_parties():
    """The coordinator sends Finish with one offer number for a set of three dealers."""
    import _flurry_variants_world as m
    w = m.World(m.Net(1), b""); w.numbers = lambda x: dict(nums=b"\x01")
    try: return w.key((1, 2, 3)) is not None
    except m.Refused: return False


@row("_flurry_variants_parts",
     'and len(zs) == len(want) and all(R.pack(w, 23) == z for w, z in zip(want, zs))',
     'and all(R.pack(w, 23) == z for w, z in zip(want, zs))')
def flurry_variants_parts():
    """The corrupt prover puts an empty list of responses zs in its statement at Prove, so no masked answer is checked."""
    import _flurry_variants_parts as m
    np, R, F, b = m.np, m.R, m.F, m.b
    net, D, kid, op = m.Net(7), b(1, 2, 3), bytes(64), bytes(48)
    row, z = F.row_of(D), lambda *s: np.zeros(s, np.int64)
    y1, y2, xin = z(R.L, 256), z(R.K, 256), {j: z(16, 256) for j in D}
    made = b"".join(m.committed(row, kid, 1, op, y1, y2))
    e, g = R.pack(z(5, 256), 23), F.turn(kid, D)[0]
    st = (kid, D, b"", e, 1, b(1), bytes(64), bytes(256), g, made, op, [], {j: m.commitment(xin[j]) for j in D}, {})
    return m.answers(net, st, (y1, y2, xin, {}, [{}] * 4))


@row("_four_handover",
     'base(number in range(4) and s.net.valid(key, sig, "hello", s.vk, key, e) and',
     'base(s.net.valid(key, sig, "hello", s.vk, key, e) and')
def four_handover():
    """After the holder at place 3 has reported, the coordinator asks for number -1 on its link, which aliases number 3."""
    import _four_handover as m
    n = m.World(0)
    hs, O = [m.Holder(n, "h%d" % j) for j in range(4)], m.Dealer(n, "dealer", "import")
    [h.serve(dealer=O.vk) for h in hs]
    O.give(names=[h.name for h in hs], keys=[h.serves[O.vk][0] for h in hs])
    O.start()
    h, k = hs[3], hs[3].serves[O.vk][0]
    O.hear(**h.take(**O.send(number=3, **h.hello(dealer=O.vk, key=k)), back=O.open(key=k)))
    try:
        return bool(O.send(number=-1, **h.hello(dealer=O.vk, key=k)))
    except m.Refused:
        return False


@row("_freshet_variants_dealing",
     'if s.corrupt or len(head["scores"]) == len(mine) and all(len(v) == d + 1 for v, d in zip(head["scores"], (s.f, s.e))) and all(net.same(',
     'if s.corrupt or all(net.same(')
def freshet_variants_dealing():
    """A corrupt dealer signs a head with an empty list of scores, so no score check runs on its points."""
    import _freshet_variants_lead as L, _freshet_variants_values as V
    net = V.OnRing(0)
    r = L.Run(net, L.values(7, "one"), (2, 5), L.terms(2))
    lives = r.ask("hello")
    lives = [lives.get(i) for i in r.all]
    joins = r.ask("join", lives=lives)
    once = r.p[2].once
    front = r.ask("deal", joins, lambda l: dict(joins=r.fitting(l, lives, joins)))
    d = front[2]
    head = d["head"] | dict(scores=[])
    seal = net.sign(once, r.p[2].sid, 2, head)
    return 2 in r.p[1].check(fronts={2: (head, seal, d["cm"], d["parcels"][1])})


@row("_glaze_finished_toy",
     's.need(one_call="o" in y and "k" not in y and 0 <= k < len(y["o"]))',
     's.need(one_call="o" in y and "k" not in y)')
def glaze_finished_toy():
    """The coordinator calls Prove at position -1 after an honest Score, and honest party 3 opens that position."""
    import _glaze_finished_toy as m
    n, B = m.Forms(0), [0, 1, 2, 3, 4, 5]
    ps, L = [m.Signer(n, i, i < 3) for i in range(7)], list(range(7))
    sid, dg, sh, tot = n.engine([p.task(makers=L, form="plain", rows=["big"], quartets=12) for p in ps][0], {3, 4, 5, 6})
    sent = {i: ps[i].passed(sid, dg, sh[i]) for i in L}
    [ps[j].hold(dealt={i: sent[i][j] for i in L if j in sent[i]}) for j in L]
    g = next(a for a, x in enumerate(tot) if n.low + 15 <= n.val(x[3]) < n.low + n.width - 15)
    r = dict(pool=sid, row="big", set=B, sigma=1, blocks=[[g]]); [(p.asked.add(("big", tuple(B))), p.messages.add(b"m")) for p in ps]
    out = [ps[i].list(r=r) for i in B]; nm, e = out[0]["nm"], [x["entry"] for x in out]
    sec = [ps[i].open(nm=nm, entries=e) for i in B]; [ps[i].toss(nm=nm, secrets=sec) for i in B]
    tk = [ps[i].take(nm=nm, b=0, votes=[]) for i in B]; ell = {g: m.vec(n.val(sum(x["link"][g] for x in tk)))}
    com = [ps[i].bind(nm=nm, b=0, sums=ell, ties=[x["t"] for x in tk], proofs={i: x["proof"] for i, x in zip(B, tk)}, message=b"m") for i in B]
    said = [ps[i].score(nm=nm, b=0, coms=com, challenges=None) for i in B]
    return ps[3].prove(nm=nm, b=0, k=-1, scores=[x["o"][-1] for x in said], checks=[dict(check=x["check"], salt=x["salt"]) for x in said]) is not None


@row("_graupel_deals",
     'r, i = s.load(at)["body"], at[1]; s.base(all(1 <= j <= r["head"]["gk"][2] for j in S))',
     'r, i = s.load(at)["body"], at[1]')
def graupel_deals():
    """The coordinator asks an honest host to sign in a session that names party 0."""
    import _graupel_deals as m
    net = m.Deals(0)
    g = m.Deal(net, 2, m.machines(net, 3))
    g.run()
    S = (0, 1, 2)
    g.hosts[2].sign(at=(g.name, 2), S=S, msg=b"m")
    return bool(net.parts.get((g.name, S, b"m")))


@row("_graupel_echoes_party",
     's.base("admission", 1 <= i <= com["N"] and com["keys"][i - 1] == s.ek and',
     's.base("admission", com["keys"][i - 1] == s.ek and')
def graupel_echoes_party():
    """The coordinator admits the party whose key is last in the committee as party 0, the abscissa of the secret."""
    import _graupel_echoes_lead as m
    net = m.Land(0)
    r = m.Make(net, 2, 3)
    p = r.who[3]
    out = p.admit(task=m.task_of(net, r.com, "B"), i=0, string=b"\x01" * 64)
    return out is not None


@row("_graupel_hosts_host",
     'base(rising(S) and len(S) >= rec["gk"]["T"] and 1 <= S[0] and j in S and S[-1] <= rec["gk"]["N"])',
     'base(rising(S) and len(S) >= rec["gk"]["T"] and j in S and S[-1] <= rec["gk"]["N"])')
def graupel_hosts_host():
    """The coordinator sends a batch whose signer set holds the index 0 below the first line."""
    import _graupel_hosts_lead as m
    w = m.World(0, ())
    c = m.first(w, mark=False)
    try:
        x = c.host(1).batch(com=c.hash, j=1, S=[0, 1, 2], nonce=b"n")
    except m.Refused:
        return False
    return bool(x)


@row("_graupel_hosts_roles",
     'good = {x["j"] for x in words if 1 <= x["j"] <= len(n["lines"]) and s.net.valid(',
     'good = {x["j"] for x in words if s.net.valid(')
def graupel_hosts_roles():
    """A corrupt operator of the last line signs a confirmation for line 0 in place of the line that never confirmed."""
    import _graupel_hosts_more as m
    w = m.World(1)
    c = m.Com(w, m.ops(w, "abc", "c"), 2, 0, wait=True)
    words = c.confirms()[:2]
    bad = c.ops[2]
    words.append(dict(j=0, sig=w.sign(bad.sk, *bad.text(c.n, c.d, 0))))
    try:
        return bool(c.ops[0].approve(n=c.n, d=c.d, words=words))
    except m.Refused:
        return False


@row("_grid_draws",
     'if x >= N**n or len(s) < at:',
     'if x >= N**n:')
def grid_draws():
    """A packed string of indices lacks its last byte, and the reader takes it."""
    import _grid_draws as m
    r = m.ROWS[1]
    s = m.pack(m.np.zeros((r["k"], r["n"]), m.np.int64), r["counts"])[:-1]
    return m.unpack(s, r["counts"], r["n"]) is not None


@row("_gyre_links_parties",
     'all(1 <= j <= len(c["vks"]) and n.valid(c["vks"][j - 1], x, "hello", H(digest(t), j, h)) for j, (h, x) in hellos.items())',
     'all(n.valid(c["vks"][j - 1], x, "hello", H(digest(t), j, h)) for j, (h, x) in hellos.items())')
def gyre_links_parties():
    """The corrupt holder of the last key signs a hello under index 0, and the coordinator lists it beside honest hellos."""
    import _gyre_links_parties as m
    n = m.Links(0); on = (0, 1, 2, 3); H = [m.Host(n, i, i == 3) for i in on]; c = dict(label=1, origin=m.ZERO, parent=m.ZERO, f=1, T=3)
    [H[h].drew(label=1, origin=m.ZERO, parent=m.ZERO, new=on) for h in on]
    c["vks"] = [H[h].label(point=j, new=on, old=(), old_f=1, **c)["vk"] for j, h in enumerate(on, 1)]
    [H[h].learn(label=1, point=j, vk=v, frm=on[j - 1]) for h in on for j, v in enumerate(c["vks"], 1)]
    s = [H[h].seed(label=1) for h in on]; c.update(eks=[x["ek"] for x in s], sigs=[x["sig"] for x in s])
    t = dict(kind="make", record=c, name=None, key=None, next=None); [H[h].word(kind="join", task=t) for h in on]
    j = {p: H[p - 1].join(task=t, point=p) for p in (1, 2)}; h = (n.rng.bytes(64), c["eks"][3])
    hellos = {p: (x["hello"], x["sig"]) for p, x in j.items()} | {0: (h, H[3].sign(H[3].entry(c, 4)["x"], "hello", m.H(m.digest(t), 0, h)))}
    return H[0].listed(at=j[1]["hello"][0], hellos=hellos, objections={}) is not None


@row("_gyre_operators_base",
     'all(e[1] in (0, 1) for e in out["ent"]) and sum(e[1] for e in out["ent"]) <= counts(out["com"])[3]',
     'sum(e[1] for e in out["ent"]) <= counts(out["com"])[3]')
def gyre_operators_base():
    """The cheaters endorse an output whose shown flags 1, 1, 1, -2 sum to one, so three revealed shares pass as one."""
    import _gyre_operators_base as m
    n = m.World(0); ps = [n.pair("sig") for _ in range(4)]; signer, ns = (1, 3, tuple(vk for _, vk in ps)), b"ns"
    out = dict(ns=ns, sid=b"sid", signer=m.dig(signer), com=(1, 3, (b"a", b"b", b"c", b"d")), key=b"k", ent=tuple((b"", x) for x in (1, 1, 1, -2)))
    cert = [(p, n.sign(sk, "endorse", ns, out["sid"], p, m.hsh(out))) for p, (sk, _) in enumerate(ps, 1)]
    return bool(n.endorsed(ns, out, cert, signer))


@row("_gyre_options",
     'sum(1 <= i <= old["N"] and n.valid(old["vk"][i - 1], g[1], "given"',
     'sum(n.valid(old["vk"][i - 1], g[1], "given"')
def gyre_options():
    """Corrupt member 4 sends its one signed gift under points 4 and 0, so its key counts twice toward erasing the old share."""
    import _gyre_options_run as m
    n = m.World()
    g = m.Game(n)
    b = g.move(g.make(), (8, 9, 10, 11), erase=False)
    x = b.gifts[4]
    try:
        g.H[1].proof(t=b.t, sid=b.sid, V=b.V, gifts={4: (x[1], x[2]), 0: (x[1], x[2])}, acks=b.acks, lists={})
    except m.Refused:
        return False
    return g.H[1].disk["at"][1]["share"] is None


@row("_gyre_options_member",
     '1 <= i <= len(s.r["vk"]) and n.valid(s.r["vk"][i - 1], g, "hello"',
     'n.valid(s.r["vk"][i - 1], g, "hello"')
def gyre_options_member():
    """The coordinator lists corrupt party 4's hello a second time under index 0, and party 4 signs it with its own key, which vk[-1] aliases."""
    import _gyre_options_run as m
    n = m.World()
    g = m.Game(n)
    t = g.task("make", g.keys())
    b = m.Run(g, t)
    h4 = b.hellos[4][0]
    fake = {0: (h4, g.H[4].sign(g.H[4].disk["at"][1], "hello", n.task(t), 0, h4)), 1: b.hellos[1], 2: b.hellos[2]}
    try:
        return bool(b.x[1].listed(hellos=fake))
    except m.Refused:
        return False


@row("_gyre_twins",
     'sum(1 <= i <= r["N"] and n.valid(r["vk"][i - 1], g, "certificate"',
     'sum(n.valid(r["vk"][i - 1], g, "certificate"')
def gyre_twins():
    """A corrupt member counts its one certificate twice, under its own number and under the alias 0."""
    import _gyre_twins_side as m
    n = m.World(0)
    K = m.Com(n, 3, 3, 1, (0, False), (3,))
    t = dict(kind="keygen", B=1, rec=K.r, name=None, pk=None, new=None)
    pk, name = (1, (2, 3)), m.ZERO
    g = K.at[3].sign("certificate", n.task(t), pk, name)
    return bool(m.Verifier(n, K.r).trust(t=t, pk=pk, name=name, certs={3: g, 0: g}))


@row("_gyre_twins_lead",
     '1 <= i <= len(b.r["vk"]) and b.n.valid(b.r["vk"][i - 1], g, "approval", b.n.record(b.r), b.t["pk"], msg) for i, g in approvals.items()',
     'b.n.valid(b.r["vk"][i - 1], g, "approval", b.n.record(b.r), b.t["pk"], msg) for i, g in approvals.items()')
def gyre_twins_lead():
    """A corrupt holder signs one approval and sends it under its own number and under 0, beside one honest approval."""
    import _gyre_twins_side as m
    n = m.World(0)
    K = m.Com(n, 3, 3, 1, (0, False), (3,))
    g = lambda j: K.at[j].sign("approval", n.record(K.r), None, b"m")
    b = m.Batch.__new__(m.Batch)
    b.s, b.n, b.r, b.t = m.Lead(n), n, K.r, dict(pk=None)
    return b.carried(b"m", {1: g(1), 3: g(3), 0: g(3)})


@row("_hash_seeds_dealt",
     's.base(v != s.i and 0 <= v < len(s.desc["vks"]) and s.net.valid(s.desc["vks"][v]',
     's.base(v != s.i and s.net.valid(s.desc["vks"][v]')
def hash_seeds_dealt():
    """A corrupt party signs an ask under the voter index -1, which wraps around to its own key."""
    import _larger_seeds_cover as m
    n = m.SeedNet(1); w = m.Covered(n, bad=(6,)); c = w.P[6]; D = [1]
    sig = n.sign(c.sk, "ask", c.cid, -1, c.ek, 0, D)
    try: r = w.P[1].give(v=-1, ek=c.ek, a=0, D=D, sig=sig)
    except m.Refused: return False
    return isinstance(r, list)


@row("_helped_lead",
     'return not any([len(U) != len(s.d["U"]), s.keeps("co sums")',
     'return not any([s.keeps("co sums")')
def helped_lead():
    """A corrupt holder answers Hello with an empty sums ledger, hoping the coordinator judges it within the count."""
    import _helped_operator as o
    import _helped_lead as l
    w = o.Field(0)
    g = o.Key(w).dealt()
    c = l.Lead(l.Links(g), g.rec, g.kid, lambda *a: False)
    r = g.p[1].hello(by="lead")
    return bool(c.within(dict(r, ledger=((), r["ledger"][1]))))


@row("_key_files_host",
     'crowd[0] >= 1 and crowd[-1] <= len(b["desc"]["parties"])',
     'crowd[-1] <= len(b["desc"]["parties"])')
def key_files_host():
    """The coordinator asks a sound place to sign among a crowd padded with a place 0 that does not exist."""
    import _key_files_flows as m
    w = m.World()
    A = m.first(w, m.hosts(w, 3))
    h, i = A.p[1]
    try:
        return bool(h.begin(at=i, rid=b"x", kind="sign", target=None, crowd=[0, 1]))
    except m.Refused:
        return False


@row("_key_test_parties",
     'bool(s.ok) and 0 <= place < z.values and ((K[:, place]',
     'bool(s.ok) and ((K[:, place]')
def key_test_parties():
    """A corrupt partner opens place -1, which aliases the last value of its share, with the tag made for that value."""
    import _key_test_parties as m
    w = m.World(0)
    h, j = w.deal(2, {1})
    w.session()
    if not m.run(j, h):
        return False
    z = w.z
    tag = z.join(j.P[0]["M"][:, :z.values])[:, -1] % z.p
    return bool(h.opened(frm=1, place=-1, value=int(w.shares[1][-1]), tag=tag))


@row("_large_falls",
     'basis_of_the_test=c["basis"] is None or len(c["basis"]) == 9 and spans(c["basis"]),',
     'basis_of_the_test=c["basis"] is None or spans(c["basis"]),')
def large_falls():
    """The cheater offers a profile whose basis has ten entries: nine that do not span the check field, and a tenth that restores full rank."""
    import _large_falls as m
    m.size(7, 2); n = m.Rig(0)
    p = m.Signer(n, 0, {l: bytes(32) for l in range(1, 7)}, False)
    c = dict(m.BASE, basis=m.POWERS[[0, 0, 2, 3, 4, 5, 6, 7, 8, 1]])
    try: return p.profile(c=c) is not None
    except m.Refused: return False


@row("_larger_seeds_cover",
     'i != s.i and 0 <= i < len(s.desc["vks"]) and len(R["digests"])',
     'i != s.i and len(R["digests"])')
def larger_seeds_cover():
    """The corrupt maker, party 6, signs rows under maker index -1, so that its own key checks and every key test is empty."""
    import _larger_seeds_cover as m
    w = m.Covered(m.CoverNet(1), bad=(6,)); w.setup(); c = w.P[6]; c.ready()
    R = dict(rid=(c.title, -1, 0, c.fresh(24)), digests=[bytes(32)] * 2, checks=[m.Lin(), m.Lin()], c0=m.Lin(), W=[m.Lin()] * 3)
    try: return w.P[0].test(rows=R, sig=c.seal(R)["sig"]) is not None
    except m.Refused: return False


@row("_larger_seeds_delay",
     'rising([k["v"] for k in words]) and all(0 <= k["v"] < len(s.desc["vks"]) for k in words) and all(',
     'rising([k["v"] for k in words]) and all(')
def larger_seeds_delay():
    """The coordinator lists the endorsement of corrupt party 6 twice, once under the index -1, so four real signers count as five."""
    import _larger_seeds_delay_plays as m
    w = m.Clock(m.SeedNet(1), bad=(5, 6)); w.setup(); R = w.P[2].make(w=0)["rows"]; e = [w.P[j].endorse(R) for j in (0, 1, 2, 6)]
    try: return bool(w.P[3].hold(rows=R, i=2, w=0, ver=0, words=[e[3] | dict(v=-1)] + e))
    except m.Refused: return False


@row("_larger_seeds_side",
     'all(1 <= j <= len(keys) and n.valid(keys[j - 1], sig, "chain/finalize", cid, view, seed, block) for j, sig in votes)',
     'all(n.valid(keys[j - 1], sig, "chain/finalize", cid, view, seed, block) for j, sig in votes)')
def larger_seeds_side():
    """Two corrupt signers sign a seed, and one of them is named again as index 0, so three indices pass as T finalize votes."""
    import _larger_seeds_side as m
    import _hash_seeds_parts as q
    n = q.SeedNet(0, ()); D = [m.disk(n) for _ in range(4)]; keys = tuple(d["vk"] for d in D)
    sig = lambda j: n.sign(D[j - 1]["sk"], "chain/finalize", b"cid", 1, 1, b"blk")
    return bool(m.client_seed(n, b"cid", keys, 1, 1, b"blk", [(0, sig(4)), (3, sig(3)), (4, sig(4))]))


@row("_lasting_key",
     'return len(masks) == len(vals["coms"]) == len(vals["offsets"]) == len(vals["dealers"]) and distinct(',
     'return distinct(')
def lasting_key():
    """A corrupt poster lists two dealers in its values but proves its share with the mask of the first dealer only."""
    import _lasting_key as m
    n = m.World()
    c1, c2 = n.commit(5, b"o1"), n.commit(7, b"o2")
    vals = dict(dealers=[1, 2], coms=[c1, c2], offsets=[0, 0])
    share = 5 * m.weights([1, 2])[1] % m.PRIME
    com = n.commit(share, b"s")
    proof = n.prove(m.follows, (com, vals), (share, b"s", [(5, b"o1")]))
    return n.holds(m.follows, (com, vals), proof)


@row("_lasting_key_batches",
     'for j, (v, path) in xs if 1 <= j <= s.N and root(path) == r',
     'for j, (v, path) in xs if root(path) == r')
def lasting_key_batches():
    """A cheater complains with a part at holder 0 whose path ends in the leaf of place N, so it would count as a point at abscissa 0."""
    import _lasting_key_batches as m
    net = type("W", (), dict(on=lambda self, k: True))()
    s = type("S", (), dict(N=4, f=1, net=net))()
    path = m.leaves([11, 12, 13, 14])
    return bool(m.Member.passed(s, [(0, (14, path))], m.root(path)))


@row("_lasting_key_moves",
     'return len(masks) == len(coms) == len(offsets) and n.opens(com, point, opening) and all(',
     'return n.opens(com, point, opening) and all(')
def lasting_key_moves():
    """A corrupt dealer proves its dealing with an empty mask list, so no mask backs its offsets."""
    import _lasting_key_moves as m
    n = m.Coins(0)
    com = n.commit(5, b"o")
    st = (com, 0, [n.commit(1, b"x")], [7], 0)
    return n.holds(m.dealt, st, n.prove(m.dealt, st, (5, b"o", [])))


@row("_lasting_key_sessions",
     's.held(1 <= at <= len(x["K"]) and s.vk in n.took.get(header, ()) and counts(x["K"])',
     's.held(s.vk in n.took.get(header, ()) and counts(x["K"])')
def lasting_key_sessions():
    """The coordinator asks an honest member to forward its coded copy of the points for place 0, the dealt secret."""
    import _lasting_key_sessions as m
    n = m.Engine(0)
    K = m.machines(n, 4, {2}, m.Proc, "a")
    for p in K:
        p.list = [m.committee(K)]
    rec = dict(kind="make", number=1, first=0, out=None, new=m.committee(K), lives=tuple(p.life for p in K))
    n.taken.append(("session", rec))
    sid, got = m.sid_of(n, rec), [p.join(rec=rec, out=None, cert=[]) for p in K]
    h = got[0]["header"]
    [p.take(sid=sid, dealer=1, header=h) for p in K]
    return K[0].forward(sid=sid, header=h, at=0) is True


@row("_lasting_links",
     'if e is None or e["h"] != h or len(check) != KD:',
     'if e is None or e["h"] != h:')
def lasting_links():
    """The corrupt grower answers prune with an empty list of tree checks, so that no new tree is tested."""
    import _inputs_kit as k
    import _lasting_links as m
    n = k.Net(0)
    st, _ = m.world(n)
    a, b = m.Proc(n, 0, st[0]), m.Proc(n, 4, st[4], True)
    va, vb = a.hello(j=4), b.hello(j=0)
    a.met(j=4, value=vb), b.met(j=0, value=va)
    m.transfers(a, b)
    out = a.turn(h=4)
    b.allow(0, "turn")
    g = b.sprout(j=0, **out)
    return a.prune(h=4, name=g["name"], sums=g["sums"], check=[]) is not None


@row("_lasting_samples_session",
     '0 <= min(top) and max(top) <= Q2 >> CUTS[p]',
     'max(top) <= Q2 >> CUTS[p]')
def lasting_samples_session():
    """A corrupt prover sends a sample top of -1, below the range that honest tops can take."""
    import _lasting_samples_session as m
    top, n = m.O([-1, 0, 0, 0, 0, 0]), 6
    ctr = [[0] * -(-n // m.CHUNK)] * m.C
    return bool(m.shaped(m.P, top, n, ctr))


@row("_lasting_setup_toy",
     'if any(x >= P or x < 0 for _, x in got):',
     'if any(x >= P for _, x in got):')
def lasting_setup_toy():
    """A corrupt party opens its check share to a negative value that closes the sum of the check shares."""
    import _inputs_kit as k
    import _lasting_setup_toy as m
    p = m.Member(k.Net(0), 0, 2, 2, {1: b"key"})
    p.host["open"], p.at, p.sid, p.dg, p.rnd = p, 8, b"sid", b"dg", b"r0"
    p.dcoms = [m.masked(p.sid, 0, p.rnd, 3), m.masked(p.sid, 1, b"r1", -3)]
    opened = [(p.rnd, {}), (b"r1", {0: p.tag(1, 1, 0, "last", b"r1")})]
    return p.store(opened=opened) is True


@row("_leaders_ring",
     'h.min() < 0 or h.max() > 1 or h.sum() > n.z.omega',
     'h.sum() > n.z.omega')
def leaders_ring():
    """The coordinator sends a hint row of 1 and -1, whose sum stays within omega while two hints are applied."""
    import _leaders_ring as m
    n, np = m.World(), m.np
    rho, t, z = b"r", np.zeros((2, 4), np.int64), np.zeros((1, 4), np.int64)
    h = np.array([[1, -1, 0, 0], [0, 0, 0, 0]])
    top = m.fips.high_bits(np.zeros((2, 4), np.int64))
    w1 = np.where(h, (top - 1) % 16, top)
    ct = n.challenge(n.public(rho, t), m.formatted(b"", b"m"), w1)[0]
    return bool(n.verify(rho, t, b"", b"m", (ct, z, h)))


@row("_lines_inputs",
     'one_place=len(set(at)) == len(at) and all(0 <= x[1] for x in at))',
     'one_place=len(set(at)) == len(at))')
def lines_inputs():
    """The coordinator hands out a profile whose places name line 0 and line -1, which are the same line of a one-line code."""
    import _lines_inputs as m
    n = m.World()
    P = dict(N=3, f=2, S=[0, 1, 2], use="block", code=m.ones(3), m=m.Q, turns=[[0, 1, 2]], places=[(0, 0), (0, -1)], widths=[6], r=10, r2=10, eta=4, tau=1)
    return m.Holder(n, 0).take(P=P) is not None


@row("_link_key",
     's.must(len(ds) == len(s.pro["dealers"]) and all(d in range(s.W.G.M) for d in ds))',
     's.must(len(ds) == len(s.pro["dealers"]))')
def link_key():
    """The coordinator names dealer -6, which aliases corrupt holder 1 among seven, so one cheater fills two dealer places."""
    import _link_key as m, _inputs_kit as k
    W = m.World(k.Net(0), dealers=(0, 1, -6))
    p = W.p[0]
    salts = [p.salt()] + [bytes(64)] * 6
    return p.join(way="link", salts=salts) is not None


@row("_local_inputs_sign",
     's.must(blind_sum=len(sums) == 2 and np.shape(sums[0]) == np.shape(A["mine"][0]) and np.shape(sums[1]) == np.shape(A["mine"][1]) and not ((sums[0] + A["mine"][0]) % Q).any()',
     's.must(blind_sum=not ((sums[0] + A["mine"][0]) % Q).any()')
def local_inputs_sign():
    """The coordinator sends an empty first blind sum, so the honest signer skips its zero test and releases."""
    import _local_inputs_after as m
    net = m.World(0, sym=False)
    G = m.Group(net, check="blinds")
    G.approve(b"m")
    for _ in range(20):
        rid = G.batch()
        att = (rid, 0)
        if rid and att in G.p[5].atts:
            G.sign(att, stop="check", inside=True)
            A = G.p[1].atts.get(att, {})
            if A.get("step") == "sums":
                return G.p[1].sums(att=att, sums=[m.np.zeros(0, m.np.int64), -m.np.array(A["mine"][1]) % 16]) is not None
            G.close(att)
    return False


@row("_log_carrier_lib",
     'k[8] == ECHO and k[9] == 1 and v[1]',
     'k[8] == ECHO and v[1]')
def log_carrier_lib():
    """A cheating member echoes the deal at stages 1 and 2, so that one member counts as two echoes."""
    import _log_carrier_more as m
    w = m.World(m.Wire(0)).open()
    d = w.new_deal()
    w.write(w.sid, m.ENTRY_DEAL, d, to=[1])
    for st in (1, 2):
        w.P[1].on_frame(w.P[3].vk, w.lie(3, 1, m.ECHO, st, m.digest(b"entry", d)))
    return w.sid in w.P[1].held


@row("_log_links_parties",
     'max(name[2:]) >= len(com) or min(name[2:]) < 0',
     'max(name[2:]) >= len(com)')
def log_links_parties():
    """A corrupt last member frames a second, different message from position -1, which aliases its own position."""
    import _log_links_parties as m
    n = m.Links(0); D = sorted((m.disk(n, "plain") for _ in range(2)), key=lambda d: d["vk"]); com = tuple(d["vk"] for d in D)
    p = m.Process(n, D[0]); p.join(sid=b"session", committee=com)
    p.frame(sender=com[1], name=(b"session", "deal", 1, 0), body=b"a")
    return bool(p.frame(sender=com[1], name=(b"session", "deal", -1, 0), body=b"b"))


@row("_menu_modules_parties",
     'lists[s.i] == (s.cm, H(s.piece)) and all(len(lists[j][0]) == PLACES for j in s.S)',
     'lists[s.i] == (s.cm, H(s.piece))')
def menu_modules_parties():
    """The coordinator lists an empty vector of commitments for the corrupt member, which the honest party takes at List."""
    import _inputs_kit as k, _menu_modules_parties as m
    p = m.Proc(k.Net(0), 0, {1: b"k"}, {})
    kid = p.take(desc=dict(version=m.VERSION, form="b20", T=2, N=2, rows=[2]))
    p.disk.update(share=[1, 2, 3], os=(b"s", [0] * m.K))
    p.disk["anchors"]["first"] = (m.mat(m.NA, m.K, m.Q, 1), [0] * m.NA)
    end = dict(name=b"n" * 32, tseed=b"t", os=p.disk["os"], share=[1, 2, 3], to=1)
    p.disk["gave"][end["name"]] = end
    p.hold(1, dict(end, digit=1))
    r = m.Run(p)
    n0, _ = r.start(task=dict(kid=kid, S=[0, 1], anchor="first", hashed=False, host=1))
    u = r.upload(nonces={0: n0, 1: b"x"}, names={1: end["name"][:16]})
    return r.listed(ct=u["ct"], sd=u["diff"], lists={0: (u["cm"], u["com"]), 1: ([], b"")}) is not None


@row("_menu_rounds_coins",
     'if len(sums) != len(s.wait) or any(not 0 <= int(t) < P for t in sums)',
     'if len(sums) != len(s.wait)')
def menu_rounds_coins():
    """The coordinator opens the zero inverse of coin 2 as the unreduced integer P, so the test that it is not zero passes."""
    import _inputs_kit as k
    import _menu_rounds_coins as m
    net = k.Net(0, ())
    e = m.Engine(net, [0, 1], lambda e: {("s", 2, m.INVERSE): 0})
    p = {i: m.Maker(net, i, e, i > 1) for i in m.S}
    sid = net.rng.bytes(16)
    got = {i: p[i].opens(sid=sid, blocks=[0, 1]) for i in m.S}
    while got[0] is not None and not isinstance(got[0], str):
        hit = [n for n, (c, x) in enumerate(p[0].wait) if c == 2 and x == (0, m.R)]
        sums = m.obj(int(t) + m.P * (n in hit) for n, t in enumerate(sum(got.values()) % m.P))
        got = {i: p[i].program(sums=sums) for i in m.S}
        if hit:
            return got[0] is not None
    return False


@row("_menu_rounds_finished_parties",
     'if not all(0 <= b < len(r["blocks"]) for b in bs):',
     'if False:')
def menu_rounds_finished_parties():
    """The coordinator asks an honest maker to vote for block -1, which aliases the last block of a voted list."""
    import _menu_rounds_finished_parties as m
    n = m.Earth(0)
    pool = m.Make(n, tuple(range(5)), "voted", 2, (160, 52), (3, 4))
    if not pool.ok:
        return False
    r = dict(pool=pool.sid, row=1, S=(1, 3, 4), sigma=bytes(8), e=0, apart=1, blocks=[[0, 1]])
    n.ps[2].allowed.append(r)
    return n.ps[2].vote(ask=r, bs=[-1]) is not None


@row("_mobile_rule_flows",
     'if 1 <= j <= min(len(ops), len(desc["lines"])) and s.net.valid(ops[j - 1]',
     'if 1 <= j <= len(ops) and s.net.valid(ops[j - 1]')
def mobile_rule_flows():
    """The coordinator hands a longer list of operators, and a word for a line beyond the list counts as a confirmation."""
    import _mobile_rule_flows as m
    w = m.World()
    op = m.hosts(w, 1)[0].op
    ks = [w.pair("sig") for _ in range(4)]
    ops, key, d = [vk for _, vk in ks], ("F", ks[0][1]), dict(lines=[(1,), (2,), (3,)])
    words = [(j, ops[j - 1], m.H(d), w.sign(ks[j - 1][0], "confirm", j, m.H(d), ("move", key[1]))) for j in (1, 2, 4)]
    try:
        op.confirmed(d, ops, words, "all_confirm", "move", key)
    except m.Refused:
        return False
    return True


@row("_moulin_chain_people",
     'base(K and 0 < number < 256 and 0 < number % 128 <= len(K[1])); line',
     'line')
def moulin_chain_people():
    """A fallen holder of the last line signs number 0, which aliases its own line, and sends a point there."""
    import _moulin_chain_plays as m
    net = m.Net(0)
    w = m.World(net, m.PLAN)
    w.fall(m.K1, "d"), w.see(8)
    lead = m.Lead(w.p[m.K1, "a"])
    run = lead.begin(w.desc(m.K1))
    lead.take(**m.send(w.p[m.K1, "d"], lead, run, 0, ("point", 5)))
    return 0 in lead.runs[run]["points"]


@row("_moulin_chain_place",
     'K = s.target() if move else s.desc; base(0 < lead <= len(K[1]))',
     'K = s.target() if move else s.desc')
def moulin_chain_place():
    """The holder of the last line of the own list signs an invitation with lead 0, which wraps around to its own line."""
    import _moulin_chain_world as m
    net = m.Net(0)
    w = m.World(net, ["abcd0", "abcd", "abce", "abef"])
    w.see(8)
    c, d = w.p["abcd", "c"], w.p["abcd", "d"]
    run, inv = b"run", (1, 2, 3)
    sig = net.sign(d.keys.sk, "invitation", run, c.i, False, inv)
    return c.channel(run=run, move=False, invited=inv, lead=0, sig=sig) is not None


@row("_moulin_chain_view",
     'all(1 <= j <= len(inv[side][1]) and ((side, j) in I.joined[rid] or I.theirs(inv[side][1][j - 1]))',
     'all((side, j) in I.joined[rid] or I.theirs(inv[side][1][j - 1])')
def moulin_chain_view():
    """A corrupt coordinator hands in a key generation task whose set holds the number 0, which wraps to the adversary's last line and would seal the whole secret to it."""
    import _moulin_chain_view as m
    net, lines = m.Net(0), []
    for x in "wxyz":
        dk, ek = net.pair("kem")
        net.tell(dk)
        lines.append((x, ek, None, None))
    I = m.Ideal(net)
    task = dict(inv=dict(kind="keygen", old=(m.H("setting"), tuple(lines)), new=None, name=None, lead="c"), S=(0,), S2=(), pk=None, nonces=())
    return I.finish(task) is not None


@row("_moulin_hosts_host",
     'own["i"] in S and 1 <= S[0] and S[-1] <= N',
     'own["i"] in S and S[-1] <= N')
def moulin_hosts_host():
    """The coordinator pads the signer set of a batch with indices 0 and below, so fewer than T real lines would sign."""
    import _moulin_hosts_people as m
    w = m.World(m.Net(0), "majority")
    on = w.make(w.name("abcdX", 3, 0))
    S = [-3, -2, -1, 0, 1]
    task = dict(form="majority", desc=m.dh(on["desc"]), name=on["name"], kh=m.kh(on["pub"]), S=S, W=S)
    return w.op["a"].host.batch(task=task) is not None


@row("_moulin_large_parties",
     'if 0 <= j < len(L) and s.net.valid',
     'if j < len(L) and s.net.valid')
def moulin_large_parties():
    """The coordinator leaves out holder 0's report and sends a copy of holder M-1's report under the number -1."""
    import _moulin_large_parties as m
    net = m.Net(); w = m.World(net); rep = w.reports()
    rep = {j: x for j, x in rep.items() if j} | {-1: rep[w.p.M - 1]}
    return bool(m.Publisher(net, w.p, ("run", "own")).publish(kid=w.kid, rho=w.key.rho, t=w.key.t, reports=rep))


@row("_moulin_lead_party",
     'S[0] >= 1 and S[-1] <= sh["N"]',
     'S[-1] <= sh["N"]')
def moulin_lead_party():
    """The coordinator hands party 1 a task whose list starts at line -1, an alias of the last line."""
    import _moulin_lead_world as m
    net = m.Net(0)
    w = m.World(net, 3, 5)
    sk, lk, S = w.lead.sk, w.lead.lk, [-1, 1, 2, 3]
    task = dict(desc=m.H(w.desc), name=w.name, pk=w.pk, S=S, W=S, G=S)
    chan = w.greet(1, sk, lk)
    return w.m[1].open(fr=m.frame(net, sk, 0, chan, lk, m.H(task), 0, 0, task, 1)) is not None


@row("_moulin_options_keys",
     '0 <= task["K"] and d["T"] <= task["W"] <= len(S)',
     'd["T"] <= task["W"] <= len(S)')
def moulin_options_keys():
    """The coordinator sends an honest party a task with K = -1, so the last masks alias values of the key."""
    import _moulin_options_keys as m
    W = m.World(0)
    C = W.committee(3, 3, [1], ["sign"])
    t = dict(dsc=m.H(C["dsc"]), name=C["name"], kh=C["kh"], opts={"sign"}, S=[1, 2, 3], W=3, K=-1, pairs=[])
    return C["p"][2].task(chan=b"c", task=t) is not None


@row("_moulin_options_party",
     'rising(S) and s.j in S and S[0] >= 1',
     'rising(S) and s.j in S')
def moulin_options_party():
    """The corrupt coordinator sends an honest party a signer list with the index -1 beside its own, so one cheater would count twice."""
    import _moulin_options_world as m
    W = m.World(0).start(3, 1, (), ())
    return W.p[1].task(bid=b"batch x", name=m.first(set(), False, ""), S=(-1, 1, 2), K=1) is not None


@row("_moulin_tracked_inputs_checks",
     '{"bits": ((0 <= b) & (b <= 1)).all()}',
     '{"bits": (b <= 1).all()}')
def moulin_tracked_inputs_checks():
    """The coordinator announces a test bit of -1 in a batch, and an honest party takes it as a bit."""
    import _moulin_tracked_inputs_party as m
    p = m.Signer(None, m.World(0))
    p.kind, p.E, p.R = "batch", {3: {}}, {3: dict(sums=dict(bits=m.np.array([-1, 1])))}
    try:
        p.sums(3)
        return True
    except m.Refused:
        return False


@row("_moulin_tracked_inputs_lead",
     's.need(piece_digest=lambda: len(m["add"]["d"]) == len(s.serving(j)) and all(',
     's.need(piece_digest=lambda: all(')
def moulin_tracked_inputs_lead():
    """A corrupt party sends a single row of d, so only the piece digest of the first live attempt is checked."""
    import _moulin_tracked_inputs_lead as m
    l, j = m.Lead(m.World()), 1
    L, l.kind, l.run, l.views = l.L, "batch", b"run", [m.H(k) for k in range(5)]
    l.R = {3: {"sums": {"bits": m.np.ones(l.L.attempts, m.np.int64)}}}
    A, (a, k) = l.live(), next(iter(l.serving(j).items()))
    e, d = dict(pads={x: m.H("pad", x) for x in A}, piece={x: m.H("com", x) for x in A}, share=b"s"), m.np.zeros((1, 4), m.np.int64)
    pieces = [m.H("false", i) for i in range(L.attempts + L.audited)]
    pieces[k] = m.H("piece", d[0], e["pads"][a], e["piece"][a])
    l.M, l.E = {3: {j: {"lead": {"pieces": pieces}}}}, {5: {j: e}, 2: {j: {"coins": [m.H("coin", l.run, 0, j, e["share"])]}}}
    try:
        l.finding(5, j, dict(entry=e, add=dict(d=d), lead={}, to={}, peer={}))
    except m.Refused:
        return False
    return True


@row("_moulin_turns_place",
     'base(all(0 < j <= len(inv["old"][1]) for j in task["S"]) and all(0 < j <= len(inv["new"][1]) for j in task["S2"]) and len(task["S"]) >= sizes(inv["old"])[1] and',
     'base(len(task["S"]) >= sizes(inv["old"])[1] and')
def moulin_turns_place():
    """The fallen coordinator sends a batch task whose signers include index 0, an alias of its own last line."""
    import _moulin_turns_plays as m
    w = m.World(m.Net(0), [m.K1], [(m.K1, "a")], leads=False).to(5)
    inv, chans = m.batch(w, m.K1, "a")
    task = dict(inv=inv, S=(0, 2, 3), S2=(), pk=None, salt=b"x")
    return bool(w.p[m.K1, "b"].task(chan=chans["old", 2], task=task))


@row("_named_relation",
     '(len(w["mu"]) < len(st["link"]) or any(v % PP for v in left))',
     'any(v % PP for v in left)')
def named_relation():
    """The prover sends no link masks mu and pledges the shorter message, so its E is never tied to the stated link."""
    import _named_relation as m
    st, w = m.deal("65, 8 of 8", 1)
    w["mu"] = []
    m.seal(st, w)
    return "link" not in m.check(st, w)


@row("_names_noclock_inputs",
     'len(d.binds) != len(d.attempts) or not all(len(a) == 2 for a in d.attempts): raise Refused("request")',
     'len(d.binds) != len(d.attempts): raise Refused("request")')
def names_noclock_inputs():
    """The coordinator sends a batch whose one attempt lists three parts (K1, F1, K2) with one binding, so K2 escapes the pair tests."""
    import _names_noclock_inputs as m
    w = m.World(m.Net(0))
    a = w.ideal(w.request(parts=[("K", 0), ("K", 0), ("F", 0)]))
    q = w.request() | dict(attempts=((a[0], a[2], a[1]),), binds=(None,))
    out = w.ask(2, q)
    return bool(out and "rid" in out)


@row("_nilas_helped",
     'assert len(pads) == len(s.D) and [x[0] for x in pads] == s.cms and s.links_pass(0, links), "links"',
     'assert [x[0] for x in pads] == s.cms and s.links_pass(0, links), "links"')
def nilas_helped():
    """The coordinator sends cms and ops one entry short, dropping the last place's pad from the check."""
    import _nilas_helped as m
    row, D = m.Row("ahead", m.path(2), (1, 2), (1, 7, 49, 55), 10, 10, 14800, 48800), (0, 1, 2)
    l = m.List(row, 3)
    rs = [m.Run(l, i, D, b"terms", m.G("fresh", i)) for i in D]
    got = [r.invite() for r in rs]
    led = {g: x for _, d in got for g, x in d.items()}
    us, dgs = [u for u, _ in got], [led[g][0] for g in range(len(row.fam.groups))]
    sh = [r.share(us, dgs, {g: led[g][1].get(r.i) for g in r.own}) for r in rs]
    cms, total = [c for c, _ in sh], row.unpack([b for _, b in sh], 6, m.Q)
    ops = [r.open(cms[:2], total)[0] for r in rs[:2]]
    try:
        return rs[0].finish(ops, [rs[x].link[1] for x in row.fam.X]) is not None or True
    except AssertionError:
        return False


@row("_nilas_options",
     'base(s.up and rising(cert["S"]) and all(1 <= i <= len(s.raw["keys"]) for i in cert["S"]) and len(cert["S"]) == len(cert["vouches"]) == v.T)',
     'base(s.up and rising(cert["S"]) and len(cert["S"]) == len(cert["vouches"]) == v.T)')
def nilas_options():
    """A cheater holding key 2 vouches twice, once as index 0 (which wraps to key 2), to meet T=2 alone."""
    import _nilas_options as m
    n = m.Toy(0)
    keys = [n.pair("sig") for _ in range(2)]
    raw = dict(T=2, keys=tuple(vk for _, vk in keys))
    ver = m.Verifier(n, "verifier", m.form(), raw)
    v, S, pk, terms = ver.view(ver.form), (0, 2), b"pk", (1, 9)
    x = n.sign(keys[1][0], v.ctx, (v.lid, S, pk, terms))
    sig = (bytes(48), m.np.full((5, 256), m.G1), m.np.zeros((6, 256), m.np.int64))
    return ver.takes(cert=dict(S=S, pk=pk, terms=terms, vouches=[x, x]), msg=b"m", sig=sig) is not None


@row("_nilas_periods",
     '0 < v["y"] < Squares.n and',
     '0 < v["y"] and')
def nilas_periods():
    """The cheater sends a vouch whose y equals the modulus and whose z is zero, so both sides of the check become zero."""
    import _nilas_periods as m
    vk, _ = m.Squares.keygen(bytes(64), m.Squares.E)
    return bool(m.Squares.verify(vk, 0, m.VOUCH, b"never approved", dict(e=0, y=m.Squares.n, z=0)))


@row("_nunatak_hosts_host",
     'base(i in range(3) and len(list) == 3',
     'base(len(list) == 3')
def nunatak_hosts_host():
    """The coordinator gives a host a job at index -1 on a list whose last entry is the host's own key."""
    import _nunatak_hosts_host as m
    n = m.Land(0)
    h = m.Host(n, "h0")
    name = h.job(list=(m.H("x"), m.H("y"), h.ik), i=-1)
    return name is not None and any(j["i"] == -1 for j in h.jobs.values())


@row("_nunatak_hosts_owner",
     'and h["num"] > x["born"] and number in range(3))',
     'and h["num"] > x["born"])')
def nunatak_hosts_owner():
    """A corrupt holder 2 takes its handing and then asks for it again under number -1, which aliases number 2."""
    import _nunatak_hosts_net as m
    n = m.Land()
    A, O = m.born(n, 2)
    A.start(O), A.expect(O)
    O.hand()
    first = A.string(O, 2)
    hello = A.h[2].hello(owner=O.vk)
    return bool(first and O.send(number=-1, **hello))


@row("_packed_pingo",
     '1 <= K <= r["K"] and s.members(k, S, r["T"]) and s.i in S and',
     's.members(k, S, r["T"]) and s.i in S and')
def packed_pingo():
    """The coordinator asks an honest Pingo signer to start a pool with K=1000 attempts per block, far above the row's cap."""
    import _packed_plays as m
    n = m.Game()
    g = m.pingo(n)
    salts = [g.ask(i, "salt", gid=g.gid) for i in g.all]
    return bool(g.ask(2, "start", gid=g.gid, S=g.all, K=1000, salts=salts, workers=m.TEAMS, file=b""))


@row("_pingo_variants",
     'if roots is not None:',
     'if roots:')
def pingo_variants():
    """The coordinator sends an empty list of roots and no paths, so no parcel is checked against a dealer's root."""
    import _pingo_variants as m
    k = m.Keys(m.World(0), 3, ("listed",))
    k.begin()
    msg = k.second(1) | dict(roots=[], paths={})
    return k.p[1].two(**msg) is not None


@row("_pooled_engine_checks",
     'pledges_open=lambda: len(openings) == len(s.pledges) and all(',
     'pledges_open=lambda: all(')
def pooled_engine_checks():
    """The coordinator adds an opening with no pledge, which cancels the sums."""
    import _inputs_kit as i, _pooled_engine_checks as m
    net = i.Net(0)
    net.sealed, net.proved = {}, set()
    k = m.Kits(b"k", m.Row(3), 1, (1, 1, 1), 1)
    s = m.Signer(net, 0, b"pool", m.Row(3), k.shares[0], k.ranges, None)
    s.input()
    t = s.prove(sums=[0] * len(k.total["masks"]))
    s.check(ts=[t])
    o = s.open(pledges=[s.pledge(report=[0] * 4)])
    return s.finish(openings=[o, [bytes(32), [-x % m.P for x in o[1]]]]) is not None


@row("_pooled_levers_inputs",
     'if not s.ready or nonce in s.nonces or not 0 <= nonce < len(s.k["fronts"]) or s.searches[search] != "free"',
     'if not s.ready or nonce in s.nonces or s.searches[search] != "free"')
def pooled_levers_inputs():
    """The coordinator reveals nonce -1, which aliases the last front of the pool."""
    import _inputs_kit as k
    import _pooled_levers_inputs as m
    net = k.Net(0)
    net.secret = {}
    s = m.Signer(net, 0, 3, None)
    s.ready, s.k, s.searches, s.spares, s.id, s.view = True, {"fronts": [0]}, ["free"], ["free"], b"i", b"v"
    return s.reveal(nonce=-1, search=0, spare=0, message=b"m") is True


@row("_quantum_graupel_hosts",
     'own_key=1 <= index <= len(c["keys"]) and s.net.public(dk) == c["keys"][index - 1]',
     'own_key=s.net.public(dk) == c["keys"][index - 1]')
def quantum_graupel_hosts():
    """The coordinator gives a host index 0 and lists the host's own key last, so that keys[-1] matches."""
    import _quantum_graupel_hosts as m
    n = m.Wire(0)
    h = m.Host(n, "A")
    h.draw(place="p", kind="make", order=0)
    ek = h.show(place="p")["ek"]
    c = dict(T=2, order=0, keys=[m.H("other"), ek])
    try:
        h.admit("p", c, 0)
    except m.Refused:
        return False
    return True


@row("_renewal",
     'if kid not in s.loaded or len(S) != s.T or len(set(S)) != s.T or s.i not in S:',
     'if kid not in s.loaded or len(set(S)) != s.T or s.i not in S:')
def renewal():
    """The coordinator asks an honest place of a 2-of-4 key to form its entry for a set that names another place twice."""
    import _renewal as m
    n = m.World()
    p = m.Place(n, m.Machine(n, "m"))
    keys = dict(ek=[p.ek] + [m.H("e", j) for j in range(3)], vk=[p.vk] + [m.H("v", j) for j in range(3)])
    p.bind(dict({"class": "24w1"}, plan=(1,), key=m.H("k"), slot=0, order=0, a=0, parent=None, **keys), None)
    kid = m.H("id")
    p.write(kid, {}, dict(sid=m.H("s"), salt=m.H("t"), own=m.H("o"), seeds={}), m.const(1, 2))
    p.load(kid=kid, acks={})
    return bool(p.keys(kid=kid, S=(0, 1, 1)))


@row("_rime_fixed",
     's.base(opens=len(sds) == len(st["S"]) == len(st["cms"]) and all(opened(gid, l, sd, R["K"])[0] == cm for l, sd, cm in zip(st["S"], sds, st["cms"])))',
     's.base(opens=all(opened(gid, l, sd, R["K"])[0] == cm for l, sd, cm in zip(st["S"], sds, st["cms"])))')
def rime_fixed():
    """The coordinator hands an honest signer fewer openings than there are signers, so one commitment goes unchecked."""
    import _rime_fixed_run as m
    n = m.Scene(0, full=True)
    g, S, msg = m.born(n), (0, 1, 2), b"short"
    who = [g.dev[i] for i in S]
    for x in who:
        x.approved.add((g.gid, S, msg))
    hd, cms, sw = zip(*[x.commit(gid=g.gid, salt=bytes(32)) for x in who])
    sds = [x.reveal(gid=g.gid, hd=a, S=S, cms=cms, total=sum(sw) % 1024, msg=msg) for x, a in zip(who, hd)]
    return who[2].sign(gid=g.gid, hd=hd[2], sds=sds[:2]) is not None


@row("_robust_box_parties",
     'if g["tuple"] == u and 1 <= g["i"] <= len(old["vks"]) and s.net.valid(old["vks"][g["i"] - 1]',
     'if g["tuple"] == u and s.net.valid(old["vks"][g["i"] - 1]')
def robust_box_parties():
    """The coordinator hands the one gift of corrupt member 4 twice, as giver 4 and as giver 0, so that an honest member erases its share."""
    import _robust_box_parties as m
    w = m.World(m.Box()); own = w.new(4, (1, 2, 3, 4)); new = w.make(own, (w.name, m.digest(w.record)), 3, 1)
    t = w.task("move", new=new, approve=False); u = dict(task=t)
    g = dict(tuple=u, digests=[], sig=w.net.sign(w.hosts[4].ids[w.record["label"]][0], "given", u, []))
    name = m.name_of(m.H("moved", u), [m.ZERO])
    acks = [w.net.sign(h.ids[new["label"]][0], "stored", name, m.digest(new)) for h in own.values()]
    return w.send(w.hosts[1], "erase", task=t, given=[dict(g, i=4), dict(g, i=0)], entries=[m.ZERO], acks=acks) is not None


@row("_robust_inputs_lead",
     'return who if len(pre["took"]) != len(pre["sent"]) or replay(s.net, A, s.prof, who, pre["took"]',
     'return who if replay(s.net, A, s.prof, who, pre["took"]')
def robust_inputs_lead():
    """A corrupt holder signs a view whose list of sent messages stops after the first round, so later rounds are never replayed."""
    import _robust_inputs_blame as m
    import _robust_inputs_small as w
    g = m.honest(w.World(0))
    g.prepare()
    p, J = g.P[1], m.Judge(g.net, g.A, g)
    x = p.view(name=next(iter(p.batches)))
    x["pre"]["sent"] = x["pre"]["sent"][:1]
    x["sig"] = p.sign("view", g.runs[0], m.H(g.A.enc(x["pre"])))
    return J.replay(who=1, vk=p.vk, **x) is None


@row("_robust_inputs_party",
     'holds=rising(L) and req["kap"] >= 1 and len(L) >= max(2 * (s.f + req["kap"]) - 1, s.T * (PARTS[kind] == "ax")))',
     'holds=rising(L) and len(L) >= max(2 * (s.f + req["kap"]) - 1, s.T * (PARTS[kind] == "ax")))')
def robust_inputs_party():
    """A coordinator asks an honest holder to join a key generation batch with kap zero."""
    import _robust_inputs_small as w
    import _robust_inputs_lists as m
    g = m.group(w.World(0))
    p = g.P[g.good[0]]
    L = list(range(1, p.N + 1))
    req = dict(kid=g.kid, runs=g.runs, L=L, kap=0, kind="gen", count=1, R=[], bits=None, salts=[p.salt(kid=g.kid) if l == p.j else b"" for l in L])
    try:
        return bool(p.join(req=req))
    except m.Refused:
        return False


@row("_robust_keygen_party",
     'all(1 <= h["i"] <= len(s.vks) and s.net.valid(s.vks[h["i"] - 1], h["sig"], "hello"',
     'all(s.net.valid(s.vks[h["i"] - 1], h["sig"], "hello"')
def robust_keygen_party():
    """The coordinator lists index 0 with a hello that the corrupt holder of the last key signs with its own key."""
    import _robust_keygen_lead as m
    net = m.World(0, ())
    c = m.Committee(net)
    hs = [c.hosts[i].hello(via="coordinator", task=c.task) for i in (1, 2, 3)]
    n = net.rng.bytes(32)
    h0 = dict(i=0, nonce=n, sig=net.sign(c.sk[4], "hello", c.task, 0, n))
    try: out = c.hosts[2].procs[-1].start(via="coordinator", M=[0, 1, 2, 3], hellos=[h0] + hs)
    except m.Refused: return False
    return out is not None


@row("_robust_lots_party",
     'all(l != s.i and 1 <= l <= s.N and s.good(l, j["sig"]',
     'all(l != s.i and s.good(l, j["sig"]')
def robust_lots_party():
    """Corrupt party 10 signs a second join under index 0, which reads its own key, so it counts twice toward the joins party 1 needs."""
    import _robust_lots_plays as p
    import _robust_lots_values as v
    net = v.Forms(0, ())
    r = p.Run(net, p.values(10, "A"), (8, 9, 10))
    lives = r.ask("hello")
    joins = r.ask("join", lives=[lives.get(i) for i in r.all])
    c = r.p[10]
    J = {l: joins[l] for l in range(2, 7)} | {0: dict(keys=joins[10]["keys"], sig=c.sign("join", c.sid, 0, joins[10]["keys"]))}
    return r.p[1].host("lead", "deal", dict(joins=J)) is not None


@row("_robust_paper_holder",
     'j not in who and all(l in range(1, prof["N"] + 1) for l in who) and rising(who)',
     'j not in who and rising(who)')
def robust_paper_holder():
    """A cheater puts a value at holder index 0 into a certificate, signed under its own key through claims[-1], so that the fit names holder 4."""
    import _robust_paper_holder as m
    n = type("Net", (), {"valid": lambda s, *a: True})()      # ideal signatures: the corrupt holder N signs for index 0, which claims[-1] reads
    prof = dict(N=4, f=1, claims=("k1", "k2", "k3", "k4"))
    vals = ((0, m.P - 1, "g"), (2, 1, "g"), (4, 7, "g"))      # the line l - 1 through 0, 1 and 2 leaves holder 4 off
    return bool(m.certificate(n, prof, "kid", (1, "sm", "sig", vals)))


@row("_robust_paper_keys",
     'if 1 <= j <= s.prof["N"] and s.n.valid(s.prof["claims"][j - 1], g, "link", "stored", j, s.j, kid0(s.prof, su), k)}',
     'if s.n.valid(s.prof["claims"][j - 1], g, "link", "stored", j, s.j, kid0(s.prof, su), k)}')
def robust_paper_keys():
    """The coordinator hands holder 1 the set-up report of corrupt holder 4 twice, once under place 0, which reads the last key of the list."""
    import _robust_paper_lead as m
    n = m.World(0, []); c = m.Lead(n); h = c.H[1]; k0 = m.kid0(c.prof, c.su)
    w = {j: (True, n.sign(c.H[4].sk, "link", "stored", j, 1, k0, True)) for j in (4, 0)}
    try: h.gather(su=c.su, words=w)
    except m.Refused: pass
    return bool(h.disk["setups"][c.su].get("result"))


@row("_robust_pingo_lead",
     'if not (sorted(got[i]["y"]) == audited and all(pub.L.short(centred(y), centred(middle(i, k) - pub.L.image(y)), len(S)) for k, y in got[i]["y"].items())):',
     'if not all(pub.L.short(centred(y), centred(middle(i, k) - pub.L.image(y)), len(S)) for k, y in got[i]["y"].items()):')
def robust_pingo_lead():
    """A cheating signer answers an audit with no nonces at all, so the audited nonce goes unchecked."""
    import _robust_pingo_liar as m
    net = m.World()
    K = m.group(net, C=(4, 5))
    m.lies(K, 4, reveal=lambda s, l, msg, run: dict(run(), y={}))
    L = m.Liar(net, K)
    L.audits = 1
    p = L.made_pool()
    return L.scored(p, 0) is not None


@row("_room_inputs_rime",
     'base(len(want) == len(st["flags"]) and all(b in (0, 1) for b in want) and sum(want) <= 4, "V17")',
     'base(len(want) == len(st["flags"]) and sum(want) <= 4, "V17")')
def room_inputs_rime():
    """A coordinator asks for responses with want=[-1,1,1,1,1,1,0,0]: the sum is 4, but -1 also counts as a request, so six masked responses are released."""
    import _inputs_kit as k
    import _room_inputs_rime as m
    net = k.Net(0)
    s = m.Signer(net, 1)
    s.gid, s.L, s.keys = b"g", 1, {1: b"k"}
    z = m.np.zeros
    s.host[b"h", b"g", 1] = dict(stage=3, flags=[True] * 8, y=z((8, 11, 256), m.np.int64), W={j: z((5, 256), m.np.int64) for j in range(8)}, S=[1], lb=b"l")
    out = s.respond(hd=b"h", want=[-1, 1, 1, 1, 1, 1, 0, 0])
    return out is not None and len(out) > 4


@row("_rows_move_rings",
     'return vk in n.sks and sig == flow(32, "sig", n.sks[vk], m)',
     'return sig == flow(32, "sig", n.sks.get(vk), m)')
def rows_move_rings():
    """A cheater presents a key that was never issued, with a signature made under no secret key."""
    import _rows_move_rings as m
    net = m.Net(m.Shape(4, sym=16), m.np.random.default_rng(1))
    vk, msg = m.flow(32, "vk", b"never issued"), b"claims"
    return net.valid(vk, msg, m.flow(32, "sig", None, msg))


@row("_sealed_glaze",
     'must(y["c"][k] is not None, len(scores) == len(s.S), all(j in scores for j in s.S), scores.get(s.i) == n.val(y["o"][k])',
     'must(y["c"][k] is not None, scores.get(s.i) == n.val(y["o"][k])')
def sealed_glaze():
    """The coordinator adds a score under a name outside the set, chosen so that the sum falls in the window."""
    import _sealed_glaze as m
    row, net = dict(form="stock", T=3, N=3, f=2, n=2, K=2, level=866, B=0.2, dev=(107500, 21750), grid=1, size=0), m.Net2(0)
    net.bad, net.born, net.honest, net.dealer = {3}, {3}, 2, m.Dealer(net, 0)
    e = net.dealer.deal(row, "sealed")
    hosts = {j: m.Host(net, j, j == 3) for j in e}
    [h.take(e[j]) for j, h in hosts.items()]
    L = m.Lead(net, hosts).open().run().commit(0)
    L.approve(b"m")
    o, = L.score(L.shifted(0, b"m"))
    asked = L.call(0, 0, o[0])[0]
    try:
        return bool(L.p[1].plain.Pr(m.ZERO, asked["pid"], 0, 0, asked["scores"] | {99: (row["level"] - sum(asked["scores"].values())) % m.P}))
    except m.No:
        return False


@row("_sealed_layer_hosts",
     'len(set(t["W"])) == len(t["W"]) >= d["T"])',
     'len(t["W"]) >= d["T"])')
def sealed_layer_hosts():
    """The coordinator sends a batch task whose signer list names party 2 twice, so three entries stand for two signers."""
    import _sealed_layer_world as m
    n = m.View(0)
    g = m.Group(n, "K")
    g.keygen()
    t = g.task() | dict(W=(2, 2, 3))
    return g.p[2].start(chan=1, task=t) is not None


@row("_second_graupel",
     'ek = com["keys"][number - 1] if 1 <= number <= len(com["keys"]) else None',
     'ek = com["keys"][number - 1]')
def second_graupel():
    """The coordinator asks a host to accept number 0, which aliases the last key of the committee list, its own place."""
    import _second_graupel_plays as m
    net = m.make(0, ())
    h = m.Host(net, "A1")
    ek = h.draw(kind="dealing", order=0, key=None)[0]["ek"]
    com = dict(T=2, order=0, keys=(m.H("foreign", 1), m.H("foreign", 2), ek))
    h.accept(com=com, number=0)
    p = h.disk["places"].get(ek)
    return bool(p) and p["com"] == com and p.get("number") == 0


@row("_second_graupel_sized",
     '1 <= number <= len(com["keys"]) and p["ek"] == com["keys"][number - 1]',
     'p["ek"] == com["keys"][number - 1]')
def second_graupel_sized():
    """The list puts an honest host's key last, and the cheater asks that host to join at number 0."""
    import _second_graupel_sized as m
    net = m.World(0)
    h = m.Host(net, "A1")
    ek = h.draw(kind="dealing", order=0, key=None)
    com = dict(T=2, order=0, keys=(b"x" * 32, ek))
    return h.join(com=com, number=0, kind="dealing", key=None) is True


@row("_second_gyre",
     'if not e or not e["link"] or not 1 <= point <= len(c["vks"]) or (e["vk"], e["ek"])',
     'if not e or not e["link"] or (e["vk"], e["ek"])')
def second_gyre():
    """The coordinator gives the last host a share at point 0, which aliases its own key at the end of the record."""
    import _second_gyre_plays as m
    n = m.make(0, ())
    hs = m.machines(n, "abcd", "")
    K = m.Held(hs, 10, key=m.H("k"))
    try:
        hs[3].first(record=K.record, point=0, name=m.H("n"), key=K.key, value=m.Lin(1))
    except m.Refused:
        return False
    return any(e["share"] and e["share"]["point"] == 0 for e in hs[3].disk["labels"].values())


@row("_second_nunatak_net",
     '{i for i, a in enumerate(links(d)) if i >= len(gates(d)) or n.drawn.get(a) != gates(d)[i] or',
     '{i for i, (a, g) in enumerate(zip(links(d), gates(d))) if n.drawn.get(a) != g or')
def second_nunatak_net():
    """The coordinator sends a move description that lists only two gate keys, and the judge is asked whether the third line is exposed."""
    import _second_nunatak_net as m
    net = m.Land(0)
    K, hs = m.scene(net, {2})
    mv = m.Move(K, 1, gate=lambda g: g[:2], skip=(2,))
    return mv.ok and 2 not in K.lines(mv.dh)


@row("_seed_anchor_parties",
     'for i, sig in votes.items() if 0 <= i < net.N) >= net.T',
     'for i, sig in votes.items()) >= net.T')
def seed_anchor_parties():
    """A corrupt party N-1 signs the finalize message once and sends it under place N-1 and place -1, so one signature counts twice toward T."""
    import types
    import _seed_anchor_parties as m
    msg = ("finalize", b"key", 0, b"false seed")
    net = types.SimpleNamespace(N=4, T=3, vk=("k0", "k1", "k2", "k3"), valid=lambda k, sig, *x: sig == (k, x))
    votes = {0: ("k0", msg), 3: ("k3", msg), -1: ("k3", msg)}      # one honest vote, and the cheater's signature twice
    return bool(m.client(net, *msg[1:], votes))


@row("_seeded_circuit",
     'return h.min() >= 0 and h.max() <= 1 and np.abs(z).max() < G1 - BETA and ct ==',
     'return np.abs(z).max() < G1 - BETA and ct ==')
def seeded_circuit():
    """The cheater signs with hint entries above one, which steer w1 to the value its challenge was made on."""
    import _seeded_circuit as m, _mldsa_plain as k
    p, rho, t, z, msg = m.Size(False), bytes(32), m.np.array([5, 7]), m.np.zeros(2, m.np.int64), b"forged"
    w1 = m.np.array([3, 4])
    ct = m.challenge(p.mu(p.pk(rho, t), b"", msg), w1)
    r1, r0 = k.Decompose((p.A(rho, z) - p.turn(p.ball(ct), m.power2round(t)[0] << m.D)) % m.Q)
    s = m.np.where(r0 > 0, 1, -1)
    h = (w1 - r1) * s % 16 + 16
    return bool(p.valid(rho, t, b"", msg, (ct, tuple(z.tolist()), tuple(h.tolist()))))


@row("_set_counts_parties",
     '0 <= min(set) and max(set) < s.c["N"]',
     'max(set) < s.c["N"]')
def set_counts_parties():
    """The coordinator asks an honest party to check its key on a set that names the party -1, which is out of range."""
    import _set_counts_parties as m
    n = m.World(0)
    ps = [m.Host(n, m.Disk(n.rng.bytes(32)), n.rng.bytes(32)) for _ in range(6)]
    d = dict(rows=(11,), sets=(), cd=m.TABLE.digest((11,)), keys=tuple(p.vk for p in ps))
    [(p.approve(d, "run"), p.start(did=m.H(d))) for p in ps]
    rec, bodies = m.made(n, d, n.rng.bytes(32), "protected", False)
    rec = rec | dict(lst=m.H(rec))
    [p.run.update(rec=rec, body=bodies[i]) for i, p in enumerate(ps)]
    cert = [p.finish(rec=rec) for p in ps]
    ps[0].load(kid=m.H("id", rec), cert=cert)
    try:
        return bool(ps[0].keys(row=11, set=(-1, 0, 1)))
    except m.Refused:
        return False


@row("_sets_inputs_holder",
     'j in lst and set(ent) == set(lst) and 0 <= terms["f"] and len(lst) > 2 * terms["f"]',
     'j in lst and set(ent) == set(lst) and len(lst) > 2 * terms["f"]')
def sets_inputs_holder():
    """The coordinator sends a holder terms with f = -1, so that fewer string holders than f + 1 would pass."""
    import _sets_inputs_others as m
    net = m.World(0)
    g = m.Group(net, 3, (), m.four())
    t = g.terms() | dict(f=-1)
    return g.p[0].start(terms=t, ent=g.ent, cts={}) is not None


@row("_sets_yedoma_party",
     'must(number.min(initial=0) >= 0 and i.max() < len(s.carried) and at.max() < n, "row")',
     'must(i.max() < len(s.carried) and at.max() < n, "row")')
def sets_yedoma_party():
    """The cheater asks a holder for the carried residue at number -1, which aliases the last carried part."""
    import _inputs_kit as k, _sets_yedoma_lead as m
    h = m.Holder(k.Net(), 2); h.take_profile(profile=m.profile()); h.carried = ["K"]
    return h.residue(number=m.np.array([-1])) is not None


@row("_shared_keys_parties",
     's.base(s.store and s.i in group and s.passes([group]), "key check at use")',
     's.base(s.store and s.passes([group]), "key check at use")')
def shared_keys_parties():
    """The coordinator asks party 1 to serve the key check on the set (2, 3, 4, 5), which does not hold it."""
    import _shared_keys_parties as m
    net = m.World(0)
    ms = [m.Machine(net) for _ in range(5)]
    d = m.describe(("stock", 5, 5, 3), ms)
    out = m.generate(net, d, ms)
    if not out:
        return False
    runs, rec, cert = out
    p = m.Process(net, ms[0])
    if not p.start(kid=m.H("id", rec), number=1, certificate=cert):
        return False
    return bool(p.serve(group=(2, 3, 4, 5)))


@row("_silent_norms_batch",
     'if (sum < 0).any() or (BITS6[sum] < 0).any():',
     'if (BITS6[sum] < 0).any():')
def silent_norms_batch():
    """The coordinator sends a sum for the output wires whose entries are a field element minus 2**18."""
    import _silent_norms_runs as m
    r = m.Run(m.Parts(0), m.ALL)
    p = r.ps[0]
    b = p.join(counts=dict.fromkeys(m.ALL, 1), kind="transfers", source=None)
    bad = m.np.full(m.ROWS // 2, int(m.EMB[1]) - 2 ** 18)
    return p.hold(name=b, key=("out",), sum=bad) is not None


@row("_slots_inputs_holder",
     'len(set(p.cut[W])) == len(p.cut[W]) >= n and all(0 <= c < WIDTH[W] for c in p.cut[W]) for W, n in',
     'len(set(p.cut[W])) == len(p.cut[W]) >= n for W, n in')
def slots_inputs_holder():
    """The coordinator hands an honest holder a profile whose short-verdict coordinates for P include -1, an alias of coordinate 25."""
    import _slots_inputs_tools as m
    w = m.World(m.Net(), m.profile(4, 1, 2, nS=0))      # a refused size stops the world before key generation
    bad = m.profile(4, 1, 2, cut=dict(m.SHORT, P=(-1,) + m.SHORT["P"][1:]))
    try: return bool(w.h[2].take(profile=bad))
    except m.Refused: return False


@row("_smooth_keygen_party",
     '1 <= b["i"] <= len(b["all"]) and nonces[b["i"] - 1] == b["nonce"]',
     'nonces[b["i"] - 1] == b["nonce"]')
def smooth_keygen_party():
    """The coordinator admits an honest holder as party 0 and puts its nonce in the last slot, so it aliases party N."""
    import _smooth_keygen_lead as m
    r = m.Gen(m.World(0), 2, 3)
    p = r.who[1]
    n = p.admit(task=m.make_task(r.net, r.com, m.head(5, p.build)), i=0)
    try:
        return n is not None and p.r23(nonces=[b"x" * 64, b"y" * 64, n]) is not None
    except m.Refused:
        return False


@row("_split_callers_world",
     'if len(helpers) != n.f + 1 or not rising(helpers) or not all(h in range(n.N) and h != i and n.sound(root, i, h, files.get(h)) for h in helpers):',
     'if len(helpers) != n.f + 1 or not rising(helpers) or not all(n.sound(root, i, h, files.get(h)) for h in helpers):')
def split_callers_world():
    """A late party registers with helpers outside the committee and hands no files."""
    import _split_callers_world as m
    net = m.World(0).open(4, gap=16)
    i = net.good[0]
    record = net.session(m.H("sid"), late=(i,))[0]
    try:
        net.register(m.H("era"), m.H("root", record), i, net.pair("sig")[0], helpers=tuple(range(-net.f - 1, 0)), files={})
    except m.Refused:
        return False
    return True


@row("_transfer_deal_parties",
     'base(form == 1 and len(S) == len(set(S)) == r["T"] and r["j"] in S and all(0 <= j < r["N"] for j in S))',
     'base(form == 1 and len(S) == len(set(S)) == r["T"] and r["j"] in S)')
def transfer_deal_parties():
    """The coordinator names an aliased index -1 (standing for N-1) in the signer set of a setup at honest holder 0."""
    import _second_seeds_parties as w
    import _transfer_deal_parties as t
    n = w.World(0)
    n.tries, n.links, n.under, n.out, n.true = {}, {}, {}, [], {}
    h = [t.Holder(n, "h%d" % j, j == 2) for j in range(3)]
    D = t.Dealer(n, "dealer")
    terms = dict(list=[x.vk for x in h], T=2, N=3, form=1, source="engine", use="first")
    tr = D.start(terms=terms)
    h[0].expect(dealer=D.vk, terms=terms)
    h[0].take(**D.send(tr=tr, number=0, **h[0].hello(dealer=D.vk)))
    return h[0].setup(dealer=D.vk, tr=tr, S=[0, -1]) is not None


@row("_two_rounds_batch",
     's.held(all(x.min() >= 0 and x.sum(1).max() <= B["cap"] for x in entries.values()))',
     's.held(all(x.sum(1).max() <= B["cap"] for x in entries.values()))')
def two_rounds_batch():
    """A corrupt rounder sends refusals of -1, so they cancel honest refusals in the sum."""
    import _two_rounds_lead as m
    W = m.World(0).start("plain", 3, 3)
    W.p[2].evil["refuse"] = lambda B, no: no - 1
    return W.prepare(2, upto="link")["stop"] == "upto"


@row("_verdicts_party",
     's.base(jr == top(b["roots"]) and len(ops) == len(S) and [H(',
     's.base(jr == top(b["roots"]) and [H(')
def verdicts_party():
    """The coordinator appends an extra opening, chosen after seeing the honest one, to the list of openings at P3."""
    import _verdicts_plays as m
    g = m.setup(m.World(1), m.A)
    r, S, h = g.r, g.one, g.H[0]
    task = dict(root=r.tree(1), kid=r.kid, blocks=1, S=S)
    a = {i: g.P[i].p1(via="one", task=task) for i in S}
    cms = [a[i]["cm"] for i in S]
    ops = [g.P[i].p2(via="one", cms=cms, fb=b"fb") for i in S]
    try:
        return g.P[h].p3(via="one", ops=ops + [m.H("grind")], jr=a[h]["jr"]) is not None
    except m.Refused:
        return False


@row("_verdicts_world",
     'if len(salts) != len(roots) or any(w.cells.get(r, (None,))[0] != s for s, r in zip(salts, roots)):',
     'if any(w.cells.get(r, (None,))[0] != s for s, r in zip(salts, roots)):')
def verdicts_world():
    """A caller without the salts asks for the opening of an honest party's roots with an empty list of salts."""
    import _verdicts_world as m
    w = m.World(0)
    roots = [w.commit(w.rng.bytes(32), dict(cell=n)) for n in range(2)]
    try:
        token = w.prove([], roots, b"coin")
    except m.Refused:
        return False
    return w.holds(token, roots, (b"coin",), lambda a, b: True)


@row("_wider_parties",
     'base(s, "chi" not in m and top == o["lists4"][i]["roots"][b] and s.fits(',
     'base(s, top == o["lists4"][i]["roots"][b] and s.fits(')
def wider_parties():
    """The coordinator hands the honest signers the proof of the cheater 3 with a list chi added, on seeds."""
    import _wider_parties as m
    class W(m.Net):
        def __init__(n): super().__init__(0, ()); n.layer, n.window, n.coins, n.C = m.Small(), (0, 256), m.Coins(n), {2, 3}
    net, text = W(), (b"", b"message")
    K = m.keygen(net, m.Signer, dict(row=(5, 5, 2, 3, "ramp", "seeds"), teams=None, T0=3, window=net.window, blind=True, a=1, sets={}), (2, 3))
    chi = lambda st, i, x: {**x, "proofs": {**x["proofs"], 3: {**x["proofs"][3], "chi": [1] * 8}}} if st == "answer" else x
    r = m.Run(K, (1, 2, 3, 4, 5), [1], chi)
    r.pool(); K[1].approved.add(r.word(1, text))
    r.call(0, 0, r.scores(0, (1, 2, 3), text)[0])
    return 1 in r.got["answer"]


@row("_window_parts",
     '[W[k] for W in b["W"].values() if 0 <= k < len(W)]',
     '[W[k] for W in b["W"].values() if k < len(W)]')
def window_parts():
    """A corrupt signer asks the engine for the top bits of attempt -1, which aliases the last attempt."""
    import _window_plays as m
    w = m.World(m.Net(0), m.SIZES[0])
    b = w.deal(w.request(w.few(), 1))
    w.F.top(w.p[w.C[0]], b["rid"], -1, b"x")
    a = w.F.b[b["rid"]]["att"][-1]
    return not a["x"][0] == a["u"][0]


@row("_corner_short_full",
     'len(ct) == s.n and min(ct) >= 0 and max(ct[:edge], default=0)',
     'len(ct) == s.n and max(ct[:edge], default=0)')
def corner_short_full():
    """The coordinator sends a sum of samples with a negative entry past the quotient edge to an honest party in the one-round test."""
    import types
    import numpy as np
    import _corner_short_full as m
    def need(**t):
        for k, v in t.items():
            if not (v() if callable(v) else v):
                raise m.Refused(k)
    no, N = (lambda *a, **k: None), types.SimpleNamespace
    f = N(w=4, t=1, Q=101, r={"gram": (1, 1), "slots": 1}, ring=N(slots=lambda x: x), once=lambda *a: (0, 0))
    s = N(one=True, turn=no, f=f, last=0, net=N(samples=None, refused=[]), name=0, n=2, S=[0], i=0, cms=[b"c"], o=[], mine=lambda r: [], need=need, ys={"top": 0},
          ct=np.zeros(2, object), ph=np.zeros(2, object), view=no, dg=b"d", within=lambda *a: True, beta=no, y=0, zeta=(0, 0), turned_=lambda v: 0,
          ax=0, bend=lambda c: c, claimed=lambda j, c: (0, 0, 0), count=no, to=lambda: [], held={}, opening=lambda *a: 1)
    m.small_dot = lambda *a: 0
    return m.Short.toss1(s, ct=np.array([-1, 0], object), qu={}, cm={0: [b"c"]}, hand={}, tops={}, more=None) is not None


@row("_exact_large_rounds",
     'm.e.min() < 0 or m.e.max() > R_',
     'm.e.max() > R_')
def band_negative():
    """The coordinator tells negative values for the opened gate bits in the band, so that the count of hints falls under the limit."""
    import numpy as np
    import _exact_large_rounds as m
    g = m.Group(5, "none", "", False)
    a, gate, msg = g.attempts()[0], g.gate()[0], b"m"
    def move(told, log):
        for k in told:
            if k[0] == "go": told[k] = np.ones_like(told[k])
            if k[0] == "call": told[k] = np.array([0])
            if k[0] == "told low":
                c = m.sample_in_ball(m.challenge(m.message_rep(g.pk, msg), m.word(log["top", a])))
                e0 = m.centre(m.times(c, g.t0, m.Q).ravel()); V = np.full(1536, m.G2, np.int64)
                i = np.nonzero(e0 > 300)[0][:56]; V[i] = e0[i]; told[k] = V
            if k[0] == "told band": told[k] = np.full(len(told[k]), -1, np.int64)
    out = g.sign(((a,),), gate, msg, move=move)[0]
    return not isinstance(out[0], str)


@row("_exact_rounds",
     'if m.e.min() < 0 or m.e.max() > R',
     'if m.e.max() > R')
def exact_rounds_band_negative():
    """The coordinator tells Band the value -1 at each doubtful coefficient whose e0 is positive, so that those coefficients no longer count as hints. The rule 'form' is off."""
    import numpy as np
    import _exact_rounds as m
    g = m.Locked(3, 1, 2)
    atts, gates = g.batch(6, 6, (), "wKF", True)
    for a, gate in zip(atts, gates):
        msg = g.find(a, "sign")
        if msg is None:
            continue
        ref = g.stock(a, msg)
        e0, w1, R = m.centre(m.times(ref.c, g.pub.t0, m.Q).ravel()), g.true[a].w1.ravel(), 2 * 1023
        def move(told, log):
            if ("told band",) in told:
                Vs = log["low", a]
                lo, hi = (m.hints(v, e0, w1) for v in (np.maximum(Vs - R, 197), np.minimum(Vs, m.G - 197)))
                d = np.nonzero(lo ^ hi)[0]
                told["told band",] = np.where(e0[d] > 0, -1, told["told band",])
        out, log, r, o = g.sign(((a,),), gate, msg, omega=ref.hints, drop=("form",), move=move, turned=True, eager=1)
        if ("band", a) in log:
            return o is not None
    return False


@row("_group_keys_parties",
     's.base(isinstance(i, int) and 0 <= i < s.N)',
     's.base(True)')
def dealer_confirm_place():
    """A corrupt party confirms the dealer's digest under the place -1, so the dealer counts a confirmation at a place that does not exist."""
    import _group_keys_parties as m
    n = m.World(0)
    g = m.Group(n, (1,))
    if not g.deal(take=False):
        return False
    x = g.dealer
    word = g.p[-1].reserve(dealer=x.vk, digest=x.digest)
    return x.confirm(i=-1, word=word) is True


@row("_groups",
     ' or not all(0 <= x < len(places) for x in vouches)',
     '')
def certified_aliased_vouch():
    """A corrupt signer sends its one vouch twice, under its place 2 and under the aliased place -1, so that it counts as two of the f + 1 vouches. The rule 'witness' is off."""
    import types
    import _groups as m
    row = types.SimpleNamespace(t=3, f=1, wit=[0, 1])
    ids = [m.mldsa.MLDSA65PrivateKey.generate() for _ in range(3)]
    places, stmt = [0, 1, 2], b"key"
    v = ids[2].sign(bytes(places) + stmt, b"groups/vouch")
    return m.certified(row, ids, places, stmt, {2: v, -1: v}, drop=("witness",))


@row("_helped_parties",
     's.need(count_of_strings=len(sds) == s.N and (wides is None or len(wides) == s.N))',
     's.need(count_of_strings=len(sds) == s.N)')
def helped_certify_wides():
    """The coordinator sends a list of third parts with one entry more than there are holders."""
    import types
    import _helped_parties as m
    s = object.__new__(m.Keyed)
    s.i, s.corrupt, s.N, s.K, s.x_, s.disk, s.lie, s.name = 1, False, 3, m.Tiny(), dict(gauss=False, w0=0), {}, {}, "holder 1"
    s.sk, s.net = b"k", types.SimpleNamespace(sign=lambda *a: b"sig", refused=[])
    sid, sds, listed = b"s" * 64, [bytes([j]) * 64 for j in (1, 2, 3)], []
    for j, sd in enumerate(sds, 1):
        y = m.flow(72, "commit", sid, j, sd)
        listed.append((y[:64], m.xor((5).to_bytes(8, "little"), y[64:])))
    s.gen = {b"h": dict(turn="certify", listed=listed, sid=sid, did=b"d", lst=b"l", salt=b"t", rho=b"r", seeds={}, A=None)}
    try:
        return s.certify(h=b"h", sds=sds, wides=[0] * 4) is not None
    except m.Refused:
        return False


@row("_import_words_parties",
     'base(number in range(len(L["keys"])))',
     'base(True)')
def import_words_count_out():
    """The network sends the count-out with the number -1, so the report of leaving from the last holder counts out a number that is not on the list."""
    import _import_words_parties as m
    n = m.World(0)
    hs = [m.Holder(n, "h%d" % j) for j in range(3)]
    lines = [h.draw() for h in hs]
    ek = [x[0] for x in lines]
    terms = (3, 1, m.H("holders", ek))
    O = m.Owner(n, "owner")
    O.give(terms=terms, su=b"s", ek=ek, links={j: x[1] for j, x in enumerate(lines)}, keys=[x[2] for x in lines])
    hs[2].leave(ek=ek[2])
    sig = hs[2].left(ek=ek[2], nonce=O.ask(), asker=O.name)
    return bool(O.count_out(terms=terms, number=-1, sig=sig))


@row("_key_moves_move",
     "if a[0] not in (0, 1) or b[0] not in (0, 1):\n        raise Refused(\"ends\")",
     'pass')
def ends_side():
    """The corrupt party names the owner of a question as member (-1, 2), a side that is neither old nor new, which Python reads as the new side."""
    import _key_moves_move as m
    s = m.Party(m.Net(0), "judge")
    q = dict(kind="echo", owner=(-1, 2), other=(0, 1), S=((1, 2, 3), (1, 2, 3)))
    try:
        m.ends(s, q)
    except m.Refused:
        return False
    return True


@row("_key_moves_seats_party",
     "if j not in s.state(name).get(\"S\", s.d[\"keys\"]):\n            raise Refused(\"ends\")",
     's.state(name)')
def key_moves_seats_party_shown():
    """The coordinator asks an honest device to show its tie value at seat 0, which is not a seat and makes its row point the sum over all sets."""
    import _key_moves_seats_party as m
    n = m.World(0)
    n.Device = type("Dev", (m.Seats, m.Base), {})
    K = m.born(n, 4, set())
    x = K.p[1]
    if not x.tie(kid=K.kid, label="t", digest=None, devs={j: 0 for j in K.p}, joins={}):
        return False
    return x.shown(name="t", j=0) is not None


@row("_lasting_full",
     'len(ct) == s.n and 0 <= min(ct) and max(ct)',
     'len(ct) == s.n and max(ct)')
def lasting_full():
    """The coordinator hands round a sample list ct that holds the negative value -1, and an honest party adds it into its sum."""
    import types
    import numpy as np
    import _inputs_kit as kit
    import _lasting_full as m
    f = types.SimpleNamespace(w=160, t=54, Q=2**160 - 67583)
    s = m.Engine(kit.Net(0), 0, types.SimpleNamespace(f=f))
    s.n, s.S, s.o, s.at, s.cms, s.dg, s.rnd = 2, [0], [], 1, [b"c"], b"", [b"r"]
    ct = np.array([-1, 0], object)
    return s.toss1(ct=ct, cm={0: s.cms}, hand={}, more=None) is not None


@row("_lasting_levers_full",
     's.need(form=len(ct) == s.n and 0 <= min(ct) and max(ct[:edge]) >> f.w - f.t == 0',
     's.need(form=len(ct) == s.n and max(ct[:edge]) >> f.w - f.t == 0')
def levers_negative_sample():
    """The coordinator hands the summed samples with the last entry set to -1, below the range of any sum of samples."""
    import _lasting_levers_full as m
    net = m.Net(12)
    net.nodes, net.theta, net.room = {}, {}, {}
    disk, keys = m.Disk(m.form(m.lev.CLASSES[3]), net, m.T, m.N), m.Group(net.rng)
    net.samples = m.Samples(disk)
    S = sorted(net.rng.choice(m.N, m.T, replace=False).tolist())
    x = m.Levers((net, disk, keys), S, ("A'", 5, 1, 1))
    x.upload()
    x.lies["ct"] = lambda v: m.np.append(v[:-1], -1)
    x.tested()
    return x.lead.__dict__.get("sum") is not None


@row("_lasting_votes_party",
     's.holds(a[0] in s.batches and a[1] in range(len(s.batches[a[0]]["own"])) and ("other", a) not in s.got)',
     's.holds(a[0] in s.batches and ("other", a) not in s.got)')
def lasting_votes_party():
    """The caller names attempt -1 of a batch of another form, so the voter reads its last attempt through the wrapped index."""
    import types
    import numpy as np
    import _lasting_votes_party as m
    n = m.Net(0)
    n.F = types.SimpleNamespace(value=lambda a, om: (0, 0))
    v = m.Voter(n, m.Profile(), 1, np.zeros(256, np.int64), False)
    y, w, order, V, r = m.nonce(0)
    dg = m.H("batch", "other")
    v.batches[dg] = dict(name=dict(form="other"), public=[dict(w=w, order=order)], own=[dict(y=0)])
    return v.other_form(a=(dg, -1), msg=b"m", ctx=b"c") is not None


@row("_names",
     'for rings in {frozenset(v) for v in good.values()} if type(j) is int and j > 0 and ok(j, sig, b"summary" + sm) else ():',
     'for rings in {frozenset(v) for v in good.values()} if ok(j, sig, b"summary" + sm) else ():')
def judge_slot():
    """The coordinator names the prover as party -1, which a list of keys reads as the last party, so its honest zero value at party 3 is judged at the point -1."""
    import hashlib
    import numpy as np
    import _names as m
    class Key:
        def __init__(s, i): s.i = i
        def verify(s, sig, msg):
            if sig != hashlib.sha256(bytes([s.i]) + msg).digest(): raise ValueError("bad")
    sign = lambda i, msg: hashlib.sha256(bytes([i]) + msg).digest()
    keys, sm, mod = [Key(i) for i in range(4)], b"s", m.W_OF[2].mod
    c = np.arange(1, 12, dtype=np.int64).reshape(1, 11)
    vals = {l: {2: (c * (l - 3)) % mod} for l in (1, 2, 3)}
    signed = {l: (v, sign(l, b"value" + m.pack(l, sm, v))) for l, v in vals.items()}
    return bool(m.judge(keys, 1, -1, sm, sign(3, b"summary" + sm), signed))


@row("_nunatak_options_batch",
     'len(rq["att"]) <= 64 or rq["new"] < 0 or set(',
     'len(rq["att"]) <= 64 or set(')
def negative_new():
    """The caller sends a plan with new = -1 next to two old nonces, so one attempt at place 0 stands for a batch that covers them both."""
    import _nunatak_options_batch as m
    n = m.World(0)
    s = m.Machine(n, 1)
    s.keep(form=tuple(m.Form()))
    s.g.update({("a", 0): (0, [0, 1, 2]), ("a", 1): (0, [0, 1, 2])})
    return s.propose(roles=[0, 1, 2], new=-1, old=[("a", 0), ("a", 1)], att=[0]) is not None


@row("_plain_pads_board",
     '0 <= d < len(post["roots"])',
     'd < len(post["roots"])')
def plain_pads_board_root_of():
    """A candidate posts a chained enrolment whose term is above the reader's, so the chain index of its root is negative and would pick a root from the end of the list. The rule 'a root for each number' is off."""
    import _plain_pads_board as m
    net = m.World(0, drop={"a root for each number"})
    post = dict(form=dict(chain=True), term=5, orders=[1, 2], roots=[[b"r1"], [b"r2"]])
    return m.root_of(net, post, 1, 1, 3) is not None


@row("_robust_paper_lead",
     'if (bad := [j for j in rest if (not v.words and set(a[j]) != set(pl.panel) - {j}) or rest[j] != hid[j]]): raise Event(bad, at="place")',
     'if (bad := [j for j in rest if rest[j] != hid[j]]): raise Event(bad, at="place")')
def place_extra_peer():
    """In a key dispute the corrupt holder 1 claims its pads at each place with an extra pad of zero toward an outsider 9."""
    import _robust_paper_lead as m
    c = m.Lead(m.World(0), C=(1,))
    c.H[1].lie = lambda name, x: x | {9: 0} if name[:2] == ("claim", "place") else x + 1 if name == ("entry", "last") else x
    for _ in range(6):
        try:
            c.generate()
        except m.Event as e:
            if e.at in ("place", "entry"):
                return e.at == "entry"
    return False


@row("_robust_pingo_party",
     's.has(kid == s.pub.kid and len(S) == s.pub.T and rising(S) and s.i not in S and set(S) <= set(s.pub.all) and sorted(items) == list(S))',
     's.has(kid == s.pub.kid and len(S) == s.pub.T and rising(S) and s.i not in S and sorted(items) == list(S))')
def robust_pingo_party():
    """The coordinator asks a party outside the set to look at ties of a set S that holds party 5, which is not a party of the key."""
    import _robust_pingo_party as m
    n = m.World(0).deal(1, set())
    g, S = m.Signer(n, 4), (1, 2, 5)
    v0 = dict(dl=b"d", c=b"c", seal=b"s", a1=5, vx=b"x", a=3)
    items = {j: dict(v=v0, g0=7, poly=[0, 0]) for j in S}
    out = g.look(link="x", kid=g.pub.kid, pid=b"p", b=0, S=S, items=items)
    return out is not None


@row("_split_callers_node",
     'if name in d["refused"] or kind > 1 or len(sigs) != len(signers) or len(tokens) != len(signers):',
     'if name in d["refused"] or kind > 1 or len(sigs) != len(signers):')
def split_callers_node():
    """A peer sends a certificate for a later epoch that has one token fewer than it has signers, and the node holds it where it should refuse it."""
    import _split_callers_node as m
    p = m.Node(m.World(0), 0, {}, ("a", b"k"))
    out = p.read(kind=0, epoch=5, view=0, block=m.H("block"), signers=(0, 1, 2), tokens=((1, 2), (3, 4)), sigs=(b"a", b"b", b"c"))
    return out is not None


@row("_two_nonces_parties",
     's.held(a in range(B["n"]) and a not in B["plain"])',
     's.held(a not in B["plain"])')
def two_nonces_other_attempt():
    """The coordinator asks an honest holder to open v for attempt -1, which aliases the last attempt of the batch. The rule 'one online phase' is off."""
    import _two_nonces_parties as m
    net = m.Net(0, ("one online phase",))
    net.builds = lambda name: True
    h = m.Holder(net, 1, False, dict(name=b"k"))
    msg = b"m"
    h.approvals = [(b"k", msg)]
    g, mu = m.np.random.default_rng(0), m.KEY.mu(msg)
    w, c = next((w, c) for w in (g.integers(0, m.Q, 1536) for _ in range(300)) for c in [m.pick(mu, m.rd(w), m.KEY.offsets)] if c)
    width = len(m.weights(dict(pick=c)))
    h.batches[0] = dict(bd=b"", n=1, plain=set(), w0=w[None], o=[m.np.zeros((1, width), m.np.int64)] * 3)
    return h.other(bid=0, a=-1, m=msg) is not None


@row("_two_rounds_parties",
     's.held(a in range(B["K"]) and a not in B["plain"] and "V" in B)',
     's.held(a not in B["plain"] and "V" in B)')
def two_rounds_other_range():
    """The coordinator asks an honest holder to open v at attempt -1, which lies outside the batch. The rule 'one online phase' is off."""
    import _two_rounds_parties as m
    import _two_rounds_lead as lead
    W = lead.World(0, drop=("one online phase",)).start("plain", 3, 5)
    C = W.prepare()
    if not C["ready"]:
        return False
    msg = W.approve()
    assert isinstance(W.p[1], m.Signer)
    return W.p[1].other(bid=C["bid"], a=-1, m=msg) is not None


@row("_whiteout_variants",
     'len(S) >= h["T"] and rising(S) and 1 <= S[0] and S[-1] <= h["N"] and s.i in S',
     'len(S) >= h["T"] and s.i in S')
def whiteout_flurry_signers():
    """The coordinator asks an honest signer for a Flurry session on a signer set that names place 9 of a list of five. The rule 'no flurry session' is off."""
    import _whiteout_variants as m
    import _whiteout_variants_lead as lead
    import _whiteout_variants_values as v
    w = v.World(0, drop=("no flurry session",))
    g = lead.Group(w, lead.head()).dealt()
    p = g.p[3]
    return any(p.flurry(S=[3, 4, 9], msg=b"m") is not None for _ in range(12))


@row("channels_inputs",
     'own_place=at is None or 0 <= at < len(L) and L[at] == s.E',
     'own_place=at is None or L[at] == s.E')
def channels_inputs_negative_place():
    """The caller hands an honest party the place -1 in a start of a run, which wraps round to its own entry at the end of the list."""
    import channels_inputs as m
    n = m.Chan(0)
    ps = m.group(n, "hh")
    L = (ps[0].E, ps[1].E)
    return ps[1].start_run(dict(list=L, T=2), at=-1) is not None


@row("committees_toy",
     'assert K >= 1 and (first >= s.next or s.off.get("index"))',
     'assert first >= s.next or s.off.get("index")')
def negative_count():
    """The coordinator asks an honest signer to commit to minus four attempts, which winds its next index back so that used indices serve again."""
    import committees_toy as m
    k = m.Key("toy")
    _, parties = m.group(k, (0, 1, 2), "count")
    s = parties[1]
    s.commit(0, 4)
    try:
        s.commit(4, -4)
    except AssertionError:
        return False
    s.commit(0, 4)
    return s.next == 4 and list(s.at) == [0, 1, 2, 3]


@row("earned_join_toy",
     '(v < x.r.nd).all() and len(v) == len(x.sets) and not any(',
     '(v < x.r.nd).all() and not any(')
def join_toy_reply_rows():
    """A corrupt signer answers Refine with one row of digits for two named attempts, so the row of one attempt is missing."""
    import types
    import numpy as np
    import earned_join_toy as m
    x = types.SimpleNamespace(r=types.SimpleNamespace(K=4, nb=2, nd=8), sets={0: None, 1: None})
    b = bytes([1, 1, 0, 0]) + np.array([[3, 5]], np.uint16).tobytes()
    return bool(m.Pads.fits(x, b))


@row("engine_carries_toy",
     'carry_range=lambda: all(len(x) == n and all(0 <= a < s.t for a in x) for x in carries.values())',
     'carry_range=lambda: all(all(0 <= a < s.t for a in x) for x in carries.values())')
def engine_carries_short_carry():
    """The coordinator sends each carry as a list of one digit in place of sixteen, and the honest holder ties its shares with it."""
    import engine_carries_toy as m
    net = m.Ring(0)
    p = m.Signer(net, 0, 1)
    net.all = [p]
    up = p.upload()
    ko = p.key(**up)["ko"]
    p.multiply(ko=ko)
    return p.tie(roots=[1], carries={k: [0] for k in range(4)}) is not None


@row("engine_carries_widths_toy",
     's.need(E1=len(ko) == n and all(abs(m)',
     's.need(E1=all(abs(m)')
def engine_carries_widths_short_ko():
    """The coordinator sends an honest signer an opened key with fifteen coefficients in place of sixteen."""
    import engine_carries_widths_toy as m
    s = m.Signer(m.Ring(0), 0, 2)
    s.key(**s.upload())
    return s.multiply(ko=[0] * (m.n - 1)) is not None


@row("exact_large_toy",
     'if mm_.min() < 0 or mm_.max() > R_ or (lo & hi).sum()',
     'if mm_.max() > R_ or (lo & hi).sum()',
     'g = Maker((100, 33), 1)')
def exact_large_band_negative():
    """The coordinator returns each value of the Band reply as its true value minus q, a negative number that agrees with it modulo q. The rule 'check 1' is off."""
    import numpy as np
    import exact_large_toy as m
    g = m.Maker((100, 33), 1)
    key = m.Box(q1=m.share(m.Qq, g.s1[None, ..., None] % m.Q), q2=m.share(m.Qq, g.s2[None, ..., None] % m.Q), p1=m.res(m.Pp, [g.s1] * 2), p2=m.res(m.Pp, [g.s2] * 2))
    atts, gates = m.pack(g, g.attempts(g.parts("K", 9)[:8], g.parts("F", 9)[:8]), g.gates(8))
    a, msg = next((a, x) for i in range(4000) for a in atts for x in [b"m%d" % i] if g.stock(a.a.y, x).why == "sign")
    out, log = m.run(g, key, a, gates[0], msg, drop=("check 1",))
    hint = lambda u, e, w: np.where(e > 0, u < e, (e < 0) & (u >= m.G + e + (w == 0)))
    V, R_ = log["low"], 2**m.BITS - 1
    e0, w1 = m.centre(m.times(out.c, g.t0, m.Q).ravel()), out.w1.ravel()
    lo, hi = hint(np.maximum(V - R_, 197), e0, w1), hint(np.minimum(V, m.G - 197), e0, w1)
    om = int((lo | hi).sum()) - 1
    neg = lambda n, e, log: e - m.Q if n == "band" else e
    got = m.run(g, key, a, gates[0], msg, omega=om, lie=neg, drop=("check 1",))[0]
    return not isinstance(got, str)


@row("glaze_menu_engine_toy",
     'if block not in (0, 1) or k not in (0, 1) or H("node", s.sid, who, x) != s.kept[who] or who in s.marks:',
     'if H("node", s.sid, who, x) != s.kept[who] or who in s.marks:')
def extra_block():
    """Party 4 puts a third block in the empty place of its node and opens it as block 2 to an honest verifier."""
    import glaze_menu_engine_toy as m

    def grow(c):
        for k in (0, 1):
            c.leaf[2, k] = (bytes([k + 1]) * 32, 7 + k)
            c.h[2, k] = m.H("leaf", c.sid, 4, (2, k), c.leaf[2, k])
        c.roots[3] = m.H("in", c.h[2, 0], c.h[2, 1])
        c.mid = [m.H("in", *c.roots[:2]), m.H("in", *c.roots[2:])]
        return m.H("node", c.sid, 4, m.H("in", *c.mid))
    p = m.pool(m.Net(0), tree=grow)
    got = p[0].answer(who=4, block=2, k=0, **p[4].prove(block=2, k=0, to=0))
    return got is not None


@row("glaze_several_honest",
     'need(len(firsts) == len(s.entries) and all(',
     'need(all(',
     'full, small, rng, ok = Field(')
def glaze_extra_first():
    """The coordinator hands a signer one more first toss value than there are entries, at a place that no entry commits to."""
    import random
    import glaze_several_honest as m
    f = m.Field(11, 1, 1, 1)
    s = m.Signer(f, 0, {}, b"pool", [[1, 2, 3, 4, 5]], (), random.Random(1))
    entries = [s.entry()]
    firsts = [s.toss(entries), b"extra"]
    try:
        return s.link(firsts) is not None
    except m.Refused:
        return False


@row("lasting_late_toy",
     'return who == i and 0 <= kappa < RANGE and (nu + tie * kappa - t) % P == 0',
     'return who == i and kappa < RANGE and (nu + tie * kappa - t) % P == 0')
def lasting_late_negative_kappa():
    """A cheater commits a key block whose kappa is -1, below the range, and shows the value t that fits it."""
    import lasting_late_toy as m
    n = m.World(0)
    nu, tie, kappa = 5, 3, -1
    digest = n.commit(n.blocks, 1, kappa, nu)
    t = (nu + tie * kappa) % m.P
    return bool(n.key_holds(digest, 1, tie, t))


@row("lasting_levers_toy",
     'if any(not 0 <= e < len(TWO) for e in kappa):',
     'if False:')
def lasting_levers_kappa():
    """The coordinator hands party 0 an empty carry for pair 3, a pair that does not exist, beside its true carries."""
    import lasting_levers_toy as m
    add = lambda r, i, msg: dict(msg, kappa={**msg["kappa"], 3: []}) if i == 0 else msg
    for seed in range(3):
        r = m.Run(m.Net(seed), [0, 4, 5], until="program", **{"to program": add})
        if r.log.get("program", {}).get(0) is not None:
            return True
    return False


@row("ogive_toy",
     'if kit < s.kits and not s.off.get("kit") or n < 1 or s.done + n > len(s.list):',
     'if kit < s.kits and not s.off.get("kit") or s.done + n > len(s.list):')
def ogive_empty_stage():
    """The coordinator asks an honest signer to score a stage of zero places, which it should refuse."""
    import ogive_toy as m
    k = m.ct.Key("toy")
    p, ps = m.three(k, (0, 1, 2), "empty", 1)
    at = sorted(ps[0].mark)[:1]
    coin = m.coin_of([s.listing(b"m", at) for s in ps])
    return ps[0].score(0, ps[0].kits, coin) is not None


@row("one_round_tail_toy",
     'if not 0 <= i < len(items):',
     'if False:',
     'print("1. The circuit in the clear")')
def one_round_tail_reclaim():
    """The coordinator names the reclaimed position -1, so a signer frees every listed attempt, even the one it just answered on."""
    import types
    import one_round_tail_toy as m
    v = types.SimpleNamespace(at=b"view")
    a = types.SimpleNamespace(name=b"attempt", v={1: v}, G=(2, 3))
    g = types.SimpleNamespace(key=lambda i, l: bytes(32), marks={1: {b"attempt": "listed", "last": ([a], (1, 2, 3))}})
    key = m.verdict(v, 1, 1, [m.rho(g, a, h, 1, 1, v) for h in a.G])
    m.reclaim(g, 1, -1, key)
    return g.marks[1][b"attempt"] == "free"


@row("outside_eval_barrier",
     'not (0 < at[0] < 7 and 0 < at[1] < 11) or tested and',
     'tested and',
     "print(\"\\n2. Graupel: a chosen ciphertext of v, degree 15,360, no corrupt signer\")")
def outside_eval_barrier():
    """The coordinator asks the signers to open a vouched honest ciphertext at component (0, 1), a power of zeta_7 that no element uses."""
    import outside_eval_barrier as m
    w = m.Graupel(1)
    v, ct, sig = w.true_value(7)
    return w.opened(7, ct, sig, True, (0, 1)) is not None


@row("outside_serac_toy",
     'w.need(j, al, r["step"] == 1 and len(sd) == len(r["cm"]) and (',
     'w.need(j, al, r["step"] == 1 and (',
     'good = [run(')
def outside_serac_seeds():
    """The coordinator hands a signer the opened seeds plus one extra seed under a place with no commitment, which moves the challenge."""
    import numpy as np
    import outside_serac_toy as m
    w = m.small("")
    al = w.ready()
    B = w.att[al]
    sd = w.seeds(al, b"x", B["om"], B["jt"])
    for k in range(256):
        sd2 = {**sd, 99: np.full(32, k, np.int64)}
        c = m.sample_in_ball(m.challenge(m.message_rep(w.key.pk, b"x"), w.top(al, B["om"], B["jt"], sd2)))
        if (m.star(c, c)[1:128] ** 2).sum() <= m.SC["GMAX"]:
            break
    try:
        w.fix(0, al, sd2)
    except m.Refused:
        return False
    return True


@row("outside_tables_toy",
     'r["sd"] is None and list(sd) == list(r["cm"]) and (w.off',
     'r["sd"] is None and (w.off',
     'good = [run(')
def extra_coin_seed():
    """The coordinator hands the signers a coin with one more seed than there are keepers, under a helper that holds no commitment."""
    import outside_tables_toy as m
    w = m.small("")
    lid, pos = w.stock(1)
    sd = w.seeds(lid, b"x", pos)
    sd = dict(sd)
    sd[99] = sd[next(iter(sd))]
    try:
        w.fix(0, lid, sd)
    except m.Refused:
        return False
    return True


@row("packed_responses_toy",
     'len(coin) == F + 1 and (rule in g.drop or',
     '(rule in g.drop or',
     'print("1. Honest runs")')
def packed_responses_short_coin():
    """The coordinator sends a coin of one coefficient, the honest signer's own point, so that the constant polynomial passes the test of the own point."""
    import packed_responses_toy as m
    g = m.Group()
    name = b"short coin"
    coin = [g.own(2, name)]
    return bool(g.meets(2, name, coin))


@row("renewal_run",
     'assert dealers == sorted(set(dealers)) and len(dealers) >= old.t and 0 <= dealers[0] and dealers[-1] < old.n',
     'assert dealers == sorted(set(dealers)) and len(dealers) >= old.t and dealers[-1] < old.n',
     'draw = lambda c')
def renewal_run_negative_dealer():
    """The coordinator lists a signed parcel from dealer -1, which aliases the last old place at the point 0, beside twelve honest dealers."""
    import numpy as np
    import renewal_run as m
    old = m.Committee(13, 19, 3)
    new = m.Committee(13, 19, 3, old)
    kid, name = b"k", b"n"
    old.shares[kid] = np.arange(19 * 1792, dtype=np.int64).reshape(19, 1792) % m.P
    parcels = [old.parcel(i, kid, new, name) for i in range(-1, 12)]
    try:
        new.take(0, old, kid, name, parcels)
    except AssertionError:
        return False
    return True


@row("rime_levers_basis_toy",
     'if not 0 <= e < p.J: return None',
     'if False: return None')
def rime_levers_basis_negative_offset():
    """The coordinator names offset -1, before the table, and the signer takes the last row of the table for it."""
    import numpy as np
    import rime_levers_basis_toy as m
    p = object.__new__(m.Public)
    p.n, p.J, p.s0, p.m = 4, 2, 0, [10] * 6
    p.table = np.zeros((2, 1536 - m.PLACES), np.uint8)
    p.score, p.far = np.zeros(8, np.int32), np.zeros(4, np.int64)
    low, ties = np.zeros(1536, np.uint8), np.zeros(1536, np.int64)
    return p.places(low, -1, ties) is not None


@row("second_graupel_batches",
     'own_name=key["i"] in range(1, len(holders[1]) + 1) and holders[1][key["i"] - 1] == s.name',
     'own_name=holders[1][key["i"] - 1] == s.name',
     'lost, removed = P(after, loss=True)')
def second_graupel_batches_number():
    """A dealer hands host A1 a record at number 0 on a list that names A1 last, so the number wraps around to A1's own line."""
    import types
    import second_graupel_batches as m
    net = m.World(0)
    gk = bytes(range(256)) * 8
    net.tables[gk[-64:]] = None
    m.R = types.SimpleNamespace(Party=lambda *a: a)
    host = m.Plain(net, "A1")
    return host.take(holders=("E", ("X1", "X2", "A1")), key=dict(group=gk, i=0)) is True


@row("sets_serac_inputs",
     'min(p["holders"] + p["columns"]) < 0 or max(',
     'max(',
     'TABLE = [')
def holder_below_zero():
    """The coordinator hands the signers a profile that names holder -1, which wraps around to the last signer."""
    import sets_serac_inputs as m
    from _inputs_kit import Net
    n = Net(0)
    w = m.World(n, holders=(-1,))
    return bool(w.ok)


@row("stored_value_cores_toy",
     'if r["step"] not in (2, 3) or b not in range(3): raise Refused',
     'if r["step"] not in (2, 3): raise Refused')
def step2_block_minus_one():
    """The coordinator asks step 2 for block -1, which names the nonce itself instead of one of the three blocks."""
    import stored_value_cores_toy as m
    w = m.World(3)
    names = w.fresh()
    B = w.batch(names)
    w.start(B, b"x")
    try:
        w.step2(0, B["rid"], -1)
    except m.Refused:
        return False
    return True


@row("tables_large_toy",
     'if st.gone or n < 1 or (j in st.S[:s.f + 1] and not st.true and "true" not in s.drop): return s.close(st)',
     'if st.gone or (j in st.S[:s.f + 1] and not st.true and "true" not in s.drop): return s.close(st)',
     'print("1. Signatures, under signer sets that change with each list")')
def zero_bodies():
    """The coordinator asks every signer in step 3 for the bodies of zero positions, and an honest signer outside the keepers answers it."""
    import tables_large_toy as m
    g = m.small(1)
    for i in range(6):
        log = g.run(b"zero %d" % i, adv=dict(look=lambda x: x), per=0)
        if log.stage == 3:
            return log.bodies[16] is not None
    return False


@row("window_attacks",
     "r['K'] < 0 or not all(x[2] >= 0 for x in r['O'])",
     'False',
     'def directed(r, K=32, c=49):')
def negative_batch():
    """The coordinator asks an honest signer to deal a batch of minus one attempt, so that the batch frees budget instead of using it."""
    import window_attacks as m
    w = m.World([1, 2], [3], 640)
    a = w.start(1)
    w.hello(a)
    r = w.request([a], (1, 3), -1, 0, frozenset())
    return bool(w.deal(a, r))


@row("../../glaze/joined/reference/whole",
     'need(len(request) == 12 + 80 * len(p.set) and all(',
     'need(all(')
def opening_length():
    """The coordinator sends Open a request that carries one more 80-byte pair than there are members in the set."""
    import types
    rows = model("rows")
    m = model("whole")
    n = types.SimpleNamespace
    p = n(set=[3], nodes=[], sid=b"\1" * 64, blocks=[n(second=lambda places: b"")])
    s = n(pool=p, b=0, r=n(kind=rows.TOSSED), view=b"\2" * 64, key=n(i=3), path=b"", first=b"")
    try:
        return m.opening(s, bytes(12 + 160)) is not None
    except m.J.Refused:
        return False


@row("../bounds/rounds",
     'len(h) != K * N or max(abs(x)',
     'max(abs(x)')
def rounds_long_hint():
    """The coordinator sends an honest signature whose hint has one extra zero entry past the K N places of the ring."""
    import random
    m = model("rounds")
    g = m.Group(random.Random(1), 1, False)
    for i in range(50):
        mu = bytes([i]) * 64
        ct, z, h = g.sign(mu)
        if m.verify(g.key, mu, (ct, z, h)):
            return m.verify(g.key, mu, (ct, z, h + [0]))
    return False


@row("../graupel/_acyclic_check",
     'need(d >= 0 and all(y["lvl"] >= l',
     'need(all(y["lvl"] >= l')
def acyclic_check():
    """The list of calls gives one rescale the negative drop -1, so it raises its input level instead of dividing."""
    m = model("_acyclic_check")
    BASE = model("_acyclic_base").BASE
    rows = ["row signing-key 0 under=ok lvl=6"] + ["row zero %d under=ok lvl=6" % i for i in range(3)]
    rows += ["row lock %d under=ok lvl=6 sp=29,30" % i for i in range(20)] + ["row seed %d under=A lvl=29" % b for b in range(48)]
    rows += ["row sbar %d under=A lvl=8" % i for i in range(5)] + ["row gamma 0 under=A lvl=6"]
    text = "\n".join(["primes " + " ".join(map(str, BASE)), "secret A large", "secret ok small"] + rows + [
        "switch A.id.ok from=A by=id to=ok lvl=6 sp=29,30 digits=0,1,2,3,4,5",
        "0 sbar i=0 lvl=8 sp=0 e=1 under=A",
        "1 rescale in=0 drop=-1 lvl=8 sp=0 e=1 under=A",
        "outputs 1", "strands gamma 1", "strands hot 1", "packed 1"])
    return "call 1" not in m.faults(text)


@row("../security/_compiler",
     'and 0 <= reading.get("height", 0) <= self.time',
     'and reading.get("height", 0) <= self.time')
def compiler_negative_height():
    """The play sets the chain height of an honest signer to -1, so that the signer labels its draw with the last block, which is not yet out."""
    m = model("_compiler")
    g = m.Game(0, m.Form(m.Signer(), label="block"))
    p = g.start(1)
    try:
        g.set(p, height=-1)
    except AssertionError:
        return False
    label, _ = p.draw()
    return label == g.blocks[-1]


@row("../security/_glaze_signer",
     'ok = free & (called >= 0) & self.num.passes(self.sent[called] + others)',
     'ok = free & self.num.passes(self.sent[called] + others)')
def glaze_signer_negative_call():
    """The coordinator calls attempt -1 in Prove, with made-up scores of the other signers that meet the window, so the honest signer proves the last scored attempt under an aliased index."""
    import numpy as np
    m = model("_glaze_signer")
    key = m.Key(2)
    rng = np.random.default_rng(5)
    me = m.Signer(key, rng, 2, 3)
    me.toss(7)
    me.commit()
    pick = np.nonzero(np.ones(me.shape))
    sent = me.score(m.Challenges(rng, me.shape), pick)
    called = np.array([-1])
    others = (key.num.level - sent[called]) % m.P
    ok = me.prove(called, others)[0]
    return bool(ok[0])


@row("../security/_lists_terms",
     'need(not pv or shown[0] in (0, 2) and s.certified(',
     'need(not pv or s.certified(')
def lists_terms_nullified_parent():
    """The corrupt leader of view 2 builds on an unnotarized block of view 1 and shows the nullification of view 1 as the certificate of that parent."""
    m = model("_lists_terms")
    w = m.World(m.Rules(), 4, (2,))
    s, K = w.main, w.genesis["next"]
    nul = s.nullify(w.honest())
    b1 = w.block(w.genesis, payload="one")
    b2 = w.block(b1, payload="two")
    lead = w.forge(K[2][1], w.r.message(s.dom, 2, m.vote(0, 0, 2, 1, m.digest(m.head(b2)))))
    return w.n["v00"].notarize(2, 1, b2, [b1], [], (1, 0, nul), lead) is not None


@row("../security/_ramp_copies",
     'return len(entries) == N and all(self.sign(self.identity[j], view, r, j, e[0]) == e for j, e in enumerate(entries))',
     'return all(self.sign(self.identity[j], view, r, j, e[0]) == e for j, e in enumerate(entries))')
def ramp_copies_short_round():
    """A corrupt relay hands over the entries of a round with the tenth party's signed entry left out, so only nine entries are checked."""
    import numpy as np
    m = model("_ramp_copies")
    w = m.World(np.random.default_rng(1))
    view, r = m.H("view", [w.did, 2, b"log"]), 3
    entries = [w.sign(w.identity[j], view, r, j, m.H("body", [j], 32)) for j in range(m.N - 1)]
    return bool(w.good(view, r, entries))


@row("../security/adaptive-graupel-survivors",
     'sorted(common) != list(s.z.all) or len(s.zero) != s.z.claims or any(len(v) != s.z.claims for v in common.values()) or not s.z.fit',
     'not s.z.fit',
     'ok = lambda b:')
def adaptive_graupel_survivors():
    """The coordinator sends in round 29 a list that holds only the receiver's own entry, so that with the point at 0 two points trivially fit."""
    m = model("adaptive_graupel_survivors")
    z = m.Sizes(3, 5, 10007, 1)
    x = m.Party(z, 1, b"s", {}, None, 0)
    x.done, x.zero, x.own = m.ORDER.index('lists'), (5,), (7,)
    x.lists({1: (7,)})
    return x.end is None


@row("../security/adaptive-split-commitments",
     "'C6' if total(xs) != ZERO or len(s.y) != len(s.rows) else 'accepts'",
     "'C6' if total(xs) != ZERO else 'accepts'",
     'ok = lambda b')
def adaptive_split_commitments():
    """The coordinator returns the revealed sum for the first row alone, a list one row short, and the check shares of that row still sum to zero."""
    import random
    m = model("adaptive_split_commitments")
    g = m.Game(2, 3, m.FIELD[5], random.Random(1))
    ps = g._party
    sums = [m.total(col) for col in zip(*(g.send(i) for i in ps))]
    for i in ps:
        g.reply(i, sums[:1])
    for _ in range(2):
        sent = {i: g.send(i) for i in ps}
        for i in ps:
            g.reply(i, {j: x[0] for j, x in sent.items()}, {j: x[1][i] for j, x in sent.items() if j != i})
    return ps[1].accepted is not None


@row("../security/attacks-bounds-affine-factor",
     'places.shape == steps.shape and (np.abs(u) <= 1).all() and (places >= 0)',
     'places.shape == steps.shape and (places >= 0)')
def affine_factor_digit_range():
    """The corrupt signer feeds the code digits with a 2 in the second polynomial, outside the ternary range."""
    import numpy as np
    m = model("attacks_bounds_affine_factor")
    rng = np.random.default_rng(0)
    g = m.Group(m.Key(rng), rng, "affine")
    u = g.digits(b"request")
    u[1, 0] = 2
    places = np.array([[7]])
    steps = np.array([[-1 if u[0, 7] == 1 else 1]])
    try:
        g.code(u, places, steps)
    except AssertionError:
        return False
    return True


@row("../security/attacks-bounds-copies",
     "        assert len(hashed) == len(p.y)\n",
     '')
def bounds_copies_short_batch():
    """The coordinator sends one message for a batch of two commitments, so the honest process answers both nonces under one challenge."""
    import numpy as np
    m = model("attacks_bounds_copies")
    rng = np.random.default_rng(1)
    key = m.Key(rng)
    share = m.shamir(rng, key.s1, m.T - 1, [1])[1]
    p = m.Process({"share": share, "cap": 2, "A": key.A, "pk": key.pk, "width": 60}, rng)
    wh = p.commit(2)
    try:
        hashed, z = p.respond([b"one"], m.high(wh), 1)
    except AssertionError:
        return False
    return len(hashed) == 1 and len(z) == 2


@row("../security/attacks-opening-false-message",
     'if len(message) != v.size or leaves is None or any(len(h) != SAMPLES * v.built for h in proof["halves"]):',
     'if len(message) != v.size or leaves is None:',
     'RUNS = 200')
def opening_empty_half():
    """In the plain form the prover sends a first list of sampled values that holds one empty entry instead of none, which leaves the transcript bytes unchanged."""
    m = model("attacks_opening_false_message")
    shape = (16, 3, 64, 3, 2, 0)
    weights, table, claim = m.case(shape, 0)
    proof = m.prove(shape, weights, table, claim)[0]
    proof["halves"][0] = [()]
    return m.verify(shape, weights, claim, proof) == "accepted"


@row("../security/attacks-riding-openings",
     'if tested and member in w.good and len(E) < w.T or member in w.good and not all(E[i] not in E[:i] for i in range(len(E))):',
     'if tested and member in w.good and len(E) < w.T:',
     'w, b = started(0, 8, RANGE)')
def attacks_riding_openings_repeated_entry():
    """The coordinator names the one corrupt entry twice in the set E that it shows an honest member."""
    m = model("attacks_riding_openings")

    class Twice(list):
        def __add__(x, other):
            return list(dict.fromkeys(x)) + list(other)

    class World(m.World):
        def __init__(w, *a):
            super().__init__(*a)
            w.bad = Twice(w.bad + w.bad[:1])

    seen, weights = [], m.lagrange

    def lagrange(xs, at, p=m.Q):
        seen.append(len(set(xs)) < len(xs))
        return weights(xs, at, p)

    m.World, m.lagrange = World, lagrange
    m.short_set(1, 1, False)
    return sum(seen) > 2


@row("../security/attacks-summed-responses-unchecked",
     'passes, count, hat = len(w1) == len(pks) and (v.astype(float)**2).mean() <= 1.21 * square, 0, ntt(v)',
     'passes, count, hat = (v.astype(float)**2).mean() <= 1.21 * square, 0, ntt(v)',
     'CASES = (')
def summed_responses_unchecked():
    """The aggregator sends w1 for only two of three signers, so the third is never read and a keyless solved image on 15 polynomials passes."""
    import numpy as np
    m = model("attacks_summed_responses_unchecked")
    rng, msg, r = np.random.default_rng(1), b"never approved", 15
    pks = [m.Key(rng).pk for _ in range(3)]
    w1, hat = rng.integers(0, 16, (2, m.K, m.N)), np.zeros((r, m.N), dtype=np.int64)
    for x, (H, value) in enumerate(m.tests(pks, msg, w1, r, "own")):
        hat[r - len(H):, x] = m.solve(H[:, r - len(H):], value)[0]
    v = m.centre(m.intt(hat))
    return bool(m.check(pks, msg, w1, v, "own")[0])


@row("../security/attacks-token-spent-by-two-sets",
     'if min(signers) < 0 or len(set(signers)) != len(signers) or not admitted(box.holders, batch, named, signers):',
     'if not admitted(box.holders, batch, named, signers):',
     'with Pool(4) as pool:')
def token_spent_by_slot():
    """The coordinator names the slot -1 beside two corrupt signers, so the honest party 4's share of the token is spent without its consent."""
    import numpy as np
    m = model("attacks_token_spent_by_two_sets")
    rng = np.random.default_rng(0)
    s = rng.integers(-4, 5, (1, m.N))
    box = m.Box(s, 3000, 5, 3, 326, {i: m.Holder(False) for i in (2, 3, 4)}, rng)
    box.make(0, 4, (0, 1, 2))
    try:
        box.session(0, np.arange(4), (-1, 0, 1))
    except m.Refused:
        return False
    return True


@row("../security/randomness-compiler",
     'assert len(ws) == len(self.commitments) == 3 and all(H(w.tobytes()) == c for w, c in zip(ws, self.commitments))',
     'assert all(H(w.tobytes()) == c for w, c in zip(ws, self.commitments))',
     'SEEDS = range(5)')
def randomness_compiler_extra_w():
    """The coordinator hands honest party 2 a fourth uncommitted nonce commitment after the three committed ones, so it answers on a shifted sum."""
    m = model("randomness_compiler")
    rng, P, net = m.world(0, False, False)
    U, mu = [p.start(rng.bytes(32)) for p in P], rng.bytes(64)
    c = [p.commit(U, mu)[0] for p in P]
    w = [p.reveal(c)[0] for p in P]
    try:
        P[2].respond(w + [w[0]])
    except AssertionError:
        return False
    return True


@row("../security/randomness-compiler-traps",
     'true = len(ws) == len(self.g.stores) and all(',
     'true = all(',
     'for echo in ("wait", "seal"):')
def short_list():
    """The coordinator hands party 1 a list of only two true first-round values, leaving out party 2, so the proof check runs on a short list."""
    m = model("randomness_compiler_traps")
    g = m.Game(0, m.Form(m.Signer()))
    g.approve(m.M, 0, 1, 2)
    P = [m.Stateless(g, i) for i in range(3)]
    ws = [p.first(m.M) for p in P]
    return P[1].second(m.M, ws[:2]) is not None


@row("../security/randomness-flurry-gifts",
     'need(key.inv and [j for j, _, _ in entries] == sorted({j for j, _, _ in entries}), "refused")',
     'need(key.inv, "refused")')
def flurry_gifts_take_repeated_giver():
    """Under the ordinary rule, party 1 is listed three times among the gifts to a restarted party 2, so that one giver fills all three counted places."""
    m = model("randomness_flurry_gifts")
    rule = m.Obj(name="ordinary", which=None, h=0, named=True)
    w = m.World(1, rule, ())
    k, W, to = w.enter(2)
    x = w.unit
    t = m.F.gift(w.P[2].K[1], w.kid, 1, 2, to, x)
    entries = [(1, x, t), (1, x, t), (1, x, t)]
    try:
        m.Take(rule, w.P[2], k, W, entries)
    except m.Abort:
        return False
    return True


@row("../security/randomness-graupel-records",
     "if len(cms) != len(S) or len(ops) != len(S) or cms[s.r['i']-1] != s.cm",
     "if cms[s.r['i']-1] != s.cm",
     'bad = 0')
def graupel_commit_lists():
    """The coordinator sends five coin commitments and five openings, the fifth a copy of the first, so the coin hashes an extra entry."""
    m = model("randomness_graupel_records")
    calls, G0 = [], m.G
    class Stop(Exception):
        pass
    def G(label, *a, out=64):
        d = G0(label, *a, out=out)
        if label == 'coin':
            calls.append(len(a[1]))
            if len(calls) == 1:
                a[1].append(a[1][0]); a[2].append(a[2][0])
            else:
                raise Stop
        return d
    m.G = G
    try:
        m.run(1, False, True, m.centre_exact, 0)
    except AssertionError:
        return False
    except Stop:
        return calls[-1] == 5
    return False


@row("../security/randomness-link-keys",
     'if len(self.x) != len(self.commitments) or len(self.x) != len(self.out) + 1 or any(H(w.tobytes()) != c for w, c in zip(self.x, self.commitments)):',
     'if any(H(w.tobytes()) != c for w, c in zip(self.x, self.commitments)):',
     'for form in ("wait", "seal"):')
def link_keys_short_lists():
    """The coordinator sends party 1 commitment and opening lists that hold only party 1's own value and leave out the other two signers."""
    m = model("randomness_link_keys")
    rng, P = m.world(0)
    m.exchange_all(P, [rng.bytes(32) for _ in P])
    p = P[1]
    p.begin([b"0" * 32, p.start(rng.bytes(32)), b"2" * 32], b"m" * 64)
    p.enter("open")
    c = p.step()
    p.enter([c])
    w = p.step()
    p.enter([w])
    return not isinstance(p.step(), str)


@row("../security/randomness-pingo-keys",
     'test(len(both) == self.n and all(x[:64] == self.coms[j][:64] for j, x in enumerate(both)), "G7")',
     'test(all(x[:64] == self.coms[j][:64] for j, x in enumerate(both)), "G7")',
     'print("1. A planted key at 5 of 5')
def pingo_keys_short_openings():
    """The coordinator sends an honest party the list of opening strings with the last party's string left off, so that party's commitment is never opened."""
    m = model("randomness_pingo_keys")
    runs, tape, _ = m.keygen(m.ROWS[3], lambda i: 0, m.PLAIN, last="four")
    coms = tape["four"][0]
    sds = [r.four(coms, None)[0] for r in runs]
    try:
        return isinstance(runs[0].five(sds[:4], {})[0], bytes)
    except m.Stop:
        return False


@row("../security/resets-gyre-helped",
     'need(all(0 <= j < len(self.links) for j in S) and self.a in senders',
     'need(self.a in senders',
     'FORMS = [')
def gyre_helped_handoff_place():
    """The coordinator names place -1 in S, so an honest sender hands off under its link to signer 2 at an aliased place."""
    import numpy as np
    m = model("resets_gyre_helped")
    rules = m.Rules(7, 2, 0, False)
    x = m.Sender(rules, 0, np.zeros(m.L * m.N, dtype=np.int64), [b"a", b"b", b"c"], None)
    try:
        return x.send((0, -1), [b"n0", b"n1"], [0, 1, 2, 3, 4]) is not None
    except m.Refusal:
        return False


@row("../security/resets-lift-glaze-pingo-play",
     'self.test(len(coins) == 5 and all(H("coin", j, c) == self.cms[j] for j, c in enumerate(coins)), "V3")',
     'self.test(all(H("coin", j, c) == self.cms[j] for j, c in enumerate(coins)), "V3")',
     'print("1. Key generation')
def pingo_short_coins():
    """The coordinator sends only four of the five coins in round 3, leaving out the coin of party 4."""
    m = model("resets_lift_glaze_pingo_play")
    m.LISTED.update((i, m.H("lasting", 0, i)) for i in range(5))
    runs = [m.Run(i, m.LISTED[i], m.H("bytes", 0, i), "test") for i in range(5)]
    toward = lambda sent, i: {j: s[1][i] for j, s in enumerate(sent) if j != i}
    first = [r.one() for r in runs]
    cms = [f[0] for f in first]
    second = [r.two(cms, toward(first, r.i)) for r in runs]
    sid = m.H("view", cms)
    coins = [m.xor(s[0], m.veil(0, sid, i, m.H("parcels", sid, i, toward(first, i)), list(toward(second, i).values()))) for i, s in enumerate(second)]
    try:
        return runs[0].three(coins[:4], toward(second, 0)) is not None
    except m.Stop:
        return False


@row("../security/resets-moulin-tracked",
     'if not self.passed or not 0 <= a < len(self.serving) or a in self.stage:',
     'if not self.passed or a in self.stage:',
     'print("plays beside good signers, unless a line names a corrupt one")')
def resets_moulin_round1_attempt():
    """The coordinator asks a keyed party for round 1 of attempt -1, so it opens the last serving piece under a negative attempt."""
    m = model("resets_moulin_tracked")
    w = m.World(1, m.ALL)
    run = m.Run(w, 1, [1, 4, 5])
    h = run.p[1]
    return h.round1(-1, b"approved by all") is not None


@row("../security/second-committees-gyre-kept",
     'if 1 <= i <= len(task["old"]) and holds(task["old"][i - 1][0], sig, "given", task["id"], sid, view, digests)',
     'if holds(task["old"][i - 1][0], sig, "given", task["id"], sid, view, digests)',
     'for f, n, batches in ((1, 4, 200), (2, 7, 60)):')
def second_committees_gyre_kept():
    """The coordinator relays the gifts of a two-host record again under the places 0 and -1, so the newcomer counts four givers where only two exist."""
    import numpy as np
    m = model("second_committees_gyre_kept")
    rng = np.random.default_rng(0)
    old = [m.Host(i, 1, rng, True) for i in (1, 2)]
    new = m.Host(1, 1, rng, True)
    task = dict(old=tuple(p.entry for p in old), new=(new.entry,), id=b"t", key=b"k")
    sid, view, gifts = b"s", b"v", []
    for i in (1, 2, 0, -1):
        giver = old[i - 1]
        ct, k = m.encaps(new.entry[1], m.H("coins", i))
        body = m.stream(k, ct, sid, view, i, 1) % m.Q
        digests = [m.H(ct, body)]
        gifts.append((i, digests, m.sign(giver.master, "given", task["id"], sid, view, digests), (ct, body)))
    return new.take(task, sid, view, gifts) is not None
