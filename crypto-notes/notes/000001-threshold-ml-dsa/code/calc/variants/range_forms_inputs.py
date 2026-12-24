"""Range keys, the forms in section 8 of proofs/range-keys.md: plays on rules of Tables A to E, as Table 1 there lists them, and three limits under all rules (sections 2 and 8).

Run:  python3 range_forms_inputs.py   (under five minutes)

The parties are in _range_forms_parties.py and _range_direct.py. The adversary is the network, plays the caller of each process and holds at most f parties of each list, but for some plays on a list of four with two liars. It is also the coordinator, but in plays on names and progress.
A play on the key works if a verifier takes a card and a signature on a message that nobody approved. A play on the count works if the challenges that honest parties answered under one key pass the budget at some root.
"""
import sys

from _range_direct import *

TW, TERMS, SIGMA = np.exp(1j * np.pi * np.arange(256) / 256), b"heights 1 to 99", 12945
over = lambda a, c: np.rint((np.fft.ifft(np.fft.fft(a * TW) / np.fft.fft(c * TW)) / TW).real).astype(np.int64)
class Stop(Exception): pass
def must(x):
    if x is None: raise Stop
    return x
def play(f, *a, **k):
    def run(net):
        try: return f(net, *a, **k)
        except Stop: return False
    return run
def make(seed=0, drop=()): n = Net(seed, drop); n.rows, n.approved, n.answered, n.largest = {}, set(), {}, 2; return n
def each(who, f): return {i: r for i, x in who.items() if (r := f(i, x)) is not None}
relay = lambda echoes, l: {i: e[l] for i, e in echoes.items() if l in e}
PLAIN, TURNED, LIMIT, ONE = build(), build(turn=True), build(worst=260, B=500), build(worst=60, B=200, roots=1)


class World:
    def __init__(w, net, N, bad=(), b=PLAIN, want=4, builds={}, ids={}, lead_bad=True, barred=lambda ls: ()):
        w.net, w.N, w.bad, w.b, w.want, w.f, w.all = net, N, list(bad), b, want, faults(N), list(range(1, N + 1)); w.D = w.f + 1
        w.ids = {i: ids.get(i) or net.pair("sig") for i in w.all}; w.ls = dict(T=w.D, keys={i: k[1] for i, k in w.ids.items()}); w.lid = H("list", w.ls)
        w.P = {i: Node(net, i, dict(sk=w.ids[i][0], lasting=net.rng.bytes(32), list=w.ls, build=builds.get(i, b)), want, TERMS, i in bad) for i in w.all}
        w.lead, w.V, w.good = Lead(net, w.ls, b, want, TERMS, barred(w.ls), lead_bad), Verifier(net, w.lid), [i for i in w.all if i not in bad]; w.V.admit(w.ls, len(w.bad))
    def deal(w, sent=lambda l, ds: ds, **how):
        """Rounds 1 to 4. Corrupt dealers deal as the play says, and a corrupt coordinator may change the request of round 4."""
        lives = w.lead.lives(lives=each(w.P, lambda i, x: x.hello())); w.J = each(w.P, lambda i, x: x.join(lives=lives)); w.F = must(w.lead.flags(joins=w.J)); w.sid = w.lead.sid
        def deal(i, x):
            if i not in w.F or not x.corrupt: return x.deal(joins=w.F[i]) if i in w.F else None
            x.go(3); x.flagged, x.coin = set(w.F[i]), x.fresh(); return x.done(x.dealing(x.coin, w.F[i], **how))
        w.dealt = each(w.P, deal); fw = must(w.lead.forward(dealings=w.dealt)); w.verdicts = each(w.P, lambda l, x: x.check(dealings=sent(l, fw[l])) if l in fw else None); return w
    def at0(w, shares):
        S = sorted(shares)[:w.D]
        if len(S) < w.D: raise Stop
        return at(S, [shares[i] for i in S], 0)
    def key(w, salt=None, counted=None, P=None, K=None, x8=lambda i: {}, x9=lambda i: {}):
        """Rounds 5 to 9. A corrupt coordinator counts and orders as the play says, and tests no spare."""
        L = w.lead; r5 = L.pick(salt or w.net.rng.bytes(32), counted or sorted(L.D)) if L.corrupt else must(L.count(verdicts=w.verdicts))
        tags = each(w.P, lambda i, x: x.echo5(**r5)); sp = each(w.P, lambda i, x: x.spares(tags=relay(tags, i)))
        r7 = L.order([i for i in P or w.all if i in L.counted], K) if L.corrupt else must(L.plan(vectors=sp)); tags = each(w.P, lambda i, x: x.echo7(**r7)); o = each(w.P, lambda i, x: x.open8(tags=relay(tags, i), **x8(i)))
        w.ops = list(w.at0(o).reshape(-1, 17)) if L.corrupt else must(L.opened(vectors=o)); w.vouches = each(w.P, lambda i, x: x.vouch(ops=w.ops, **x9(i)))
        L.pk = w.pk = RHO + R.pack(R.Power2Round(strip(w.N, w.sid, L.K, w.ops, L.gk, L.total) % Q)[0], 10); w.plan, w.lay, w.g = H("plan", L.deal, r7), L.lay, L.g; return w
    def lone(w): return [w.good[0]] + w.bad + w.good[1:]  # an order in which nonce 0 has one honest lot
    mu = lambda w, M: R.mu_of(R.H(w.pk, 64), b"", M)
    def echo(w, v, M, who, more=lambda i: {}):
        for i in who: w.P[i].approve(v, M)
        return each({i: w.P[i] for i in who}, lambda i, x: x.echo(index=v, sum=w.lead.sums[v], **more(i))) | {b: w.P[b].tags(H("request", w.plan, w.mu(M), v, w.lead.sums[v])) for b in w.bad}
    def opens(w, v, M, who=None, more=lambda i: {}):
        tags = w.echo(v, M, who or w.good, more); out = each({i: w.P[i] for i in who or w.good}, lambda i, x: x.open(index=v, tags=relay(tags, i))) | {b: w.P[b].ix[v]["op"] for b in w.bad}
        return tags, list(w.at0(out).reshape(-1, 17))
    def ch(w, v, M, ops, g=None): return challenge(w.N, w.sid, w.lay[v], ops, w.g[v] if g is None else g, w.lead.sums[v], w.mu(M))
    def charge(w, v, M, ops): return R.Charge(w.ch(v, M, ops)[3])[:w.b["roots"]]
    def third(w, i, v, tags, ops, want=1, **more): return w.P[i].answer(index=v, want=want, ops=ops, tags=relay(tags, i), **more)
    def whole(w, i, share, v, c, gy=None, gk=None, y=1):
        """The response at 0, from the share of party i and the points of the corrupt parties."""
        if not isinstance(share, np.ndarray): raise Stop
        x1 = lambda b, lots, g: turned([w.P[b].pts[d][a, 34:] for d, a in lots], g)
        mine = [(y * x1(b, w.lay[v], w.g[v] if gy is None else gy) + R.mul(c, x1(b, w.lead.K, w.lead.gk if gk is None else gk))).ravel() % Q for b in w.bad]
        return R.centre(at([i] + w.bad, [share] + mine, 0), Q).reshape(5, 256)
    def known(w, lots, g): return sum(R.X(e, w.P[d].lots[a][0]) for (d, a), e in zip(lots, g) if d in w.bad)
    def card(w, pk, honest): return {i: w.vouches[i] for i in honest} | {b: w.net.sign(w.ids[b][0], "vouch", w.lid, pk, TERMS) for b in w.bad}
    def forge(w, s1, pk=None, vouches=None):
        pk, M = pk or w.pk, b"nobody approved this"; mu = R.mu_of(R.H(pk, 64), b"", M)
        if vouches is None: vouches = w.card(pk, [must(next((i for i in w.good if i in w.vouches), None))])
        for _ in range(60):
            y = w.net.rng.integers(-2 ** 18, 2 ** 18, (5, 256)); w1 = R.HighBits(R.matvec(A, y)); ct = R.H(mu + R.pack(w1, 4), 48); c = R.SampleInBall(ct)
            sig = R.Combine([y + R.mul(c, s1) - np.eye(1, 1280).reshape(5, 256).astype(np.int64)], pk, (0, w1, ct, c), b"", None)
            if sig: return w.V.verify(lid=w.lid, pk=pk, terms=TERMS, vouches=vouches, M=M, sig=sig) and (pk, M) not in w.net.approved
        return False
    def passed(w): return (sum((e for (p, _, _), e in w.net.answered.items() if p == w.plan), np.zeros(w.b["roots"], np.int64)) > w.b["B"] << 32).any()
    def case(w, i, l, seed=None, d=None):
        d = d or w.dealt[i]; return dict(inputs=w.lead.inputs, i=i, l=l, digests=w.J[i]["digests"], sig=w.J[i]["sig"], header=d["header"], seal=d["seal"], parcel=d["parcels"][l], seed=seed or w.P[l].kem[i][0])
    def wrap(w, rnd, v, out): return [dict(by=i, sid=w.sid, round=rnd, index=v, body=x) for i, x in out.items() if isinstance(x, np.ndarray)]
    def attempt(w, T, v, M, pub, swap=lambda r: r, calm=False):
        """One attempt under the honest leader T. All parties run the steps as written."""
        rq = T.ask(index=v, M=M, pub=pub)
        if rq is None: return None
        for x in w.P.values(): x.approve(v, M)
        tags = each(w.P, lambda i, x: x.echo(**rq)); w.second = w.wrap(2, v, each(w.P, lambda i, x: None if calm and i > 2 * w.f + 1 else x.open(index=v, tags=relay(tags, i)))); r3 = T.opened(replies=swap(w.second))
        if r3 is None or "skip" in r3: return None
        out = each(w.P, lambda i, x: x.answer(tags=relay(tags, i), **r3)); return T.combine(replies=w.wrap(3, v, out)) if r3["want"] else None
last = lambda N: list(range(N - faults(N) + 1, N + 1))
def keyed(net, N=4, b=PLAIN, want=4, builds={}, **k): w = World(net, N, last(N), b, want, builds).deal(); return w.key(P=w.lone(), **k)


# ---- Table A: lists and forms ----
def own_key(net, doubtful):
    """Keys of the adversary on a list of four vouch for a key that it drew."""
    w = World(net, 4, [3, 4][-doubtful:]); s1 = net.rng.integers(-4, 5, (5, 256)); pk = RHO + R.pack(R.Power2Round(R.matvec(A, s1) + net.rng.integers(-4, 5, (6, 256)))[0], 10)
    return w.forge(s1, pk, w.card(pk, []))
def two_holds(net, N=4, drop=False, frees=True):
    w = keyed(net, N, build(frees=frees)); one, two = w.good[:w.N - 2 * w.f], w.good[w.N - 2 * w.f:]
    if not drop: one, two = [1], [2]
    tags, ops = w.opens(0, b"one", one); c = w.ch(0, b"one", ops)[3]; z = w.whole(one[0], w.third(one[0], 0, tags, ops), 0, c)
    for i in one[1:] if drop else []: w.P[i].drop(index=0)
    tags = w.echo(0, b"two", (one[1:] if drop else []) + two); d = w.ch(0, b"two", ops)[3]
    return w.forge(over(z - w.whole(two[0], w.third(two[0], 0, tags, ops), 0, d), c - d))
def copied_key(net, drop=False):
    """Parties 1 and 2 also stand on a list with two liars of four, which copies the key. Their callers approve a message, or drop an index, for that list."""
    w = keyed(net); t = strip(4, w.sid, w.lead.K, w.ops, w.lead.gk, w.lead.total); u = World(net, 4, [3, 4], ids={1: w.ids[1], 2: w.ids[2]}).deal(); L = u.lead; order = L.order
    def copy(P, K=None): r = order(P, [3, 4]); L.total = (t + sum(commit(4, u.sid, i, a, u.P[i].lots[a][1])[1] for i, a in L.K)) % Q; return r | dict(sum=L.total)
    L.order = copy; u.key(); M = b"for the other list"
    if drop: Host(net, [w.P[1], u.P[1]]).drop(lid=u.lid, plan=u.plan, pk=u.pk, index=0); return w.P[1].ix[0]["state"] == "dropped"
    for i in (1, 2): Host(net, [w.P[i], u.P[i]]).approve(lid=u.lid, plan=u.plan, pk=u.pk, index=0, M=M)
    tags = each({i: w.P[i] for i in (1, 2)}, lambda i, x: x.echo(index=0, sum=w.lead.sums[0])) | w.echo(0, M, []); ops = list(w.at0({1: must(w.P[1].open(index=0, tags=relay(tags, 1))), 4: w.P[4].ix[0]["op"]}).reshape(-1, 17))
    ch = w.ch(0, M, ops); sig = R.Combine([w.whole(1, w.third(1, 0, tags, ops), 0, ch[3])], w.pk, ch, b"", None)
    return w.V.verify(pk=w.pk, terms=TERMS, vouches=w.card(w.pk, [1]), M=M, sig=must(sig))
def other_chain(net):
    """A verifier has admitted two sound lists, and is shown a block of the other committee."""
    x, y = World(net, 4), World(net, 7, lead_bad=False).deal().key(); x.V.admit(y.ls, 0); sig = must(y.attempt(Turn(net, y.P[1], None), 0, b"m", y.lead.publish()))
    return x.V.verify(lid=y.lid, pk=y.pk, terms=TERMS, vouches={i: y.vouches[i] for i in y.all[:y.D]}, M=b"m", sig=sig)
def mixed_turn(net):
    """Parties 1 and 2 run plain lots and party 3 turned ones. The salt is ground until two kept key lots have the exponent 0."""
    w = World(net, 4, [4], builds={3: TURNED}).deal(); must(w.verdicts.get(3)); heads = [head_of(w.sid, i, w.dealt[i]["header"]) for i in w.all]; nl = lots_of(4, 4)
    for n in itertools.count():
        salt = H(n); deal = deal_of(w.sid, salt, w.all, heads); K = [i for i in w.all if turn_of(net, TURNED, w.sid, deal, i, int(values(nl, "spares", deal, i)[0] % (1 + XS))) == 0]
        if len(K) >= 2: break
    w.key(salt=salt, P=w.lone(), K=K[:2]); tags, ops = w.opens(0, b"m"); g = [turn_of(net, TURNED, w.sid, deal, i, a) for i, a in w.lay[0]]; c, d = w.ch(0, b"m", ops)[3], w.ch(0, b"m", ops, g)[3]
    z, u = w.whole(1, w.third(1, 0, tags, ops), 0, c) - w.known(w.lay[0], w.g[0]), w.whole(3, w.third(3, 0, tags, ops), 0, d, g) - w.known(w.lay[0], g)
    return w.forge(over(R.X(g[0], z) - u, R.X(g[0], c) - d))
def mixed_scores(net, i, filled=False):
    """Party 3 reads nine scores and is shown the eight of the honest dealer i, as they came or filled up to its lengths. If it complains, its seed gives the row of i. Dealer 2 sends it no item."""
    def sent(l, ds):
        if l != 3: return {j: d for j, d in ds.items() if j != 3}
        d = must(ds.get(i)); h, p = d["header"], d["parcel"]
        return {i: d | dict(header=h | dict(sigma=np.pad(h["sigma"], ((0, 0), (0, 1)))), parcel=p | (dict(item=np.append(p["item"], 0)) if "item" in p else {})) if filled else d}
    w = World(net, 4, [4], builds={3: build(scores=9)}).deal(sent); seed = must(must(w.verdicts.get(3))["shown"].get(i)); nl = lots_of(4, 4)
    pts = points(net, w.sid, i, 3, 4, nl * W + 8, w.dealt[i]["parcels"][3], seed)[1][:nl * W].reshape(nl, W); row = at([3, 4], [pts, w.P[4].pts[i]], 0)
    w.key(counted=[1, 2, 4], K=[i, 4]); (_, a), (_, b) = w.lead.K
    return w.forge(R.centre(row[a, 34:], Q).reshape(5, 256) + w.P[4].lots[b][0])
def high_peak(net, mixed):
    """Party 1 answers a challenge over the limit, and party 2 never sees it and counts it at the limit."""
    for _ in range(25):
        w = keyed(net, 4, ONE, 8, {1: build(B=200, roots=1)} if mixed else {}); S, u, mine = 0, None, []
        for v in range(len(w.lay)):
            tags, ops = w.opens(v, b"m"); e = int(w.charge(v, b"m", ops)[0])
            if u is None and e > 60 << 32: u = v; w.third(1, v, tags, ops); continue
            if u is None: w.third(1, v, tags, ops, 0)
            if S + e + (60 << 32) > 200 << 32 and not (mixed and e > 60 << 32): break
            w.third(2, v, tags, ops, 0); S += e * (not (mixed and e > 60 << 32)); mine.append((v, tags, ops))
        for x in mine: w.third(2, *x)
        if w.passed(): return True
    return False


# ---- Table B: turned lots and more scores ----
def nilas_rule(net, N):
    w = keyed(net, N, TURNED); salt = lambda i: H("salt", i); tags, ops = w.opens(0, b"m", more=lambda i: dict(salt=salt(i))); out = []
    for i in w.good[:2]:
        g = spin(w.sid, w.mu(b"m"), salt(i), w.P[w.bad[0]].ix[0]["group"], w.D); c = w.ch(0, b"m", ops, g)[3]
        out.append((g[0], c, w.whole(i, w.third(i, 0, tags, ops), 0, c, g) - w.known(w.lay[0], g)))
    (g, c, z), (h, d, u) = out; e = (h - g) % 512
    return w.forge(over(R.X(e, z) - u, R.X(e, c) - d))
def told_turn(net, where, N):
    """Party 2 is told other exponents for the one honest lot."""
    w = World(net, N, last(N), TURNED).deal(); flip = lambda g, k=256: [(g[0] + k) % 512] + g[1:]; L = w.lead
    x8 = lambda i: {} if i != 2 else dict(gk=flip(L.gk)) if where == "key" else dict(gn=[flip(g) for g in L.g]) if where == "nonce" else {}
    w.key(P=w.lone(), K=[1] + w.bad, x8=x8, x9=lambda i: dict(g=flip(L.gk)) if i == 2 and where == "vouch" else {})
    if where == "vouch":
        pk = RHO + R.pack(R.Power2Round(strip(N, w.sid, L.K, w.ops, flip(L.gk), L.total) % Q)[0], 10)
        return pk != w.pk and all(net.valid(w.ls["keys"][i], v, "vouch", w.lid, k, TERMS) for k, h in ((w.pk, 1), (pk, 2)) for i, v in w.card(k, [h]).items())
    tags, ops = w.opens(0, b"m"); c = w.ch(0, b"m", ops)[3]; z = w.whole(1, w.third(1, 0, tags, ops), 0, c); g = flip(w.g[0])
    if where == "answer": d = w.ch(0, b"m", ops, g)[3]; return w.forge(over(z - w.whole(2, w.third(2, 0, tags, ops, g=g), 0, d), c - d))
    share, rest = w.third(2, 0, tags, ops), w.known(L.K, L.gk)
    if where == "key": return w.forge(over(z - w.whole(2, share, 0, c, gk=flip(L.gk)), 2 * c) + rest)
    return w.forge(over(z - (z - w.whole(2, share, 0, c, gy=g)) // 2 - w.known(w.lay[0], w.g[0]), c))
def aligned(net, how):
    """Two dealers of seven keep for each nonce lot the best of 256 seeds. The coordinator is honest."""
    for _ in range(16 if how == "few" else 4):
        w = World(net, 7, [6, 7], TURNED, 2 if how == "few" else 14, lead_bad=False)
        for b in w.bad:
            def seeds(sd, x=w.P[b]):
                for a in range(1 + XS, x.nl):
                    g = turn_of(net, TURNED, x.sid, x.sid, x.i, a) if how == "knows" else 0; tries = net.rng.integers(0, Q, (256, 17))
                    sd[a] = max(tries, key=lambda t: R.X(g, first(7, x.sid, x.i, a, tuple(map(int, t))))[0])
                return sd
            w.P[b].seeds = seeds
        w.deal().key(); pairs = [(v, g) for v, g in zip(w.lay, w.g) if {6, 7} <= {i for i, _ in v}]; high = [np.concatenate([p := w.known(v, g)[0], -p]) > 4.5 * SIGMA for v, g in pairs]
        if how == "few" and any(h[g[[i for i, _ in v].index(6)]] and h[g[[i for i, _ in v].index(7)]] and len({e for (i, _), e in zip(v, g) if i > 5}) == 1 for (v, g), h in zip(pairs, high)): return True
        if how != "few" and len(pairs) >= 2: return not w.lead.named and np.all(high, 0).any()
    return False
def shared_mask(net):
    w = World(net, 4, [4], build(scores=9)).deal(); h = w.dealt[1]["header"]; shown = (h["sigma"][0, 8] - h["sigma"][0, 0]) % Q
    nl = lots_of(4, 4); row = net.rows[w.sid, 1][:nl * W].reshape(nl, W); core = core_of(w.sid, 1, h)
    return shown == (sums(row, 8, 0, "weights", core) - sums(row, 0, 0, "weights", core)) % Q
def no_scores(net):
    """Dealer 4 sends no score and false points to party 2. A faulty first leader counts it, and party 1 leads later."""
    w = World(net, 4, [4], build(scores=9)).deal(ns=0, shift={2: 1}); w.key(P=w.lone(), K=[1, 3]); T = Turn(net, w.P[1], None); w.attempt(T, 0, b"m", w.lead.publish())
    return bool(T.named & set(w.good))

def two_victims(net):
    """Dealer 4 sends false points to parties 2 and 3. The coordinator is honest, and the play works if no key comes out."""
    w = World(net, 4, [4], build(scores=9), lead_bad=False).deal(shift={2: 1, 3: 1})
    try: return len(w.key().vouches) < w.D
    except Stop: return True


# ---- Table C: the states of an index ----
def erased(net, N, frees=False):
    """Party 1 holds the request, drops the index and is asked for its share. Its build keeps the echoed digest, unless frees is set."""
    w = keyed(net, N, build(frees=frees)); tags, ops = w.opens(0, b"m"); w.P[1].drop(index=0); c = w.ch(0, b"m", ops)[3]
    return w.forge(over(w.whole(1, w.third(1, 0, tags, ops), 0, c, y=0), c))
def reopened(net):
    """An index that too few parties echoed is dropped and then asked for its openings."""
    w = keyed(net, 4, build(frees=False)); tags = w.echo(0, b"m", [1]); w.P[1].drop(index=0)
    return w.P[1].open(index=0, tags=relay(tags, 1)) is not None
def after_refusal(net, who, frees=True):
    """Parties 1 and 2 refuse an index. The next message is picked after the opening, for a challenge whose hash starts with a zero byte."""
    w = keyed(net, 4, build(worst=260, frees=frees), 8)
    for v in range(len(w.lay)):
        tags, ops = w.opens(v, b"m", [1, 2]); high = w.charge(v, b"m", ops).max() > 260 << 32
        for i in (1, 2): w.third(i, v, tags, ops, 0)
        if high: break
        w.third(3, v, w.echo(v, b"m", [1, 2, 3]), ops, 0)
    else: return False
    w1 = R.pack(w.ch(v, b"m", ops)[1], 4); M = next(M for n in itertools.count() if R.H(w.mu(M := b"%d" % n) + w1, 48)[0] == 0 and w.charge(v, M, ops).max() <= 260 << 32)
    if who == "again": M = b"m"
    tags = w.echo(v, M, [2, 3]); _, _, ct, c = w.ch(v, M, ops)
    if who == "open": return w.P[2].open(index=v, tags=relay(tags, 2)) is not None
    if who == 3: z = w.whole(3, w.third(3, v, tags, ops), v, c); return ct[0] == 0 and R.MLDSA_Verify(w.pk, M, R.Combine([z], w.pk, w.ch(v, M, ops), b"", None) or b"", b"")
    return w.forge(over(w.whole(2, w.third(2, v, tags, ops), v, c, y=0), c))
def two_budgets(net, how):
    """Party 1 answers until its ledger is full. Party 2 is led to leave these indexes out, and answers the next ones."""
    w = keyed(net, 4, build(B=500) if how == "drop" else LIMIT, 14); high = lambda v, M, ops: w.charge(v, M, ops).max() > 260 << 32; who = 1
    for v in range(len(w.lay)):
        if who == 2: tags, ops = w.opens(v, b"m"); w.third(2, v, tags, ops); continue
        tags, ops = w.opens(v, b"m", [1, 3] if how in ("drop", "hold") else None)
        if w.third(1, v, tags, ops) is None: who = 2
        if how == "drop": w.P[2].drop(index=v)
        if how == "word": w.third(2, v, tags, ops, 0, refused=True)
        if how == "openings": w.third(2, v, tags, next(o for _ in itertools.count() if high(v, b"m", o := list(net.rng.integers(0, Q, (w.D, 17))))), 0)
        if how == "hold": M = next(M for n in itertools.count() if high(v, M := b"%d" % n, ops)); w.P[2].approve(v, M); w.P[2].echo(index=v, sum=w.lead.sums[v]); w.third(2, v, {}, ops, 0)
    return w.passed()
def full_ledger(net):
    """Party 2 charges later indexes first, so that its budget refuses an index which party 1 has answered."""
    w = keyed(net, 4, LIMIT, 14); u, S, mine = None, 0, []
    for v in range(len(w.lay)):
        tags, ops = w.opens(v, b"m"); e = w.charge(v, b"m", ops)
        if e.max() > 260 << 32: w.third(1, v, tags, ops, 0); w.third(2, v, tags, ops, 0)
        elif u is None: u = v, tags, ops, e; w.third(1, v, tags, ops)
        elif (S + e).max() <= 500 << 32: S = S + e; w.third(2, v, tags, ops, 0); mine.append((v, tags, ops))
        else: break
        if u and (S + u[3]).max() > 500 << 32: break
    w.third(2, *must(u)[:3], 0)
    for x in mine: w.third(2, *x)
    return w.passed()
def replay(net, drop=False):
    """A faulty leader serves an index to party 1 alone. Party 2 replays it with no share wanted, and party 4 is silent. Gives True if the index is closed at all honest parties."""
    w = keyed(net); tags = w.echo(0, b"m", w.good); ops = list(w.at0({1: w.P[1].open(index=0, tags=relay(tags, 1)), 4: w.P[4].ix[0]["op"]}).reshape(-1, 17)); w.third(1, 0, tags, ops)
    if drop: w.P[3].drop(index=0)
    T = Turn(net, w.P[2], None); T.closing = True; pub = w.lead.publish(); del w.P[4]; w.attempt(T, 0, b"m", pub)
    return all(x.ix[0]["state"] != "open" for x in w.P.values()) and not T.named
def turns(net, how, close=False):
    """Party 4 and party 2 lead in turn, on a budget that covers two open indexes. Party 4 shows its index with another message to each honest party, drops the echoes on one message, or serves the index to party 1 alone. It is silent in the other turns.
    With close, party 2 first replays the index of party 4. Gives the number of faulty turns after which party 2 still signs, and the last refusal."""
    w = keyed(net, 4, build(B=2 * WORST + 1000), 6); pub, liar = w.lead.publish(), w.P[4]
    for v in (0, 2, 4):
        w.P[4] = liar
        if how != "alone": [w.echo(v, b"for party %d" % i if how == "split" else b"m", [i]) for i in w.good]
        else: tags = w.echo(v, b"m", w.good); w.third(1, v, tags, list(w.at0({1: w.P[1].open(index=v, tags=relay(tags, 1)), 4: liar.ix[v]["op"]}).reshape(-1, 17)))
        del w.P[4]
        if close: T = Turn(net, w.P[2], None); T.closing = True; w.attempt(T, v, b"m", pub)
        if not w.attempt(Turn(net, w.P[2], None), v + 1, b"m", pub): return v // 2, [r for who, _, r in net.refused if who != "turn"][-1]
    return 3, None
def calm(net):
    """An honest leader asks three parties of four for openings, and sends round 3 to all."""
    w = World(net, 4, lead_bad=False).deal().key(); w.attempt(Turn(net, w.P[1], None), 0, b"m", w.lead.publish(), calm=True)
    return w.P[4].ix[0]["state"] == "open"
def skips(net):
    """An honest leader signs until the budget refuses a challenge. The play works if a party stops earlier, for indexes that it counts as open."""
    w = World(net, 4, [], build(worst=260, B=700), 12, lead_bad=False).deal().key(); T, pub = Turn(net, w.P[1], None), w.lead.publish()
    for v in range(len(w.lay)):
        w.attempt(T, v, b"m", pub); why = {r for _, _, r in net.refused}
        if "base: budget" in why or "base: reserve" in why: return "base: budget" not in why
    return False


# ---- Table D: a judge and later leaders ----
def frame(net, how):
    """A case against an honest dealer, from the view of the coordinator and the keys of a corrupt party, which is 4, or 2 in the session of seven."""
    b = build(scores=9) if how in ("rule", "scores") else PLAIN; w = World(net, 7, [2, 3]) if how == "list" else World(net, 4, [4], b); w.deal()
    i, l = (1, 2) if how == "list" else (3, 4) if how in ("sid", "rule", "scores") else (1, 4); case = w.case(i, l); sk, vk = net.pair("sig"); h = case["header"]; false = h | dict(sigma=(h["sigma"] + 1) % Q)
    J = Judge(net, [dict(T=2, keys={k: w.ls["keys"][k] for k in range(1, 5)}) if how == "list" else w.ls], b if how == "scores" else PLAIN)
    if how == "join": x = case["inputs"] | dict(lives=case["inputs"]["lives"] | {i: H("ek", vk)}); case |= dict(inputs=x, header=false, seal=(vk, net.sign(sk, "deal", head_of(sid_of(x), i, false))))
    if how == "life": case |= dict(header=false, seal=(vk, net.sign(sk, "deal", head_of(w.sid, i, false))))
    if how == "seal": case |= dict(header=false)
    if how == "leaf": case |= dict(parcel=case["parcel"] | dict(item=(case["parcel"]["item"] + 1) % Q))
    if how == "seed": case |= dict(seed=net.rng.bytes(32))
    if how == "sid": case |= dict(inputs=case["inputs"] | dict(want=8), sid=w.sid)
    if how == "short": case |= dict(parcel=case["parcel"] | dict(item=case["parcel"]["item"][:-1]))
    if how == "self": case |= dict(l=i)
    return J.weigh(**case) == ("convicted", w.ls["keys"][i])
def two_headers(net):
    """Dealer 4 seals a true and a false header. Party 2 complains on the false one."""
    w = World(net, 4, [4]).deal(shift={2: 1}); seed = must(w.verdicts[2]["shown"].get(4))
    return Judge(net, [w.ls], PLAIN).weigh(**w.case(4, 2, seed, w.P[4].dealing(w.P[4].coin, w.F[4]))) == ("named", w.ls["keys"][2])
def barred(net, how):
    """Party 1 leads on a first list and then counts dealers on a second one, where party 4 of the first list stands at place 2. Gives True if it leaves out an honest dealer or, in the true case, place 2 alone."""
    w = World(net, 4, [3, 4] if how == "liars" else [4]).deal(shift={} if how == "liars" else {2: 1}); T = Turn(net, w.P[1], Judge(net, [w.ls], PLAIN)); key = w.ls["keys"]
    if how == "liars":
        w.key(); false = net.rng.integers(0, Q, 34)
        def lie(r): true = {m["by"]: m["body"] for m in r}; mine = at([3, 4], [true[3], true[4]], 1); return [m | dict(body=at([0, 1], [false, mine], m["by"])) if m["by"] in w.bad else m for m in r]
        w.attempt(T, 0, b"m", w.lead.publish(), lie)
    else: T.bar(**dict(word=dict(case=w.case(2, 4), dealer=key[2]), name=dict(dealer=key[2])).get(how, {}) | ({} if how == "word" else dict(case=w.case(4, 2, w.verdicts[2]["shown"][4]))))
    u = World(net, 5, [2], ids={1: w.ids[1], 2: w.ids[4], 3: w.ids[2]}, lead_bad=False, barred=T.bars).deal().key(); out = set(u.all) - set(u.lead.counted)
    return out == {2} if how == "true" else bool(out & set(u.good))
def later(net, how):
    """A faulty first leader publishes a false copy, and party 1 leads."""
    w = World(net, 4, [4], TURNED).deal(false=range(1 + XS, 9) if how in ("layout", "true") else ()); w.key(P=w.lone()); T, pub = Turn(net, w.P[1], None), w.lead.publish()
    if how == "digests": pub["digests"][0][0] = net.rng.bytes(64)
    if how == "layout": pub["lay"][0] = [(2, pub["lay"][0][0][1]), (3, pub["lay"][0][1][1])]
    if how == "exponents": pub["g"][0] = [(e + 1) % 512 for e in pub["g"][0]]
    if how == "key": pub["pk"] = RHO + R.pack(net.rng.integers(0, 1024, (6, 256)), 10)
    if how in ("sid", "form"): pub |= dict(sid=net.rng.bytes(32)) if how == "sid" else dict(worst=1)
    if how == "sum": pub["sums"][0] = (pub["sums"][0] + 1) % 512
    if how == "late": w.attempt(T, 1, b"m", pub); old = [m for m in w.second if m["by"] == 2]
    if how == "process": u = World(net, 4, [4], TURNED, ids=w.ids).deal().key(); u.attempt(Turn(net, u.P[1], None), 0, b"m", u.lead.publish()); old = [m for m in u.second if m["by"] == 2]
    sig = w.attempt(T, 0, b"m", pub, (lambda r: [m for m in r if m["by"] != 2] + old) if how in ("late", "process") else lambda r: r)
    if how == "true": return sig is None and T.named == {4}
    if how == "sum": return any("d" in w.P[i].ix[0] for i in w.good)
    return sig is None and all(w.P[i].ix[0]["state"] == "charged" for i in w.good) if how in ("exponents", "key", "form") else bool(T.named & set(w.good))


# ---- Table E: parcels that travel directly ----
class Far(World):
    """An honest coordinator. The hosts of corrupt parties run as written, and the play changes what they send."""
    def __init__(w, net, N, bad=(), hosts=None, ids={}, want=4, b=PLAIN):
        super().__init__(net, N, bad, b, want, ids=ids, lead_bad=False); w.lead, w.H = Direct(net, w.ls, w.b, w.want, TERMS), hosts or {i: Post(net, i) for i in w.all}
    def deal(w, how={}, silent=()):
        lives = w.lead.lives(lives=each(w.P, lambda i, x: x.hello())); w.J = each(w.P, lambda i, x: w.H[i].join(x, x.disk, w.want, TERMS, lives))
        w.F = must(w.lead.flags(joins={i: j for i, j in w.J.items() if i not in silent})); w.sid = w.lead.sid
        def deal(i, x):
            if i not in w.F or not x.corrupt: return x.deal(joins=w.F[i]) if i in w.F else None
            x.go(3); x.flagged, x.coin = set(w.F[i]), x.fresh(); return x.done(x.dealing(x.coin, w.F[i], **how.get(i, {})))
        cut = {i: w.H[i].cut(w.sid, i, d) for i, d in each(w.P, deal).items()}
        w.dealt, w.mail = {i: c[0] for i, c in cut.items()}, {(i, l): m for i, c in cut.items() for l, m in c[1].items()}; return w
    def false(w, i, l): p = w.mail[i, l]["parcel"]; return p | (dict(item=(p["item"] + 1) % Q) if "item" in p else dict(ct=w.net.rng.bytes(32)))
    def carry(w, lost=(), false=(), only=None):
        for (i, l), m in w.mail.items():
            if (i, l) not in lost and (only is None or (i, l) in only): w.H[l].parcel(**(m | (dict(parcel=w.false(i, l)) if (i, l) in false else {})))
        return w
    def ask(w, told={}, late=(), first=lambda q: []):
        """told holds reports of corrupt parties, and first gives reports that the network brings ahead of the true ones."""
        q = must(w.lead.fronts(dealings={i: d for i, d in w.dealt.items() if i not in late})); w.reports = list(each({l: w.H[l] for l in w.F if l not in told}, lambda l, h: h.ask(**q)).values())
        w.wants = must(w.lead.wanted(reports=first(q) + w.reports + [dict(by=l, link=l, sid=w.sid, ask=q["ask"], lack=x) for l, x in told.items()])); return w
    def relay(w, serve=lambda i, l, p: p): return w.lead.relay(parcels={(i, l): [p] for i, l in w.wants if (p := serve(i, l, w.H[i].fetch(sid=w.sid, l=l))) is not None})
    def fourth(w, r4): w.r4 = must(r4); w.verdicts = each({l: w.H[l] for l in r4}, lambda l, h: h.fourth(**r4[l])); return w
    def leave(w):
        for b in w.bad: del w.P[b]; w.verdicts.pop(b, None)
        return w
    def names(w): return bool((w.lead.named | w.lead.convicted) & set(w.good))
none = lambda i, l, p: None
def lost(f):
    """The play works if no card comes out. The corrupt parties fall silent after round 4."""
    def run(net, *a):
        try: w = f(net, *a).leave().key(); return len(w.vouches) < w.D
        except Stop: return True
    return run
@lost
def parcel_for(net, how, N=4):
    """The last dealer withholds, spoils or lengthens the parcel of party 2."""
    w = Far(net, N, [N]).deal({N: dict(extra={2: 1}) if how.startswith("long") else dict(shift={2: 1}) if how == "shifted" else {}}); x = (N, 2)
    w.carry(lost=[x] if how.startswith("withheld") or how == "long, fetched" else [], false=[x] if how.startswith("false") else [])
    if how == "withheld, early" and w.lead.fronts(dealings=w.dealt) and (r4 := w.lead.relay(parcels={})): return w.fourth(r4)  # a caller that tries round 4 at once
    w.ask(first=lambda q: [dict(by=2, link=N, sid=w.sid, ask=q["ask"], lack=[])] if how == "withheld, forged" else [])
    if how == "replaced": w.carry(only=[x], false=[x])
    w.fourth(w.relay(lambda i, l, p: None if how.endswith(("not served", "late")) else w.false(i, l) if how.endswith("served false") else p))
    if how.endswith("late"): w.lead.relay(parcels={x: [w.mail[x]["parcel"]]})
    return w
@lost
def long_and_short(net):
    """Dealers 1 and 7 seal a long and a short parcel for party 4, so that the total length fits."""
    w = Far(net, 7, [1, 7]).deal({1: dict(extra={4: 1}), 7: dict(extra={4: -1})}).carry().ask(); return w.fourth(w.relay())
@lost
def false_report(net, how, N=4):
    """The last party reports that parcels lack: those of all others, also with no join of its own, or its own."""
    w = Far(net, N, [N]).deal(silent=[N] if how == "no join" else []).carry(); w.ask({N: [N] if how == "itself" else w.good}); return w.fourth(w.relay())
@lost
def resent(net, to):
    """Dealer 4 withholds a parcel until the reply of party 2 in round 4 is lost, and then hands it to the host or to the coordinator, which sends its request again."""
    w = Far(net, 4, [4]).deal().carry(lost=[(4, 2)]).ask(); w.fourth(w.relay(none)); del w.verdicts[2]
    if to == "host": w.carry(only=[(4, 2)])
    r4 = must(w.lead.relay(parcels={} if to == "host" else {(4, 2): [w.mail[4, 2]["parcel"]]})); w.verdicts |= each({2: w.H[2]}, lambda l, h: h.fourth(**r4[l])); return w
@lost
def calm_direct(net, b=PLAIN): w = Far(net, 4, b=b).deal().carry().ask(); return w.fourth(w.relay())
@lost
def second_front(net, N):
    """The dealings of 1 and of all corrupt dealers but the last come late. The last one serves one party at the first fetch, then seals a second header and withholds the new parcel of this party.
    The move needs a coordinator that keeps the parcel which passed under the first header."""
    w = Far(net, N, last(N)).deal(); x, v = w.P[N], w.f + 1; w.carry(lost=[m for m in w.mail if m[0] == N]).ask(late=[1] + w.bad[:-1]); r4 = w.relay(lambda i, l, p: p if l == v else None)
    if r4: return w.fourth(r4)
    d = x.dealing(x.coin, w.F[N], shift={v: 1}); new = d.pop("parcels"); w.dealt[N] = d
    return w.fourth(w.ask().relay(lambda i, l, p: None if l == v else new[l]))
@lost
def two_late(net, what):
    """Dealer 4 withholds all parcels. The parcels of dealer 1 come only at a second fetch, or its dealing comes after the first ask."""
    w = Far(net, 4, [4]).deal(); w.carry(lost=[x for x in w.mail if x[0] == 4 or x[0] == 1 and what == "parcels"]).ask(late=[1] if what == "dealing" else [])
    return w.fourth(w.relay(none) or (w.ask() if what == "dealing" else w).relay(lambda i, l, p: p if i == 1 else None))
@lost
def old_reports(net):
    """Dealers 1 and 7 come late, 6 withholds all parcels and 7 that of party 2. The network brings the reports of the first ask again."""
    w = Far(net, 7, [6, 7]).deal(); w.carry(lost=[x for x in w.mail if x[0] == 6 or x == (7, 2)]).ask(late=[1, 7]); old = w.reports
    return w.fourth(w.relay(none) or w.ask(first=lambda q: old).relay(none))
@lost
def two_shapes(net):
    """Two sessions of two shapes run at once on the same hosts. Dealer 4 hands party 2 its parcel in the other session only."""
    w = Far(net, 4, [4]); u = Far(net, 4, [4], hosts=w.H, ids=w.ids, want=6); w.deal(); u.deal(); u.carry(only=[(4, 2)]); w.carry(lost=[(4, 2)]).ask(); return w.fourth(w.relay(none))
def named(net, how):
    """Plays on names: complaints on a false parcel, with no parcel or on a dropped dealer, and an honest dealer that is late."""
    w = Far(net, 4, [] if how == "late" else [4]).deal({4: dict(shift={2: 1})} if how in ("bare", "true", "dropped") else {}); w.carry(lost=dict(late=[(1, 3)], dropped=[(4, 3)]).get(how, [])).ask()
    w.fourth(w.relay(none)); p = w.mail[1, 4]["parcel"]
    if how in ("false", "long"): w.verdicts[4] = dict(good=[4], shown={1: w.P[4].kem[1][0]}, parcels={1: w.false(1, 4) if how == "false" else p | dict(item=np.append(p["item"], 0))})
    must(w.lead.count(verdicts=w.verdicts))
    return w.lead.convicted == {4} and not w.names() if how == "true" else not w.lead.convicted if how == "dropped" else w.names()


# ---- honest runs ----
SIGNED = []
def signs(net, N, b, want, drop=(), ids={}, say=""):
    """An honest key generation, and a leader in turn for each index."""
    w = World(net, N, [], b, want, ids=ids, lead_bad=False).deal().key(); pub, ok, card = w.lead.publish(), [], {i: w.vouches[i] for i in w.all[:w.D]}
    for v in range(len(w.lay)):
        if v in drop: each(w.P, lambda i, x: x.drop(index=v)); continue
        T = Turn(net, w.P[v % N + 1], None); sig = w.attempt(T, v, b"block %d" % v, pub)
        if w.P[1].ix[v]["state"] != "refused": ok.append(bool(sig) and w.V.verify(lid=w.lid, pk=w.pk, terms=TERMS, vouches=card, M=b"block %d" % v, sig=sig) and not T.named)
    states = [x["state"] for x in w.P[1].ix]; SIGNED.extend(ok)
    print("N = %d, %s: %d of %d signatures verify, %d refused, %d dropped" % (N, say, sum(ok), len(ok), states.count("refused"), states.count("dropped")), flush=True)
    return all(ok) and not net.refused and not w.lead.named and all([x["state"] for x in p.ix] == states for p in w.P.values())
def far_signs(net, N):
    """Parcels travel directly, and the network loses each third one and changes one."""
    w = Far(net, N).deal(); gone = sorted(w.mail)[::3]; w.carry(lost=gone, false=[sorted(w.mail)[1]]).ask(); w.fourth(w.relay()).key(); pub, card = w.lead.publish(), {i: w.vouches[i] for i in w.all[:w.D]}
    ok = [bool(sig := w.attempt(Turn(net, w.P[v + 1], None), v, b"block %d" % v, pub)) and w.V.verify(lid=w.lid, pk=w.pk, terms=TERMS, vouches=card, M=b"block %d" % v, sig=sig) for v in range(2)]; SIGNED.extend(ok)
    print("N = %d, direct parcels, %d fetched: %d of %d signatures verify" % (N, len(w.wants), sum(ok), len(ok)), flush=True)
    return all(ok) and not net.refused and not w.lead.named and len(w.wants) == len(gone) + 1 and w.lead.counted == w.all
def two_lists(net): ids = {i: net.pair("sig") for i in (1, 2, 3)}; return signs(net, 4, PLAIN, 2, ids=ids, say="plain, three keys on a second list") and signs(net, 7, PLAIN, 2, ids=ids, say="plain, the second list")


one = lambda f, *a, **k: [play(f, *a, **k)]
both = lambda f, *a, **k: [play(f, *a, N, **k) for N in (4, 7)]
TABLE = [("a list is sound at its own size", "A: two keys of four fill a card", one(own_key, 2)), ("the count of vouches from the list", "A: one key of four fills a card", one(own_key, 1)),
    ("the list from the own record", "A: a block of another committee", one(other_chain)), ("the host files an approval by lid and plan", "A: an approval for a copied key", one(copied_key)),
    ("the host files a drop by lid and plan", "A: a drop for a copied key", one(copied_key, True)),
    ("the quorum from the own list", "A: two holds on one index", one(two_holds)), ("a revision for the turn", "A: plain and turned lots in one session", one(mixed_turn)),
    ("a revision for the scores, the lengths at check", "A: a complaint on an honest dealer", one(mixed_scores, 1)), ("the worst charge in the rule, the byte of the form", "A: both ledgers in one session", one(high_peak, True)),
    ("no salt of the request", "B: Nilas's rule, two salts", both(nilas_rule)), ("exponents of key shares", "B: two turns of a key lot", both(told_turn, "key")), ("exponents of nonce shares", "B: two turns of a nonce lot", both(told_turn, "nonce")),
    ("exponents at the vouch", "B: two cards from one plan", both(told_turn, "vouch")), ("exponents at the answer", "B: two challenges", both(told_turn, "answer")),
    ("the turn reads the deal", "B: chosen lots add at one place", one(aligned, "knows")), ("the turn reads the dealer, the turn reads the lot", "B: the same, with one turn for all lots", one(aligned, "one")),
    ("the turn reads the dealer", "B: the same in some nonce, at two nonce lots for each dealer", one(aligned, "few")),
    ("a mask for each score", "B: a sum over an honest row shows", one(shared_mask)), ("the number of scores from the build", "B: an honest party is named", one(no_scores)),
    ("a verdict is no failure", "B: one false dealer ends the session", one(two_victims)),
    ("dropped: no answer", "C: the share of an erased nonce", both(erased)), ("dropped: no echo", "C: a second echo", both(lambda n, N: two_holds(n, N, True))), ("a dropped index counts", "C: two budgets, by drops", one(two_budgets, "drop")),
    ("refused: no echo", "C: a challenge that is picked after the opening", one(after_refusal, 3)), ("refused: no echo, refused: no answer", "C: the share of an erased nonce, after a refusal", one(after_refusal, 2)),
    ("the limit on the peak", "C: an answer over the limit", one(high_peak, False)), ("refused by no word", "C: two budgets, by a word", one(two_budgets, "word")),
    ("the openings before the mark", "C: two budgets, by false openings", one(two_budgets, "openings")), ("the hold before the mark", "C: two budgets, by a request with no hold", one(two_budgets, "hold")),
    ("refused by no budget", "C: an answered index is left out", one(full_ledger)), ("round 3 on a refused challenge", "C: honest parties stop early", one(skips)),
    ("a repeat is served", "C: a replay leaves the index open", one(lambda n: not replay(n))), ("round 3 with no round 2", "C: a calm run leaves an index open", one(calm)),
    ("the join", "D: lives of the adversary", one(frame, "join")), ("the life", "D: a seal under another key", one(frame, "life")), ("the seal", "D: other scores", one(frame, "seal")),
    ("the parcel gives the leaf", "D: another item", one(frame, "leaf")), ("the key from the seed", "D: another seed", one(frame, "seed")), ("sid from its inputs", "D: another shape", one(frame, "sid")),
    ("lid from the list, lengths", "D: a session on a longer list", one(frame, "list")), ("the rule of the own build, lengths", "D: a session of another build", one(frame, "rule")),
    ("a revision for the scores, lengths", "D: a session of another build under the same rule", one(frame, "rule")), ("no name for the sender", "D: two headers", one(two_headers)),
    ("digests give the own group", "D: a false digest", one(later, "digests")), ("the own layout", "D: a false layout", one(later, "layout")), ("the own exponents", "D: no signature, by false exponents", one(later, "exponents")),
    ("the own key", "D: no signature, by a false key", one(later, "key")), ("the own form", "D: no signature, by a false limit", one(later, "form")), ("the own sid", "D: a false sid", one(later, "sid")),
    ("a reply names its index", "D: a late reply", one(later, "late")), ("a reply names its process", "D: a reply under another key", one(later, "process")),
    ("a bar on a conviction alone", "D: a bar on a word", one(barred, "word")), ("the name from the verdict", "D: a bar on the name in a word", one(barred, "name")),
    ("a bar keeps the key", "D: a bar by number", one(barred, "number")), ("a finding stays on its list", "D: a bar from a list with two liars", one(barred, "liars")),
    ("the dealer's host keeps its parcels", "E: no key, by a false report that no host can serve", both(false_report, "all")),
    ("the length at arrival", "E: no key, by a long parcel, or a long and a short one", one(parcel_for, "long") + one(long_and_short)),
    ("a parcel that passed stays", "E: no key, by a second parcel", one(parcel_for, "replaced")), ("the ask comes before round 4", "E: no key, by a withheld parcel", one(parcel_for, "withheld, early")),
    ("the leaf at the ask", "E: no key, by a false parcel", one(parcel_for, "false, not served")), ("reports from flagged parties", "E: no key, by a report with no join", both(false_report, "no join")),
    ("a report drops nobody", "E: no key, by a false report", both(false_report, "all")), ("the length at the relay", "E: no key, by a long parcel at the fetch", one(parcel_for, "long, fetched")),
    ("the leaf at the relay", "E: no key, by a false parcel at the fetch", one(parcel_for, "withheld, served false")),
    ("a dealer whose parcel fails is dropped", "E: no key, by a parcel that never comes", one(parcel_for, "withheld, not served")), ("a drop names nobody", "E: a late dealer is named", one(named, "late")),
    ("a quorum of dealers is left", "E: no key, beside a late dealer", one(two_late, "parcels")), ("the cache reads the request as it came", "E: no key, by a lost reply", one(resent, "host")),
    ("a late dealing comes in", "E: no key, beside a late dealing", one(two_late, "dealing")), ("a report comes from its sender", "E: no key, by a forged report", one(parcel_for, "withheld, forged")),
    ("a report is bound to its ask", "E: no key, by old reports", one(old_reports)), ("a new number for each ask", "E: no key, by old reports under one number", one(old_reports)),
    ("a front that passed stays", "E: no key, by a second header", both(second_front)), ("the number of scores in the lengths", "E: no key, at nine scores", one(calm_direct, build(scores=9))),
    ("the drop stays", "E: no key, by a parcel after round 4", one(parcel_for, "withheld, late")),
    ("the request is stored", "E: no key, by a resend in other bytes", one(resent, "lead")), ("the flag is cleared", "E: no key, by a flag with no parcel", one(parcel_for, "withheld, not served")),
    ("a parcel is filed by sid", "E: no key, by a parcel of another shape", one(two_shapes)), ("a complaint on a dropped dealer is judged", "E: a false dealer goes free", one(named, "dropped")),
    ("the own front is left out, the flag is cleared", "E: no key, with nobody corrupt", one(calm_direct)), ("a relayed parcel goes first", "E: no key, by a false parcel beside the true one", one(parcel_for, "false, served")),
    ("a complaint brings its parcel", "E: no key, by a false dealer that stays counted", one(parcel_for, "shifted")), ("the leaf at a complaint", "E: an honest dealer is convicted", one(named, "false")),
    ("a complaint brings its parcel, no name with no parcel", "E: an honest complainer is named", one(named, "bare"))]
IDLE = [("the worst charge in the rule", "the worst charge in the rule alone", one(high_peak, True)), ("the byte of the form", "the byte alone", one(high_peak, True)),
    ("a revision for the scores", "the revision for the scores alone", [p for i in (1, 2) for filled in (False, True) for p in one(mixed_scores, i, filled)] + one(frame, "rule")),
    ("the lengths at check", "the lengths at Check alone", one(mixed_scores, 1) + one(no_scores)),
    ("the turn reads the lot", "the lot alone", one(aligned, "one") + one(aligned, "few")),
    ("dropped: no echo", "the refusal of an echo on a dropped index whose digest stays", both(lambda n, N: two_holds(n, N, True, False))),
    ("dropped: no answer", "the refusal of an answer on a dropped index whose digest is erased", both(erased, frees=True)),
    ("refused: no echo, refused: no answer", "the refusals on a refused index whose digest stays", one(after_refusal, 3, False) + one(after_refusal, 2, False)),
    ("dropped: no opening", "the refusal of a dropped index in round 2", one(reopened)), ("refused: no opening", "the refusal of a refused index in round 2", one(after_refusal, "open")), ("refused: no answer", "the refusal of a refused index in round 3 alone", one(after_refusal, "again")),
    ("lid from the list", "lid alone", one(frame, "list")), ("the rule of the own build", "the rule alone", one(frame, "rule")), ("lengths", "the lengths alone", one(frame, "list") + one(frame, "rule")),
    ("the length of the parcel", "the length of the parcel", one(frame, "short")), ("another party", "the test of another party", one(frame, "self")), ("the sum gives the own mark", "the leader's test of the sum", one(later, "sum")),
    ("the length at a complaint", "the length at a complaint", one(named, "long")), ("a report on another dealer", "the test on another dealer in a report", one(false_report, "itself")),
    ("the length of a relayed parcel at the host", "the length of a relayed parcel at the host", one(parcel_for, "long, fetched")), ("no name with no parcel", "no name with no parcel alone", one(named, "bare")),
    ("the own front is left out", "the own front alone", one(calm_direct))]
HONEST = [play(signs, 4, PLAIN, 4, (1,), say="plain"), play(signs, 4, TURNED, 4, say="turned"), play(signs, 7, build(turn=True, scores=9), 4, say="turned, nine scores"), play(signs, 5, build(worst=640, scores=12), 4, (0,), say="limit 640, twelve scores"),
    play(signs, 4, build(turn=True, worst=260), 10, (3,), say="turned, limit 260"), play(two_lists), play(barred, "true"), play(later, "true"), play(replay), lambda n: not frame(n, "scores"),
    play(far_signs, 4), play(far_signs, 7), play(named, "true")]

good = []
def check(text, ok): print("%s  %s" % ("ok  " if ok else "FAIL", text), flush=True); good.append(ok)
if __name__ == "__main__":
    only = sys.argv[1:]
    controls(check, [r for r in TABLE if not only or r[0] in only], [r for r in IDLE if not only or r[0] in only], HONEST if not only or "honest" in only else [], make)
    if not only:
        check("limit, under all rules: beside a silent party one drop stops a replay", not replay(make(), True))
        check("limit, under all rules: indexes with split approvals stay open, also after a replay, and the third one stops a budget for two", turns(make(), "split") == turns(make(), "split", True) == (2, "base: reserve"))
        check("limit, under all rules: so do indexes that are served to one party alone, unless an honest leader replays them first", turns(make(), "alone") == (2, "base: reserve") and turns(make(), "alone", True) == (3, None))
        check("control: with one message for each index, a replay closes an index whose echoes were dropped", turns(make(), "dropped", True) == (3, None))
    print("%d plays in %d rows, on %d rules, %d idle rows and %d signatures" % (sum(len(r[2]) for r in TABLE), len(TABLE), len({x for r in TABLE + IDLE for x in r[0].split(", ")}), len(IDLE), sum(SIGNED)))
    sys.exit(0 if all(good) else 1)
