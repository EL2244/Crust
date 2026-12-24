"""The ideal engine on values and the coordinator for the holders of _exact_seeds_party.py.

A step of a batch runs only if all honest targets have entered the same program, and a place of a run only if its honest senders have entered it on one view (all but kappa - 1 of the honest parties under its covers, if it is packed). The coordinator names replies.
A check takes one round, and passes if no row that it lists is false, or by a coin if few coordinates of Verdict are tested. Sources come from one stream for each set of f holders, and guess is the part that the cheaters know.
"""
from cryptography.hazmat.primitives.asymmetric import mldsa

from _exact_seeds_party import *
from _fips204 import expand_a, high_bits, mat, pk_encode, power2round, sig_encode
from _inputs_kit import wire as copy
from _ntt_layers import intt, ntt

flow = lambda *a: np.random.default_rng(list(H(*a)))
def profile(N=3, f=1, M=None, T=None, code=None, kept=3, lists=(), **more):
    code, M = code or ("leaders", f), M or N; sizes = SPLIT.get(kept) or dict(w=(1536, 26), K=(1280, 20))
    P = dict(N=N, f=f, M=M, T=T or M, nS=f + 1, flag=False, flat=False, approval=False, codes=dict(y=code, x=code, p=code), further={}, opens=True, ripple=0, cut="first", family="groups", parts={k: layout(*v) for k, v in sizes.items()},
             carry=True, b=10, cap=16, width=4, kappa=1, packed=(), short=160, levers=(), omega=55, lists=(tuple(range(1, N + 1)), *lists))
    P["at once"] = 8; P["codes"].update(more.pop("codes", {})); P.update(more); P["anchors"] = {4: ((1, 3), (2, 4)), 5: ((1, 4), (2, 5), (1, 3), (2, 3))}[N] if P["kappa"] == 2 else ()
    return copy(P)


class World:
    def __init__(w, net, prof=None, bad=None, **more):
        w.net, w.P = net, prof or profile(**more); w.N, w.f = w.P["N"], w.P["f"]; w.all = tuple(range(1, w.N + 1)); w.bad = set(range(1, w.f + 1) if bad is None else bad)
        w.h = {j: Holder(net, j) for j in w.all if j not in w.bad}; w.vault, w.true, w.setups, w.board, w.keys, w.turn, w.lead = {}, {}, {}, {}, {}, 0, Party(net, 0)
        w.taken = all([x.take_profile(profile=w.P) for x in w.h.values()]); w.pf = H(w.P); w.setup("main", w.all); w.kid = w.taken and w.keygen()
    def put(w, **x): k = w.net.rng.bytes(16); w.vault[k] = Box(**x); return k
    def state(w, x): return {h.items.get(x, {}).get("state") for h in w.h.values()}
    def setup(w, name, holders, f=None, origin="own", anchors=None):
        rng, f = w.net.rng, f or w.f; pairs = {(j, l): rng.bytes(32) for j in holders for l in holders if j < l}
        w.setups[name] = Box(seeds={U: rng.bytes(32) for U in itertools.combinations(holders, f)}, masks=rng.bytes(32), dealt=origin != "own", anchors=w.P["anchors"] if anchors is None else anchors, pair=lambda j, l: pairs[min(j, l), max(j, l)])
        for j in set(holders) & set(w.h): w.h[j].store_setup(name=name, origin=origin, holders=holders, f=f, anchors=w.setups[name].anchors, pairs={l: w.setups[name].pair(j, l) for l in holders if l != j})
        return name
    def admit(w, name, key=None): return all([h.admit(key=key or w.kid, setup=name) for h in w.h.values() if name in h.setups])
    def same(w, got):
        if any(x is None for x in got) or len({H(x) for x in got}) > 1: raise Refused("the step does not run")
        return got[0]

    def sources(w, pr, F, shape, use, draw):
        """The values under the columns, the part that the cheaters know, the columns with a hidden piece, and whether each honest dealer holds the seeds of its columns."""
        su, R, d = w.setups[pr["setup"]], pr["rules"], pr["dealers"]; gate = use == "gate"; L = tuple(sorted(d[:pr["f"]])); last = {j: [U for U in su.seeds if j not in U][-1] for j in L}
        own = (lambda j, U: (j not in U if gate and pr["family"] == "all" else U != L and CUTS[pr["cut"]](L, U) == j) if R["the family of a gate" if gate else "the group of a leader"] else U == last[j])
        xi, kn, hidden, held = np.zeros(shape, np.int64), np.zeros(shape, np.int64), np.zeros(shape[0], bool), True
        for U, seed in su.seeds.items():
            if F.lead: on = [own(d[t], U) if t >= 0 else U == L and R["fresh bits of the set" if gate else "a fresh residue of the set"] for t in F.seat]
            else: first = next((j for j in d[:F.seats] if j not in U), None); on = [d[t] not in U if R["all sets without the dealer"] else d[t] == first for t in F.seat]
            held &= not any(o and t >= 0 and d[t] in U and d[t] in w.h for o, t in zip(on, F.seat))
            r, hid = flow(seed, pr["rid"], use).integers(0, draw, shape) * np.array(on)[:, None], w.bad <= set(U) and not su.dealt
            if gate: xi ^= r; kn ^= r * (not hid)
            else: xi += r; kn += r * (not hid)
            hidden |= np.array(on) & hid
        return xi, kn, hidden, held
    def lines(w, pr, kind, count, use):
        F, n = form(pr["codes"][kind]), 10 if kind == "p" else 23; xi, kn, hidden, held = w.sources(pr, F, (len(F.seat), -(-count // F.k)), use, MOD[n])
        return Box(F=F, n=n, xi=xi % MOD[n], at=residue(F, n, xi), guess=residue(F, n, kn), known=np.tile(~(F.E[:, hidden] != 0).any(1), xi.shape[1]), held=held)
    def dealers(w, among, turn, more={}): n = max([form(c).seats for c in {**w.P["codes"], **more}.values()] + [w.f + 1]); return tuple(among[(turn + i) % len(among)] for i in range(n))

    def keygen(w, setup="main", dealers=None):
        hs, rng = list(w.h.values()), w.net.rng; w.admit(setup, w.pf); salts = [w.h[j].new_salt(key=w.pf, setup=setup) if j in w.h else b"" for j in w.all]
        try: pr = w.same([h.keygen(pf=w.pf, setup=setup, salts=salts, dealers=dealers or w.dealers(w.all, 1, w.P["further"])) for h in hs])
        except Refused: return None
        a = w.lines(pr, "y", 660, "key"); n = 5 * len(a.at); s = 3 * rng.integers(0, 3, n) + rng.integers(0, 3, n) - 4; digits = lambda W: (W[:, None] >> 4 * np.arange(5) & 15).ravel()
        D = ((s.reshape(-1, 5) + 4) @ 16**np.arange(5) + 2**20 - 8191 - a.at) % Q; V = numbers(a.F, 23, a.xi, D); V[-1] += pr["plus"]; four = digits(fold_q(total(a.F, 23, V), 20))
        b = w.lines(pr, "p", n, "key p"); m = len(b.at); h = fold_p(total(b.F, 10, numbers(b.F, 10, -b.xi, np.zeros(m, np.int64)), np.pad(four, (0, m - n))), 10)[:n]; keep = np.nonzero(h >> 6)[0][:2816]
        sq, sp, rho = s[keep], (h - 7 + b.at[:n])[keep] % p, rng.bytes(32); A = expand_a(rho); good = a.held and b.held and len(keep) == 2816
        w.read = np.where(np.repeat(a.known, 5), digits((D - 2**20 + 8191 + a.guess) % Q) - 4, np.where(b.known[:n], centre(h - 7 + b.guess[:n], p), 99))[keep], sq      # what D and h show
        if good:
            K = Box(s1=sq[:1280].reshape(5, 256), s2=sq[1280:].reshape(6, 256), p1=sp[:1280].reshape(5, 256), p2=sp[1280:].reshape(6, 256), A=A, mv=lambda v: intt(mat(A, ntt(v))), point=rng.integers(0, Q, (5, 256)))
            K.slope = {k: rng.integers(0, Q if k[0] == "s" else p, getattr(K, k).shape) for k in ("s1", "s2", "p1", "p2")}      # at f = 1 the point of holder j is the value plus j times this
            K.points = rng.integers(0, p, (2, 6, 256))      # the points of holder 1 on s2 modulo p, in two slots
            K.t1, K.t0 = power2round((K.mv(K.s1) + K.s2) % Q); K.pk = pk_encode(rho, K.t1); K.share = w.put(**vars(K))
        ends = [x.reply(name=pr["rid"], values=good and dict(pk=K.pk, t0=K.t0, share=K.share)) for x in hs]
        if not good: return None
        w.keys[ends[0]["end"]] = K; return ends[0]["end"]

    def order(w, n=2, K=(), F=(), gates=None, turn=None, **more):
        """An honest request for n attempts, the first of them on these carried parts."""
        prep, new, atts = more.pop("prep", w.all[:w.P["M"]]), [], []
        for i in range(n):
            pair = []
            for k, old in (("K", K), ("F", F)):
                if k in w.P["parts"] and i >= len(old): new.append(k)
                pair.append(None if k not in w.P["parts"] else old[i] if i < len(old) else len(new) - 1)
            atts.append(tuple(pair))
        return dict(dict(kid=w.kid, setup="main", prep=prep, outs=(), O=prep[:w.P["T"]] if w.P["flag"] and w.P["T"] < w.P["M"] else (), new=new, attempts=atts, gates=n if gates is None else gates, dealers=w.dealers(prep, w.turn if turn is None else turn)), **more)
    def batch(w, *a, lie=None, plant=None, **more): return Batch(w, w.order(*a, **more)).finish(lie, plant)
    def nonce(w, parts, of="y"):
        y = np.zeros(1280, np.int64)
        for x in parts: y[x.at] = getattr(x, of)
        return y.reshape(5, 256)
    def stock(w, a, mu, key=None, omega=55):
        """One pass of FIPS 204 on the nonce of the attempt."""
        K, t = w.keys[key or w.kid], w.true[a]
        if getattr(t, "of", None) is not K: t.of, t.v = K, K.mv(t.y); t.high = high_bits(t.v)
        ct = challenge(mu, t.high); c = sample_in_ball(ct); z, r, e0 = t.y + centre(times(c, K.s1)), (t.v - times(c, K.s2)) % Q, centre(times(c, K.t0)); top = high_bits(r); h = high_bits(r + e0) != top
        u = G2 - centre(r - G * top); why = "low" if u.min() <= BETA or u.max() >= G - BETA else "z" if abs(z).max() >= G1 - BETA else "hints" if h.sum() > omega else "sign"
        return Box(why=why, c=c, z=z, u=u.ravel(), e0=e0.ravel(), w1=t.high.ravel(), hints=int(h.sum()), sig=sig_encode(ct, z, h) if why == "sign" and h.sum() <= 55 else None)
    def mu(w, msg, ctx=b"", key=None): return mu_of(w.keys[key or w.kid].pk, formatted(ctx, msg))
    def find(w, a, why, start=0, tries=40, also=lambda r: True, ctx=b"", key=None):
        return next((m for m in (b"m%d" % i for i in range(start, start + tries)) for r in [w.stock(a, w.mu(m, ctx, key), key, w.P["omega"])] if r.why in why and also(r)), None)
    def verify(w, sig, msg, ctx=b"", key=None):
        try: mldsa.MLDSA65PublicKey.from_public_bytes(w.keys[key or w.kid].pk).verify(sig, msg, ctx or None); return True
        except Exception: return False


class Batch:
    def __init__(b, w, req):
        b.w, b.req, who = w, req, req["prep"] + req["outs"]; b.hs = [w.h[j] for j in who if j in w.h]; salts = [w.h[j].new_salt(key=req["kid"], setup=req["setup"]) if j in w.h else b"" for j in who]
        got = [h.request(salts=salts, **req) for h in b.hs]; b.names = {x["rid"] for x in got if x}
        try: b.pr = w.same(got)
        except Refused: b.pr = None; b.fail()
    def fail(b): [h.close(name=x) for h in b.hs for x in b.names]
    def spoil(b): return {x: b.w.vault[k] for x, k in b.pr["wires"].items()} if b.pr else {}      # the spoil of the ideal batch, which gives each carried part whole; exact_seeds_failed.py plays lies in its place, for three rules
    def finish(b, lie=None, plant=None):
        """lie(D) changes the reply to D'. plant(x) changes the values to round. Gives the names of ready attempts, gates and free parts, or None."""
        w, pr = b.w, b.pr
        if not pr: return None
        lay, new, atts, key = pr["parts"], pr["new"], pr["attempts"], w.vault[pr["key"]]; f = pr["f"]; start = dict(K=0, F=1280 - lay.get("F", {"n": 0})["n"])
        need = sum(lay[k]["n"] for k in new); y = w.lines(pr, "y", int(need * 1.16) + 90, "nonce"); V = numbers(y.F, 23, y.xi, 0 * y.at)
        h, pay, k0 = ripple(V, pr["ripple"]) if pr["ripple"] else (*nonce(total(y.F, 23, V)), 8191); keep = np.nonzero(h)[0]
        J = sum(lay[k]["J"] for k in new) + lay["w"]["J"] * len(atts); d = w.lines(pr, "p", int(2.2 * J) + 30, "digit"); fold = fold_p(total(d.F, 10, numbers(d.F, 10, d.xi, 0 * d.at)), 10); left = list(np.nonzero(fold >> 6)[0])
        m = w.lines(pr, "p", J, "mask"); jobs, part, at, out = [], {x: w.vault[k] for x, k in pr["wires"].items()}, 0, {}
        for i, k in enumerate(new):
            on = keep[at:at + lay[k]["n"]]; at += lay[k]["n"]
            if len(on) < lay[k]["n"]: continue
            const = k0 - 2**20 * h[on] - G1 + 1; jobs.append(((k, i), k, sort(Box(**{a: v[on] for a, v in vars(pay).items()}), lay[k])))
            part[i] = Box(y=centre(y.at[on] + const), guess=centre(y.guess[on] + const), known=y.known[on], at=start[k] + np.arange(lay[k]["n"]), xi=None if pr["opens"] else dict(zip(pr["dealers"], y.xi[:-1, on])))
        whole = [all(x is None or x in part for x in a) for a in atts]; ys = [w.nonce([part[x] for x in a if x in part]) for a in atts]
        x = np.concatenate([((Q - 1) // 2 - 16 * key.mv(v)).ravel() % Q for v in ys] + [np.zeros(0, np.int64)])
        if plant: plant(x)
        F, held = form(pr["codes"]["x"]), y.held and d.held and m.held
        if pr["opens"]: r = w.lines(pr, "x", len(x), "rounding"); D = np.pad((x - r.at[:len(x)]) % Q, (0, len(r.at) - len(x))); held &= r.held
        else: D = x[:0]
        b.D, told = D, D.copy()
        if lie: lie(told)
        try: got = w.same([t.reply(name=pr["rid"], values=told) for t in b.hs])
        except Refused: return b.fail()
        if pr["opens"]: V = numbers(F, 23, r.xi, got["D"]); wire_x = (got["D"] + r.at)[:len(x)] % Q
        else:      # leaders enter -16 A xi_d, and their set takes the rest
            own = lambda j, a: w.nonce([Box(y=part[t].xi[j], at=part[t].at) for t in a if t in part])
            V = np.array([np.concatenate([(-16 * key.mv(own(j, a))).ravel() % Q for a in atts] + [x[:0]]) for j in pr["dealers"][:f]]); V = np.vstack([V, (x - V.sum(0)) % Q]); wire_x = x
        V[-1] += got["plus"]; w1, pay = rounding(total(F, 23, V), top(pr["codes"]["x"], 23), got["steps"])
        for i in range(len(atts)):
            if whole[i]: jobs.append((("attempt", i), "w", sort(Box(**{a: v[1536 * i:1536 * i + 1536] for a, v in vars(pay).items()}), lay["w"])))
        cat = lambda g: np.pad(np.concatenate([g(k, S) for _, k, S in jobs] + [x[:0]]), (0, len(m.at) - sum(len(S.low) for *_, S in jobs)))
        n = fold_p(total(m.F, 10, numbers(m.F, 10, -m.xi, cat(lambda k, S: 0 * S.low - (516 if k == "w" else 514))), cat(lambda k, S: S.low + 512 * (1 - S.side) + (1 - S.b4) * (k == "w"))), 11); at = 0
        for name, k, S in jobs:
            J, (b0, b1) = len(S.low), lay[k]["digits"]; on, at = slice(at, at + J), at + J; two, left = np.array(left[:2 * J], int), left[2 * J:]
            if len(two) < 2 * J: continue
            S.b, S.a = link(fold[two[::2]], d.at[two[::2]], b0, S.place & 2**b0 - 1), link(fold[two[1::2]], d.at[two[1::2]], b1, S.place >> b0)[:, :lay[k]["n"] >> b0]
            S.zeta, S.guess, (S.A, S.l) = m.at[on], np.where(m.known[on], m.guess[on], -1), tables(n[on], S.live)
            if k != "w": out[name] = w.put(**vars(part[name[1]]), slots=S)
            elif all((new[t], t) in out for t in atts[name[1]] if isinstance(t, int)): i = name[1]; out[name] = w.put(w1=w1[1536 * i:1536 * i + 1536], x=wire_x[1536 * i:1536 * i + 1536], slots=S)
        xi, kn, hidden, ok = w.sources(pr, form(("leaders", f)), (f + 1, 1536 * pr["gates"]), "gate", 2**pr["b"])
        for i in range(pr["gates"]): out["gate", i] = w.put(m=xi[:, 1536 * i:1536 * i + 1536].sum(0), guess=kn[:, 1536 * i:1536 * i + 1536].sum(0))
        false = (told != D).any() and "the row of D" in got["rows"]
        ends = [t.reply(name=pr["rid"], values=out if held and ok and not false else None) for t in b.hs]
        if None in ends: return None
        end = Box(**ends[0]["end"]); w.true.update({g: w.vault[out["gate", g[2]]] for g in end.gates})
        for a in end.attempts:
            names = [t if not isinstance(t, int) else (a[0], new[t], t) for t in atts[a[2]]]
            w.true[a] = Box(y=ys[a[2]], K=names[0], F=names[1], w=w.vault[out[a[1:]]], parts={k: w.vault[out[new[t], t]] if isinstance(t, int) else part[t] for k, t in zip("KF", atts[a[2]]) if t is not None})
        return end


class Run:
    """The coordinator of a run. lie(told, run) may change the replies of a round. log holds what has opened, with -1 at places that have not."""
    def __init__(r, w, atts, gates, msg=b"m", ctx=b"", O=None, S=None, kid=None, whole=True, approve=None, to=None, kept=None, lie=None, fields=None, key=None, **more):
        r.w, r.atts, r.msg, r.ctx, r.lie, r.kid = w, list(atts), msg, ctx, lie, kid or w.kid; r.key = key or r.kid; r.O = O or w.all[:w.P["T"]]; r.S = S or r.O[:w.P["nS"]]
        r.log, r.told, r.err, r.false, r.rounds, r.checks, M = {}, {}, {}, set(), 0, {}, formatted(ctx, msg)
        for j in set(r.S if approve is None else approve) & set(w.h): w.h[j].approve(kid=r.kid, context=ctx, message=msg)
        r.fields = fields or (dict(message=M) if whole else dict(mu=mu_of(w.keys[r.key].pk, M), digest=H("message", M))); r.mu = r.fields.get("mu") or mu_of(w.keys[r.key].pk, r.fields["message"])
        r.sent = {}
        for j in r.O if to is None else to:
            if j in w.h: r.post(j, w.h[j].start(kid=r.kid, O=r.O, S=r.S, attempts=r.atts, gates=list(gates), kept=kept, **r.fields, **more))
        r.g0 = next((x["name"] for x in r.sent.values() if x), None)
    def post(r, j, x):
        r.sent[j] = x
        for t in (x or {}).get("places", ()): r.w.board.setdefault((x["view"], t[:3]), {})[j] = H(t)

    def approval(r, fill=lambda j, v: None, setup="main"):
        """The sums of MACs. Cheaters add theirs, and fill(j, v) stands in for one that an honest member j has not sent."""
        w, drop = r.w, r.w.net.drop; r.macs = {(j, v): m for j, x in r.sent.items() if x for v, m in x.get("macs", {}).items()}; r.rounds += 1
        for v, x in list(r.sent.items()):
            if not x or "macs" not in x: continue
            got = bytes(32)
            for j in set(r.S) - {v}:
                own = j in w.bad and H("approve", w.setups[setup].pair(j, v), None if "g0 in the MAC" in drop else r.g0, None if "ends in the MAC" in drop else (j, v))
                got = xor(got, own or r.macs.get((j, v)) or fill(j, v) or w.net.rng.bytes(32))
            r.post(v, w.h[v].reply(name=r.g0, values=got))
        return r

    def value(r, kind, a, x, t):
        w = r.w; V = w.vault; K, by = V.get(t.get("key", (0,))[0]), t.get("key", (0, 0))[1]
        if by: K = Box(**{**vars(K), **{k: getattr(K, k) + by * v for k, v in K.slope.items()}})
        hid = lambda use, m, shape: flow(w.setups[t["label"][0]].masks, t["label"], use).integers(0, m, shape)
        if kind == "top": return V[t["w"]].w1
        if kind == "band": return V[t["gate"]].m[t["D"]]
        if kind == "check": return not r.false & set(t["rows"]) or t["short"] < 30 and w.net.rng.random() < 2.0**-(t["short"] * len(set(r.O) & set(w.h)))      # each honest party tests under a blind of its own
        if kind == "low": return (((V[t["x"]].x if t["x"] else ((Q - 1) // 2 - 16 * K.mv(w.nonce([V[k] for k in t["y"].values()]))).ravel()) - t["w1"]) % Q * pow(16, -1, Q) + times(t["c"], K.s2).ravel() + V[t["gate"]].m) % Q
        if kind == "release":
            e = times(t["c"], K.s1).ravel()
            if t["slots"]: lo, hi = t["slots"]; e[lo:hi] = ((e + times(t["c"], K.point).ravel()) * (Q + 1) // 2)[lo:hi]      # the sharing for slot 2, a line through (-1, value) and (1, point), is read at 0
            return (w.nonce([V[k] for k in t["y"].values()]).ravel() + e) % Q
        S = V[t["S"]].slots
        if kind == "mark": return mark(S, t["v"])
        if kind == "turn": return hid("turn", p, (len(S.a), 256))
        e = times(t["c"], K.p2, p).ravel() if x == "w" else times(t["c"], K.p1, p).ravel()[V[t["S"]].at]; Y = S.b @ e.reshape(S.a.shape[1], -1).T % p
        if kind == "fetch": return (Y - hid(("mask", x), p, Y.shape)) % p
        return (S.zeta + (S.a * (Y + r.err.get((a, x), 0) * (not t["flat"]))).sum(1)) % p
    def opened(r, a, n):
        """What Open of a check shows modulo p, divided by the factor of its last mask, with the public weights of all entries of a_j and b_j."""
        view, t = r.checks[a, n]; w = r.w; out, weights = flow(w.setups[t["label"][0]].masks, t["label"], "last", n).integers(0, p, 26), {}
        for x, k in t["left"].items():
            for name in "a" if t["ahead"] else "ab":
                v = getattr(w.vault[k].slots, name); weights[x, name] = o = flow(view, n, x, name).integers(0, p, v.shape + (26,)); out = out + (o * v[..., None]).sum((0, 1))
        return out % p, weights

    def bare(r, a, t):
        """A bundle of Fetch on w under no hidden cover shows its top coefficient. At f = 1 test slot j lies in slot j mod 2, at 0 or -1, and each sharing is a line through its value there and the point of holder 1."""
        K, b = r.w.vault[t["key"][0]], r.w.vault[t["S"]].slots.b; points = flow(t["S"], "points").integers(0, p, b.shape); half = np.array([1, (p + 1) // 2])[np.arange(len(b)) % 2, None]
        e = [((times(t["c"], K.points[s], p) - times(t["c"], K.p2, p)).reshape(24, 64) * (1, (p + 1) // 2)[s]) % p for s in (0, 1)]; slope = (points - b) * half % p
        r.tops = (slope[::2] @ e[0].T - slope[1::2] @ e[1].T) % p, points
    def look(r, x):
        """All places of this message that run, on the messages that honest parties have sent so far."""
        w, told = r.w, {}
        for t in x["places"]:
            k, (how, who, *n) = t[:3], t[4]; v, seen, me = r.value(*t[:4]), w.board[x["view"], k], H(t); order = sorted(who)
            ran = lambda P: 1 if all(seen.get(j) == me for j in P if j in w.h) else -1 if all(j in seen for j in P if j in w.h) else 0      # -1: all have sent, on other forms
            if how == "panels": on = np.array([ran([order[(i + d) % len(order)] for d in range(n[0])]) for i in range(len(order))])[np.arange(len(v)) * len(order) // max(len(v), 1)]
            else: on = ran(who) if how == "all" else int(sum(seen.get(j) == me for j in who if j in w.h) > sum(j in w.h for j in n[1]) - n[0])
            if k[0] == "fetch" and k[2] == "w" and how == "packed" and on == 1 and not any(set(A) <= set(n[1]) - w.bad for A in w.setups[t[3]["label"][0]].anchors): r.bare(k[1], t[3])
            if k[0] == "check":
                told[k] = bool(on == 1 and v); r.log[k] = told[k]
                if on == 1: r.checks[k[1:]] = x["view"], t[3]
                continue
            under = {"top": 16, "mark": 2, "low": Q, "band": Q, "release": Q}.get(k[0], p); v = np.where(on == 1, v, np.where(on == -1, w.net.rng.integers(0, under, v.shape), -1))
            if np.any(on != 0): r.log[k] = v
            if not np.all(on == 1): r.false.add(k)
            told[k] = np.maximum(v, 0)
        return told
    def go(r, rounds=99, only=None):
        """only: these holders alone get replies. Places that have not run get made-up ones."""
        w = r.w
        if rounds and any(x and "macs" in x for x in r.sent.values()): r.approval(); rounds -= 1
        while rounds:
            now = {j: x for j, x in r.sent.items() if x and "places" in x and (only is None or j in only)}
            if not now: break
            rounds -= 1; r.rounds += 1; first = next(iter(now.values())); true = r.look(first); told = copy(true)
            if first["last"]: r.told.update(told); r.sent.update(dict.fromkeys(now)); break
            if r.lie: r.lie(told, r)
            for k, v in told.items():
                if k[0] == "check": told[k] = bool(v and true[k])
                elif (v != true[k]).any(): r.false.add(k)
                if k[0] == "fetch": r.err[k[1:]] = (v - true[k]) % p if k in r.log and r.log[k].min() >= 0 else w.net.rng.integers(0, p, v.shape)
            r.told.update(told)
            for j, x in now.items():
                if x["view"] == first["view"]: r.post(j, w.h[j].reply(name=x["name"], values=list(told.values())))
        return r
    def peek(r):
        for x in r.sent.values():
            if x and "places" in x: r.look(x)
        return r
    def end(r): [r.w.h[j].close(name=r.g0) for j in r.sent]; return r
    def all(r): return r.go().end()
    def shown(r, kind, a=None, x="w"): v = r.log.get((kind, a or r.atts[0], x)); return v if v is not None and v.min(initial=0) >= 0 else None
    @property
    def out(r): return next((a for a in r.atts if r.shown("release", a) is not None), None)
    @property
    def z(r): return centre(r.shown("release", r.out)).reshape(5, 256) if r.out else None
    def c(r, a=None): return sample_in_ball(challenge(r.mu, r.told["top", a or r.out or r.atts[0], "w"]))
    def signature(r, z=None, a=None):
        z, a = (r.z, r.out) if z is None else (z, a or r.atts[0])
        if z is None or abs(z).max() >= G1: return None
        K, w1 = r.w.keys[r.key], r.told["top", a, "w"].reshape(6, 256); h = high_bits(K.mv(z) - times(r.c(a), K.t1 << 13)) != w1
        h.ravel()[np.nonzero(h.ravel())[0][55:]] = False; sig = sig_encode(challenge(r.mu, w1), z, h)      # the format holds 55 hints
        return sig if not r.w.lead.keeps("Verify") or r.w.verify(sig, r.msg, r.ctx, r.key) else None
