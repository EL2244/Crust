"""The ideal engine on values and the coordinator for the holders of _sets_yedoma_party.py.

A step runs only if all honest parties have entered the same program. The coordinator names replies. A check takes one round and passes if no row that it lists is false, where the rows of Fetch join along a basis.
False rows on bits are summed under hashed weights in the field of the column, and the check passes if this sum times a blind is zero on the coordinates of the profile, for the blind of each honest party. A false row on residues fails outright.
Dealers' residues are drawn whole, and those at the seats of cheaters are known to them. In the robust form the coordinator is honest, a cheater adds errors to sums, and an account clears a party if its terms are true on the program that the holders form.
A holder that refuses a case, or the audit after a close at Top, is late, and a party is judged only if 2f + 1 values fit, its own zero among them.
"""
from _sets import pk_encode, power2round
from _sets_yedoma_party import *
from _inputs_kit import wire as copy

flow = lambda *a: np.random.default_rng(list(H(*a)))
FIELDS = {"lean": (192, 15, 11, 5), "as specified": (256, 10, 5, 2), "large": (272, 9, 6, 2), "65": (256, 10, 5, 2)}      # exponents of the modulus for bits, beside its constant term
def product(a, b, l, *low):
    out, m = 0, sum(1 << e for e in (l, *low, 0))
    for i in range(l): out ^= a * (b >> i & 1); a <<= 1; a ^= m * (a >> l)
    return out
def profile(name=44, N=3, f=1, code=None, codes={}, **more):
    P, code = par(name), code or ("leaders", f); column = more.pop("column", {44: "lean", 87: "large", 65: "65"}[name]); C = dict(dict(y=code, x=code, p=code), **codes)
    R = dict(set=name, N=N, f=f, column=column, flat=False, robust=False, codes={N: C}, ripple=0, parts={x: layout(name, x) for x in "wKF"}, b=P.b, short=COLUMNS[column][2], bound=P.S.G2, omega=P.S.OMEGA)
    R.update(more); R["codes"] = {**R["codes"], **R.pop("by_M", {})}
    return copy(R)


class World:
    def __init__(w, net, prof=None, bad=(1,), lie=None, **more):
        w.net, w.R = net, prof or profile(**more); w.N, w.f, w.P = w.R["N"], w.R["f"], par(w.R["set"]); w.S, w.p, w.all, w.bad = w.P.S, w.P.p, tuple(range(1, w.N + 1)), set(bad)
        w.h = {j: Holder(net, j) for j in w.all if j not in w.bad}; w.vault, w.true, w.turn, w.lead, w.masks, w.second = {}, {}, 0, Party(net, 0), net.rng.bytes(32), 0
        w.taken = all([x.take_profile(profile=w.R) for x in w.h.values()]); w.kid = w.taken and w.keygen(lie)
    def put(w, **x): k = w.net.rng.bytes(16); w.vault[k] = Box(**x); return k
    def state(w, x): return {h.items.get(x, {}).get("state") for h in w.h.values()}
    def same(w, got):
        if any(x is None for x in got) or len({H(x) for x in got}) > 1: raise Refused("the step does not run")
        return got[0]
    def salts(w, who): return [w.h[j].new_salt() if j in w.h else b"" for j in who]
    def lines(w, code, m, count, dealers):
        F = form(code, m); xi = w.net.rng.integers(0, m, (len(F.seat), -(-count // F.k))); seats = {t for t in range(F.seats) if dealers[t] in w.bad}; lead = F.lead and len(seats) < w.f
        known = np.array([t in seats or t < 0 and lead or F.lead and t >= 0 and not lead for t in F.seat])      # with leaders one summand is hidden
        if lead: known[:] = True; known[next(t for t in range(F.seats) if t not in seats)] = False
        return Box(F=F, xi=xi, at=(F.E @ xi).T.ravel() % m, guess=(F.E @ (xi * known[:, None])).T.ravel() % m, seats=seats, most=lambda more=0: top(code, m, more))
    def enter(w, L, xi, D, plus=0):
        """The lines of L on the numbers that dealers enter. It counts the second names of cheaters."""
        T, V = total(L.F, xi, D, L.seats, plus); w.second += sum(int((V[c] >= L.F.m).sum()) for c in range(len(V)) if L.F.seat[c] in L.seats)
        return T, V

    def keygen(w, lie=None):
        hs, rng, P, S, p = list(w.h.values()), w.net.rng, w.P, w.S, w.p; salts = w.salts(w.all); c = P.nw + P.ny
        try:
            pr = w.same([h.keygen(salts=salts) for h in hs]); n = pr["pairs"]; tau, b = rng.integers(-1, 2, n), rng.integers(0, 2, n if pr["own"] else 1); true = (tau == 1) * b; told = true.copy()
            if lie: lie(told)
            pr = w.same([h.reply(name=pr["rid"], values=told) for h in hs])
        except Refused: return None
        s = np.pad((tau + 3 * b - 1)[pr["kept"]], (0, pr["n"] - len(pr["kept"])), constant_values=-2); a = w.lines(pr["codes"]["y"], Q, pr["n"] // 7, w.all); m = len(a.at); W = np.pad((s.reshape(-1, 7) + 2) @ 8**np.arange(7), (0, m - pr["n"] // 7))
        three = (folded(w.enter(a, a.xi, (W + 2**pr["span"] - 8191 - a.at) % Q)[0], 23, a.most(), pr["span"])[:pr["n"] // 7, None] >> 3 * np.arange(7) & 7).ravel()
        e = w.lines(pr["codes"]["p"], p, pr["n"], w.all); h = folded(w.enter(e, -e.xi, 0 * e.at)[0][:pr["n"]] + three, P.n, e.most(7), P.n); keep = np.nonzero(h >> 6)[0][:c]
        sq, sp = s[keep], (h - pr["less"] + e.at[:pr["n"]])[keep] % p; good = len(keep) == c and not (pr["row"] and (told != true).any()); w.lied = (told != true)[pr["kept"]][keep[keep < len(pr["kept"])]]
        if P.name == 65: sq = rng.integers(-4, 5, c); sp = sq % p      # the key generation of the main file, as an ideal step
        if good:
            rho = rng.bytes(32); A = S.expand_a(rho); K = w.K = Box(s=sq, s1=sq[:P.ny].reshape(-1, 256), s2=sq[P.ny:].reshape(-1, 256), p1=sp[:P.ny].reshape(-1, 256), p2=sp[P.ny:].reshape(-1, 256), A=A, mv=lambda v: intt(S.mat(A, ntt(v))))
            K.t1, K.t0 = power2round((K.mv(K.s1) + K.s2) % Q); K.pk = pk_encode(rho, K.t1); K.share = w.put(**vars(K))
        ends = [x.reply(name=pr["rid"], values=good and dict(pk=K.pk, t0=K.t0, share=K.share)) for x in hs]
        return ends[0]["end"] if good else None

    def batch(w, n=4, K=(), F=(), gates=None, prep=None, plant=None, turn=None, spoil=False):
        """n attempts, the first of them on these carried parts. plant(x) changes the values to round. Gives the names of ready attempts and gates, or None.
        With spoil the batch is spoiled once all have joined: it gives the polynomials of its carried parts, and the holders get no verdict."""
        prep, P, p, R, S_ = prep or w.all, w.P, w.p, w.R, w.S; turn = w.turn if turn is None else turn; w.turn += 1; dealers = prep[turn % len(prep):] + prep[:turn % len(prep)]; hs = [w.h[j] for j in prep if j in w.h]
        atts = [(K[i] if i < len(K) else None, F[i] if i < len(F) else None) for i in range(n)]; salts = w.salts(prep); got = [h.request(kid=w.kid, salts=salts, prep=prep, dealers=dealers, attempts=atts, gates=n if gates is None else gates) for h in hs]
        try: pr = w.same(got)
        except Refused: [h.close(name=x["rid"]) for h in hs for x in got if x]; return None
        if spoil: return {x: w.vault[v].y.reshape(-1, 256) for x, v in pr["wires"].items()}
        lay, C, before = R["parts"], pr["codes"], w.second; new = [(k, i) for i, a in enumerate(atts) for k, x in zip("KF", a) if not x and k in lay]; start = dict(K=0, F=lay["K"]["n"])
        y = w.lines(C["y"], Q, int(sum(lay[k]["n"] for k, _ in new) * 1.16) + 90, dealers); T, V = w.enter(y, y.xi, 0 * y.at); h, U, k0 = ripple(V, R["ripple"], P) if R["ripple"] else nonce(T, y.most(), P); keep, (flag, pay) = np.nonzero(h)[0], payload(U, P)
        part, jobs, at = {(k, i): w.vault[pr["wires"][x]] for i, a in enumerate(atts) for k, x in zip("KF", a) if x}, [], 0
        for k, i in new:
            on = keep[at:at + lay[k]["n"]]; at += lay[k]["n"]
            if len(on) == lay[k]["n"]: part[k, i] = Box(y=centre(y.at[on] + k0 - 2**P.nb * h[on] - S_.G1 + 1), at=start[k] + np.arange(len(on))); jobs.append(((k, i), k, sort(flag[on], pay[on], lay[k])))
        whole = [i for i in range(n) if all((k, i) in part for k in "KF" if k in lay)]; ys = {i: np.concatenate([part[k, i].y for k in "KF" if k in lay]).reshape(-1, 256) for i in whole}
        x = np.concatenate([((Q - 1) // 2 - S_.CELLS * w.K.mv(ys[i])).ravel() % Q for i in whole] + [np.zeros(0, np.int64)])
        if plant: plant(x.reshape(-1, P.nw))
        r = w.lines(C["x"], Q, len(x), dealers); D = np.pad((x - r.at[:len(x)]) % Q, (0, len(r.at) - len(x))); top_, flag, pay, _ = rounding(w.enter(r, r.xi, D, 8191 * pr["plus"])[0][:len(x)], r.most(), P, pr["plus"])
        for t, i in enumerate(whole): jobs.append((("attempt", i), "w", sort(flag[t * P.nw:(t + 1) * P.nw], pay[t * P.nw:(t + 1) * P.nw], lay["w"])))
        J, out, pools, at = sum(lay[k]["J"] for _, k, _ in jobs), {}, {}, 0; m = w.lines(C["p"], p, J, dealers)
        for win in set(pr["window"].values()): d = w.lines(C["p"], p, int(2.4 * J) + 30, dealers); fold_ = folded(w.enter(d, d.xi, 0 * d.at)[0], P.n, d.most(), P.n); pools[win] = [d.at, fold_, list(np.nonzero(fold_ >> win)[0])]
        for _, k, S in jobs: trim(S, "w" if k == "w" else "y", P, None if pr["trim"] else "trim")
        cat = lambda g: np.pad(np.concatenate([g(k, S) for _, k, S in jobs] + [x[:0]]), (0, len(m.at) - J))
        nj = folded(w.enter(m, -m.xi, cat(lambda k, S: 0 * S.nu + pr["absorb"]["w" if k == "w" else "y"]))[0] + cat(lambda k, S: S.more), P.n, m.most(MORE[P.name]["w"]), P.n + 1)
        for name, k, S in jobs:
            n_, on, hot = len(S.nu), slice(at, at + len(S.nu)), []; at += n_
            for bits, v in zip(lay[k]["digits"], (S.place & 2**lay[k]["digits"][0] - 1, S.place >> lay[k]["digits"][0])):
                pool = pools[pr["window"][bits]]; use, pool[2] = np.array(pool[2][:n_], int), pool[2][n_:]
                if len(use) == n_: hot.append((*link(pool[1][use], pool[0][use], bits, v, p), pool[1][use] >> pr["window"][bits] << pr["window"][bits], (pool[1][use] - pool[0][use] - 3) % p != 0))
            if len(hot) < 2: continue
            S.b, S.a, S.zeta, S.guess, S.line, (S.A, S.l) = hot[0][0], hot[1][0][:, :lay[k]["n"] >> lay[k]["digits"][0]], m.at[on], m.guess[on], np.arange(on.start, on.stop), tables(nj[on], S.live, P)
            S.seen, S.false = hot[0][1] ^ hot[0][2] & 63, hot[0][3] | hot[1][3]      # what theta and the tops show of iota; slots with a false digit
            if k != "w": part[name].slots = S; out[name] = w.put(**vars(part[name]))
            elif all(hasattr(part[t, name[1]], "slots") for t in "KF" if t in lay): t = whole.index(name[1]); out[name] = w.put(top=top_[t * P.nw:(t + 1) * P.nw], x=x[t * P.nw:(t + 1) * P.nw], slots=S)
        for i in range(pr["gates"]): g = w.net.rng.integers(0, 2**R["b"], (w.f + 1, P.nw)); out["gate", i] = w.put(m=g.sum(0), guess=g[1:].sum(0))
        end = Box(**[t.reply(name=pr["rid"], values=out) for t in hs][0]["end"]); w.true.update({g: w.vault[out["gate", g[2]]] for g in end.gates})
        for a in end.attempts: i = a[2]; w.true[a] = Box(y=ys[i], K=atts[i][0] or (a[0], "K", i), F=atts[i][1] or (a[0], "F", i), w=w.vault[out[a[1:]]], parts={k: part[k, i] for k in "KF" if k in lay}, names=names_of(r.most(), pr["plus"]), second=w.second > before)
        return end

    def cell(w, x): x = np.where(x == Q - 1, -1, x) if w.P.name != 87 else x; return x % w.S.CELLS, x // w.S.CELLS      # w1 and kappa
    def stock(w, a, m, c=None):
        """One pass of FIPS 204 on the nonce of the attempt, with the tests in the order of the run. The low part is read from x, which a play may have planted."""
        S, K, t, G = w.S, w.K, w.true[a], w.P.G; w1, kappa = w.cell(t.w.x); ct = S.challenge(mu_of(K.pk, m), w1); c = S.sample_in_ball(ct) if c is None else c
        z, u, e0, nk = t.y + centre(times(c, K.s1)), kappa + centre(times(c, K.s2)).ravel(), centre(times(c, K.t0)).ravel(), w.R["parts"]["K"]["n"] // 256; h, big = hints(u, e0, w1, G), lambda v: abs(v).max(initial=0) >= S.G1 - S.BETA
        why = "third" if abs(e0).max() >= w.R["bound"] else "low" if u.min() <= S.BETA or u.max() >= G - S.BETA else "F" if big(z[nk:]) else "K" if big(z[:nk]) else "hints" if h.sum() > w.R["omega"] else "sign"
        return Box(why=why, c=c, z=z, u=u, w1=w1, e0=e0, wide=big(z), low=u.min() <= S.BETA or u.max() >= G - S.BETA)
    def find(w, a, why, start=0, tries=40): return next((m for m in (b"m%d" % i for i in range(start, start + tries)) if w.stock(a, m).why in why), None)


class Run:
    """The coordinator of a run. lie(told, run) may change the replies of a round, and cheat(told, run) the sums. log holds what has opened."""
    def __init__(r, w, atts, gates, msg=b"m", O=None, lie=None, cheat=None, **more):
        r.w, r.atts, r.msg, r.lie, r.cheat, r.O, r.log, r.told, r.err, r.false, r.by, r.sent = w, list(atts), msg, lie, cheat, O or w.all, {}, {}, {}, {}, set(), {}
        for j in set(r.O) & set(w.h): w.h[j].approve(message=msg); r.sent[j] = w.h[j].start(kid=w.kid, O=r.O, message=msg, attempts=r.atts, gates=list(gates), **more)
        r.g0, r.used = next((x["name"] for x in r.sent.values() if x), None), {}
    def value(r, kind, a, x, t):
        w = r.w; V, p = w.vault, w.p; K = V.get(t.get("key"))
        if kind == "top": return V[t["w"]].top
        if kind == "band": return V[t["gate"]].m[t["D"]]
        if kind == "check": return r.verdict(a, x, t)
        if kind == "low": r.used[a] = t["c"], t["w1"]; return ((V[t["x"]].x - t["w1"]) % Q * pow(w.S.CELLS, -1, Q) + times(t["c"], K.s2).ravel() + V[t["gate"]].m) % Q
        if kind == "release": return (np.concatenate([V[k].y for k in t["y"]]) + times(t["c"], K.s1).ravel()) % Q
        S = V[t["S"]].slots
        if kind == "mark": return mark(S, t["v"], p, t["beta"], t["inv"], t["rows"])
        e = t["times"] * times(t["c"], K.p2, p).ravel() - t["less"] if x == "w" else times(t["c"], K.p1, p).ravel()[np.arange(len(V[t["S"]].y)) + (x == "F") * w.R["parts"]["K"]["n"]]; Y_ = S.b @ (e % p).reshape(S.a.shape[1], -1).T % p
        if kind == "fetch": return (Y_ - flow(w.masks, t["label"]).integers(0, p, (32, 32))[:len(Y_), :Y_.shape[1]]) % p
        return (S.zeta + (S.a * (Y_ + r.err.get((a, x), 0) * (not t["flat"]))).sum(1)) % p
    def verdict(r, a, number, t):
        w = r.w; err = {k: r.false[k] & (t["top"] if k[0] == "top" else -1) for k in t["rows"] if k in r.false}; F = FIELDS[w.R["column"]]
        if any(k[0] not in ("top", "mark") for k in err): return False
        draw = lambda *x: int.from_bytes(flow(*x).bytes(F[0] // 8), "little"); tested, view = 0, H(r.g0, r.told)
        for k, e in err.items():
            for i, b in zip(*np.nonzero(e[:, None] >> np.arange(6) & 1)): tested ^= draw(view, k, i, b)
        return all(product(tested, draw(w.masks, "blind", a, number, j), *F) % 2**t["short"] == 0 for j in r.O if j in w.h)
    def go(r, rounds=99):
        w = r.w
        while rounds:
            rounds -= 1
            try: first = w.same(list(r.sent.values()))
            except Refused: break
            if "places" not in first: break
            true = {t[:3]: r.value(*t) for t in first["places"]}; told = copy(true)
            if r.cheat: r.cheat(told, r); r.by |= {k for k in told if k[0] != "check" and (told[k] != true[k]).any()}
            r.log.update(copy(told))
            if first["last"]: r.sent = {0: None}; break
            if r.lie: r.lie(told, r)
            for (k, v), t in zip(told.items(), first["places"]):
                if k[0] == "check": told[k] = bool(v and true[k]); continue
                if k[0] == "fetch": r.err[k[1:]] = (v - true[k]) % w.p
                if (v != true[k]).any() and (k[0] != "fetch" or joined(v - true[k], t[3]["size"], *COLUMNS[w.R["column"]][:2], w.p)): r.false[k] = v ^ true[k]
            r.told.update(told)
            if w.R["robust"] and any(k[0] == "top" and r.w1(k[1]) is None for k in told) and not w.lead.keeps("send the reply on"): break
            r.sent = {j: w.h[j].reply(name=r.g0, values=list(told.values())) for j in r.sent}
        return r
    def peek(r):
        x = next(iter(r.sent.values()))
        if x and "places" in x and all(r.sent.values()): r.log.update({t[:3]: r.value(*t) for t in x["places"]})
        return r
    def end(r): [h.close(name=r.g0) for h in r.w.h.values()]; return r
    def all(r): return r.go().end()
    def shown(r, kind, a=None, x="w"): return r.log.get((kind, a or r.atts[0], x))
    def w1(r, a=None, names=None):
        v = r.told["top", a or r.atts[0], "w"]
        if r.w.P.name != 44: return v
        up = np.array(names or r.w.true[a or r.atts[0]].names)[v >> 2]
        return (v & 3) + 4 * up if up.min() >= 0 else None
    @property
    def out(r): return next((a for a in r.atts if r.shown("release", a) is not None), None)
    @property
    def z(r): return centre(r.shown("release", r.out)).reshape(-1, 256) if r.out else None
    def c(r, a=None): return r.w.S.sample_in_ball(r.w.S.challenge(mu_of(r.w.K.pk, r.msg), r.w1(a or r.out)))
    def signature(r, z=None):
        w, a = r.w, r.out or r.atts[0]; z, S = r.z if z is None else z, r.w.S
        if z is None or abs(z).max() >= S.G1: return None
        w1 = r.w1(a); h = S.high_bits(w.K.mv(z) - times(r.c(a), w.K.t1 << 13)) != w1.reshape(-1, 256)
        if h.sum() > S.OMEGA: return None
        sig = S.sig_encode(S.challenge(mu_of(w.K.pk, r.msg), w1), z, h)
        return sig if S.stock_verify(w.K.pk, r.msg, sig) else None
    def audits(r, always=False):
        """The robust form: the audit of each attempt that has not signed, and accounts after a failed audit or check (or always). Gives the parties that are named, and keeps those that are late."""
        w, named, failed, r.late = r.w, set(), {k for k, v in r.told.items() if k[0] == "check" and not v}, set()
        for a in r.atts:
            rows = {j: w.h[j].audit(name=r.g0, attempt=a) for j in r.O if j in w.h}
            if None not in rows.values() and set(next(iter(rows.values()))) & set(r.false): failed.add(a)
            if w.P.name == 44 and w.lead.keeps("send the reply on") and (r.w1(a) is None or abs(centre(times(r.c(a), w.K.t0))).max() >= w.R["bound"]): r.late |= {j for j, x in rows.items() if x is None}
        if not failed and not always: return named
        acc = {j: w.h[j].account(name=r.g0) for j in r.O if j in w.h}; case = w.same([dict(atts=x["atts"], facts=x["facts"]) for x in acc.values()])      # the honest coordinator's record gives the same story
        built = {j: h.build(**case) for j, h in w.h.items()}; r.late |= {j for j, x in built.items() if x is None}
        for j in r.O:
            said = [x for i, x in built.items() if i != j and x is not None]
            if len(said) + (j not in w.bad) > 2 * w.f and (r.by if j in w.bad else any(x != acc[j]["after"] for x in said)): named.add(j)
        return named


def dead(w, count, part, leader, place=900, by=1):
    """The search of specs/exact-robust.md (section 5) in a dead batch with f leaders that carries count parts K. All claim their points of the first lane of the side -C A xi of one leader's ties, summed over one K,
    and the cheater claims as if its point of xi at this place were higher. Holders read each carried residue by its number, for the parts of a cut too. The account at the end is ideal.
    Gives the parties that are named and those that are late."""
    K = [w.true[a].K for a in w.batch(count + 2).attempts[:count]]; shown = w.batch(count, K=K, spoil=True); n, f, rng, bad = w.R["parts"]["K"]["n"], w.f, w.net.rng, min(w.bad); A = intt(w.K.A[0, :n // 256])
    values, more = np.array([[shown[x].ravel() % Q, *rng.integers(0, Q, (f, n))] for x in K]), rng.integers(0, Q, (f, count, 1 + f, n))      # vector 0 of a part is y, and vector 1 + e is xi of leader e
    point = {j: (values + sum(j**(e + 1) * more[e] for e in range(f))) % Q for j in w.all}; factor = -w.S.CELLS * np.hstack([A[:, :1], -A[:, :0:-1]]).ravel() % Q; lie = point[bad][part, 1 + leader] + by * (np.arange(n) == place)
    unfit = lambda x: np.nonzero((np.diff([x[j] for j in w.all], f + 1, axis=0) % Q).any(0))[0]
    before, lo, hi, first = {j: factor @ (lie if j == bad else point[j][part, 1 + leader]) % Q for j in w.all}, 0, n, (n if w.lead.keeps("stride") else 768) * (part * (1 + f) + 1 + leader)      # first is the number of place 0
    if not len(unfit({j: [x] for j, x in before.items()})): return set(), set()
    while True:
        ends = (hi - lo) * np.arange(min(81, hi - lo)) // min(81, hi - lo); reads = {j: h.residue(number=first + np.arange(lo, hi)) for j, h in w.h.items()}
        if None in reads.values(): return set(), {j for j, x in reads.items() if x is None}
        claims = {j: lie[lo:hi] if j == bad else point[j][reads[j]] for j in w.all}; parts = {j: np.add.reduceat(factor[lo:hi] * claims[j] % Q, ends) % Q for j in w.all}
        named = {j for j in w.all if parts[j].sum() % Q != before[j]}      # parts sum to the earlier claim
        if named or not len(unfit(parts)): return named, set()
        i = unfit(parts)[0]
        if hi - lo <= 81: read = next(iter(reads.values())); return {j for j in w.all if claims[j][i] != point[j][read][i]}, set()
        before, lo, hi = {j: parts[j][i] for j in w.all}, lo + ends[i], lo + np.append(ends, hi - lo)[i + 1]
