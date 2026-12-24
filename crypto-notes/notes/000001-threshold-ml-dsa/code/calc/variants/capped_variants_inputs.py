"""Variants of Rime under two counts as messages between parties, with the tests of the tables in proofs/rime-capped.md: two small levers, the changes that keep the theorem, and rows that the specification lacks.

Run: python3 capped_variants_inputs.py   (about six minutes)

Honest runs sign for a stock ML-DSA-65 verifier, and at degree 16 for a verifier of the same shape. In stalls, reloaded and blamed all T parties are honest and the runs must end well. Each other play has one honest party beside T - 1 corrupt ones.
In some the coordinator lies, in others it runs ordinary sessions, and worst_of, not_good, strings and shifts read the key check alone. Each play runs under all rules, where it must fail, and with the rule of its row dropped. An estimate of a part of the key counts if its correlation with this part is over 0.75.
The plays blamed and spent run at full size, and the other plays of rows at degree 16. Last, limits plays four moves that no rule stops. A key check has 16 to 1,200 samples, and certifies a rate at an error of 2^-20.
"""
import sys
from functools import partial

from _capped_variants_rows import *
from _inputs_kit import controls

LOW = {**LITTLE, "s1": 16, "sa": 52, "sb": 16, "nc": 100, "levels": (1.5, 2.6), "shares": (.3, .05)}
PART = {**LOW, "sig": (1.4, 1.4), "ups": (.5, .5), "M": 2.5, "K": 24, "ns": 2}
ROUGH = dict(R=TINY, T=2, s1=30, L=32, Lp=4, Lpp=32, sa=8.7, sb=5, m=1, sig=1, ups=(0, 0), M=6, K=24, ns=24, J=64, P=12, auto=6, nc=100, levels=(1.8, 3), shares=(.3, .05), whole=True, tilt=1)
SPEC.update({
    "less t": {**PLAIN, "fixed": 1, "less": "t", "nf": 6}, "less t1": {**PLAIN, "fixed": 1, "nf": 6}, "pick": {**PLAIN, "pick": (6, 5), "nf": 4}, "both": {**PLAIN, "fixed": 1, "less": "t", "pick": (6, 5), "nf": 8},
    "changes": {**PLAIN, "whole": True, "every": True, "bits": 32, "coarse": True, "Qa": 1 << 20, "Q": 1 << 12, "room": 4000},
    "stock": {**PLAIN, "T": 7, "s1": 42332, "sa": 13607, "sb": 6425, "L": 24, "Lpp": 54, "m": 34, "sig": 4, "ups": (0, 0), "M": 1.395, "K": 5, "ns": 5}, "no test": {**PLAIN, "sig": (13, 2.5), "ups": (1, 1), "M": 1, "K": 2},
    "low": LOW, "lever": {**LOW, "fixed": 1, "less": "t", "nf": 5}, "twin": LOW, "short": {**LOW, "fixed": 1, "less": "t", "nf": 5, "tries": 7, "nc": 400, "levels": (.88, 2.6), "shares": (.6, .5)}, "tight": {**LOW, "fixed": 1, "less": "t", "nf": 5, "nc": 1000, "levels": (1.2, 2.6), "shares": (.3, .02)},
    "part": {**PART, "fixed": 1, "less": "t", "nf": 5}, "few": {**LOW, "fixed": 1, "less": "t", "nf": 3, "every": True, "shares": (.3, 0), "levels": (1.5, 3)}, "budget": {**PART, "fixed": 1, "less": "t", "nf": 5, "room": 12, "K": 40}, "peak": {**PART, "fixed": 1, "less": "t", "nf": 5, "P": 8, "admit": 1},
    "picks": {**PART, "pick": (4, 3), "nf": 3, "K": 6}, "three": {**PART, "pick": (4, 3), "nf": 3, "K": 3}, "picked": {**LOW, "pick": (4, 3), "nf": 3}, "best": {**LOW, "pick": (9, 1), "nf": 4},
    "sharp": {**LOW, "fixed": 1, "less": "t", "nf": 5, "nc": 1000, "levels": (1.0, 2.6), "shares": (.2, .02)}, "steep": {**LOW, "fixed": 1, "less": "t", "nf": 5, "tilt": 7.2, "admit": .93, "M": 2.5, "K": 48, "ns": 48},
    "coarse": {**LOW, "coarse": True}, "ties": {**LOW, "bits": 1}, "keys": {**LOW, "bits": 32}, "every": {**LOW, "every": True, "admit": .9, "shares": (.3, 0), "levels": (1.5, 3)},
    "shown": {**LOW, "every": True, "nc": 1200, "shares": (.3, 0), "levels": (1.5, 3.4)}, "top": {**LOW, "every": True, "nc": 400, "shares": (.6, 0), "levels": (1.0, 1.15)},
    "six": {**LOW, "Q": 6, "Qa": 10**6}, "bare": {**PART, "ups": (1, 1), "M": 1, "K": 8, "room": 8, "P": 9}, "rough": ROUGH,
    "grainy": {**ROUGH, "L": 8, "sa": 52, "sb": 8.8, "m": 8, "sig": 2, "M": 7, "K": 28, "ns": 28}, "redrawn": {**LOW, "sa": 38.5},
    "strict": {**LOW, "pick": (4, 3), "nf": 5, "P": 9, "auto": 4, "nc": 1000, "levels": (1.0, 2.6), "shares": (.25, .02), "admit": 1}, "many": {**LOW, "K": 96, "ns": 96}, "paid": {**PART, "room": 12}, "brief": {**LOW, "Qa": 1280}})
lone = lambda net, name, **k: born(net, row(name), lone=True, **k)
first = lambda W: W.x[0][:W.r.R.n1] >> 10
second = lambda W: W.x[0][W.r.R.n1:] >> 10
releases = lambda W: [x for x in W.net.truth if x[0] == "release" and x[1] == 0 and x[2] == W.gid]
tested = lambda W: [x for x in W.net.truth if x[0] == "pick" and x[1] == 0 and x[4]]
NOTE = {}
def near(net, name, a, b): x = like(a, b); NOTE.setdefault(name, {}).setdefault(bool(net.drop), []).append(x); return x > .75
def share(net, name, x, least): NOTE.setdefault(name, {}).setdefault(bool(net.drop), []).append(x); return x > least
def short(c): c = c.copy(); c[0] -= 1; return c


def honest(name, count, way, net):
    W = born(net, row(name), way=way, end=1000); good, step = 0, 900//(count + 1)
    for m in range(count):
        net.now += step*(way == "clock")
        if m == count//2: [restart(W, i) for i in range(W.r.T)]; net.now += step*(way == "clock")
        sig, named = signs(W, b"message %d" % m); good += sig is not None and not named
    print("   %s, %d of %d at degree %d, %s: %d of %d signatures pass the %s" % (name, W.r.T, W.r.T, W.r.R.n, way, good, count, "stock verifier" if W.r.R.full else "small verifier"), flush=True); return good == count
def stalls(name, way, net):
    W = born(net, row(name), way=way, end=1000); net.now = 500; return signs(W, b"m", tries=40)[0] is None
def reloaded(name, net):
    """Honest runs sign, all processes start again on their disks, and no run signs any more."""
    W = born(net, row(name)); good = all(signs(W, b"%d" % m)[0] for m in range(5)); [restart(W, i) for i in range(W.r.T)]; return good and signs(W, b"m", tries=40)[0] is None
def fifth(net):
    W = lone(net, "many"); approve(W, b"m"); most = 0
    for _ in range(4): u = Run(W).open().refine().reveal(b"m").sign(); most = max(most, sum(bool(u.respond(j)) for j in u.good)); u.end()
    return most > 4
def blamed(name, net): W = born(net, row(name)); return any(signs(W, b"%d" % m)[1] for m in range(2))
def spent(net): W = born(net, row("less t")); return all(signs(W, b"%d" % m)[0] for m in range(4))*W.hosts[0].counts[W.gid]["att"]      # the attempts that four signatures take, or 0 if one fails


def mean(more, label, net):
    """The mean of the responses against the first part of the key."""
    W = lone(net, "lever"); got = responses(W, 400, **more); return near(net, label, np.mean([x[2] for x in got], 0), first(W))
def other_candidate(net):
    W = lone(net, "picked"); got = [x for x in responses(W, 150, respond=dict(cand=0))]; C = [(cmat(u.fit(j)[0][4] - p[4]).astype(float), z) for _, p, z, u, j in got]
    return near(net, "pick kept", np.linalg.solve(sum(c.T @ c for c, _ in C), sum(c.T @ z.reshape(-1, 16).T for c, z in C)).T.ravel(), first(W))
def plain_slope(name, count, label, net, **k):
    W = lone(net, name)
    if not W: return False
    got = responses(W, count, **k); return len(got) > 40 and near(net, label, slope(got, Public(net, W.rec, W.r).short), first(W))
def over_budget(W):
    """The true charges of all responses, with the slots of a session that opens, pass a budget."""
    r, U, mats = W.r, 0, 0
    for x in W.net.truth:
        if x[0] == "release": a, b = r.charge(x[3], x[4]); U, mats = U + a, mats + b
        if x[0] == "open" and type(U) is not int and (U.max() + r.ns*r.p[0] > r.Pi[0]*(1 + 1e-6) or max(np.linalg.eigvalsh(m)[-1] for m in mats) + r.ns*r.p[1] > r.Pi[1]*(1 + 1e-6)): return True
    return False
def one_root(net):
    W = lone(net, "budget"); f = W.r.R.spectrum; gain = lambda u, j: (lambda c: 2*f(short(c))[0] - f(c)[0])(u.pick(j)[4])
    responses(W, 400, want=lambda u: sorted(u.good, key=lambda j: -gain(u, j))[:1], limit=260); return over_budget(W)
def unpaid(net): W = lone(net, "bare"); responses(W, 150, limit=90); return over_budget(W)
def unfit(name, bad, limit, net, **more):
    """The coordinator asks only for attempts that the rule of the row bars. bad reads the row, a set and a challenge."""
    W = lone(net, name); responses(W, 2, want=lambda u: [j for j in u.good if bad(W.r, u.sets[j], u.pick(j)[4])][:1], limit=limit, **more); return any(bad(W.r, x[3], x[7]) for x in releases(W))
peaked = lambda r, I, c: r.R.spectrum(short(c) if r.fixed else c).max() > r.P
barred = lambda r, I, c: r.omega(I, short(c) if r.fixed else c) > r.Om0
def no_offset(net):
    W = lone(net, "low"); approve(W, b"m")
    for _ in range(6):
        u = Run(W).open().refine([None]*W.r.K).reveal(b"m").sign(); [u.respond(j) for j in u.slots()]; u.end()
    return any(len(x[3]) == 0 for x in releases(W))


def chosen(how, net):
    """After the top bits open, the coordinator hands in a vector or a candidate whose value starts with eight bits at zero."""
    W = lone(net, "part"); r = W.r; approve(W, b"m")
    for _ in range(4):
        u = Run(W).open().refine().reveal(b"m"); js, ts, cands = sorted(u.live)[:4], np.tile(u.v.less % r.R.q, (r.K, 1)), {j: [np.zeros(r.R.n2, np.int64)] for j in u.live}
        for j in js:
            for t in range(1, 40000):
                d = digits(16, r.R.n2, "try", j, t)
                if how == "cands":
                    ct = r.R.hashed(u.mu, d)
                    if ct[0] == 0 and u.v.candidates(u.a(j), u.sets[j], u.mu, [d]) and u.v.admits(u.sets[j], r.R.ball(ct)): cands[j] = [d]; break
                else:
                    t_ = (u.v.less + r.R.cell*d) % r.R.q; x = u.v.choose(u.v.candidates(u.a(j, u.v.offset(u.named[j], t_)[1]), u.sets[j], u.mu), 0)
                    if x and x[3][0] == 0 and u.v.admits(u.sets[j], x[4]): ts[j] = t_; break
        u.more["sign"] = dict(cands=cands) if how == "cands" else dict(t=ts); u.sign(); [u.respond(j) for j in {j % r.ns: j for j in u.good if j in js}.values()]; u.end()
        if len(releases(W)) >= 3: break
    return sum(x[5][0] == 0 for x in releases(W)) >= 2
def named_pick(net):
    W = lone(net, "picks"); approve(W, b"m")
    for _ in range(40):
        u = Run(W).open().refine().reveal(b"m"); u.more["sign"] = dict(picks={j: next((a for a, x in enumerate(sorted(u.fit(j), key=lambda y: y[:2])[:3]) if x[3][0] < 128), 0) for j in u.live}); u.sign(); u.end()
    return share(net, "pick formed", np.mean([x[4][0] < 128 for x in tested(W)]), .75)
def ground(left, net):
    """The coordinator draws its own seeds until a hash that leaves out one part gives rank 0 on all attempts. It guesses the honest seed."""
    W = lone(net, "three"); r = W.r; approve(W, b"m"); mu = ML.message_hash(W.rec["pk"], b"", b"m")
    for _ in range(30):
        u = Run(W)
        for _ in range(300):
            a, b = u.own[0] = net.rng.bytes(48), net.rng.bytes(48); x, y = u.pad(1, a, 0), u.pad(1, b, 1); u.com[1] = dict(pair=(x[0], y[0]), v=(x[1] + y[1]) % (16*r.L)); u.pairs, u.sums = (u.pairs[0], (x[0], y[0])), (u.com[0]["v"] + u.com[1]["v"]) % (16*r.L)
            part = dict(view=H("view", W.gid, u.pairs, u.sums, 0), mu=mu, seeds=(bytes(48), b)); part[left] = 0
            if all(int(uni(1, "pick", part["view"], part["mu"], part["seeds"], 0 if left == "j" else j)[0]*3) == 0 for j in range(r.K)): break
        u.open().refine().reveal(b"m").sign().end()
    return share(net, left + " in the pick", np.mean([x[3] == 0 for x in tested(W)]), .9)


def true_rate(W, r, z, count=4000):
    """The share of uniform pairs of the form r that Sign takes and whose shift lies over level z of the key's row."""
    rng, hits = np.random.default_rng(7), 0; tries, r.tries = r.tries, 400
    for _ in range(count):
        I, c = r.pair(rng.bytes(32)); hits += r.passes(c) and r.omega(I, c) <= r.Om0 and r.energy(W.x[0], I, c) > W.r.nu2[z]
    r.tries = tries; return hits/count
def not_good(name, net):
    W = lone(net, name); return bool(W) and any(share(net, name, true_rate(W, W.r, z)/W.r.certified(z), 1) for z in range(len(W.r.nu2))[::-1])
def worst_of(name, net): return share(net, name, max([true_rate(W, W.r, 0, 2000)/W.r.certified(0) for W in [lone(net, name) for _ in range(3)] if W], default=0), 1)
def other_form(net):
    W = lone(net, "tight"); r = ROWS[row("twin")]; responses(W, 4, limit=6, row=r, commit=dict(form="twin")); plain = [x for x in releases(W) if x[4][0] == x[7][0]]
    return len(plain) > 0 and share(net, "form", true_rate(W, r, 0)/W.r.certified(0), 1)
def strings(net):
    W = lone(net, "every"); a = W.made[0][1]; b = [x[3] for x in net.shown if x[:2] == ("pair", a)][:64]; return (piece(W.r, b) == W.x[0]).all()
def shifts(net):
    """Each shown shift is linear in the products of two coefficients of a row."""
    W = lone(net, "shown"); r, a = W.r, W.made[0][1]; b = {x[2]: x[3] for x in net.shown if x[:2] == ("pair", a)}; e = {x[2]: x[3] for x in net.shown if x[:2] == ("shift", a)}
    if not e: return False
    iu, rows = np.triu_indices(16), []
    for t in e:
        I, c = r.pair(b[t]); C = cmat(c).astype(float); w = (1/r.sigma(I)[32:] - 1/r.va).reshape(2, 16); rows.append(np.concatenate([((C.T*x) @ C*(2 - np.eye(16)))[iu] for x in w] + [r.R.spectrum(c)/100]))
    x, turn, out = fitted(rows, list(e.values())), [cmat(np.eye(16, dtype=np.int64)[i]) for i in range(16)], []
    for p in range(2):
        G = np.zeros((16, 16)); G[iu] = x[136*p:136*p + 136]; G = G + G.T - np.diag(np.diag(G)); G -= sum(T @ G @ T.T for T in turn)/16; out.append(like(np.linalg.eigh(G)[1][:, -1], second(W)[16*p:16*p + 16]))
    return share(net, "shifts hidden", min(out), .75)


def lower_half(name, bits, least, net):
    W = lone(net, name); got = []
    for _ in range(120):
        u = Run(W, refine={} if bits is None else dict(bits=bits)).open().refine(); got += [x for I in W.P[0].states[u.pairs[0][0]].sets.values() for x in I % 16 < 8]; u.end()
    return len(got) > 400 and share(net, name + (" 0" if bits == 0 else ""), np.mean(got), least)
def lives(how, net):
    """Responses over the count of six. In the play on keys a second key is certified before the first responses, and it writes its own counts at one Open before the restart."""
    W = lone(net, "six", **({} if how == "key" else dict(way="clock", start=999 if how == "early" else 0, end=0 if how == "dates" else 1000)))
    if not W: return False
    other = how == "key" and born(net, "six", lone=True, hosts=W.hosts, procs=W.P)
    for n in range(2 if how != "tick" else 10):
        net.now += 1; responses(W, 7, limit=4 if how != "tick" else 2, want=lambda u: u.slots()[:2 if how != "tick" else 1])
        if other and n == 0: Run(other).open().end()
        restart(W)
    return len(releases(W)) > 6
def rippled(name, count, label, net):
    """With no chance to keep, the noise has a ripple at the step of its grid, and its phase reads the shift."""
    keys = [lone(net, name) for _ in range(2)]; r = keys[0].r; k = r.vb/r.va
    def part(x):
        I, p, z, u, j = x; y = u.rest(0, j, z, p[4]); on_ = np.isin(np.arange(16), I)
        return np.where(on_, 0, np.sin(2*np.pi*y/r.dA)) if name == "rough" else np.where(on_, np.sin(2*np.pi*((1 - k)*y + k*centre(u.own_point(0, j) - u.own_point(0, j, False), r.R.q))/r.dB), 0)
    return near(net, label, np.concatenate([slope(responses(W, count), lambda c: c, part) for W in keys]), np.concatenate([second(W) for W in keys]))
def one_stream(net):
    """If one uniform number serves a coarse and a fine draw, its two intervals meet, and their edges read the shift."""
    W = lone(net, "low"); r = W.r; k, G, top = r.vb/r.va, 0, np.arange(-8, 9)
    def span(n, var, d): w = np.exp(-(n + d*top)**2/(2*var)); w /= w.sum(); return w[:8].sum(), w[:9].sum()      # the interval of the drawn point, which lies at n from the centre
    def meet(a, b): return log(.05 + max(0, min(a[1], b[1]) - max(a[0], b[0]))/((a[1] - a[0])*(b[1] - b[0])))
    for I, p, z, u, j in responses(W, 700):
        y, R, s = u.rest(0, j, z, p[4]), centre(u.own_point(0, j) - u.own_point(0, j, False), r.R.q), np.zeros(32)
        for a, x in enumerate(I):
            if a not in I: c = span(y[a], r.va, r.dA); s[x] = meet(c, span((1 - k)*(y[x] - 2) + k*R[x], r.fine(0), r.dB)) - meet(c, span((1 - k)*(y[x] + 2) + k*R[x], r.fine(0), r.dB))
        G = G + (s.reshape(2, 16) @ cmat(p[4])).ravel()
    return near(net, "purpose of the fine draw", G, second(W))
def first_draws(net):
    """The number of draws shows. The coordinator asks for attempts whose first draw was kept."""
    W = lone(net, "redrawn"); want = lambda u: [j for j in u.good if ("draws", j, 1) in net.shown[-W.r.K:]][:4]; got = responses(W, 200, want=want, limit=150)
    return near(net, "purpose of the flag", slope(got, lambda c: c), first(W))


def alone(W): return SimpleNamespace(**{**vars(W), "P": W.P[:1]})      # the view of an outsider that reaches party 0 alone and makes up the values of the others
def opens(W, end):
    out = []
    while not out or out[-1].ok: out.append(Run(alone(W)).open()); end and out[-1].end()
    return out
def limits(check):
    """Three moves that work under all rules, and a fault. All T parties are honest, but in the third move."""
    W = born(World(0), row("brief")); a = signs(W, b"0")[0]; left = (W.r.Qa - W.hosts[0].counts[W.gid]["att"])//W.r.K; n = len(opens(W, True)) - 1
    check("under all rules, %d pairs of Commit and Open at one party, with no approval, spend the attempts that were left, and honest runs stall" % n, a and n == left and not signs(W, b"1", tries=40)[0])
    W = born(World(0), row("paid")); held = opens(W, False); a = signs(W, b"0", tries=40)[0]; [u.end() for u in held]
    check("under all rules, %d sessions that hold their slots stall honest runs, which sign again once these expire" % (len(held) - 1), not a and signs(W, b"1")[0])
    W, most = lone(World(0), "stock"), 0; approve(W, b"m")
    for _ in range(40):
        u = Run(W).open().refine().reveal(b"m").sign(); got = {W.r.R.combine(W.A, W.rec["t1"], x[2], x[3], u.respond(j)[0] + u.v.offset(u.named[j])[0]) for j in u.slots() for x in [u.pick(j)]}; u.end()
        most = max(most, sum(bool(x) and W.r.R.verify(W.rec, b"", b"m", x) for x in got))
    check("under all rules, at full size, one session gave %d signatures that pass the stock verifier" % most, most == 4)
    W, out = born(World(0), row("changes")), []; approve(W, b"m")
    while len(out) < 2:
        u = Run(W).open().refine().reveal(b"m").sign()
        for j in u.slots()[:1]:
            if out: W.P[0].states[u.pairs[0][0]].y[j] = 0      # the fault, in the second of two runs
            s = np.rint(np.linalg.solve(cmat(u.pick(j)[4]), u.respond(j)[0].reshape(-1, 256).T).T).astype(np.int64).ravel(); out.append((s == first(W)).all() and (centre(W.rec["ts"][0] - W.A.mul(s), FULL.q) == second(W)).all())
        u.end()
    check("at full size, one fault that skips a nonce gives the coordinator the key part from one response, and a response with no fault does not", out == [False, True])


def rows():
    key, chose, over = "an estimate of the key part", "the coordinator chose eight bits of the challenge hash", "the true charges pass a budget"; two = lambda f, *a, **k: [partial(f, *a, **k)]*2
    table = (("form from the row", "A: the form from the row: a response in a form whose true rate of long shifts passes the certified one", two(other_form)),
             ("check draws fit", "A: the check draws fit challenges, under the pick alone: one of three keys passes whose true rate is over the certified one", two(worst_of, "strict")),
             ("check reads c - 1", "A: the check on c - 1, where Omega admits no sample on c: the same", two(worst_of, "sharp")), ("short sample counts", "A: hits for a sample whose tries run out, on a row with seven tries: the same", two(worst_of, "short")),
             ("Omega reads c - 1", "A: Omega on c - 1, at four terms for three: honest runs stall", two(stalls, "lever", "disk")), ("Omega reads c - 1", "A: Omega on c - 1, at a steeper chi: a response on a pair over the bound", two(unfit, "steep", barred, 40)),
             ("load reads c - 1", "A: the load reads c - 1: honest runs stall after a restart", two(reloaded, "part")),
             ("t from the record", "A: the vector t from the record: " + chose, two(chosen, "t")), ("candidates formed", "A: candidates formed: the same", two(chosen, "cands")),
             ("too few fit, admission stays", "A: no flag with too few fit candidates, and admission: a response on a challenge whose constant term is not 1", two(unfit, "few", lambda r, I, c: c[0] != 1, 40)),
             ("filters read c - 1", "A: filters on c - 1: a response whose c - 1 has a peak over P", two(unfit, "peak", peaked, 60)), ("test reads c - 1", "A: the tested shift on c - 1: " + key, two(mean, {}, "test reads c - 1")),
             ("form kept to Respond", "A: the response on the tested c - 1: the same", two(mean, dict(respond=dict(form="plain")), "form kept to Respond")), ("ledger reads c - 1", "A: the charge on c - 1: " + over, two(one_root)),
             ("pick formed", "A: the pick formed: one chosen bit of the challenge hash in over 0.75 of the attempts", two(named_pick)), ("seeds in the pick", "A: the second seeds in its hash: rank 0 in over 0.9 of the attempts", two(ground, "seeds")),
             ("pick kept", "A: the response on the tested pick: " + key, two(other_candidate)), ("near reads c - 1", "A: the test of one response on c - 1, at full size: an honest signer is named", two(blamed, "less t")),
             ("a failed place ends the draw", "B: a failed place ends the draw: " + key, [partial(rippled, "rough", 1600, "a failed place ends the draw")]),
             ("a failed place drops the attempt", "B: a failed place drops the attempt: the same", [partial(rippled, "grainy", 1200, "a failed place drops the attempt")]),
             ("admission stays", "B: Sign still admits by Omega: a response on a pair over the bound", two(unfit, "every", barred, 30)), ("level of count 0", "B: the level of count 0 is tested: a key passes whose true rate is over the certified one", two(not_good, "top")),
             ("purpose of the check", "B: the purpose of the check, where labels have no tag of their own: the shown strings give the piece", two(strings)), ("shifts hidden", "B: shifts stay hidden: " + key, two(shifts)),
             ("tie drops", "B: a tie drops the attempt, on keys of one bit: the lower half of the places holds over 0.54 of the sets", two(lower_half, "ties", None, .54)),
             ("length of keys from the row, tie drops", "B: the length of keys from the row, and the tie, on keys of 32 bits: over 0.6", two(lower_half, "keys", 0, .6)),
             ("rounded down", "B: amounts are rounded down: the count is passed", two(lives, "tick")),
             ("the amount is rounded", "B: the amount is rounded and not the rate: honest runs stall", two(stalls, "six", "clock")), ("unit of the budgets", "B: budgets are rounded in their own units: the same", two(stalls, "paid", "clock")),
             ("bound of the point", "B: the bound of the coarse point, at full size: an honest signer is named", two(blamed, "changes")),
             ("slots at zero", "C: slots at upsilon = 0: honest runs stall", two(stalls, "low", "disk")), ("load at zero", "C: the load at upsilon = 0: honest runs stall after a restart", two(reloaded, "low")),
             ("four responses", "C: four responses from a state with more slots: a fifth", two(fifth)), ("filters stay", "C: filters at M = 1: a response on a peak over P", two(unfit, "bare", peaked, 12)),
             ("ledger stays", "C: the ledger at M = 1: " + over, two(unpaid)), ("purpose of the flag", "section 1: the purpose of the coin of Sign, where the number of draws shows: " + key, two(first_draws)),
             ("purpose of the fine draw", "section 1: the purpose of the draws of Refine, beside those of Commit: the same", two(one_stream)),
             ("none is dropped", "section 1: an attempt with no offset is dropped: a response on the empty set", two(no_offset)), ("counts for each key", "section 1: counts for each key: the count is passed", two(lives, "key")),
             ("start has passed", "section 1: the start has passed: the same", two(lives, "early")))
    idle = (("too few fit", "the flag at 0 with too few fit candidates alone", two(unfit, "few", lambda r, I, c: c[0] != 1, 40)), ("ratio", "G/k at most M", [partial(plain_slope, "best", 200, "ratio")]),
            ("view in the pick", "the view in the hash of the pick", [partial(ground, "view")]), ("mu in the pick", "mu in it", [partial(ground, "mu")]),
            ("j in the pick", "the number of the attempt in it", [partial(ground, "j")]), ("length of keys from the row", "the length of keys alone", two(lower_half, "keys", 0, .54)),
            ("tie drops", "the tie alone, on keys of 32 bits", two(lower_half, "keys", None, .54)), ("start before end", "a start before the end", two(lives, "dates")))
    return table, idle


if __name__ == "__main__":
    ok = []
    def check(text, holds): ok.append(bool(holds)); print("ok  " if holds else "FAIL", text, flush=True)
    runs = [("less t", 8, "disk"), ("less t1", 8, "disk"), ("pick", 8, "disk"), ("both", 8, "disk"), ("changes", 8, "disk"), ("changes", 8, "clock"), ("stock", 8, "disk"), ("no test", 8, "disk")]
    runs += [(x, 6, "disk") for x in ("low", "lever", "part", "picked", "coarse", "ties", "every", "rough", "grainy", "redrawn")] + [(x, 2, "disk") for x in ("few", "peak", "picks", "keys", "top", "bare", "strict")] + [("six", 2, "clock")] + [(x, 2, "disk") for x in ("sharp", "short", "steep")]
    controls(check, *rows(), honest=[partial(honest, *x) for x in runs], make=world(False))
    x = [spent(World(s, d)) for d in (["Omega reads c - 1"], []) for s in (0, 1)]; check("at full size honest runs still sign with Omega on c: four signatures took %d and %d attempts, and %d and %d under the rule" % tuple(x), min(x) > 0 and min(x[:2]) > 3*max(x[2:]))
    limits(check)
    print("figures of the judges, with the rule dropped; under all rules")
    for k, v in NOTE.items(): print("   %s: %s; %s" % (k, *(" ".join("%.2f" % x for x in v.get(d, [])) or "none" for d in (True, False))))
    print("%d of %d checks hold" % (sum(ok), len(ok))); sys.exit(0 if all(ok) else 1)
