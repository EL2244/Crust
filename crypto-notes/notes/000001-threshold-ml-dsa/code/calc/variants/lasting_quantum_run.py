#!/usr/bin/env python3
"""The late form of proofs/glaze-lasting-pool.md with the rules of proofs/glaze-lasting-quantum.md on names and lanes, at full size, with signatures for a stock ML-DSA-87 verifier.
Run: python3 lasting_quantum_run.py   (from code/calc/variants; needs packages of ../requirements.txt, numba among them; about six minutes on one thread, 2 GB)

It takes rules W2, W3 and W4 (i): six lanes in groups and in Check, a name that is tossed on commitments made ahead, and weights whose hashes hold the name, the total of toss 2 and the values that they weigh in full.
Real: the messages of the session at degree 256 with tags, column tests, K2 to K4 and K9, the program, steering and responses. All queries are classical.
Ideal or smaller: key and store are dealt, digits have 3 bits in place of 11, marks lie in memory, commitments and proofs of scores are ideal, and pieces of tosses, the toss seed and both views have 32 bytes.
Under all rules three parties judge a move, or all of them in the moves on one name in two runs. Where a second line follows, one test is dropped and the move runs again.
"""
import sys

import _lasting_late

_lasting_late.LANES = L = 6
import _lasting_whole as whole
from _inputs_kit import plain
from _lasting_whole import *
from _lasting_whole import _mldsa

in_full = lambda *a: repr(plain(a)).encode()


def irreducible(low, p):
    """Rabin's test for X^6 + low over the field with p elements."""
    n = len(low)

    def mul(a, b):
        c = [0] * (2 * n - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                c[i + j] += x * y
        for i in range(2 * n - 2, n - 1, -1):
            for j, y in enumerate(low):
                c[i - n + j] -= c[i] * y
        return [x % p for x in c[:n]]

    def power(a, e):
        out = [1] + [0] * (n - 1)
        for bit in bin(e)[2:]:
            out = mul(out, out)
            out = mul(out, a) if bit == "1" else out
        return out

    def coprime(a):
        a, b = list(a), [x % p for x in low] + [1]
        while any(a):
            while not a[-1]:
                a.pop()
            while len(b) >= len(a):
                t = b[-1] * pow(a[-1], -1, p) % p
                b = [(x - t * y) % p for x, y in zip(b, [0] * (len(b) - len(a)) + a)][:-1]
            a, b = b or [0], a
        return len(b) == 1
    x, at = [0, 1] + [0] * (n - 2), {}
    at[1] = power(x, p)
    for k in range(2, n + 1):
        at[k] = power(at[k - 1], p)
    less = lambda a: [(u - v) % p for u, v in zip(a, x)]
    return at[n] == x and all(coprime(less(at[n // r])) for r in (2, 3, 5) if n % r == 0)


class Wide(Signer):
    names, ended, move = None, False, 0

    def need(s, **tests): Signer.need(s, running=not s.ended, **tests)

    def ahead_of_task(s):
        """A secret in memory and its commitment."""
        x = s.fresh(64)
        cm = flow(64, "name-commit", s.grp.pk, s.disk.name, s.i, x)
        s.held_secrets = {cm: x}
        return cm

    @step("S", "task", "listed")
    def start(s, S, task, listed):
        s.ended = s.names is not None  # A start after the act ends the run.
        s.need(list_form=list(listed) == list(S), own_place=listed.get(s.i) in s.held_secrets)
        Signer.start.__wrapped__(s, S, task)
        cm = listed[s.i] if listed[s.i] in s.held_secrets else next(iter(s.held_secrets))
        s.names, s.nonce = listed, s.held_secrets.pop(cm) if s.keeps("one use") else s.held_secrets[cm]
        s.sent["nonces"] += 64
        return s.nonce

    @step("nonces")
    def upload(s, nonces):
        s.turn(0)
        s.need(openings=list(nonces) == s.S and all(s.names[j] == flow(64, "name-commit", s.grp.pk, s.disk.name, j, nonces[j]) for j in s.S))
        f, r, g, n = s.f, s.f.r, s.net.rng, s.n
        s.sid = s.dg = flow(64, "name", s.S, s.task, s.names, nonces)
        s.a, s.lam, s.own = f.vectors(s.disk.name, s.sid, n), f.weight(s.S, s.i), s.disk.share(s.i)
        s.ax = s.lam * f.ring.back(f.ring.add(f.ring.mul(s.a, s.own[0][:, None, :f.rank]), 2), f.Q).reshape(-1) % f.Q
        nz, s.pad = chain(g, r["nz"], n), s.zs(n, "upload", s.sid)
        sa = (s.ax + nz + s.pad) % f.Q
        s.ct = (sa >> f.t << f.t) + (1 << f.t - 1)
        s.ph, s.y = nz - (sa - s.ct), chain(g, r["y"], f.m)
        s.sh = f.ring.slots(s.ph)
        s.Y, s.groups = near(chain(g, r["Y"], L * s.G), 0), set(range(s.G))
        s.rnd, s.fresh_rows, hand = [s.fresh(64) for _ in range(2)], {}, {}
        for h in s.o:
            s.vals = np.concatenate([s.y, s.Y + s.toward(h, L * s.G, "zeta"), s.toward(h, L * s.G, "zeta'")]) % f.Q
            rows = f.rows(s.vals)
            diff, more, tag, cov = s.commit(h, rows, [s.toward(h, 1, ("cover", 0))[0]], "rows")
            s.fresh_rows[h], hand[h] = (s.vals, rows, tag, cov), (diff, more, s.tag(s.i, h, 1, s.sid, diff, more))
            s.count("corrections", (diff, f.w), (more, f.w), 32)
        s.count("samples", (sa >> f.t, f.w - f.t))
        s.cms, s.at = [flow(128, "cm", s.sid, s.i, e, x) for e, x in enumerate(s.rnd)], 1
        return dict(ct=sa >> f.t, cm=s.cms, hand=hand, more=s.listed())

    def total(s, e, got):
        seed = Signer.total(s, e, got)
        s.last = sum(int.from_bytes(H("piece", x[0]), "little") for x in got.values()) % 2**256
        assert seed == H("toss", s.sid, e, s.last)      # the total is the one that gives the seed
        return seed

    @step("k", "group", "scores", "cells")
    def prove(s, k, group, scores, cells):
        lanes = prog.lanes
        prog.lanes = lambda *a: lanes(*a[:-1], in_full("weights", s.sid, s.last, a[-1], k // s.K, k, group, s.sqv[k], s.known[k], [s.sums["c", group, l] for l in range(L)]))
        try:
            return Signer.prove.__wrapped__(s, k, group, scores, cells)
        finally:
            prog.lanes = lanes

    def check(s, group, forms, values, vw):
        f, one = s.f, np.eye(L, dtype=int).astype(object)
        s.groups.remove(group)
        s.ck = ctx = f.once(lambda: in_full("check", s.sid, s.last, vw, group, forms, values), "input", s.last, vw, group, values)

        def make():
            (u, _), t = s.weigh(forms, values, obj(small(L * len(forms), ctx)).reshape(L, -1))
            b, x, beta = f.res(L, "beta", ctx), np.eye(L, k=-1, dtype=int).astype(object), np.zeros((L, L), object)
            x[:, -1] = [-c for c in FIELD]
            for c in b[::-1]:
                beta = (beta.dot(x) + c * one) % f.Q
            wl, wf, at = [-f.adjoint(y % f.Q, s.a) for y in u], np.zeros((L, len(s.vals)), object), f.m + L * group
            wf[:, at:at + L], wf[:, at + L * s.G:at + L * s.G + L] = one, beta
            return flip(u.reshape(L, -1, f.deg)).reshape(L, -1), t, [f.weights(wl)], wf
        s.phi, s.tt, s.W, s.wf = f.once(make, "check", ctx)
        values, lin, out = s.lam * s.lasting(s.W, lambda p: s.own[1 + p]) % f.Q, s.phi.dot(s.ax), {}
        for h in s.to():
            om = bump(L - 1, s.move, f.Q)((s.wf.dot(s.fresh_rows[h][0]) - lin) % f.Q)
            _, more, tag, cov = s.commit(h, np.zeros((0, f.nc), object), [0, 0], ("check", group))
            xi, tags = f.res(2 * L, "xi", ctx, in_full(s.i, h, om, more)).reshape(2, L), s.lam * s.lasting(s.W, lambda p: s.disk.tags(s.i, h, p)) % f.Q
            both = [s.open(h, x.dot(values), x.dot(tags), s.fresh_weights(x.dot(s.wf)), cov[e], tag[e]) for e, x in enumerate(xi)]
            m = om, more, np.array([R[:2 * f.k - 2] for R, _ in both]), flow(64, "tags", ctx, [t for _, t in both])
            out[h] = *m, s.tag(s.i, h, "check", ctx, *m)
            s.count("check", *[(x, f.w) for x in m[:3]], 96)
        s.group = group
        return out

    def accept(s, hand):
        f, ctx, verdicts = s.f, s.ck, {}
        s.need(tag_on_opening=lambda: set(hand) == set(s.o) and all(x[4] == s.tag(j, s.i, "check", ctx, *x[:4]) for j, x in hand.items()))
        for j, (om, more, R, digest, _) in hand.items():
            xi, key = f.res(2 * L, "xi", ctx, in_full(j, s.i, om, more)).reshape(2, L), s.keyed(j, np.zeros((0, f.nc), object), more, ("check", s.group))
            keys = f.weight(s.S, j) * s.lasting(s.W, lambda p: s.disk.keys(j, s.i, p)) % f.Q
            verdicts[j] = digest == flow(64, "tags", ctx, [s.fits(j, f.full(R[e], x.dot(om)), x.dot(keys), s.fresh_weights(x.dot(s.wf)), key[e]) for e, x in enumerate(xi)])
        s.marked(verdicts)
        own = s.wf[:, f.m:].dot(np.concatenate([s.toward(s.i, L * s.G, "zeta"), s.toward(s.i, L * s.G, "zeta'")]))
        s.Wsum = W = cen(sum(x[0] for x in hand.values()) + own + s.phi.dot(s.sum - s.ct + s.pad), f.Q)
        s.need(K9_bound=s.within("K9", max(abs(W)), len(s.o) * f.r["bW"]), K9_class=not any((W + s.phi.dot(s.ph) - s.tt) % P))


class Named(Run):
    def opened(x):
        listed = x.lie("listed", {i: p.ahead_of_task() for i, p in x.p.items()})
        return x.each("start", S=x.S, task=x.task, listed=listed)

    def upload(x):
        got = x.nonces = x.opened()
        x.up = got and x.each("upload", x.judge, nonces=x.lie("nonces", got))
        return x.up


whole.Signer, whole.Run = Wide, Named
Q = ROWS["late 256"]["Q"]
c = next(c for c in range(1, 200) if irreducible([-c, -1, 0, 0, 0, 0], Q))
FIELD = [-c, -1, 0, 0, 0, 0]
g = next(g for g in range(2, 200) if irreducible([-g, 0, 0, 0, 0, 0], P))
ok = irreducible([-4, -1, 0, 0, 0], Q) and irreducible([-4, -1, 0], Q) and irreducible([-2, 0, 0, 0, 0], P) and not irreducible([-4, 0, 0, 0, 0, 0], P) and not irreducible([-8, 0, 0, 0, 0, 0], P)
print("fields of degree 6: X^6 - X - %d modulo Q, X^6 - %d modulo P; the test passes the printed fields of degree 5 and 3 and refuses X^6 - 4 and X^6 - 8 modulo P: %s" % (c, g, "holds" if ok else "MISSED"), flush=True)
w, tally, x = world("late 256", 6), Counter(), None
while tally["signed"] < 3 and tally["sessions"] < 8:
    y = honest(w, ("late", 19, 2, 2), tally)
    x = y if y.called is not None else x
ok &= report(w, tally, 3)
p = x.p[x.S[0]]
model = {a: b for a, b, _ in fields(T, p.n, len(p.opened), 0, "late 256", 2 * L * p.G)}
calls = p.sent["check"] // check_call(T, L, "late 256")[0]
model.update({"nonces": 128, "openings": 5.5 * (len(p.log[0]) - len(p.opened) + calls * L * (SRC + MASKS)), "check": calls * check_call(T, L, "late 256")[0]})
print("bytes sent, counted; by the count:", ", ".join("%s %d; %d" % (k, p.sent.get(k, 0), v) for k, v in model.items()))
ok &= set(p.sent) == set(model) and all(abs(p.sent[k] - v) <= 4 * (k == "openings") for k, v in model.items())
judge, cheat, group = x.S[:3], x.S[-1], max(x.ready.p[x.S[0]].groups)
call = lambda **lies: x.ready.branch(lies, judge).call(x.called, group)


def chosen_last():
    """The cheater tries secrets, after the others have opened, until the name begins with twelve zero bits."""
    y = Named(w, x.S, x.task)
    name = lambda v: flow(64, "name", y.S, y.task, y.p[cheat].names, v)
    y.lies, y.judge = dict(nonces=lambda v: next(u for u in ({**v, cheat: flow(64, i)} for i in range(1 << 20)) if name(u)[:2] < b"\0\x10")), judge
    return y.upload() and all(y.p[h].sid[:2] < b"\0\x10" for h in judge)


def solve(a, b, mod):
    """The solution of a x = b for a matrix a of full column rank."""
    m, size = np.concatenate([a, b], 1) % mod, a.shape[1]
    for c in range(size):
        r = next(r for r in range(c, len(m)) if m[r, c])
        m[[c, r]] = m[[r, c]]
        m[c] = m[c] * pow(int(m[c, c]), -1, mod) % mod
        m = np.array([row if i == c else (row - row[c] * m[c]) % mod for i, row in enumerate(m)], object)
    return m[:size, size:]


def two_runs(lists):
    """Two runs up to Weigh. lists: "kept" gives the second run the list of the first, whose parties keep their memory, "planted" gives both runs commitments of a cheater at all places, and "new" gives two lists.
    One name gives one stream under both lists of differences and one pair of covers under both calls of Check. It gives two counts of equations on the lasting key that hold.
    From Project: one cheater reads the change of the masks y of all others. From Check: 16 cheaters solve for the sum on the rows of the honest signer in each lane, at 23 columns."""
    f, runs, last, mine, lone = x.f, [], None, {j: flow(64, "planted", j) for j in x.S}, x.S[0]
    for turn in (0, 1):
        y = Named(w, x.S, x.task)
        y.p[cheat].corrupt, made = True, {i: p.ahead_of_task() for i, p in y.p.items()}
        for i, p in y.p.items() if last else ():
            p.held_secrets.update(last.p[i].held_secrets)
        listed = {j: flow(64, "name-commit", w[2].pk, y.disk.name, j, mine[j]) for j in x.S} if lists == "planted" else last.p[cheat].names if last and lists == "kept" else made
        got = y.each("start", S=y.S, task=y.task, listed=listed)
        y.up = up = got and y.each("upload", nonces=mine if lists == "planted" else got)
        if not (up and y.multiply(b"m") and y.program()):
            return None
        p, others, last = y.p[cheat], [j for j in y.S if j != cheat], y
        move_score(y, 1, p.known[1][MASKS])
        got = y.each("prove", k=1, group=0, scores=y.o[1], cells=y.cells[1])
        hand = y.each("weigh_call", links={j: m["link"] for j, m in got.items()}, eps=sum(m["eps"] for m in got.values()) % P)[lone]
        xi, seen, weights = [], [], [f.rows(v % f.Q) for v in p.wf]
        for h, (om, more, R, _, _) in hand.items():
            pads = f.rows(np.concatenate([obj([0] * f.m)] + [-sum(y.p[j].toward(h, L * p.G, use) for j in y.S if j != lone) for use in ("zeta", "zeta'")]) % f.Q)
            for e, v in enumerate(f.res(2 * L, "xi", p.ck, in_full(lone, h, om, more)).reshape(2, L)):
                xi.append(v)
                seen.append(f.full(R[e], v.dot(om)) - sum(c * (u * pads).sum(0) for c, u in zip(v, weights)))
        o = y.p[lone]  # for the judge
        true = o.lam * o.lasting(o.W, lambda part: o.own[1 + part]) + [(u * f.rows(np.concatenate([obj([0] * f.m), o.Y, 0 * o.Y]) % f.Q)).sum(0) for u in weights]
        near_key = sum((up[j]["ct"] << f.t) + (1 << f.t - 1) for j in others) + p.pad + p.ax  # <a, sk> plus the phases of the others
        runs.append((p.gm.astype(object), near_key, sum(y.p[j].z for j in others), sum(up[j]["hand"][cheat][0] for j in others), np.array(xi, object), np.array(seen, object), true))
    (g0, n0, z0, d0, x0, r0, t0), (g1, n1, z1, d1, x1, r1, t1) = runs
    back = np.array([[a * pow(b, -1, f.Q) % f.Q for a, b in lag(range(f.k + 1, 2 * f.k + 1), at)] for at in range(1, f.k + 1)], object)
    masks = (d0 - d1)[:f.m // f.k, :f.k].dot(back.T).reshape(-1)
    key = f.ring.back(f.ring.add(f.ring.mul(p.a, f.ring.to(f.cut(y.disk.sk))[:, None]), 2), f.Q).reshape(-1)  # for the judge
    sums = solve(np.concatenate([x0, -x1], 1), (r0 - r1)[:, :2 * f.k - 1], f.Q)
    return int(sum((g0.dot(n0) - g1.dot(n1) - z0 + z1 + masks - (g0 - g1).dot(key)) % f.Q == 0)), int(((sums - np.concatenate([t0, t1])[:, :2 * f.k - 1]) % f.Q == 0).sum())


def signed(k, z):
    """The judge: the true total of attempt k misses the window, and the stock verifier accepts the signature."""
    total = x.coin(k)[0] + sum(w[0].theta[x.p[cheat].sid, j, k] for j in x.S)
    sig = z and x.sign(k, list(z.values()))
    return bool(sig) and not inside(total) and _mldsa.stock_verify(ps, w[2].pk, b"", x.msg, sig)


def started_again():
    """After Upload the start comes again on the same list. Then the same reply comes again, or the true reply to Upload comes."""
    field, out = lambda name: {j: m[name] for j, m in x.up.items()}, []
    reply = lambda h: dict(ct=sum(field("ct").values()), cm=field("cm"), hand=x.handed(field("hand"))(h), more=field("more"))
    for then in (lambda p: p.upload(nonces=x.nonces), lambda p: p.toss1(**reply(p.i))):
        y = x.uploaded.branch({}, judge)
        out += [y.p[h].start(S=y.S, task=y.task, listed=y.p[h].names) or then(y.p[h]) for h in judge]
    return any(out)


def moved():
    """The cheater moves its claim first, and forms the second hash, both openings and the hash on sums on the moved claim."""
    y = x.ready.branch({}, judge)
    y.p[cheat].move = 1
    return y.call(x.called, group) or [y.p[h].marks for h in judge] != [{cheat}] * 3


good = bool(call())
print("ok  " if good else "FAIL", "a copy with no change answers", flush=True)
ok &= good
counts = x.f.m, 2 * L * (2 * x.f.k - 1)
equations = "one repeat of the name gives %d exact equations from Project and %d from two calls of Check, on the %d coefficients of the lasting key and %d masks" % (*counts, x.f.nx, L * p.G)
for text, play, rule, *gone in (
        ("a secret chosen after the others have opened", chosen_last, "openings", "openings", "the parties run under a name of the cheater's choice", chosen_last),
        ("a list that serves a second run", lambda: two_runs("kept"), "own place", "one use", equations, lambda: two_runs("kept") == counts),
        ("commitments of the cheater at all places, in two runs", lambda: two_runs("planted"), "own place", "own place", equations, lambda: two_runs("planted") == counts),
        ("a start that comes again ends the run, with no second Upload", started_again, "running"),
        ("a shifted sum of samples", lambda: shifted_sum(x, judge, False), "K4"),
        ("a false last opening of the called coin", lambda: void(x, judge), "K9 class", "K9 class", "all 17 answer outside the window, and the stock verifier accepts", lambda: signed(1, void(x, None))),
        ("a false difference in the sixth lane", lambda: call(eps=bump(L * (SRC + MASKS) - 1, 1, P)), "K9 class"),
        ("a moved claim in the sixth lane marks its prover", moved, "column test")):
    ok &= control(w, text, play, [rule])
    if gone:
        w[0].drop = {gone[0]}
        good = bool(gone[2]())
        w[0].drop = set()
        print("ok  " if good else "FAIL", "the same move with no test %s: %s" % tuple(gone[:2]), flush=True)
        ok &= good
good = two_runs("new") == (0, 0)
print("ok  " if good else "FAIL", "control, two runs under two names: no such equation holds", flush=True)
ok &= good
print("all checks and controls hold" if ok else "FAILED")
sys.exit(0 if ok else 1)
