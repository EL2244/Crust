#!/usr/bin/env python3
"""A session of proofs/glaze-lasting-samples.md at full size with the rules of proofs/glaze-lasting-quantum.md, and a signature for a stock ML-DSA-87 verifier.
Run: python3 lasting_quantum_samples.py   (from code/calc/variants; needs packages of ../requirements.txt, numba among them; 7 to 20 minutes on one thread)

A random set of 17 among 25 makes coins, tests them and proves its scores on samples, with 20 columns toward each of 16 verifiers. Samples, tags, column tests, proofs and the signature are real.
The store and the signing key are dealt, so no set-up runs, and all queries are classical. The rules of the wide level are a tossed name, six lanes in groups, in Check and in the column test
of a proof, 70 rows in the test of shortness, a field of degree 6, leaves and nodes of 64 bytes, and hashes that hold the name, the total of toss 2 and the values that they weigh, less the record.
All else is cut or dealt as in _lasting_samples_full.py, without the tests that lasting_samples_run.py adds to it.
Controls go on from a copy of the honest session, and three parties judge them. The last control starts a second session on the same list, and the line before the last repeats it with its rule dropped.
"""
import sys

import _lasting_late

_lasting_late.LANES = L = 6
import _lasting_samples as model
import _lasting_samples_full as full
from _inputs_kit import plain
from _lasting_samples_full import *

M, MASKS_, FIELD, one = 70, 4 * L, [-3, -1, 0, 0, 0, 0], np.eye(L, dtype=int).astype(object)
rel.ROWS_G, rel.BIG = M, 2.25
in_full = lambda *a: repr(plain(a)).encode()


def pile(parts):
    out = np.empty(np.shape(parts[0]) + (L,), object)
    for i, x in enumerate(parts):
        out[..., i] = x
    return out


def kmul(a, b):
    c = [0] * (2 * L - 1)
    for i in range(L):
        for j in range(L):
            c[i + j] = c[i + j] + a[..., i] * b[..., j]
    return pile([(c[i] + (7 * c[i + L] if i < L - 1 else 0)) % P for i in range(L)])


def weigh(keys, digit, st, chi, drop):
    rel.Term.power = [rel.embed(1)]
    for _ in range(rel.DEGREE):
        rel.Term.power.append(kmul(rel.Term.power[-1], digit))
    terms = np.concatenate([t.lift(rel.DEGREE).reshape(-1, L) for t in rel.constraints({n: rel.Term(v) for n, v in keys.items()}, st, drop)])
    return kmul(terms, chi[:len(terms)]).sum(0) % P


rel.pile, rel.kmul, rel.weigh = pile, kmul, weigh
rel.embed = lambda x: pile([np.vectorize(lambda t: int(t) % P, otypes=[object])(np.array(x, object))] + [0] * (L - 1))
joined = lambda t: np.array([sum(t[c] * (1 << 11 * (c // L)) for c in range(i, COLS, L)) for i in range(L)], object).T % P
lifted = lambda t: sum(kmul(t.reshape(3, L, L)[:, i], one[i]) for i in range(L)) % P
full.leaf = leaf = lambda sid, j, k, x, salt: flow(64, "leaf", sid, j, k, salt, x["top"])
combination = lambda first: obj(small(420 * L, first)).reshape(420, L)


def named(t, st):
    out, at = {}, 0
    for n, size in [("a", 257), ("kappa", 128), ("bits", 10), ("E", 1), ("mu", 4), ("y", M), ("e", 1), ("g", 6), ("top", 1), ("joins", 3), ("r", 1), ("beta", 1)] + [(n, len(x[0])) for n, x in st["spec"].items()]:
        out[n], at = t[at:at + size], at + size
    return out


def column_weights(name, first, pub, j, h, top, ctr, n):
    cw = obj(small(L * n, in_full("column", name, first, pub[0], pub[3], pub[5], j, h, top, [t.tolist() for t in ctr]))).reshape(L, n)
    cw[:, -L:] = one
    return cw


class Wide(Holder):
    names, ended = None, False

    def need(s, **tests): Holder.need(s, running=not s.ended, **tests)

    def ahead_of_task(s):
        x = s.fresh(64)
        cm = flow(64, "name-commit", s.grp.pk, s.disk.name, s.i, x)
        s.net.secrets[s.i][cm] = x
        return cm

    @step("S", "task", "listed")
    def start(s, S, task, listed):
        s.ended = s.names is not None  # A start after the act ends the run.
        held, spent, mine = s.net.secrets[s.i], s.net.spent[s.i], listed.get(s.i)      # the memory of the process, over its sessions
        s.need(list_form=list(listed) == list(S), own_place=mine in held, unspent=mine not in spent)
        Signer.start.__wrapped__(s, S, task)
        spent.add(mine)
        s.names, s.nonce = listed, held[mine]
        return s.nonce

    @step("nonces")
    def upload(s, nonces):
        s.turn(0)
        s.need(openings=list(nonces) == s.S and all(s.names[j] == flow(64, "name-commit", s.grp.pk, s.disk.name, j, nonces[j]) for j in s.S))
        f, r, g, n, s.held = s.f, s.f.r, s.net.rng, s.n, {}
        s.sid = s.dg = flow(64, "name", s.S, s.task, s.names, nonces)
        s.a, s.lam, s.own = f.vectors(s.disk.name, s.sid, n), f.weight(s.S, s.i), s.disk.share(s.i)
        s.ax = s.lam * f.ring.back(f.ring.add(f.ring.mul(s.a, s.own[0][:, None, :f.rank]), 2), f.Q).reshape(-1) % f.Q
        nz, s.pad = chain(g, r["nz"], n), s.zs(n, "upload", s.sid)
        sa = (s.ax + nz + s.pad) % f.Q
        s.ct = (sa >> f.t << f.t) + (1 << f.t - 1)
        s.ph, s.y = nz - (sa - s.ct), chain(g, r["y"], f.m)
        s.sh = f.ring.slots(s.ph)
        s.Y, s.groups = near(chain(g, r["Y"], L * s.G), 0), set(range(s.G))
        s.rnd, hand = [s.fresh(64) for _ in range(2)], {}
        for h in s.o:
            s.vals = np.concatenate([s.y, s.Y + s.toward(h, L * s.G, "zeta"), s.toward(h, L * s.G, "zeta'")]) % f.Q
            diff, more, _, _ = s.commit(h, None, [s.toward(h, 1, ("cover", 0))[0]], "rows")
            hand[h] = diff, more, s.tag(s.i, h, 1, s.sid, diff, more)
        s.cms, s.at = [flow(128, "cm", s.sid, s.i, e, x) for e, x in enumerate(s.rnd)], 1
        return dict(ct=sa >> f.t, cm=s.cms, hand=hand, more=(s.listed(), s.ys["top"]))

    def total(s, e, got):
        seed = Signer.total(s, e, got)
        s.last = sum(int.from_bytes(H("piece", x[0]), "little") for x in got.values()) % 2**256
        assert seed == H("toss", s.sid, e, s.last)      # the total is the one that gives the seed
        return seed

    @step("got")
    def early(s, got):
        s.turn(4)
        f, k, seed, out = s.f, s.net.samples, s.total(1, got), {}
        s.chi, n = f.res(f.m, seed), f.m + 3 + 2 * L * s.G

        def make():
            g, cw = join(s.gm.T.astype(float) @ limbs(s.chi, f.size)) % f.Q, f.res(2 * n, seed, "columns").reshape(2, n)
            cw[:, f.m + 1:f.m + 3] = np.eye(2, dtype=int)
            return g, -f.adjoint(flip(f.cut(g)).reshape(-1), s.a) % f.Q, np.concatenate([s.chi, obj([1] + [0] * (n - f.m - 1))]), cw
        s.g, s.wl, s.wf1, s.cw = f.once(make, "early", s.dg)
        own = s.lam * s.wl.dot(k.share(s.i))
        for h in s.to():
            w, m = s.held[h]
            x = obj([(s.wf1.dot(w) + own) % f.Q]), s.cw.dot(w) % f.Q
            x = *x, flow(64, "tags", s.dg, m.dot(s.cw.T) % f.Q, (k.g.dot(m).dot(s.wf1) + s.lam * s.wl.dot(k.share_tags(s.i, h))) % f.Q)
            out[h] = *x, s.tag(s.i, h, "early", s.dg, *x)
            s.count("early test", (x[0], f.w), (x[1], f.w), 96)
        s.at = 5
        return out

    def check(s, group, forms, values, vw):
        f, k, out = s.f, s.net.samples, {}
        s.groups.remove(group)
        s.ck = ctx = f.once(lambda: in_full("check", s.sid, s.last, vw, group, forms, values), "input", s.last, vw, group, values)

        def make():
            (u, _), t = s.weigh(forms, values, obj(small(L * len(forms), ctx)).reshape(L, -1))
            b, x, beta = f.res(L, "beta", ctx), np.eye(L, k=-1, dtype=int).astype(object), np.zeros((L, L), object)
            x[:, -1] = [-c for c in FIELD]
            for c in b[::-1]:
                beta = (beta.dot(x) + c * one) % f.Q
            wf, at = np.zeros((L, f.m + 2 * L * s.G), object), f.m + L * group
            wf[:, at:at + L], wf[:, at + L * s.G:at + L * s.G + L] = one, beta
            return flip(u.reshape(L, -1, f.deg)).reshape(L, -1), t, np.array([-f.adjoint(y % f.Q, s.a) % f.Q for y in u]), wf
        s.phi, s.tt, s.W, s.wf = f.once(make, "check", ctx)
        lin, wf = s.phi.dot(s.ax), s.wf[:, f.m:]
        for h in s.to():
            w, m = s.held[h]
            x = (wf.dot(w[f.m + 3:]) - lin) % f.Q, flow(64, "lanes", ctx, (wf.dot(k.g.dot(m)[f.m + 3:]) + s.lam * s.W.dot(k.share_tags(s.i, h))) % f.Q)
            out[h] = *x, s.tag(s.i, h, "check", ctx, *x)
            s.count("check", (x[0], f.w), 96)
        s.group = group
        return out

    def accept(s, hand, more=()):
        f, k, ctx = s.f, s.net.samples, s.ck
        s.need(tag_on_opening=lambda: set(hand) == set(s.o) and all(x[2] == s.tag(j, s.i, "check", ctx, *x[:2]) for j, x in hand.items()))
        verdicts = {j: x[1] == flow(64, "lanes", ctx, (s.wf[:, f.m:].dot(k.g.dot(s.key[j])[f.m + 3:]) + f.weight(s.S, j) * s.W.dot(k.share_keys(j, s.i))
                                                        - k.g.dot(obj(k.digits(j, s.i))) * x[0]) % f.Q) for j, x in hand.items()}
        s.marked({j: ok & dict(more).get(j, True) for j, ok in verdicts.items()})
        own = s.wf[:, f.m:].dot(np.concatenate([s.toward(s.i, L * s.G, "zeta"), s.toward(s.i, L * s.G, "zeta'")]))
        s.Wsum = W = cen(sum(x[0] for x in hand.values()) + own + s.phi.dot(s.sum - s.ct + s.pad), f.Q)
        s.need(K9_bound=s.within("K9", max(abs(W)), len(s.o) * f.r["bW"]), K9_class=not any((W + s.phi.dot(s.ph) - s.tt) % P))

    def listed(s):
        out, _ = Holder.listed(s)
        for b in range(s.B):
            s.tree[b] = [[leaf(s.sid, s.i, k, *s.leaf[k]) for k in range(b * s.K, b * s.K + s.K)] + [bytes(64)] * (32 - s.K)]
            while len(s.tree[b][-1]) > 1:
                s.tree[b].append([flow(64, x, y) for x, y in zip(s.tree[b][-1][::2], s.tree[b][-1][1::2])])
        return out, [s.tree[b][-1][0] for b in range(s.B)]

    def public(s, j, link):
        st, name = Holder.public(s, j, link)
        return st, (s.sid, s.last, s.seed, name, j, s.call["b"], s.call["k"], s.content[s.call["b"]][2][s.call["k"]], st["o"], st["l"])

    @step("k", "group", "scores", "cells")
    def prove(s, k, group, scores, cells):
        lanes = prog.lanes
        prog.lanes = lambda *a: lanes(*a[:-1], in_full("weights", s.sid, s.last, a[-1], k // s.K, k, group, s.sqv[k], s.known[k], [s.sums["c", group, l] for l in range(L)]))
        try:
            out = Signer.prove.__wrapped__(s, k, group, scores, cells)
        finally:
            prog.lanes = lanes
        (x, salt), b, mid = s.leaf[k], k // s.K, {}
        st, name = s.public(s.i, s.link)
        st.update(a=cen(x["w"][:257], P), kappa=s.kap, j=[int(v) for v in s.dirs[k][1]])

        def matrix_(y, w):
            mid.update(s.sample(P, obj([*y, *w["e"], *w["g"]]) % P, ("call", b)))
            return projections(name, x["top"], mid["top"])
        w, info = rel.witness(st, s.net.rng, E=[int(s.e[k])], mu=[int(v) for v in x["w"][-LINK:]], r=s.radius[k], o=st["o"], matrix=matrix_, **s.lie)
        s.takes(b, "proved", witness=all(0 <= d <= 3 for n in st["spec"] for d in w[n]))
        s.net.trials.append(info["trials"])
        later = s.sample(P, obj(v for n in LATER for v in w[n]) % P, ("call", b), len(mid["w"]))
        path = [level[(k % s.K >> i) ^ 1] for i, level in enumerate(s.tree[b][:-1])]
        pub, hand = (x["top"], salt, path, mid["top"], obj(st["z"]), later["top"]), {}
        first = flow(64, "first", name, pub)
        s.count("proof, listed", *[(y, 59) for y in (pub[0], pub[3], pub[5])], (pub[4] + (1 << 24), 25), len(salt))
        s.count("path and share of the link", sum(map(len, path)), (obj(st["l"]), 44))
        for h in s.to():
            m = s.sample(P, obj(small(MASKS_, s.fresh())), ("masks", b), s.slice(s.i, h, MASKS_))
            ctr, tags = s.tagged(h, [x, mid, later, m])
            cw, t = column_weights(name, first, pub, s.i, h, m["top"], ctr, tags.shape[1]), joined(tags)
            U = rel.prove(w, named(t, st), st, combination(first), lifted(t[-MASKS_:-L]), m["w"][:3 * L].reshape(3, L))
            y = m["top"], ctr, cw.dot(np.concatenate([v["w"] for v in (x, mid, later, m)])) % P, np.array(U[1:]), flow(64, "proof", first, tags.dot(cw.T) % P, U[0])
            hand[h] = *y, s.tag(s.i, h, "proof", first, *y)
            s.count("proof, handed", (y[0], 59), unary(ctr), (y[2], 44), (y[3], 44), 96)
        return out | dict(pub=pub, hand=hand)

    def formed(s, j, pub, y):
        c, (st, name) = s.call, s.public(j, s.call["links"][j])
        first, node = flow(64, "first", name, pub), leaf(s.sid, j, c["k"], dict(top=pub[0]), pub[1])
        for i, other in enumerate(pub[2]):
            node = flow(64, *((node, other) if c["k"] % s.K >> i & 1 == 0 else (other, node)))
        s.need(tag_on_the_proof=y[5] == s.tag(j, s.i, "proof", first, *y[:5]),
               counts=[len(v) for v in (pub[0], pub[2], pub[3], pub[4], pub[5], y[0], y[2])] == [400, 5, M + 7, M, 91, MASKS_, L] and y[3].shape == (3, L),
               path=node == s.nodes[j][c["b"]], length_of_z=rel.short(pub[4]))
        return st | dict(G=s.f.once(lambda: projections(name, pub[0], pub[3]), "projections", first), z=list(pub[4])), first

    def holds_on(s, j, pub, y, st, first):
        b, d = s.call["b"], obj(s.net.samples.digits(j, s.i))
        keys = s.keyed_on(j, P, [(("leaf", b), 0, pub[0]), (("call", b), 0, pub[3]), (("call", b), M + 7, pub[5]), (("masks", b), s.slice(j, s.i, MASKS_), y[0])], y[1])
        cw, t = column_weights(s.public(j, s.call["links"][j])[1], first, pub, j, s.i, y[0], y[1], keys.shape[1]), joined(keys)
        U0 = rel.solve(named(t, st), joined(d[:, None])[0], st, combination(first), lifted(t[-MASKS_:-L]), y[3])
        return y[4] == flow(64, "proof", first, (keys.dot(cw.T) - np.outer(d, y[2])) % P, U0)


class Named(Called):
    def upload(x, listed=None):
        x.listed = listed or {i: p.ahead_of_task() for i, p in x.p.items()}
        got = x.nonces = x.each("start", S=x.S, task=x.task, listed=x.listed)
        x.up = got and x.each("upload", nonces=got)
        return x.up

    def each(x, name, who=None, **m):
        got = Called.each(x, name, who, **m)
        if name == "project":
            x.z = got
        return got


whole.Signer, whole.Run = Wide, Named
w, tally, x = world("late 256", 7), Counter(), None
w[0].samples, w[0].trials, w[0].secrets, w[0].spent = Samples(w[1]), [], {i: {} for i in range(N)}, {i: set() for i in range(N)}
while tally["signed"] < 1 and tally["sessions"] < 6:
    y = honest(w, ("late", 19, 2, 2), tally)
    x = y if y.called is not None else None
ok = report(w, tally, 1) and not any(p.marks for p in x.p.values())
print("trials of the test of shortness, in the mean over %d proofs: %.2f" % (len(w[0].trials), np.mean(w[0].trials)))
sent, calls = {k: np.mean([p.sent[k] for p in x.p.values()]) for k in x.p[x.S[0]].sent}, round(x.p[x.S[0]].sent["check"] / model.check(T, L)[0])
listed_, handed_ = model.proof(498 + M, 4, L, L)
want = {"listed samples, handed samples": model.upload(T, 2, L)[0], "early test": model.early(T)[0], "check": calls * model.check(T, L)[0],
        "proof, listed": calls * (listed_ + M * 25 / 8 + 32), "path and share of the link": calls * (64 * 5 + 22), "proof, handed to one verifier": calls * handed_}
sent["listed samples, handed samples"], sent["proof, handed to one verifier"] = sent.pop("listed samples") + sent.pop("handed samples"), sent.pop("proof, handed") / 16
print("bytes sent in the last session, with %d call: counted in the mean; by the count:" % calls, ", ".join("%s %.0f; %.0f" % (k, sent[k], v) for k, v in want.items()), flush=True)
ok &= all(abs(sent[k] / v - 1) < 0.01 for k, v in want.items())
judge, cheat, group = x.S[:3], x.S[-1], max(x.ready.p[x.S[0]].groups)


def play(marks=False, change=None, **lies):
    y = x.ready.branch(lies, judge)
    y.p[cheat].corrupt = True
    (change or (lambda y: None))(y)
    return y.call(x.called, group) or [y.p[h].marks for h in judge] != [{cheat} if marks else set()] * 3


def started_again():
    """After Upload the start comes again on the same list. Then the same reply comes again, or the true reply to Upload comes."""
    field, out = lambda name: {j: m[name] for j, m in x.up.items()}, []
    reply = lambda h: dict(ct=sum(field("ct").values()), cm=field("cm"), hand=x.handed(field("hand"))(h), more=field("more"))
    for then in (lambda p: p.upload(nonces=x.nonces), lambda p: p.toss1(**reply(p.i))):
        y = x.uploaded.branch({}, judge)
        out += [y.p[h].start(S=y.S, task=y.task, listed=y.p[h].names) or then(y.p[h]) for h in judge]
    return any(out)


def named_twice():
    """The coordinator starts a second session on the list of the first, and relays it truly up to Project. One name gives the same vectors, pads and labels of samples, under new draws.
    Listed samples then show the difference of the masks y, and the sums of samples that of the phases. The move works if this gives G - G' times the phase of the first session,
    which is one exact equation on the engine key for each row. The matrices and vectors come from the memory of a corrupt member, and only the last test reads the key."""
    y, f = Named(w, x.S, x.task), x.f
    if not y.upload(x.listed):
        return False
    field = lambda run, name: {j: m[name] for j, m in run.up.items()}
    got = y.each("toss1", ct=sum(field(y, "ct").values()), cm=field(y, "cm"), hand=y.handed(field(y, "hand")), more=field(y, "more"))
    if not (got and y.each("project", got=y.echo(got))):
        return False
    ct = [(sum(field(r, "ct").values()) << f.t) + (T << f.t - 1) for r in (x, y)]
    g, a = [r.p[cheat].gm.astype(object) for r in (x, y)], y.p[cheat].a
    masks = sum((centre(x.up[j]["more"][1], f.Q) - centre(y.up[j]["more"][1], f.Q) + P // 2) % Q2 // P for j in x.S)
    seen = (sum(x.z.values()) - sum(y.z.values()) - masks - g[1].dot(ct[0] - ct[1])) % f.Q
    key = f.ring.back(f.ring.add(f.ring.mul(a, f.ring.to(f.cut(w[1].sk))[:, None]), 2), f.Q).reshape(-1)
    return np.linalg.matrix_rank((g[0] - g[1]).astype(float)) == f.m and all(seen == (g[0] - g[1]).dot(ct[0] - key) % f.Q)


def score(y): y.o[x.called][cheat] = (y.o[x.called][cheat] - 2 * ROW.slack) % P


good = bool(x.ready.branch({}, judge).call(x.called, group))
print("ok  " if good else "FAIL", "a copy with no change answers", flush=True)
ok &= good
for text, f, rules in (
        ("a start that comes again ends the run, with no second Upload", started_again, ["running"]),
        ("a false difference in the sixth lane", lambda: play(eps=bump(L * (SRC + MASKS) - 1, 1, P)), ["K9 class"]),
        ("a score past the slack marks its prover", lambda: play(True, score), ["column test"]),
        ("a false high part of the cut marks its prover", lambda: play(True, lambda y: setattr(y.p[cheat], "lie", dict(n1=lambda t: t + 1))), ["column test"]),
        ("a second session on the same list", named_twice, ["unspent"])):
    ok &= control(w, text, f, rules)
w[0].drop = {"unspent"}
good = named_twice()
print("ok  " if good else "FAIL", "the same play with the test for a spent name secret dropped gives %d exact equations on the %d coefficients of the engine key" % (x.f.m, x.f.nx), flush=True)
ok &= good
print("all checks and controls hold" if ok else "FAILED")
sys.exit(0 if ok else 1)
