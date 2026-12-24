"""Assembly and repair for lasting_votes_inputs.py: Table D."""
from _lasting_votes_party import *


class Validator(Voter):
    @step("view", "i", "body", "mac")
    def hear(s, view, i, body, mac):
        d, lk, tok = s.d, body["lock"], body["token"]
        s.need(link_of_a_vote=s.linked(i, mac, "finalize", view, body))
        shape = lambda v: elems(v["row"], d.f + 1) and len(v["tags"]) == d.N
        s.need(whole_vote_at_a_collector=not lk or s.i not in (d.opt.get("collectors") or d.all) or len(lk["ct"]) == 4 * d.K * len(d.mods))
        s.holds((lk is None or shape(lk) and len(lk["ct"]) in (4 * d.K * d.n, 4 * d.K * len(d.mods))) and (tok is None or shape(tok)))
        for k, v in (("lock", lk), ("token", tok)):
            v and s.heard.setdefault((view, k), {}).setdefault(i, v)
        return True

    def opened(s, u):
        """The payloads of the votes whose checks pass under the polynomial of the second lock."""
        d2, votes, tested = s.notar[u]["d2"], s.heard.get((u, "lock"), {}), s.keeps("checks of the lock")
        out = search(s.d, votes, d2, lambda i, psi: not tested or votes[i]["chk"] == check(d2, votes[i]["salt"], i, ev(psi, i)))
        return out and {i: votes[i]["ct"] ^ s.shut(d2, votes[i]["salt"], i, ev(out[0], i), len(votes[i]["ct"])) for i in out[1]}

    def read(s, u, m, pay, shown): return {i: s.d.parts((s.body(x, m) - s.key(s.notar[u]["d2"], m, i, [ev(p, i) for p in shown])) % s.d.mods) for i, x in pay.items()}

    def value(s, B, need):
        """v and its points, from points that fit in each prime."""
        fits = [fit({i: int(b[0][k]) for i, b in B.items()}, s.d.f, need, p) for k, p in enumerate(s.d.primes)]
        if all(fits):
            pts = {x: np.array([at(t, x, p) for t, p in zip(fits, s.d.primes)]) for x in (0,) + s.d.all}
            return s.d.crt(pts[0]), pts

    def col(s, a, i, pts): B = s.batches[a[0]]; return (ev_small(s.d, B["dc"], i) * pts[i][:, None] + ev_small(s.d, s.own(a)["xc"], i)) % s.d.pr[:, None]
    def labels(s, B, W, g): return np.array([at({i: ev_small(s.d, B[i][1], g)[k] for i in W}, 0, p) for k, p in enumerate(s.d.primes)])
    def tops(s, a, B, W, v): return {g: top(a, g, v * s.d.G // s.d.M, walk(s.d, a, g, s.tables[a, g][0], s.labels(B, W, g), v)[0]) for g in s.d.speakers(a) if (a, g) in s.tables}
    def bit(s, a, S): return next((b for b in (0, 1) if s.matches(a, b, S) >= s.d.T), None)

    def sign(s, u, m, a, B, S):
        d, n, ch = s.d, s.notar[u], s.chosen(u, a)
        pts = {i: (b[2] - s.veil(n["d2"], m, i, ev(S, i))) % Q for i, b in B.items()}
        for W in itertools.combinations(pts, d.f + d.kappa):
            base = {i: pts[i] for i in W}
            if sum(same(at(base, i, Q), x) for i, x in pts.items()) >= d.T:
                sig = KEY.assemble(d.unpack(base).ravel(), ch)
                if sig and verified(repr(n["prop"]).encode(), sig, s.salt(n["phi"])):
                    return dict(kind="signature", at=m, sigma=S, cert=dict(prop=n["prop"], sig=sig, salt=s.salt(n["phi"])))
        return dict(kind="miss", at=m, sigma=S)

    @step("view")
    def assemble(s, view):
        d, u = s.d, view
        s.holds(u in s.notar and (atts := s.attempts(u)) and None not in atts and (pay := s.opened(u)))
        pay, shown = {i: x for i, x in pay.items() if len(x) > 4 * d.K * d.n}, []
        for m, a in enumerate(atts, 1):
            B = s.read(u, m, pay, shown)
            S, got = s.rows.get((u, m)), s.value(B, d.T if s.keeps("fit at assembly") else d.f + 1)
            s.holds(got)
            v, pts = got
            if S is None:
                W = [i for i in sorted(B, reverse=True) if i not in s.names and (not s.keeps("columns") or same(ev_small(d, B[i][1], s.i), s.col(a, i, pts)))][:d.T]
                k, Sp, sums = v * d.G // d.M, d.speakers(a), s.sums.get(a) if d.adder(a) not in s.names else None
                keys = s.tops(a, B, W, v) if len(W) == d.T else {}
                sums = at({g: s.got[a, g][k] for g in Sp}, 0) if not sums and all((a, g) in s.got for g in Sp) else sums and sums[k]
                S = sums and len(keys) == len(Sp) and plus(sums, times([-1], at({g: cover(d, a, g, k, keys[g]) for g in Sp}, 0)))
            b = s.bit(a, S) if S else None
            if b is None and S and not s.keeps("hashes at assembly"):
                b = 0
            if b is None:
                s.asked[u, m] = shown
                return dict(kind="ask", pos=m, shown=shown)
            if b:
                return s.sign(u, m, a, B, S)
            shown.append(S)
        return dict(kind="reject")

    @step("a", "g", "vals", "path", "sig")
    def fetched(s, a, g, vals, path, sig):
        """The values of a speaker, on the root of its stored table."""
        s.holds((a, g) in s.tables and H(path) == s.tables[a, g][1] and [H(v) for v in vals] == path[1:])
        s.got[a, g] = vals
        return True

    @step("view")
    def open_token(s, view):
        n, votes, dg = s.notar[view], s.heard.get((view, "token"), {}), H("token", view)
        hs = {x[0]: x[2] for x in n["sigs"]}
        d = s.d
        out = search(d, votes, dg, lambda i, t: sum(h == s.token_hash(view, l, ev(t, l)) for l, h in hs.items()) > d.f, s.keeps("tags of the token"))
        s.holds(out)
        return dict(prop=n["prop"], phi=n["phi"], sigs=n["sigs"], token=out[0])

    @step("view", "pos", "shown", "hashes?", "att?")
    def repair(s, view, pos, shown, hashes=None, att=None):
        d, u, m = s.d, view, pos
        s.holds(u in s.notar and (atts := s.attempts(u)) and None not in atts and (pay := s.opened(u)))
        s.need(position_of_a_repair=m in range(1, d.K + 1), count_of_shown=len(shown) == max(m - 1, 0))
        for e, S in enumerate(shown):
            s.need(degree_of_a_shown_row=elems(S, d.f + 1), own_seed=ev(S, s.i) == s.own(atts[e])["seeds"][0])
            s.holds(s.matches(atts[e], 0, S, None if s.keeps("kept hashes in an answer") else hashes and hashes[e]) >= d.T - (not s.keeps("T hashes")), "T hashes")
        got = s.value(s.read(u, m, pay, shown), d.T - (not s.keeps("T points")))
        s.holds(got, "T points")
        a, d2 = atts[m - 1] if att is None or s.keeps("attempt of a repair") else att, s.notar[u]["d2"]      # with no test of the position, 0 reads the last attempt
        salt = flow(16, "salt", s.seed, s.i, d2, m)
        R, tags = s.own(a)["R"][got[0] * d.G // d.M], [tag((d2, m), salt, s.i, i, s.col(a, i, got[1])) for i in d.all]
        return dict(i=s.i, R=R, salt=salt, tags=tags, sig=s.net.sign(s.id[0], "answer", s.place(d2, m), R, salt, tags))

    @step("view", "pos", "answers", "shown?")
    def finish(s, view, pos, answers, shown=None):
        """The end of a repair. It names rows, and gives False while the answers do not fit."""
        d, u, m = s.d, view, pos
        s.holds(u in s.notar and (atts := s.attempts(u)) and None not in atts and (pay := s.opened(u)) and (u, m) in s.asked and ((u, m) not in s.rows or s.keeps("late answers")))
        shown = s.asked[u, m] if shown is None or s.keeps("own ask") else shown
        a, d2, B = atts[m - 1], s.notar[u]["d2"], s.read(u, m, {i: x for i, x in pay.items() if len(x) > 4 * d.K * d.n}, shown)
        A = s.got["answers", u, m] = {x["i"]: x for x in answers if elems(x["R"], d.f + 1) and len(x["tags"]) == d.N and s.signed(x["i"], x["sig"], "answer", s.place(d2, m), x["R"], x["salt"], x["tags"])} | s.got.get(("answers", u, m), {})
        yes = {i: sum(x["tags"][i - 1] == tag((d2, m), x["salt"], j, i, ev_small(d, B[i][1], j)) for j, x in A.items()) for i in B}
        s.names |= {i for i in B if len(A) - yes[i] > d.f - (not s.keeps("f + 1 tags"))}
        R = fit({j: x["R"] for j, x in A.items()}, d.f, d.T if s.keeps("fit of answers") else d.f + 1, F)
        if not R or s.bit(a, at(R, 0)) is None:
            return False
        s.rows[u, m] = S = at(R, 0)
        W, got = [i for i in sorted(B, reverse=True) if (yes[i] >= d.T if s.keeps("true labels") else i not in s.names)][:d.T], s.value(B, d.T)
        if len(W) == d.T and got:
            k, Sp = got[0] * d.G // d.M, d.speakers(a)
            keys = s.tops(a, B, W, got[0])
            want = {g: plus(at(R, g), cover(d, a, g, k, keys[g])) for g in keys}
            bad = {g for g in keys if (a, g) in s.got and s.got[a, g][k] != want[g]}
            s.names |= bad
            if a in s.sums and len(keys) == len(Sp) and s.sums[a][k] != at(want, 0):
                posts = all((a, g) in s.got for g in Sp) and at({g: s.got[a, g][k] for g in Sp}, 0)
                if posts and posts != s.sums[a][k] or not s.keeps("adder named on the posts"):
                    s.names.add(d.adder(a))
        return True


def ev_small(d, A, x): return sum(A[:, :, e] * (x ** e % d.pr)[:, None] for e in range(A.shape[2])) % d.pr[:, None]
