"""The dealer, the coordinator and the tools of a lying one, for stateless_seeded_inputs.py."""
import copy

from _seeded_party import *

COVER = ((1, 2, 3, 4), (1, 5, 6, 7), (2, 3, 5, 6), (2, 4, 5, 7), (3, 4, 6, 7))      # five sets of four that hold each pair of seven
ONE, TWO, NEXT = ("rules", b""), ("rules with another challenge", b"2"), ("the next version", b"")
R_ = {x[:2]: k + 1 for k, x in enumerate(PLAN) if x[0] != "deal"}      # rounds by name
M, M2 = b"message", b"another message"


class World(Net):
    def __init__(n, seed=0, drop=(), full=False):
        super().__init__(seed, drop)
        n.p, n.code, n.plant = Size(full), ONE, 1      # plant sets inputs of the first attempt to zero, for voids

    def born(n, C=(2, 6), blocks=COVER, yes=(M, M2)):
        n.C, n.P = tuple(C), {j: Holder(n, j, j in C) for j in ALL}
        n.good = [j for j in ALL if j not in C]
        n.key = n.deal(b"dealer", blocks)
        [p.approve(n.key["kid"], b"", m) for p in n.P.values() for m in yes]
        return n

    def deal(n, link, blocks, to=None, like=None, keep=(), expect=True, **more):
        """One deal. like is an earlier deal, of which it keeps the named parts."""
        p, rnd = n.p, lambda k: n.rng.integers(0, Q, k)
        d = dict(s1=n.rng.integers(-4, 5, p.nl) % Q, s2=n.rng.integers(-4, 5, p.nk) % Q, rho=n.rng.bytes(32), salt=n.rng.bytes(32), poly=[rnd(p.nl) for _ in range(F)],
                 seeds={B: n.rng.bytes(32) for B in blocks}, pairs={x: n.rng.bytes(32) for x in combinations(ALL, 2)})
        d.update({k: like[k] for k in keep if k != "t"})
        d["t"] = like["t"] if "t" in keep else (p.A(d["rho"], d["s1"]) + d["s2"]) % Q
        pub = dict(parties=tuple(b"party %d" % j for j in ALL), blocks=tuple(blocks), rho=d["rho"], t=d["t"], salt=d["salt"])
        for j, x in (to or n.P).items():
            if expect:
                x.expect(link, pub["parties"], pub["blocks"])
            d["kid"] = x.take(link=link, pub=pub, share=(d["s1"] + sum(c * j ** (k + 1) for k, c in enumerate(d["poly"]))) % Q, seeds={B: s for B, s in d["seeds"].items() if j not in B},
                              pairs={i: d["pairs"][min(i, j), max(i, j)] for i in ALL if i != j}, **more) or d.get("kid")
        return d

    def falls(n, s1): return s1 is not None and np.array_equal(s1 % Q, n.key["s1"])
    def valid(n, msg, sig, ctx=b""): return n.p.valid(n.key["rho"], n.key["t"], ctx, msg, sig)


class Run:
    """One attempt. ans[r] holds the answers of round r, back[j] what party j was sent, and known[j] the step and history that the last cookie of j names."""

    def __init__(r, n, msg=M, a=0, ctx=b"", say=None, key=None, P=None):
        r.n, r.msg, r.a, r.ctx, r.say, r.key, r.P = n, msg, a, ctx, say or {}, key or n.key, P or n.P
        r.code = r.say.get("code") or r.P[1].code
        r.ans, r.back, r.vals, r.pts, r.cook, r.known, r.rej, r.long, r.bare = {}, {j: [] for j in ALL}, {}, {}, {}, {}, {}, {}, False

    @property
    def at(r): return len(r.back[1])

    def fork(r, k, **kw):
        """A copy that is rewound to the end of round k."""
        o = copy.copy(r)
        o.back, o.known = {j: x[:k] for j, x in r.back.items()}, {j: x[:2] for j, x in r.cook.get(k + 1, r.cook.get(k, {})).items()}
        o.ans, o.vals, o.pts, o.cook = ({q: x for q, x in d.items() if q <= k} for d in (r.ans, r.vals, r.pts, r.cook))
        o.__dict__.update(kw)
        return o

    def ask(r, j, whole=False, cookie=None, back=None, **kw):
        """The next answer of party j. It goes on from the state that the last cookie names, or from the whole transcript."""
        back = r.back[j] if back is None else back
        k, V = (0, None) if whole or j not in r.known else r.known[j]
        req = dict(kid=r.key["kid"], ctx=r.ctx, msg=r.msg, a=r.a, start=V, rounds=back[k:], cookie=cookie, rejections=r.rej.get(j, {}), say=r.say) | kw
        o = r.P[j].ask(**req)
        if o and "lacks" in o:
            strip = lambda b: dict(b, lists={q: [x[:2] + (None,) for x in L] for q, L in b["lists"].items()})      # tags may be absent behind a cookie
            o = r.P[j].ask(**req | dict(start=None, rounds=[strip(b) for b in back[:-1]] + back[-1:] if r.bare else back, cookie=r.cook.get(len(back), {}).get(j), rejections=r.long.get(j, req["rejections"])))
        if o and "cookie" in o and back is r.back[j]:
            r.known[j] = o["cookie"][:2]
        return o

    def state(r, c):
        """What a corrupt party holds after the last round that it answered."""
        return next(st for (_, V), st in r.P[c].mem.items() if V == r.known[c][1])

    def ctxof(r, c):
        x, rec = r.P[c], r.P[c].disk[r.key["kid"]][0]
        return dict(rec, say={})

    def retag(r, ans, c, kind, body):
        """A corrupt party puts another header or point under its tags."""
        ans[c][kind] = dict(ans[c][kind], body=body, tags=r.P[c].tags(r.ctxof(c), kind, r.state(c), body))

    def half(r, ans, c, k, x):
        """The same for the point of the zero test (W) or of Q."""
        W, Q_ = np.split(ans[c]["C"]["body"], 2)
        r.retag(ans, c, "C", np.append(x, Q_) if k == "W" else np.append(W, x))

    def cor(r, k, i, j, kind, n): return r.back[j][k - 1]["corr"].get(i, (0, 0, {}))[2].get(kind, zeros(n + r.n.p.e))      # the public correction of i for j in round k

    def step(r, values=None, answers=None, deliver=None, who=ALL):
        """One round. values, answers and deliver are the lies: they change the sums, the answers, or what one party is sent. False if a party refuses."""
        k = r.at + 1
        ans = {j: r.ask(j) for j in who}
        r.ans[k] = ans
        if not all(ans.values()) or not all("cookie" in x for x in ans.values()):
            return False
        r.cook[k] = {j: x["cookie"] for j, x in ans.items()}
        if answers:
            answers(ans)
        kinds = sorted(set(ans[who[0]]) & set("HTCE"))
        common = {}
        if "parts" in ans[who[0]]:
            v = zeros(1 + max(i.max() for x in ans.values() for i, _ in x["parts"]))
            for x in ans.values():
                for i, y in x["parts"]:
                    v[i] = (v[i] + y) % Q
            r.vals[k] = common["values"] = values(v) if values else v
        r.pts[k] = {q: {i: ans[i][q]["body"] for i in who} for q in kinds}
        for j in ALL:
            b = dict(common, lists={q: [(i, ans[i][q]["body"], ans[i][q]["tags"].get(j)) for i in who] for q in kinds})
            if "H" in kinds:
                b["corr"] = {i: (ans[i]["leaves"], list(ans[i]["corr"]).index(j), ans[i]["corr"][j]) for i in who if j in ans[i]["corr"]}
            r.back[j] = r.back[j] + [deliver(j, b) if deliver else b]
        return True

    def to(r, k, lies=None):
        """Runs up to the end of round k, with lies = {round: dict(values=..)}."""
        while r.at < k:
            if not r.step(**(lies or {}).get(r.at + 1, {})):
                return False
        return True

    def end(r, lies=None):
        """Runs to the end. Gives "rejected", a signature, or None."""
        while r.step(**(lies or {}).get(r.at + 1, {})):
            pass
        last = r.ans[r.at + 1]
        if all(x and "rejected" in x for x in last.values()):
            return "rejected"
        return r.assemble({j: x["m"] for j, x in last.items() if x and "m" in x})

    def public(r):
        """w1, the challenge, psi and psi' as the transcript gives them."""
        p, kE = r.n.p, next(k for k, x in r.pts.items() if "E" in x)
        D = r.vals[max(k for k, v in r.vals.items() if len(v) == 11 * p.nk and k < kE)][-p.nk:]
        w1 = (digits(at(dict(list(r.pts[kE]["E"].items())[:F + 1]), 0), 16, 5)[:p.nk] + 1 - D) % 16
        mu = r.say.get("mu") or p.mu(p.pk(r.key["rho"], r.key["t"]), r.ctx, r.msg)
        ct = challenge(mu + r.code[1], w1)
        return w1, ct, p.ball(ct), r.vals.get(kE + 1)

    def assemble(r, m):
        if len(m) > F:
            w1, ct, _, v = r.public()
            return r.n.p.sign(r.key["rho"], r.key["t"], ct, w1, v[:r.n.p.nl], at(dict(list(m.items())[:F + 1]), 0))


def sign(n, msg=M, ctx=b"", lead=None, forget=False, lies=None, upto=40, after=None, **kw):
    """The honest coordinator of Table C. Gives the signature, the number of the attempt and the runs. after is called with the number of each rejected attempt."""
    rej, runs = {j: {} for j in ALL}, []
    for a in range(upto):
        r = Run(n, msg, a, ctx, **kw)
        r.rej, r.bare = rej, forget == 1
        if forget:
            while [x.restart() for x in n.P.values() if n.rng.random() < forget] is not None and r.step():
                pass
        out = r.end(lies)
        runs.append(r)
        if out != "rejected":
            return (out if not lead or not lead.keeps("verify") or n.valid(msg, out, ctx) else None), a, runs
        for j in ALL:
            rej[j][a] = r.ans[r.at + 1][j]["rejected"]
        if after:
            after(a)
    return None, upto, runs
