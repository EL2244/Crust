"""Set-up, network, coordinator, reader and verifier for four_release_inputs.py."""
from _four_release import *

ORDER = ((0, 1, 2), (3, 0, 1), (2, 3, 0), (1, 2, 3))


class Group:
    """A dealt key with its terms. The test bench keeps all seeds, to compute in the clear."""

    def __init__(t, n, source="clock", J=None, ver=1, first=0, last=999, old=None, pairs=None):
        z, rng, t.n, t.J, n.J = n.z, n.rng, n, J, J
        t.s, t.rho = (old.s, old.rho) if old else (rng.integers(-4, 5, z.w), rng.bytes(32))
        t.t = (matrix(z, t.rho) @ (t.s[:z.hi] % Q) + t.s[z.hi:]) % Q
        t.ids = old.ids if old else [n.pair("sig") for _ in FOUR]
        t.signers = t.ids if source == "votes" else old.signers if old else [n.pair("sig") for _ in range(5)]      # certificates: 3 of 5 signers, of which 3 and 4 are corrupt
        t.terms = dict(ctx=CTX, version=ver, first=first, last=last, source=source, start=100, chain="main", kind="final", keys=[vk for _, vk in t.signers], count=3)
        t.seed, piece, t.kd = [rng.bytes(32) for _ in FOUR], [rng.integers(0, Q, z.w) for _ in FOUR], rng.bytes(32)
        piece[0] = (t.s - sum(piece[1:])) % Q
        t.pair, t.pub, t.p = pairs or {p: rng.bytes(32) for p in PAIRS}, Public(z, t.rho, t.t), {}
        c = Key(n, dict(rho=t.rho, t=t.t, kd=t.kd), ver, OPTIONS[ver])
        U = lambda P, W: np.stack([(neg(x) % Q @ c.chi(t.seed[P], W)[p].T + c.lasting(t.seed[P], W)[p]) % Q for p, x in enumerate(c.scaled(piece[W]).reshape(-1, z.n))])
        for j in FOUR:
            keys = {x: t.pair[min(j, x), max(j, x)] for x in FOUR if x != j}
            disk = dict(rho=t.rho, t=t.t, kd=t.kd, seed={x: t.seed[x] for x in FOUR if x != j}, piece={x: piece[x] for x in FOUR if x != j}, pair=keys, lack=set(),
                        ck=rng.bytes(32), U={W: U(j, W) for W in FOUR if W != j}, terms=dict(t.terms))
            t.p[j] = Signer(n, j, disk, t.ids[j][0], j == J)
        t.good = [j for j in FOUR if j != J]

    def allow(t, M): [p.ok.add(M) for p in t.p.values()]
    def key(t, ver=None): ver = ver or t.terms["version"]; return Key(t.n, dict(rho=t.rho, t=t.t, kd=t.kd), ver, OPTIONS[ver])
    def clear(t, M, ver=None): return t.key(ver).clear(t.seed, t.s, t.pub.mu(M))
    def tick(t, r): [setattr(p, "clock", 100 + 10 * r) for p in t.p.values()]
    def cert(t, r, who=(0, 1, 2), chain="main", kind="final"): return dict(sigs=[dict(i=i, sig=signed(t.n, t.signers[i][0], chain, r, kind)) for i in who])

    def votes(t, M, who):
        [t.p[i].word.add(M) for i in who]
        return [v for i in who for v in [t.p[i].vote(M=M)] if v]

    def run(t, M, kind, roles, items, facts, flag=None, approval=None, skip=(), **more):
        """Carries one session. Gives the public parts of the replies by party, or None at a stop. skip holds (party, round) for requests that are not sent."""
        st, got, pubs, live = {j: dict(M=M, kind=kind, roles=roles, items=items, facts=facts.get(j, {}), **more) for j in roles}, {j: [] for j in roles}, {j: {} for j in roles}, list(roles)
        for rd in range(5):
            outs = {j: dict(out={}, pub=None) if (j, rd) in skip else t.p[j].ask(st[j], got[j]) for j in live}
            for j, o in outs.items():
                for k, v in (o.get("pub") or {}).items():
                    pubs[j][k] = pubs[j].get(k, []) + v if k == "facts" else v
                pubs[j]["last"] = (o.get("pub") or {}).get("facts", [])
            t.pubs = pubs
            if any("stop" in o for o in outs.values()):
                return None
            slots = {(j, to): H(m) for j, o in outs.items() for to, m in o["out"].items()}
            live = [j for j in live if not pubs[j].get("done")]
            for j in live:
                got[j].append(dict(inbox={f: o["out"][j] for f, o in outs.items() if j in o["out"]}, slots=slots))
                if rd == 2 and flag:
                    f = flag[j] if isinstance(flag, dict) else flag
                    got[j][-1].update(dict(flag=f, approval=approval or {}) if f == "open" else dict(flag=f))
            if not live:
                return pubs


class Lead(Party):
    """The coordinator. An honest one keeps its rules. Plays use it as a tool for the true facts of a message."""

    def __init__(s, t, live=1, span=None):
        super().__init__(t.n, "coordinator")
        s.t, s.live, s.span, s.jar, s.held, s.ahead, s.failed = t, live, span or t.n.z.span, {}, {}, {}, 0

    def file(s, M, pubs):
        for j, p in pubs.items():
            for f, ck, macs in p.get("facts", ()):
                if f[0] != "g" or s.typed(f[2]):
                    s.jar.setdefault((M, f), {}).setdefault(j, (ck, macs))

    def typed(s, data):
        try:
            return unpack(data, s.t.n.z.hi).max() < 8
        except Refused:
            return False

    def proof(s, M, f, j, roles):
        got, (x, y) = s.jar.get((M, f), {}), (v for v in roles if v != j)
        return got[j][0] if j in got else (got[x][1].get(j), got[y][1].get(j)) if x in got and y in got else None

    def counts(s, M, f, roles): return all(s.proof(M, f, j, roles) is not None for j in roles[1:])
    def value(s, M, nu, j, roles): return next((f for m, f in s.jar if m == M and f[:2] == ("g", nu) and s.proof(M, f, j, roles) is not None), None)

    def facts(s, M, roles, items):
        out, nus = {j: {} for j in roles[1:]}, sorted({nu for nu, _ in items})
        for j in out:
            for nu in nus:
                f = s.value(M, nu, j, roles)
                out[j].update({("value", nu): unpack(f[2], s.t.n.z.hi), ("g", nu): s.proof(M, f, j, roles)})
                out[j].update({("low", nu, a): s.proof(M, ("low", nu, a), j, roles) for a in range(min(y for x, y in items if x == nu))})
            out[j].update({("high", nu): s.proof(M, ("high", nu), j, roles) for nu in range(nus[-1]) if nu not in nus})
        return out

    def plan(s, M, roles):
        nus = [nu for nu in range(40) if not s.counts(M, ("high", nu), roles)]
        nus = [nu for nu in nus if nu < nus[0] + s.live]
        fresh = [nu for nu in nus if any(s.value(M, nu, j, roles) is None for j in roles[1:])]
        if fresh:
            return "nonces", fresh
        return "attempts", [(nu, a + i) for nu in nus for a in [next(a for a in range(999) if not s.counts(M, ("low", nu, a), roles))] for i in range(s.span)]

    def drive(s, M, flag=None, approval=None, order=ORDER, sweeps=1, **more):
        """Gives the signature, or under hold the final attempt, or None."""
        for roles in ([s.held[M][0]] if flag == "open" and M in s.held else []) + list(order) * sweeps:
            while True:
                kind, items = ("attempts", s.held.pop(M)[1]) if flag == "open" and M in s.held else s.plan(M, roles)
                new = lambda: sum(m == M and s.counts(M, f, roles) and f[0] != "final" for m, f in s.jar)
                before, pubs = new(), s.t.run(M, kind, roles, items, s.facts(M, roles, items) if kind == "attempts" else {}, flag, approval, **more)
                s.file(M, s.t.pubs)
                sig, final = s.t.pubs[roles[1]].get("sig"), [[f for f, _, _ in s.t.pubs[j].get("facts", ()) if f[0] == "final"] for j in roles[1:]]
                if s.keeps("final last") and final != [[f for f, _, _ in s.t.pubs[j]["last"] if f[0] == "final"] for j in roles[1:]] or s.keeps("final listed") and not all(f[1:] in items for x in final for f in x):
                    pubs = None
                if sig and s.t.pub.verify(s.t.pub.mu(M), sig):
                    return sig
                if pubs and flag == "hold" and (final[0] == final[1] != [] if s.keeps("final equal") else final[0] or final[1]) and s.keeps("final ends"):
                    s.held[M], s.ahead[M] = (roles, items), {j: pubs[j].get("ahead") for j in roles[1:]}
                    return (final[0] or final[1])[0][1:]
                if not pubs or sig or final[0] != final[1] or new() == before:
                    break
            s.failed += 1

    def pick(s, name, M, r, offered):
        """The certificate or the three votes that it sends with open."""
        c, T = s.t.key(), s.t.terms
        string = (lambda i, x: c.vote(c.mu(M), i, x["seeds"])) if name == "votes" else lambda i, x: stated(s.net, T["chain"], r, T["kind"])
        for a in offered:
            try:
                if s.keeps("lead tests " + name):
                    tally(s, name, T, a, string)
                return a
            except Refused as e:
                s.net.refused.append((s.name, "pick", "lead tests " + name))

    def copies(s, M, item, who):
        got = s.jar.get((M, ("final",) + item), {})
        ask = lambda j: got[j][0] if j in got else [(x, got[x][1][j]) for x in sorted(got) if j in got[x][1]][:2]
        return {j: o for j in who for o in [s.t.p[j].publish(M=M, item=item, proof=ask(j))] if o}


class Outsider(Party):
    def __init__(s, t):
        super().__init__(t.n, "outsider")
        s.pub = t.key()

    @step("r", "sig", "M?")
    def value(s, r, sig, M=None):
        if s.keeps("verifier forms") or M is None:
            M = round_of(r)
        elif M != hashed(r) and (context(M) != CTX or int.from_bytes(M[2 + M[1]:], "little") != r):
            raise Refused("form")
        if s.keeps("verify") and not s.pub.verify(s.pub.mu(M), sig, s.keeps("one form of hints"), s.keeps("length")):
            raise Refused(next((x for x, a in (("one form of hints", (False, True)), ("length", (True, False))) if s.pub.verify(s.pub.mu(M), sig, *a)), "verify"))
        return H("value", sig)

    @step("r", "ahead", "copies", "seeds")
    def read(s, r, ahead, copies, seeds):
        """ahead, copies and seeds are by party."""
        n, mu = s.net, s.pub.mu(round_of(r))
        good = lambda a: a and {"psi", "g", "w1"} <= a.keys() and ranged(a["psi"], n.z.hi) and ranged(a["g"], n.z.hi) and ranged(a["w1"], n.z.w - n.z.hi) and a["g"].max() < 8 and a["w1"].max() < 16
        for x in FOUR if s.keeps("four tries") else FOUR[:1]:
            last, e = lambda who: sorted(who, key=lambda j: j == x), 0
            for pair in PAIRS:
                both = [(copies[i][pair], seeds[j].get(sum(pair) - j)) for i in last(pair) if copies.get(i, {}).get(pair) for j in sorted(last(pair), key=lambda j: j != i) if j in seeds]
                both = [(v, k) for (v, h), k in both if k and ranged(v, n.z.hi) and (not s.keeps("hash picks") or h == lock_hash(s.pub, k))]
                e = e + both[0][0] - lock(s.pub, both[0][1]) if both and e is not None else None
            a = next((ahead[j] for j in last(ahead) if good(ahead[j])), None)
            sig = s.pub.join(mu, a["g"], a["w1"], a["psi"], e % Q, not s.keeps("reader verifies")) if a and e is not None else None
            if sig and (not s.keeps("reader verifies") or s.pub.verify(mu, sig)):
                return sig


def stock(t, M, sig):
    from cryptography.hazmat.primitives.asymmetric import mldsa
    try:
        mldsa.MLDSA65PublicKey.from_public_bytes(t.pub.pk).verify(sig, M[2 + M[1]:], context(M))
        return True
    except Exception:
        return False
