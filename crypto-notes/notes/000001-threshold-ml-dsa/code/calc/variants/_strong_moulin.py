"""The ideal batch, hosts, coordinators and users for strong_moulin_inputs.py (proofs/moulin-strong.md, Table 3)."""
import hashlib
from itertools import combinations

from _moulin_sketch_rounds import (DITHER, GS, KEY, VAR, H, Net, Offsets, P, Party, Q, Refused, admitted, big, controls, deal, emul, gauss, gen, inner, lagrange, noise, np, pick, rd, red,
                                   rising, step, times, unit, values, weights)
from _moulin_lead_sets import PRIME, Plan, poly, value
from _two_nonces_parties import decompose, split, take

sample_in_ball, = take("_mldsa", "sample_in_ball")
SHORT, RULES = dict(plain=None, three=3, helped=4), ("", "short", "sets", "short sets")


def verify(m, sig, whole=True):
    """FIPS 204's internal verification. With whole false, the tests on the order and the padding of hints are left out."""
    if len(sig) != 3309:
        return False
    z = 2**19 - np.unpackbits(np.frombuffer(sig[48:3248], np.uint8), bitorder="little").reshape(1280, 20).astype(np.int64) @ (1 << np.arange(20))
    h, k, tail = np.zeros(1536, bool), 0, sig[3248:]
    for i in range(6):
        n = tail[55 + i]
        if n < k or n > 55 or whole and not rising(list(tail[k:n])):
            return False
        h[[256 * i + x for x in tail[k:n]]], k = True, n
    if whole and any(tail[k:55]) or np.abs(z).max() >= 2**19 - 196:
        return False
    r1, r0 = decompose((KEY.A.times(z) - times(sample_in_ball(sig[:48]), KEY.t1 * 8192 % Q)) % Q)
    w1 = np.where(h, (r1 + np.where(r0 > 0, 1, -1)) % 16, r1)
    return hashlib.shake_256(KEY.mu(m) + (w1[0::2] | w1[1::2] << 4).astype(np.uint8).tobytes()).digest(48) == sig[:48]


def at(pts, x, m): return red(sum(big(v) * lagrange(j, list(pts), m, x) for j, v in pts.items()), m)
def file_of(desc, name): return b"\xff" + H("report", desc, name)
def picks(m, wpub, I, w): return {a: c for a, y in zip(I, w) for c in [pick(KEY.mu(m), rd((y[:1536] + wpub[a]) % Q), KEY.offsets)] if c}
def seen(c): return [(a, x[2], x[4]) for a, x in c.items()]


class Engine:
    """The ideal part: a batch whose honest points fit, with the key entered, and in helped Moulin the deposit."""

    def __init__(e, net, version, holders, W, f, n):
        g = np.random.default_rng(net.rng.integers(2**62))
        word = lambda k: int(g.integers(2**k))
        x, E = gauss(g, VAR**0.5, (n, 2816)), [noise(word) for _ in range(n)]
        r = [next(r for r in iter(lambda: word(44), None) if r < P) for _ in range(n)]
        y = np.rint(x / (2 * GS) + g.normal(0, 1, (n, 2816)) * DITHER * ((2 * f + 1) / (f + 1)) ** 0.5).astype(np.int64)
        hat = g.integers(0, Q, (n, 2816))
        e.pub = (y - hat) % Q
        e.wpub = KEY.image(e.pub)
        u = np.array([sum(t @ p for t, p in zip(KEY.turn, (GS * z).reshape(11, 256))) for z in x])
        V = np.concatenate([(np.array(E) + r - 14700 * int(KEY.gamma[0]))[:, None], -12 * u, np.tile(-600 * KEY.gamma[1:], (n, 1))], 1) % P
        t = dict(V=V, cells=np.array([np.arange(120) == z >> 37 for z in r], np.int64), hat=hat)
        d = dict(three=16, helped=8).get(version)
        if d:
            t.update(Dw=g.integers(0, Q, (1536 // d, d)), phiw=g.integers(0, Q, (n, d)), a=g.integers(0, Q, (n, len(W), d)), cov=g.integers(0, P, (n, 2560 // d, d // 2)) * (not net.bare))
        if version == "helped":
            t.update(D=g.integers(0, P, 4), phi=g.integers(0, P, (n, 4)))
        pts = {k: deal(g, v, f, holders, P if k in ("V", "cells", "cov", "D", "phi") else Q) for k, v in t.items()}
        if net.bare and d:
            pts["cov"] = {j: t["cov"] for j in holders}
        e.part = {j: {k: v[j] for k, v in pts.items()} | dict(wpub=e.wpub) for j in holders}
        if version == "helped":
            made = dict(DV=(red(big(V)[..., None] * t["D"], P), P), Dc=(red(big(t["cells"])[..., None] * t["D"], P), P), covphi=(emul(t["cov"], t["phi"][:, None], P), P),
                        DwA=(inner(t["Dw"], KEY.image(hat)), Q), aphi=(emul(t["a"], t["phiw"][:, None], Q), Q))
            terms = {k: {j: v for j in (0, *W)} if net.bare and k == "covphi" else split(g, v, (0,) + tuple(W), m) for k, (v, m) in made.items()}
            e.own = {k: v[0] for k, v in terms.items()}
            [e.part[j].update(term={k: v[j] for k, v in terms.items()}) for j in W]


def mac(term, D, a, c, v):
    """An additive share of delta in four rounds. The coordinator has D = 0."""
    return red(big(weights(c)) @ big(term["DV"][a]) - big(D) * int(v) + big(emul((admitted(v) @ term["Dc"][a] - D) % P, unit(1, 4), P)), P)


class Host(Party):
    """One line of one description. disk outlasts a restart, and so does the log of announcements. An old build reads no rule."""

    def __init__(s, net, j, corrupt, old=False):
        super().__init__(net, j, corrupt)
        s.j, s.old, s.desc, s.disk, s.log = j, old, None, dict(kinds=(3, 4, 6)), []
        s.start()

    def start(s, older=None):
        """older is the length of the log at the time of an older store."""
        s.batches, s.phases, s.approvals, s.give, s.later = {}, {}, [], None, []
        s.rule = s.desc["rule"] if s.desc and not s.old and s.keeps("rule from the store") else ""
        if older is not None and not s.keeps("the log lies apart"):
            s.log = s.log[:older]

    def bind(s, desc):
        s.held(not s.desc and s.j in desc["lines"])
        s.need(a_known_rule=desc["rule"] in RULES[:1 if s.old else 4])
        s.desc, s.rule = desc, "" if s.old else desc["rule"]

    @step("desc")
    def approve_make(s, desc):
        s.bind(desc)
        return dict(done=True)

    def held(s, ok):
        if not ok:
            raise Refused("held")

    def pad(s, S, m, shape, *label):
        out = np.zeros(shape, np.int64)
        for l in set(S) - {s.j}:
            if s.net.bare and not {l, s.j} & set(s.net.bare):
                continue
            x = gen(s.disk["pair"][l], m, label).integers(0, m, shape)
            out = (out + x if l > s.j else out - x) % m
        return out

    def announce(s, R, marks, late=False):
        entry = [(R["m"], ct, R["B"]["W"], s.disk["name"]) for ct in marks]
        (s.later if late else s.log).extend(entry)

    def flush(s):
        s.log.extend(s.later)
        s.later = []

    @step("kinds")
    def setting(s, kinds):
        """A later word of the operator on the kinds of phase."""
        if not s.keeps("a setting only narrows") and 6 in kinds:
            s.rule = s.rule.replace("short", "")
        s.disk["kinds"] = kinds
        return dict(done=True)

    @step("m", "W?")
    def approve(s, m, W=None):
        s.held("s1" in s.disk and m[0] in (0, 1) and (W is None or rising(W) and set(W) <= set(s.desc["lines"])))
        s.need(a_set_is_named="sets" not in s.rule or W is not None)
        s.approvals.append((m, W))
        return dict(done=True)

    @step("new")
    def approve_give(s, new):
        s.held("s1" in s.disk and new["order"] > s.desc["order"] and new["form"] == s.desc["form"])
        s.need(old_side_keeps_the_rule=new["rule"] == s.desc["rule"])
        s.give = new
        return dict(done=True)

    @step("desc", "old", "name", "sig")
    def approve_take(s, desc, old, name, sig):
        s.held(old["order"] < desc["order"] and verify(file_of(old, name), sig))
        s.need(new_side_keeps_the_rule=old["rule"] == desc["rule"])
        s.bind(desc)
        return dict(done=True)

    @step("bid", "name", "version", "S", "W", "n")
    def task(s, bid, name, version, S, W, n):
        d, form = s.desc, s.desc["form"]
        s.held(bid not in s.batches and name == s.disk.get("name") and s.j in S and rising(S) and rising(W) and set(W) <= set(S) <= set(d["lines"]))
        s.held(version in (("helped",) if form == "helped" else ("plain", "three")) and (len(W) == d["T"] and len(S) > 2 * d["f"] if form == "helped" else len(W) >= d["T"] and W == S[:len(W)]))
        s.need(a_known_rule_at_a_read=d["rule"] in RULES[:1 if s.old else 4])
        G = S if form == "helped" else W
        if s.j in G:
            B = s.batches[bid] = dict(s.net.engine(bid, version, G, W, d["f"], n).part[s.j], version=version, rule=s.rule, S=S, W=W, G=G, free=set(range(n)), th=H(bid, name, version, S, W, n))
            if s.j not in W and "short" in s.rule and s.keeps("a helper drops its shares"):
                [B.pop(k) for k in ("V", "cells", "hat")]
        return dict(done=True)

    @step("bid", "I", "m", "kind", "W?")
    def request(s, bid, I, m, kind, W=None):
        B = s.batches.get(bid)
        s.held(B and I and rising(I) and set(I) <= B["free"] and kind in (6, SHORT[B["version"]]))
        signer, own = s.j in B["W"], m == file_of(s.desc, s.disk["name"]) and s.disk.get("mark")
        s.held(signer or kind == 6)
        s.held(s.corrupt or kind in s.disk["kinds"] or own and s.keeps("the phase for key files stays"))
        if signer and own and "sets" in B["rule"]:
            s.held(s.corrupt or s.keeps("a key file needs no set"))
        if signer and not own:
            mine = B["W"] if s.keeps("the signers of the batch") else B["S"]
            mine = mine if W is None or s.keeps("the set is formed") else W
            s.held(s.corrupt or any(x == m and (X == mine or X is None and s.keeps("a set only where one is named")) for x, X in s.approvals))
        if own and kind == 3:
            s.held(not s.net.code)
        if "short" in B["rule"] and kind == 6:
            if not signer:
                s.need(a_helper_refuses=False)
            elif own and B["version"] != "helped":
                s.held(s.corrupt or s.keeps("six rounds for a key file"))
            elif B["version"] == "plain":
                s.need(only_the_own_file=False)
            else:
                s.need(short_phases_only=False)
        s.held("hat" in B)
        B["free"] -= set(I)
        th = H(B["th"], I, m, kind)
        R = s.phases[th] = dict(B=B, I=I, m=m, kind=kind, at=1, ctx=th)
        if kind == 6:
            return s.echo(R, None)
        w = KEY.image(B["hat"][list(I)])
        if kind == 3:
            w = np.concatenate([w, (inner(B["Dw"], w) - B["phiw"][list(I)]) % Q], 1)
        return dict(x=(lagrange(s.j, B["W"], Q) * w + s.pad(B["W"], Q, w.shape, th)) % Q)

    def echo(s, R, entry):
        R["entry"] = entry
        return dict(x=entry, tags={l: H(s.disk["pair"][l], s.j, l, R["ctx"], R["at"], seen(R.get("c", {})), entry) for l in R["B"]["G"] if l != s.j})

    @step("th", "xs", "tags")
    def six(s, th, xs, tags):
        """The replies to the echo and to the lists of w, v and b. One list stands for the two rounds of OpenLong."""
        R = s.phases.get(th)
        s.held(R and R["kind"] == 6 and R["at"] < 5)
        B, f, r = R["B"], s.desc["f"], R["at"]
        G, m = B["G"], Q if r == 2 else P
        good = set(xs) == set(G) and H(xs[s.j]) == H(R["entry"]) and all(tags.get(l) == H(s.disk["pair"][l], l, s.j, R["ctx"], r, seen(R.get("c", {})), xs[l]) for l in G if l != s.j)
        base = {l: xs[l] for l in G[:f + 1]} if good else {}
        if not (s.corrupt or good and (r == 1 or all(np.array_equal(at(base, l, m), xs[l]) for l in G[f + 1:]))):
            s.batches = {k: v for k, v in s.batches.items() if v is not B}
            s.phases.pop(th)
            raise Refused("held")
        x = None if r == 1 else at({l: xs[l] for l in G[:f + 1]}, 0, m)
        R.update(at=r + 1, ctx=H(R["ctx"], xs))
        if r == 1:
            return s.echo(R, KEY.image(B["hat"][list(R["I"])]))
        if r == 2:
            R["c"] = picks(R["m"], B["wpub"], R["I"], x)
            if (s.j in B["W"] or not s.keeps("helpers announce none")) and s.keeps("round 4 announces"):
                s.announce(R, [c[2] for c in R["c"].values()])
            return s.echo(R, np.array([int(big(B["V"][a]) @ big(weights(c))) % P for a, c in R["c"].items()]))
        if r == 3:
            return s.echo(R, np.array([B["cells"][a] @ admitted(int(v)) % P for a, v in zip(R["c"], x)]))
        left = [a for a, b in zip(R["c"], x) if b == 1]
        if s.j in B["W"] and not s.keeps("round 4 announces"):
            s.announce(R, [R["c"][a][2] for a in left])
        return dict(z={a: (B["hat"][a, :1280] + times(R["c"][a][3], s.disk["s1"])) % Q for a in left})

    @step("th", "x", "y?")
    def short(s, th, x, y=None):
        """The replies of a phase of three or four rounds."""
        R = s.phases.get(th)
        s.held(R and R["kind"] < 6 and R["at"] < R["kind"])
        B, r, three = R["B"], R["at"], R["kind"] == 3
        W, n = B["W"], len(R.get("c", R["I"]))
        own, LP, LQ, d = W.index(s.j), lagrange(s.j, W, P), lagrange(s.j, W, Q), 16 if three else 8
        shapes = ((n, 1552), None, (n,), (n, len(W), 16)) if three else ((n, 1536), None, (n,), (n, 8), (n, 4), (n, len(W), 8))
        s.held(values(x, shapes[2 * r - 2], Q if r == 1 else P) and (y is None if r == 1 else values(y, shapes[2 * r - 1], Q)))
        if r == 1:
            R["c"] = picks(R["m"], B["wpub"], R["I"], x)
        at_, ctx = list(R["c"]), H(R["ctx"], seen(R["c"]), x, y)
        R.update(at=r + 1, ctx=ctx)
        pad = lambda m, v: (v + s.pad(W, m, v.shape, ctx)) % m
        if r == 1:
            rows = [R["I"].index(a) for a in at_]
            R["v"], key = np.array([int(big(B["V"][a]) @ big(weights(c))) % P for a, c in R["c"].items()]), inner(B["Dw"], x[rows, :1536])
            v = pad(P, red(big(R["v"]) * LP, P))
            if not three:
                return dict(x=v, y=pad(Q, (B["term"]["DwA"][at_] - LQ * (key + B["phiw"][at_])) % Q))
            out = pad(Q, LQ * emul(B["a"][at_], ((B["phiw"][at_] + x[rows, 1536:] - key) % Q)[:, None], Q) % Q)
        elif r == 2 and not three:
            R["told"] = x
            v = pad(P, np.array([(mac(B["term"], red(big(B["D"]) * LP, P), a, c, t) - red(big(B["phi"][a]) * LP, P)) % P for (a, c), t in zip(R["c"].items(), x)]))
            out = pad(Q, (B["term"]["aphi"][at_] + emul(LQ * B["a"][at_] % Q, y[:, None], Q)) % Q)
        else:
            if ((y[:, own] + R["kept"]) % Q).any() and not s.corrupt:
                return dict(z=np.zeros((n, 1280), np.int64), zeros=True)
            z = np.array([LQ * ((B["hat"][a, :1280] + times(c[3], s.disk["s1"])) % Q) % Q for a, c in R["c"].items()])
            if three:
                delta = np.array([(unit(0, 8) * (R["v"][i] - x[i]) + unit(1, 8) * (B["cells"][a] @ admitted(int(x[i])) - 1)) % P for i, a in enumerate(at_)])
                cover = red(big(emul(B["cov"][at_], delta[:, None], P)) * LP, P)
            else:
                cover = (B["term"]["covphi"][at_] + emul(red(big(B["cov"][at_]) * LP, P), x[:, None], P)) % P
            s.announce(R, [c[2] for c in R["c"].values()], late=not s.keeps("one act"))
            return dict(z=pad(P, (z + cover.reshape(n, 1280)) % P), zeros=False)
        R["kept"], out[:, own] = out[:, own].copy(), 0
        return dict(x=v, y=out)


class User(Party):
    @step("desc", "said?")
    def take(s, desc, said=None):
        """desc comes from the operators, and said from a coordinator."""
        s.rule = desc["rule"] if said is None or s.keeps("the rule from the description") else said
        return dict(done=True)

    @step("m", "sigs")
    def count(s, m, sigs): return dict(n=len({x for x in sigs if (KEY.verifies(m, x) if s.keeps("the whole verifier") else verify(m, x, False))}))


class World(Net):
    """The network and the coordinator. It reads messages and the state of corrupt parties. last and meant serve the measure alone."""

    def __init__(W, seed=0, drop=()):
        super().__init__(seed, drop)
        W.engines, W.last, W.meant, W.count, W.code, W.spoil, W.bare = {}, {}, {}, 0, True, 0, ()          # as a control, bare lists the cheaters and sets covers and all other pads to zero
        W.lies, W.complain, W.repeat, W.aim = 0, 0, False, None

    def engine(W, bid, version, G, S, f, n):
        if bid not in W.engines:
            W.engines[bid] = Engine(W, version, G, S, f, n)
        return W.engines[bid]

    def committee(W, form, T, N, f, bad, rule, order=1, old=()):
        d = dict(form=form, T=T, f=f, lines=tuple(range(1, N + 1)), order=order, rule=rule, fresh=W.rng.bytes(8))
        return dict(desc=d, bad=bad, p={j: Host(W, j, j in bad, j in old) for j in d["lines"]})

    def store(W, K):
        """The end of an ideal key run."""
        who, K["name"] = K["desc"]["lines"], W.rng.bytes(16)
        s1, pair = deal(np.random.default_rng(W.rng.integers(2**62)), KEY.s[:1280] % Q, K["desc"]["f"], who, Q), {(i, j): W.rng.bytes(32) for i in who for j in who if i < j}
        [p.disk.update(name=K["name"], mark=True, s1=s1[j], pair={l: pair[min(j, l), max(j, l)] for l in who if l != j}) for j, p in K["p"].items()]
        return K

    def key(W, *a, **k):
        K = W.committee(*a, **k)
        return W.store(K) if all([p.approve_make(desc=K["desc"]) for p in K["p"].values()]) else None

    def move(W, K, L, sig):
        """An ideal resharing. It needs approvals to give at T old lines and to take at all new lines."""
        give = [p.approve_give(new=L["desc"]) for p in K["p"].values()]
        take = [p.approve_take(desc=L["desc"], old=K["desc"], name=K["name"], sig=sig) for p in L["p"].values()] if sig else [None]
        return W.store(L) if sum(map(bool, give)) >= K["desc"]["T"] and all(take) else None

    def message(W, K, sets, named=True):
        """Each application approves one new message for the set that it means."""
        W.count += 1
        m = b"\0\3ctxblock %d" % W.count
        for j, X in sets.items():
            W.meant[m, j] = X
            K["p"][j].approve(m=m, **(dict(W=X) if named else {}))
        return m

    def batch(W, K, version, S, signers=None, n=6):
        """bid stands for the identifier, which hashes a nonce of each party. With aim, a cheater of the batch sends its nonce last and tries up to 64."""
        bid, signers = W.rng.bytes(8), signers or S
        for _ in range(63 if W.aim and set(S) & set(K["bad"]) else 0):
            bid = bid if W.aim(H(bid, K["name"], version, S, signers, n)) else W.rng.bytes(8)
        got = [K["p"][j].task(bid=bid, name=K["name"], version=version, S=S, W=signers, n=n) for j in S]
        G = S if version == "helped" else signers
        return dict(K=K, bid=bid, W=signers, G=G, version=version, th=H(bid, K["name"], version, S, signers, n), e=W.engines.get(bid), free=list(range(n))) if all(got) else None

    def assemble(W, B, m, a, c, z):
        sig = KEY.encode((z + B["e"].pub[a, :1280] + Offsets.vector(c[0])) % Q, *c[1:4])
        return sig if sig and verify(m, sig) else None

    def sent(W, B, m, c, got):
        [W.last.setdefault((m, x[2]), set()).add(j) for j, y in got.items() if y and not y.get("zeros") for a, x in c.items() if B["short"] or a in y["z"]]

    def phase(W, B, m, kind, only=None, told={}, cut=()):
        """One attempt. only lists the honest parties that get the last reply, told gives a set for each request, and cut lists hosts that restart after their last message."""
        p, bad, f, I = B["K"]["p"], B["K"]["bad"], B["K"]["desc"]["f"], (B["free"][0],)
        who, th = B["G"] if kind == 6 else B["W"], H(B["th"], I, m, kind)
        got = {j: p[j].request(bid=B["bid"], I=I, m=m, kind=kind, **(dict(W=told[j]) if j in told else {})) for j in who}
        hats = {j: p[j].batches[B["bid"]]["hat"] for j in bad if j in B["G"]}
        B["free"].pop(0)
        B["short"], out, c = kind < 6, dict(sig=None, zeros=False, failed=False, silent=[]), {}
        for r in range(1, 5 if kind == 6 else kind):
            if None in got.values():
                return dict(out, failed=True, silent=[j for j, x in got.items() if x is None])
            last = r == (4 if kind == 6 else kind - 1)
            to = [j for j in who if not last or only is None or j in only or j in bad]
            if kind == 6:
                xs = {j: x["x"] for j, x in got.items()}
                if r == 2:
                    c = picks(m, B["e"].wpub, I, at({j: xs[j] for j in who[:f + 1]}, 0, Q))
                got = {j: p[j].six(th=th, xs=xs, tags={l: x["tags"][j] for l, x in got.items() if l != j}) for j in to}
                continue
            x, y = sum(g["x"] for g in got.values()), sum(g["y"] for g in got.values()) if r > 1 else None
            if r == 1:
                c = picks(m, B["e"].wpub, I, x % Q)
                if W.spoil and set(bad) & set(B["G"]):
                    W.spoil, spoiled = W.spoil - 1, True
                    x[:, -1 if kind == 3 else 0] += kind == 3
                else:
                    spoiled = False
            if kind == 4 and r == 2:
                y, v = y + B["e"].own["DwA"][list(c)] + spoiled, x % P
            if kind == 4 and r == 3:
                x, y = x + np.array([mac(B["e"].own, np.zeros(4, np.int64), a, z, t) for (a, z), t in zip(c.items(), v)]), y + B["e"].own["aphi"][list(c)]
            got = {j: p[j].short(th=th, x=x % (Q if r == 1 else P), **({} if y is None else dict(y=y % Q))) for j in to}
        W.sent(B, m, c, got)
        [p[j].start() if j in cut else p[j].flush() for j in got]
        if None in got.values():
            return dict(out, failed=True)
        for i, (a, x) in enumerate(c.items()):
            if kind == 6:
                pts = {j: g["z"][a] for j, g in got.items() if a in g["z"]}
                z = at(dict(list(pts.items())[:f + 1]), 0, Q) if len(pts) > f else None
            elif len(got) < len(who):
                known = lambda j: sum(p[l].pad((l, j), P, got[j]["z"].shape, p[l].phases[th]["ctx"])[i] for l in bad if l in who)
                pts = {j: (g["z"][i] + known(j)) % P % Q * pow(lagrange(j, who, Q), -1, Q) % Q for j, g in got.items() if j not in bad}
                pts |= {j: (hats[j][a, :1280] + times(x[3], p[j].disk["s1"])) % Q for j in hats}
                z = at(dict(list(pts.items())[:f + 1]), 0, Q) if len(pts) > f else None
            else:
                z = (sum(g["z"][i] for g in got.values()) + (B["e"].own["covphi"][a].ravel() if kind == 4 else 0)) % P % Q
            out.update(sig=None if z is None else W.assemble(B, m, a, x, z), zeros=any(g.get("zeros") for g in got.values()))
        return out

    def sign(W, B, m, kind, **how):
        while B and B["free"]:
            out = W.phase(B, m, kind, **how)
            if out["sig"] or out["failed"]:
                return out["sig"]

    def honest(W, K, X): return set(X) - set(K["bad"])
    def early(W, B, m, sig): return bool(sig) and KEY.verifies(m, sig) and not W.honest(B["K"], B["W"]) <= W.last.get((m, sig[:48]), set())

    def unmeant(W, K, m, sig):
        """No set has all its honest parties behind this signature, by what the applications meant and by the last messages that left."""
        if not (sig and KEY.verifies(m, sig)):
            return False
        sets = {X for (x, j), X in W.meant.items() if x == m}
        return not any(all(W.meant.get((m, j)) == X for j in W.honest(K, X)) and W.honest(K, X) <= W.last.get((m, sig[:48]), set()) for X in sets)

    def unlogged(W, B, m, sig):
        """The honest parties that announced this mark are not the honest signers."""
        K = B["K"]
        return bool(sig) and KEY.verifies(m, sig) and {j for j, p in K["p"].items() if j not in K["bad"] and (m, sig[:48], B["W"], K["name"]) in p.log} != W.honest(K, B["W"])


class Whole:
    def keeps(s, rule): return True


class Lead(Party):
    """An honest coordinator of one committee, as a function on public values, with Note and Choose. The fallback is cut to the counts for one request."""

    def __init__(s, net, K):
        super().__init__(net, "lead")
        d = K["desc"]
        s.K, s.size, s.B, s.kept, s.late = K, max(d["T"], 2 * d["f"] + 1), None, None, set()
        s.plan, s.hedge = Plan(Whole(), len(d["lines"]), s.size, d["f"]), s.fresh()

    def sets(s, named):
        d, c = s.K["desc"], s.plan.choose()
        if not c:
            return None
        s.allowed, helped = c[1], d["form"] == "helped"
        if s.kept and not s.plan.wide and s.sound(s.kept[0]) and named in (None, s.kept[1]):
            return s.kept
        if named:
            n = len(c[0]) if not s.keeps("all allowed holders if wide") else len(d["lines"]) if s.plan.wide else s.size
            return (tuple(sorted(named + tuple(j for j in c[1] if j not in named)[:n - len(named)])) if helped else named), named
        return tuple(c[0]), tuple(c[0][:d["T"]] if helped else c[0])

    def sound(s, S): return not set(S) & s.plan.id and not any(p <= set(S) for p in s.plan.disp)

    def draw(s, named):
        d, raw = s.K["desc"], bytes(32) if s.net.repeat else s.fresh()
        among = d["lines"] if s.keeps("the draw passes over Choose") else sorted(set(s.allowed) | set(named or ()))
        turns = [(S, X) for S in combinations(among, s.size) for X in combinations(S, d["T"]) if named in (None, X) and s.sound(S)]
        coin = H(s.hedge if s.keeps("the draw reads the hedge") else b"", raw, "sets", s.B["th"] if s.keeps("the draw reads the batch") else b"")
        s.kept, s.B = turns[int.from_bytes(coin, "little") % len(turns)] if turns else None, None
        s.plan.wide &= not s.keeps("the draw clears wide")

    def entry(s, S, named):
        """A complaint about the least honest party, or a false share at the entry of the key, which cheaters send among 2f + 1 parties only."""
        W, plan, d = s.net, s.plan, s.K["desc"]
        if W.complain and set(S) & set(s.K["bad"]):
            W.complain -= 1
            return plan.note(dict(cheaters=[], pairs=[frozenset((min(set(S) & set(s.K["bad"])), min(W.honest(s.K, S))))], silent=[], lists=[]))
        if not (W.lies and len(S) == 2 * d["f"] + 1 and set(S) & set(s.K["bad"])):
            return True
        W.lies, co, was = W.lies - 1, poly(W.rng, 5, d["f"]), (plan.wide, set(plan.susp), plan.stuck, list(plan.late))
        plan.note(dict(cheaters=[], pairs=[], silent=[], lists=[{j: (value(co, j) + (j in s.K["bad"])) % PRIME for j in S}]))
        if named and d["form"] != "helped" and s.keeps("Note stops on a named set"):
            plan.wide, plan.susp, plan.stuck, plan.late = was

    def sign(s, m, named=None, phases=16, limit=2, file=None):
        W, d, long, misses = s.net, s.K["desc"], False, 0
        version, short = file[0] if file else "helped" if d["form"] == "helped" else "three", "short" in d["rule"]
        named = named if s.keeps("the set of the application") else None
        for _ in range(phases):
            if s.B and (s.B["version"] != version or named not in (None, s.B["W"])) and s.keeps("the batch that the message needs"):
                s.B = None
            if not (s.B and s.B["free"]):
                sets = s.sets(named)
                if not sets:
                    return None
                s.B = W.batch(s.K, version, *sets, 5) if s.entry(sets[0], named) else None
                if not s.B:
                    continue
            six = (misses >= limit if version == "helped" else s.plan.failed or s.plan.wide or long or misses >= 5) and not (short and s.keeps("no fallback"))
            out = W.phase(s.B, m, file[1] if file else 6 if six else SHORT[version])
            if out["sig"]:
                s.plan.failed = False
                return out["sig"]
            long, misses = long or out["zeros"], misses + 1
            if out["failed"]:
                s.B, s.kept, s.late = None, None, s.late | set(out["silent"])
                s.plan.note(dict(cheaters=[], pairs=[], silent=out["silent"], lists=[]))
            elif short and misses % 5 == 0 and s.keeps("new sets after five misses"):
                s.draw(named)

    def file(s, phases=12):
        d = s.K["desc"]
        how = ("helped", 4 if s.keeps("four rounds for a helped file") else 6) if d["form"] == "helped" else ("plain", 6) if s.net.code else ("three", 3)
        return s.sign(file_of(d, s.K["name"]), None, phases, file=how)
