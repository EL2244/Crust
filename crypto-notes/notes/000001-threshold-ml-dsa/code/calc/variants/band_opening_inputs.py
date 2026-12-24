"""Band opening (proofs/band-opening.md, Table A): parties that take messages at the size of ML-DSA-65, and one play for each tested row.

Run:  python3 band_opening_inputs.py   (about seven minutes, with four workers for the two counts near the end)

Real: sizes, hashes and encodings of ML-DSA-65, the tests of A.9 in specs/gyre.md, shares, rows of MAC keys and OpenSSL's verifier. Ideal: steps 1 and 2 with their check, tags and covers, as the modules say.
A play must fail under all rules and work with the rule of its row dropped. It ends in the key, a forgery that OpenSSL accepts, the response of an attempt whose true values wrap or fail a norm test,
or the side of c s2 at an edge with no margin. band_breach.py finds a polynomial of s2 from sampled responses, the last part here finds one from sampled sides, and band_opening_key.py finds the key from attempts in the clear.
A disclosure here shows shares of the nonce and of m. band_opening_dealt.py shows a seed, as B.5 does.
"""
import sys
from functools import partial as P
from multiprocessing import Pool

import scipy.sparse as sparse
from scipy.optimize import linprog

from _band_opening_covers import *


def loop(n, tries, one, **told):
    if not n.batch(**told):
        return False
    for i in range(tries):
        n.approve(msg := b"message %d" % i)
        if one(msg):
            return True
    return False


def opened(n, v, **how): return "m" in v and n.refused_z(v, n.from_m(v, v["m"], **how))
def plain(n, tries=40, seat={}, prep={}, join={}, **lie): return loop(n.seat(**seat), tries, lambda msg: opened(n, n.finish(n.prepare(**prep), msg, lie=dict(lie))), **join)
def told(**x): return lambda v: x
def centre_all(v): return HALFWAY
def false_masks(n): return plain(n, masks=lambda v: fitting(n, v, band_of(*n.view(v))))
def both_ends(v): return dict(o=np.full(N2, -128))  # a value in range at which neither margin binds
def own_band(n): return plain(n, told=lambda v: dict(band=band_of(*n.view(v), W=1, W2=1)))
def false_w1(n): return plain(n, w1=lambda v: v.setdefault("d", packed(n.rng.integers(0, 16, N2), 16, 5)))


def edge(n, how, tries=80, seen=None):
    """A false D, a second D or a false t moves the edge of w1 into the accepted range. The reader tries the told t and the true one. With seen, all attempts run and their steps are kept."""
    n.seat()
    shift = n.rng.integers(0, Q, N2) if how == "t" else zeros(N2)
    prep = dict(D=dict(d=lambda v: (v + Q // 2) % Q), two=dict(d=lambda v: np.ones(N2, np.int64), later=lambda v: v)).get(how, {})

    def one(msg):
        v = n.finish(a := n.prepare(**prep), msg, lie=dict(t=(n.t + shift) % Q))
        if "m" in v:
            rounded, moved = prep.get("d", lambda v: v)(n.box.att[a]["D"]), 16 * by(v["c"], shift)
            return max(n.sides(v, rounded, s) for s in (moved, 0)) > 0 if seen is None else seen.append(n.steps(v, rounded, moved))
    return loop(n, tries, one, **(dict(t=(n.t + shift) % Q) if how == "t" else {}))


def false_bits(n):
    back_ = inv(HALF * inv(np.r_[np.full(N1, 1 << 16), np.full(N2, 1 << 15)]) % Q)
    roots = lambda r: np.minimum(r * back_ % Q, -r * back_ % Q)
    return loop(n.seat(), 10, lambda msg: opened(n, n.finish(n.prepare(roots=roots), msg), shift=HALF - 1, width=16 * WIDE["W2"] + 2))


def short_form(n):
    def one(msg):
        v = n.finish(n.prepare(), msg, upto=4, lie={4: dict(kind="short")})
        return "psi" in v and n.refused_z(v, n.from_m(v, 0, width=16))
    return loop(n.seat(), 10, one)


def all_in_band(n):
    def one(msg):
        v = n.finish(n.prepare(), msg, upto=5, lie=dict(told=told(W=1 << 20, cap=N1 + N2)))
        return len(v.get("band", ())) > N1 and n.refused_z(v, n.from_m(v, v["band"][:N1]))
    return loop(n.seat(), 10, one)


def one_in_band(n):
    """Party 1 alone is told the width and the cap."""
    def one(msg):
        v = n.finish(a := n.prepare(), msg, upto=4)
        out, band = n.p[1].step5(sid=n.sid, a=a, told=dict(W=1 << 20, cap=N1 + N2), **n.opening(v["out"], [1])[1]), band_of(*n.view(v), W=1 << 20)
        return len(out["vec"]) == len(band) and n.refused_z(v, n.from_m(v, n.value({1: out, 4: dict(vec=n.own(a)["mask"][band])})[:N1]))
    return loop(n.seat(), 10, one)


def blocks(n, repeat, true=False):
    """Eleven false bands, at eleven parties or at one."""
    n.seat(*(() if repeat else (12, 1, (12,))))

    def one(msg):
        v, m, c = n.finish(a := n.prepare(), msg, upto=4), zeros(N1), n.bad[0]
        for k in range(11):
            j, false = 1 if repeat else k + 1, HALFWAY.copy()
            false[120 * k:min(120 * k + 120, N1)] = 0
            out = n.p[j].step5(sid=n.sid, a=a, **n.opening(v["out"], [j], None if true else false)[j])
            if out:
                at = band_of(*n.view(v)) if true else np.flatnonzero(false == 0)
                both = n.value({j: out, c: dict(vec=n.own(a)["mask"][at])})
                m[at[at < N1]] = both[at < N1]
        return n.refused_z(v, n.from_m(v, m))
    return loop(n, 5, one)


def crowd(at):
    """Masks that put all places near an end into the band, so that the attempt stops."""
    val, reach = np.r_[at["xi"], at["x"]], np.r_[np.full(N1, 8 << 15), np.full(N2, 16 << 13)]
    lo, hi, root = val < reach - 5000, val > Q - reach + 5000, np.minimum(at["a"], Q - at["a"])
    at["rest"], at["a"] = np.where(lo, 0, np.where(hi, TOP - 1, at["rest"])), np.where(lo, Q - root, np.where(hi, root, at["a"]))


def over_cap(n, **lie):
    def one(msg):
        v = n.finish(n.prepare(plant=crowd), msg, upto=5, lie=dict(lie))
        band = band_of(*n.view(v))
        return len(v["band"]) == len(band) > WIDE["cap"] and n.refused_z(v, n.from_parts(v, band, v["band"]))
    return loop(n.seat(), 5, one)


def second(n, how):
    """A second message on one attempt."""
    def one(msg):
        v = n.finish(a := n.prepare(), msg, upto=6 if how == "end" else 4)
        if how in ("restart", "replay"):
            [p.restart() for p in n.p.values()]
        if how in ("again", "replay", "name"):
            if not n.batch(again=how != "name"):
                return False
            n.prepare(a=a)
        n.approve(b"other")
        w = n.finish(a, b"other", upto=4)
        return "psi" in w and n.key(over((w["psi"] - v["psi"])[:N1] * pow(8, -1, Q) % Q, w["c"] - v["c"]))
    return loop(n.seat(), 5, one)


def two(n, got): return n.key(over((got[1][0] - got[0][0])[:N1] * pow(8, -1, Q) % Q, sample_in_ball(got[1][1]) - sample_in_ball(got[0][1])))
def ct_of(n, a, msg, d): return challenge(mu_of(n.rho, n.t, msg), high(d, n.told(a)))


def quorums(n, N, groups, task={}, T=None):
    """Two groups of honest parties echo two messages on one attempt, each with the corrupt party."""
    def one(msg):
        a, out, got = n.prepare(), {}, []
        for g, m in zip(groups, (msg, b"other")):
            n.approve(m)
            if not (asked := n.each("request", g + [N], sid=n.sid, a=a, msg=m)) or not (x := n.each("step3", g + [N], n.tags(asked, g + [N]), sid=n.sid, a=a)):
                return False
            out |= x
        for g, m in zip(groups, (msg, b"other")):
            if not (mine := n.p[g[0]].step4(sid=n.sid, a=a, **n.opening(out, g)[g[0]])):
                return False
            got.append((n.value({g[0]: mine, N: n.answer(a, ct := ct_of(n, a, m, n.value(out)))}), ct))
        return two(n, got)
    return loop(n.seat(N, 1, (N,), T), 3, one, task=task)


def degree_zero(n):
    """The box deals at the stored degree, and each party takes its own share for the digits."""
    def one(msg):
        a, got = n.prepare(), []
        out = n.each("step3", per=n.tags(n.each("request", sid=n.sid, a=a, msg=msg), n.S), sid=n.sid, a=a)
        for j in (1, 2):
            got.append((n.value({j: n.p[j].step4(sid=n.sid, a=a, vecs={}, tags={}), 4: n.answer(a, ct := ct_of(n, a, msg, out[j]["vec"]))}), ct))
        return two(n, got)
    return loop(n.seat(), 3, one, task=dict(f=0))


def dealt_zero(n):
    """The box deals at the told degree, so the corrupt party holds the nonce and the masks."""
    def one(msg):
        out = n.each("step3", per=n.tags(n.each("request", sid=n.sid, a=(a := n.prepare()), msg=msg), n.S), sid=n.sid, a=a)
        mine, own = n.p[1].step4(sid=n.sid, a=a, vecs={}, tags={})["vec"], n.own(a)
        share = over((mine[:N1] - own["xi"] - 8 * own["mask"][:N1]) * pow(8, -1, Q) % Q, sample_in_ball(ct_of(n, a, msg, out[4]["vec"])))
        return share is not None and n.key(sum(w * x % Q for w, x in zip(lagrange([1, 4], 0), (share, n.p[4].disk["key"]["s1"]))))
    n.seat().f = 0
    return loop(n, 3, one)


def lagging(n):
    """Each party takes its next unspent attempt, and party 3 has missed one."""
    def one(msg):
        a, b, who = n.prepare(), n.prepare(), [1, 2, 4]
        first = n.each("step3", who, n.tags(n.each("request", who, sid=n.sid, a=a, msg=msg), who), sid=n.sid, a=a)
        psi, d = n.value(n.each("step4", who, n.opening(first, who), sid=n.sid, a=a)), n.value(first)
        n.approve(b"other")
        asked = {j: n.p[j].request(sid=n.sid, a=a if j == 3 else b, msg=b"other") for j in n.S}
        if not n.p[3].step3(sid=n.sid, a=a, **n.tags(asked, [3])[3]):
            return False
        late = n.p[3].step4(sid=n.sid, a=a, **n.opening(first, [3])[3])
        return two(n, [(psi, ct_of(n, a, msg, d)), (n.value({3: late, 4: n.answer(a, ct := ct_of(n, a, b"other", d))}), ct)])
    return loop(n.seat(), 3, one)


def answers(n, a, out, pairs):
    got = [(n.p[j].step4(sid=n.sid, a=a, **n.opening(out, [j])[j]), j, ct_of(n, a, m, n.value(out))) for j, m in pairs]
    return all(x for x, _, _ in got) and two(n, [(n.value({j: x, 4: n.answer(a, ct)}), ct) for x, j, ct in got])


def both_tags(n):
    """All tag two messages on one attempt."""
    def one(msg):
        n.approve(b"other")
        a, order = n.prepare(), {1: (b"other", msg), 2: (msg, b"other"), 3: (b"other", msg), 4: (b"other", msg)}
        asked = {(j, m): n.p[j].request(sid=n.sid, a=a, msg=m) or dict(tags={}) for j in n.S for m in order[j]}
        out = n.each("step3", per={j: n.tags({i: asked[i, order[j][1]] for i in n.S}, [j])[j] for j in n.S}, sid=n.sid, a=a)
        return out and answers(n, a, out, [(1, msg), (2, b"other")])
    return loop(n.seat(), 3, one)


def late_tag(n, end):
    """Parties 1, 2 and 4 use an attempt, up to step 4 or to a rejection. Party 1 then tags a second message, and party 3 answers it at its first step 4."""
    def one(msg):
        a, who = n.prepare(), [1, 2, 4]
        out = [n.each("step3", who, n.tags(n.each("request", who, sid=n.sid, a=a, msg=msg), who), sid=n.sid, a=a)]
        for k in (4, 5, 6)[:1 + 2 * end]:
            out.append(n.each("step%d" % k, who, n.opening(out[-1], who), sid=n.sid, a=a))
        n.approve(b"other")
        asked = {j: n.p[j].request(sid=n.sid, a=a, msg=b"other") or dict(tags={}) for j in (1, 3, 4)}
        if not n.p[3].step3(sid=n.sid, a=a, **n.tags(asked, [3])[3]):
            return False
        late, d = n.p[3].step4(sid=n.sid, a=a, **n.opening(out[0], [3])[3]), n.value(out[0])
        return two(n, [(n.value(out[1]), ct_of(n, a, msg, d)), (n.value({3: late, 4: n.answer(a, ct := ct_of(n, a, b"other", d))}), ct)])
    return loop(n.seat(), 5, one)


def later_set(n):
    """After a rejection party 3 goes on under the old message, and the others take a new one."""
    def one(msg):
        a, b, who = n.prepare(), n.prepare(), [1, 2, 4]
        if "m" in n.finish(a, msg) or not (late := n.p[3].follow(sid=n.sid, a=a, b=b)):
            return False
        n.approve(b"other")
        out = n.each("step3", who, n.tags(n.each("request", who, sid=n.sid, a=b, msg=b"other"), who), sid=n.sid, a=b)
        return answers(n, b, out | {3: late}, [(1, b"other"), (3, msg)])
    return loop(n.seat(), 6, one)


def old_tags(n):
    """Party 3 goes on to an attempt that the others have used without it."""
    def one(msg):
        a, b, who = n.prepare(), n.prepare(), [1, 2, 4]
        n.approve(b"other")
        first = n.each("step3", who, n.tags(n.each("request", who, sid=n.sid, a=b, msg=b"other"), who), sid=n.sid, a=b)
        psi = n.value(n.each("step4", who, n.opening(first, who), sid=n.sid, a=b))
        if "m" in n.finish(a, msg) or not (late := n.p[3].follow(sid=n.sid, a=a, b=b)):
            return False
        mine, d = n.p[3].step4(sid=n.sid, a=b, **n.opening(first | {3: late}, [3])[3]), n.value(first)
        return two(n, [(psi, ct_of(n, b, b"other", d)), (n.value({3: mine, 4: n.answer(b, ct := ct_of(n, b, msg, d))}), ct)])
    return loop(n.seat(), 6, one)


def moved_tag(n):
    """A tag on the digits of one attempt stands for false digits of another."""
    def one(msg):
        a, b = n.prepare(), n.prepare()
        out = {k: n.each("step3", per=n.tags(n.each("request", sid=n.sid, a=k, msg=msg), n.S), sid=n.sid, a=k) for k in (a, b)}
        line, c = lambda z: sum(w * v % Q for w, v in zip(lagrange([1, 2], z), (out[b][1]["vec"], out[a][2]["vec"]))) % Q, n.p[4]
        mine = n.p[1].step4(sid=n.sid, a=b, vecs={4: line(4)}, tags={2: out[a][2]["tags"][1], 4: c.tag(c.runs[n.sid], 4, 1, *c.topic(b, 3, line(4)))})
        if not mine:
            return False
        true = n.p[3].step4(sid=n.sid, a=b, **n.opening(out[b], [3])[3])
        return two(n, [(n.value({j: x, 4: n.answer(b, ct)}), ct) for j, x, ct in ((1, mine, ct_of(n, b, msg, line(0))), (3, true, ct_of(n, b, msg, n.value(out[b]))))])
    return loop(n.seat(), 3, one)


def disclosed(n, N, users, voters, late=False, T=None):
    """Some parties use an attempt, and another one discloses it."""
    def one(msg):
        a, who, j = n.prepare(who=[] if late else users + [N]), users + [N], voters[0]
        use = lambda: n.finish(a, msg, who=who, upto=4)
        v = None if late else use()
        out = n.p[j].disclose(sid=n.sid, a=a, **n.tags({i: n.p[i].vote(sid=n.sid) or dict(tags={}) for i in voters + [N]}, [j])[j])
        if late:
            [n.p[i].check(sid=n.sid, a=a) for i in who]
            v = use()
        if not out or "psi" not in v:
            return False
        x = n.value({j: out, N: dict(vec=np.r_[n.own(a)["xi"], n.own(a)["mask"][:N1]])})
        return n.key(over((v["psi"][:N1] - x[:N1] - 8 * x[N1:]) * pow(8, -1, Q) % Q, v["c"]))
    n.seat(N, 1, (N,), T)
    return any(loop(n, 1, one) for _ in range(3))


def told_each(n, what, N):
    """A told o or e, read as any residue, puts other places of psi' into the band of each party."""
    def one(msg):
        v = n.finish(a := n.prepare(), msg, upto=4)
        psi, o, w1, e = n.view(v)
        base = band_of(psi, o, w1, e if what == "o" else zeros(N2))
        rest, room, least, m2 = np.setdiff1d(np.arange(N2), base[base >= N1] - N1), WIDE["cap"] - len(base), psi[N1:] - 16 * (WIDE["W2"] - 1), zeros(N2)
        for k, j in enumerate(n.good):
            at, x = rest[k * room:(k + 1) * room], o.copy() if what == "o" else zeros(N2)
            x[at] = least[at] - 16 * BETA + 1 if what == "o" else G2 - ((least[at] + w1[at]) // 16 - V0)
            out, band = n.p[j].step5(sid=n.sid, a=a, told={what: x}, **n.opening(v["out"], [j])[j]), band_of(psi, x if what == "o" else o, w1, e if what == "o" else x)
            if len(out["vec"]) == len(band):
                m2[band[band >= N1] - N1] = n.value({j: out, N: dict(vec=n.own(a)["mask"][band])})[band >= N1]
        return n.refused_z(v, n.from_m2(v, m2))
    return loop(n.seat(N, 1, (N,)), 6, one)


def split(n, how):
    """Parties 1 and 2 answer two challenges on one attempt."""
    def one(msg):
        a, b, other = n.prepare(), n.prepare(), msg if how == "w1" else b"other"
        n.approve(other)
        ask = lambda j, at, m: n.p[j].request(sid=n.sid, a=at, msg=m) or dict(tags={})
        first, then = {j: ask(j, a, msg) for j in (1, 3, 4)}, {1: ask(1, b, other), 2: ask(2, a, other), 4: ask(4, a, other)}
        per = n.tags(first, (1, 3, 4)) | (n.tags(first, (2,)) if how == "w1" else n.tags(then, (2,)))
        if not (out := n.each("step3", per=per, sid=n.sid, a=a)):
            return False
        true, false = n.value(out), packed(n.rng.integers(0, 16, N2), 16, 5) if how == "w1" else None
        got = []
        for j, m, d in ((1, msg, None), (2, other, false)):
            if not (mine := n.p[j].step4(sid=n.sid, a=a, **n.opening(out, [j], d)[j])):
                return False
            got.append((n.value({j: mine, 4: n.answer(a, ct := ct_of(n, a, m, true if d is None else d))}), ct))
        return two(n, got)
    return loop(n.seat(), 3, one)


def forge(n, how):
    def one(msg):
        mu, goal = mu_of(n.rho, n.t, b"not " + msg), b"not " + msg
        lie = dict(ask={}, mu={2: dict(mu=mu)}, c=dict(ct=lambda v: challenge(mu, high(v["digits"], n.told(v["a"])))))[how]
        v = n.finish(n.prepare(), goal if how == "ask" else msg, lie=lie)
        return "m" in v and stock(n.rho, n.t, goal, signature(n.rho, n.t, v["ct"], v["w1"], v["psi"], v["m"]))
    return loop(n.seat(), 40, one)


def reuse(n, part):
    """A signature shows both masks of its attempt."""
    kept = []

    def one(msg):
        v = n.finish(n.prepare(), msg, upto=4 if kept else 6)
        if kept:
            return n.refused_z(v, n.from_m(v, kept[0]) if part == "m" else n.from_m2(v, kept[1]))
        if "m" in v:
            kept.extend([v["m"], (v["psi"][N1:] - 16 * (n.image(v, (v["psi"][:N1] - 8 * v["m"]) % Q // 8 - Y0) + V0)) % Q // 16])
    return loop(n.seat(), 40, one)


def packs(n):
    def one(msg):
        v = n.finish(n.prepare(), msg, upto=5)
        band = band_of(*n.view(v))
        at = band if len(v["band"]) == len(band) else np.flatnonzero(np.isin(np.arange(N1 + N2) // 32, band // 32))
        return len(at) == len(v["band"]) and n.refused_z(v, n.from_parts(v, at, v["band"]))
    return loop(n.seat(), 6, one)


def blame(n, part, j):
    """Party 3 takes no part in the attempt."""
    def one(msg):
        v = n.finish(a := n.prepare(), msg, who=[1, 2, 4], upto=5)
        out, own = n.p[j].trace(sid=n.sid, a=a, part=part), n.own(a)["mask"]
        if out:
            x = n.value({j: out, 4: dict(vec=own[:N1] if part == "m" else own[N1:])})
            return n.refused_z(v, n.from_m(v, x) if part == "m" else n.from_m2(v, x))
    return loop(n.seat(), 5, one)


def give(n, v, spoil=False, cut=False):
    """With cut the hints are those of step 5, as in step 6 of the proof. Else they are set against w1, as in A.9."""
    shares, (psi, *rest) = {j: v["last"][j]["vec"] for j in reversed(n.S)}, n.view(v)
    if spoil:
        shares[n.bad[0]] = (shares[n.bad[0]] + 1) % Q
    hints = dict(hints=judge(bare(psi, band_of(psi, *rest), v["band"])[N1:], *rest) == 2) if cut else {}
    return Output(n, "coordinator").out(rho=n.rho, t=n.t, f=n.f, msg=v["msg"], ct=v["ct"], w1=v["w1"], psi=psi, shares=shares, **hints)


def false_share(n, want):
    """For "triple" the same step on true shares must give a signature that verifies."""
    def one(msg):
        v = n.finish(n.prepare(), msg)
        if "m" in v:
            out, good = give(n, v, True, want == "triple"), lambda x: x is not None and stock(n.rho, n.t, msg, x["sig"])
            if want == "triple":
                return good(give(n, v, False, True)) and out is not None and out["sig"] is not None and not good(out)
            return out is None if want == "stall" else out is not None and not good(out)
    return loop(n.seat(), 40, one)


def covered(play):
    def run(n):
        n.__class__ = Covers
        return play(n)
    return run
TWO = dict(N=3, f=2, bad=(2, 3), T=3)
def under(**lie): return covered(lambda n: plain(n, seat=TWO, **{k: P(f, n) for k, f in lie.items()}))
def moved_psi(n, v): return np.r_[HALFWAY[:N1], (v["psi"][N1:] + 2 * times(n.A, HALFWAY[:N1] - v["psi"][:N1])) % Q]
def moved_low(n, v): return np.r_[v["psi"][:N1], HALFWAY[N1:]]
def fit(n, v): return fitting(n, v, band_of(*n.view(v)))
def moved(move):
    """False responses, and then the masks that open or, in place of noise, masks in range that pass."""
    def best(n, v):
        w = v | dict(psi=move(n, v))
        band = band_of(*n.view(w))
        return v["band"] if (v["band"] < 2 * TOP[band]).all() else fitting(n, w, band)
    return under(psi=move, band=best)
def fit_sum(n, v): return fitting(n, v, band_of(*n.view(v)), v["band"])
def digits_(n, v): return packed(n.rng.integers(0, 16, N2), 16, 5)


@covered
def asked_twice(n):
    def one(msg):
        v = n.finish(n.prepare(), msg, upto=4)
        go = v["go"]
        true, false = go("check5", v["psi"]), go("check5", HALFWAY)
        if true is None or false is None or (band := go("step5", false)) is None or (d := go("check6", band)) is None:
            return False
        v["m"] = go("step6", (d - false + true) % Q)
        return opened(n, v)
    return loop(n.seat(**TWO), 10, one)


@covered
def one_block(n):
    def one(msg):
        false = HALFWAY.copy()
        false[:120] = 0
        v = n.finish(n.prepare(), msg, lie=dict(psi=lambda v: false, band=lambda v: v["band"] % WIDE["W"]))
        return opened(n, v) or n.refused_z(v, n.from_parts(v, np.arange(120), v["band"]))
    return loop(n.seat(**TWO), 10, one)


@covered
def short_cover(n):
    def one(msg):
        v = n.finish(a := n.prepare(), msg, lie=dict(psi=centre_all))
        at = n.box.att[a]
        return n.truth(v)[1] and (v["m"] == (at["rest"] + TOP * (at["a"] < HALF))[:N1]).sum() >= 640
    return loop(n.seat(**TWO), 10, one)


def shown_key(n, end):
    """A check on false digits shows the key of the batch, whether it ends or not."""
    n.__class__ = OneKey
    n.seat(**TWO).batch()
    n.approve(b"first")
    d = n.value(n.each("request", sid=n.sid, a=(a := n.prepare()), msg=b"first"))
    n.checked(a, 3, d, (d + 1) % Q, end=end)
    key = n.total * inv(n.error) % Q
    return any(opened(n, n.finish(n.prepare(), b"first", HALFWAY, key)) for _ in range(10))


KEY, Z, SIDE, FORGE = "the key shows", "a refused response shows", "sides at an edge show", "a forgery verifies"
TABLE = [(r, r + ": " + t, [p, p]) for r, t, p in (
    ("refusal ends all under the key", Z, P(shown_key, end=True)), ("one open check", Z, P(shown_key, end=False)), ("attempt in string", KEY, moved_tag),
    ("memory only", KEY, P(second, how="restart")), ("T", KEY, P(quorums, N=4, groups=([1], [2, 3]), task=dict(T=1))), ("f", KEY, degree_zero), ("f", KEY + ", on a tape of the told degree", dealt_zero),
    ("members", KEY + ", two echoes", P(quorums, N=5, groups=([1, 2], [3, 4]), T=3)), ("members", KEY + ", two echoes at 2 of 3", P(quorums, N=3, groups=([1], [2]), T=2)),
    ("members", KEY + ", use and disclosure", P(disclosed, N=5, users=[1, 2], voters=[3, 4], T=3)),
    ("own bytes", KEY + ", a repeat", P(second, how="again")), ("own bytes", KEY + ", after a restart", P(second, how="replay")), ("bytes in name", KEY, P(second, how="name")),
    ("t formed", SIDE, P(edge, how="t")), ("m fresh", Z, P(reuse, part="m")), ("m2 fresh", Z, P(reuse, part="m2")), ("one coefficient", Z, packs),
    ("one D", SIDE, P(edge, how="two")), ("check D", SIDE, P(edge, how="D")), ("check bits", Z, false_bits), ("ready", SIDE, P(edge, how="D")),
    ("unspent, once 3", KEY, P(late_tag, end=False)), ("spent before the tag, once 3", KEY, both_tags), ("mark stays, once 3", KEY, P(late_tag, end=True)),
    ("agreement for each set", KEY, later_set), ("agreement for each set", KEY + ", on old tags", old_tags), ("approval", FORGE, P(forge, how="ask")), ("mu formed", FORGE, P(forge, how="mu")),
    ("echo", KEY, P(split, how="echo")), ("attempt in echo", KEY, P(split, how="attempt")), ("attempt in echo", KEY + ", a party that lags", lagging), ("w1 true", KEY, P(split, how="w1")), ("c formed", FORGE, P(forge, how="c")), ("form formed", Z, short_form),
    ("psi true", Z, P(plain, psi=centre_all)), ("psi early", Z + ", eleven parties", P(blocks, repeat=False)), ("psi early, once 5", Z + ", eleven repeats", P(blocks, repeat=True)),
    ("band formed", Z, own_band), ("W formed", Z, P(plain, told=told(W=1))), ("W2 formed", Z, P(plain, told=told(W2=1))), ("W formed, cap formed", Z + " at step 5", all_in_band),
    ("W formed, cap formed", Z + " at step 5, told to one party", one_in_band),
    ("e formed", Z + ", 32 parties", P(told_each, what="e", N=33)), ("o formed", Z + ", 52 parties", P(told_each, what="o", N=53)),
    ("o formed", Z + ", on values in range, up to 1000 attempts", P(plain, tries=1000, told=both_ends)),
    ("stop ends", Z, P(plain, prep=dict(plant=crowd))), ("masks true", Z, false_masks), ("verdict formed", Z, lambda n: loop(n.seat(), 10, lambda msg: opened(n, n.finish(n.prepare(), msg, lie={6: dict(accept=True)})))),
    ("test z", Z, plain), ("test low", Z, plain), ("no trace of spent", Z + ", from m", P(blame, part="m", j=1)), ("no trace of spent", Z + ", from m'", P(blame, part="m2", j=1)),
    ("no trace of unspent", Z, P(blame, part="m", j=3)), ("votes", KEY, P(disclosed, N=4, users=[1, 2], voters=[3])),
    ("no vote after check", KEY, P(disclosed, N=4, users=[1, 2], voters=[3, 1])), ("no check after vote", KEY, P(disclosed, N=4, users=[1, 2], voters=[3, 1], late=True)),
    ("decode", "an accepted attempt gives no signature", P(false_share, want="stall")), ("decode, verify", "a triple that has no encoding is given out", P(false_share, want="false")),
    ("decode, verify", "a triple that OpenSSL refuses is given out, on the hints of step 5", P(false_share, want="triple")),
    ("psi rows", "with covers: " + Z, moved(moved_psi)), ("x rows", "with covers: " + Z, moved(moved_low)), ("once reply", "with covers: " + Z, asked_twice),
    ("first check in check 6", "with covers: " + Z, under(psi=lambda n, v: HALFWAY)), ("band in check 6", "with covers: " + Z, under(band=fit)), ("keys for each mask", "with covers: " + Z, under(band=fit_sum)),
    ("own veil", "with covers: " + Z, under(band=fit, d6=lambda n, v: v["d5"])), ("cover 6", "with covers: " + Z, under(band=fit)),
    ("size of cover", "with covers: 640 masks of a refused attempt show", short_cover))]
IDLE = [(r, t, [p]) for r, t, p in (
    ("setting", "the test on the setting of a task", P(plain, join=dict(task=dict(setting="short")))), ("w1 true", "a true w1, where all are told one false value", false_w1),
    ("unspent", "unspent alone", P(late_tag, end=False)), ("spent before the tag", "spent before the tag alone", both_tags), ("mark stays", "the mark stays, alone", P(late_tag, end=True)),
    ("e formed", "a formed e, on the value zero (the judge reads no hint)", P(plain, told=told(e=zeros(N2)))),
    ("cap", "the cap", over_cap), ("cap formed", "a formed cap", P(over_cap, told=told(cap=N1 + N2))),
    ("once 5", "step 5 once, on true values", P(blocks, repeat=True, true=True)), ("hints", "the count of hints (the same)", plain), ("verify", "the test of the signature", P(false_share, want="false")),
    ("E rows", "the rows of digits, with covers", under(w1=digits_, band=lambda n, v: v["band"] if (v["band"] < WIDE["W"]).all() else fit(n, v))), ("cover 5", "the cover of step 5", one_block))]
IDLE.append(("once 3, once 4", "steps 3 and 4 once, beside the marks", [P(late_tag, end=False), P(late_tag, end=True), both_tags, P(second, how="spent"), P(second, how="end")]))


def honest(n, kind, N, f, T=None, S=None):
    n.__class__ = kind
    seen = []

    def one(msg):
        v = n.finish(n.prepare(), msg)
        seen.append(("m" in v, n.truth(v)[1]))
        if "m" in v:
            SIGNED.append(stock(n.rho, n.t, msg, give(n, v)["sig"] if kind is World else signature(n.rho, n.t, v["ct"], v["w1"], v["psi"], v["m"])))
    loop(n.seat(N, f, (), T, S), 60, one)
    return not n.refused and any(a for a, _ in seen) and not any(a and b for a, b in seen) and sum(not a and not b for a, b in seen) < 3


def stops(n):
    ends = []
    loop(n.seat(4, 1, ()), 10, lambda msg: ends.append(n.finish(n.prepare(plant=crowd), msg)))
    over = [v for v in ends if len(band_of(*n.view(v))) > WIDE["cap"]]
    return not n.refused and len(over) > 6 and all(len(v["band"]) == 0 and "m" not in v for v in over)


def recover(log_attempts, rng, reach=70):
    """The wrong coefficients of one polynomial of s2, from sides sampled as accepted attempts would show them."""
    s, n = rng.integers(-4, 5, 256), rng.poisson(2**log_attempts * 0.19 * 256 * 2 * reach * 16 / Q)
    cols, signs, depth = np.argsort(rng.random((n, 256)), axis=1)[:, :TAU], rng.choice([-1, 1], (n, TAU)), rng.integers(-16 * reach, 16 * reach, n)
    side = np.where(depth + 16 * (signs * s[cols]).sum(1) >= 0, 1, -1)
    M = sparse.csr_matrix(((-side[:, None] * signs).ravel().astype(float), (np.repeat(np.arange(n), TAU), cols.ravel())), shape=(n, 256))
    x = linprog(np.r_[np.zeros(256), -1], A_ub=sparse.hstack([M, np.ones((n, 1))]).tocsr(), b_ub=side * (depth + 0.5) / 16, bounds=[(-4.4, 4.4)] * 256 + [(None, None)], method="highs-ipm").x[:256]
    return int(np.count_nonzero(np.rint(x) != s))


def crossings(job):
    """Over 200 attempts: accepted ones, those that the reader reads truly at all places, places that c s2 carries over the edge, and the least distance to the edge."""
    how, rule, seed = job
    edge(World(seed, rule), how, 200, seen := [])
    return len(seen), sum(np.array_equal(step, true) for _, step, true in seen), sum(np.count_nonzero(true) for _, _, true in seen), min(np.abs(a0).min() for a0, _, _ in seen)


def in_range(seed): return bool(plain(World(seed, ["o formed"]), tries=200, told=both_ends))


good = []
def check(text, ok): print("%s  %s" % ("ok  " if ok else "FAIL", text), flush=True); good.append(ok)
if __name__ == "__main__":
    controls(check, TABLE, IDLE, [P(honest, kind=World, N=4, f=1), P(honest, kind=World, N=7, f=2), P(honest, kind=World, N=5, f=1, T=3, S=[1, 2, 4, 5]), P(honest, kind=Covers, N=3, f=2, T=3), P(honest, kind=OneKey, N=3, f=2, T=3), stops], World)
    check("OpenSSL accepted %d signatures of %d, from 300 attempts" % (sum(SIGNED), len(SIGNED)), all(SIGNED) and len(SIGNED) > 15)
    with Pool(4) as pool:
        for how, rule in (("t", ["t formed"]), ("two", ["one D"]), ("D", ["check D"]), ("true", [])):
            got = np.array(pool.map(crossings, [(how, rule, seed) for seed in range(2, 6)]))
            (done, read, over_), least = got[:, :3].sum(0), got[:, 3].min()
            text = "sides in 800 attempts %s: %d accepted, %d read truly at all places, %d places carried over the edge, and the nearest place lies within %d of it" % ("without " + rule[0] if rule else "under all rules", done, read, over_, least // 16 + 1)
            check(text, read == done and (over_ > 2 if rule else over_ == 0 and least >= 16 * BETA))
        hits = sum(pool.map(in_range, range(2, 32), 1))
    o, w1 = np.arange(-255, 1)[:, None], np.arange(16)
    gap = np.maximum(o + 16 * BETA - (16 * (V0 - G2 + BETA + 1) - w1), 0) + np.maximum(16 * (V0 + G2 - BETA) - w1 - (o + Q - 16 * BETA), 0)
    check("o told in range works in %d of 30 more runs of 200 attempts; it frees %.1f values at the two ends in the mean and %d at most, so 1 attempt in %d at 0.19 accepted" % (hits, gap.mean(), gap.max(), round(Q / (0.19 * N2 * gap.mean()), -1)), 3 < hits < 20)
    rng = np.random.default_rng(1)
    check("a linear program on the sides of 2^22 attempts finds a polynomial of s2, and misses over 64 coefficients at 2^17", recover(22, rng) == 0 and recover(17, rng) > 64)
    print("%d plays in %d rows that work, and %d idle rows" % (sum(len(r[2]) for r in TABLE), len(TABLE), len(IDLE)))
    sys.exit(0 if all(good) else 1)
