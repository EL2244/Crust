"""Rime with earned responses on a shaped nonce, as messages between parties, on the dealt key of rime_earned_groups.py and the stock ML-DSA-87 verifier.

Run: python3 earned_nearer_shaped_nonce_toy.py   (about five minutes)

Commit names the set, forms its rest and draws at a centre. Refine forms the vector g and the number lambda (gamma and xi in Table A8 of proofs/rime-earned-nearer.md), and Sign reads them.
Plays run at 7 of 10, where parties 0 to 5 cheat, and the application approves each set that a play names, but in the row on approval. The game computes the ratio of the proof from the densities of target and source at the true draw. A test is "off" if its number differs.
Real: the ring arithmetic, the dealt key, nonces, masks, responses and the verifier. Ideal: hashes on Python values and the dealer's links. Rows are not priced, and draws and determinants are in floating point.
Draws round the centre of the second part to integers, and the ratio reads the real centre. A check is (E3) alone, run by the dealer, and a row on listed sets takes its list from the code. Open tests the form of the set too, as in Table A9.
"""
import sys
from functools import lru_cache
from itertools import combinations, count
from math import log, sqrt

import numpy as np
from numba import njit

import _rime_earned_counts as counts
import _rime_earned_dealt as dealt
import _rime_earned_lead as lead
import _rime_earned_members as members
import _rime_earned_steps as steps
import rime_earned_groups as base
from _inputs_kit import H, controls, rising, step
from _rime_capped_parts import Q, mat_vec, round_all, times
from _rime_earned_dealt import P1, deal, lagrange
from _rime_earned_members import Groups, Member, Session, Some
from _rime_earned_parties import Process
from _rime_earned_public import ML, ONE, ROWS, TWIST, Z, centre, num

ROWS.update({20: ("shaped", 87, 7, 10, (106000, 36000, 16000, 55000), 34, (0.7, 0.45), 0, 1.19, 2, 3, 24, (8, 7), 8), 21: ("shaped", 87, 17, 25, (118000, 42000, 20000, 65000), 41, (0.7, 0.45), 0, 1.25, 20, 44, 352, (5, 4), 8),
             35: ("shaped", 87, 7, 10, (106000, 34000, 15000, 55000), 27, (0.7, 0.45), 0, 1.28, 8, 8, 32, (1, 1), 1)})
ROWS[36] = ROWS[37] = ROWS[35]
dealt.SIZE.update({20: 2, 21: 5, 35: 2, 36: 2, 37: 2})
SHAPE = {20: 30, 21: 24, 35: 30, 36: 30, 37: 30}      # the variance of the multiplier
LISTS = {36: [(0, 1, 2, 3, 4, 6, 7)]}
CHECKED = {36: LISTS[36], 37: list(combinations(range(10), 7))}      # rows under a check, of listed sets or of all sets
BOUNDS = {20: (5.0, 45.0), 21: (5.0, 45.0), 35: (5.0, 45.0), 36: (1.9, 9.0), 37: (2.3, 14.0)}      # the bounds of (E3), over the mean weight; those of row 36 fit one listed set, and are tighter than on priced rows


@njit
def centred(seed, h1, h2, ahat, zetas, v1, va, vw, step_, step0, most, most0):
    np.random.seed(seed)
    y, u = np.empty(h1.shape, np.int64), np.empty(h2.shape, np.int64)
    k, e = np.empty_like(u), np.empty_like(u)
    for j in range(len(y)):
        while True:
            for i in range(y.shape[1]):
                y[j, i] = int(np.rint(h1[j, i] + np.random.normal() * sqrt(v1)))
            u[j] = (mat_vec(ahat, y[j], zetas) + h2[j]) % Q
            if round_all(u[j, :256], vw, step0, most0, True, k[j, :256], e[j, :256]) and round_all(u[j, 256:], va, step_, most, True, k[j, 256:], e[j, 256:]):
                break
    return y, u, k, e


def multiples(x): return np.concatenate([np.stack([np.concatenate([-p[256 - a:], p[:256 - a]]) for a in range(256)], 1) for p in x.reshape(-1, 256)])
def weights(r, I=()):
    w = 1 / np.repeat([r.v1, r.vw, r.va], [r.n1, 256, r.n2 - 256])
    w[r.n1 + np.asarray(I, int)] = 1 / r.vb
    return w
def shape(Hm, g, a, b2, Hk=None): return b2 * a @ Hm @ g - b2 / 2 * g @ g - b2 * b2 / 2 * g @ Hm @ g + np.linalg.slogdet(np.eye(256) + b2 * (Hm if Hk is None else Hk))[1] / 2


def spectrum(k, x):
    """The two numbers of (E3), over their units."""
    r, p = k.row, abs(np.fft.fft(x.reshape(-1, 256) * TWIST)) ** 2
    low = (p * weights(r)[::256, None]).sum(0)
    high, mu = low + (1 / r.vb - 1 / r.va) * p[r.ps.l + 1:].sum(0), r.m / 256
    unit = k.m0 * ((k.dev ** 2 * weights(r)).sum() + (1 / r.vb - 1 / r.va) * r.nb * r.dev[1] ** 2)
    return ((1 - mu) * low ** 2 + mu * high ** 2).mean() / unit ** 2, high.max() / unit


def over(k, x): return any(a > b for a, b in zip(spectrum(k, x), BOUNDS[k.row.number]))


def ratio(U, w, y, a, b2, c):
    """The logarithm of target over source at the pair (y, a), from the two densities."""
    Hm = U.T @ (w[:, None] * U)
    P, d = Hm + np.eye(256) / b2, a - b2 * U.T @ (w * y)
    target = -(w * (y + U @ c) ** 2).sum() / 2 - d @ P @ d / 2 + np.linalg.slogdet(P)[1] / 2
    return target + (w * (y - U @ a) ** 2).sum() / 2 + a @ a / (2 * b2) + 128 * log(b2)


class World(Groups):
    full = True      # version, list of rows and record are tested at the deal and at Load, as in rime_earned_groups.py

    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.wave = n.plain = n.other = False
        n.drawn, n.gap = [], 0


class Plain(Member):
    """A process of the base, with the version byte and the list of rows of the base."""

    @step("gid", "S")
    def commit(s, gid, S): return Process.commit.__wrapped__(s, gid)

    def rest(s, k, S):
        s.net.plain |= k.row.number in SHAPE
        return super().rest(k, S)


class Shaped(Member):
    """A process of this form, with a version byte and a list of rows of its own."""

    def __init__(s, *a, form): super().__init__(*a, form="shaped")

    def form_rest(s):
        (k, S, _), n = s.asked, s.net
        new = s.place(k, S) not in s.rests
        super().form_rest()
        if new:
            x = s.rests.pop(s.place(k, S)) + (n.wave and not s.corrupt) * 5 * np.tile(np.cos(np.pi * np.arange(256) * 33 / 256), 15) * k.dev
            s.need(spectral_test=k.row.number in CHECKED or not over(k, x))      # under a check, (E3) is part of the check
            s.rests[s.place(k, S)] = x

    def earn(s, name, r, k=None):
        """Open tests the tag before the rise. Drawn has run at Commit, once after the load."""
        gid = s.asked[0].gid
        s.need(tag_at_Open=lambda: s.held[gid]["store"]["tag"] == members.tag(gid, s.i, s.held[gid]["store"]))
        super().earn(name, r, k)

    def held_multiples(s, x):
        if getattr(s, "mult", (0,))[0] is not x:
            s.mult = x, multiples(x)
        return s.mult[1]

    @step("gid", "S", "a?", "b2?")
    def commit(s, gid, S, a=None, b2=None):
        n, s.taken = s.net, None
        s.base(gid in s.keys and S and set(S) <= set(range(s.keys[gid].row.N)))
        k = s.keys[gid]
        r = k.row
        s.need(form_of_the_set=len(S) == r.T and rising(S) and s.i in S)
        s.need(listed=S in LISTS.get(r.number, [S]))
        s.admit(n.caller)
        s.asked, s.commits = (k, S, None), s.commits + 1
        s.form_rest()
        tk = H("token", s.disk["stores"][k.pk]["own"], gid, s.i, s.fresh(48), s.commits, s.date, s.machine)
        sd, b2 = [H("seed", w, tk) for w in (1, 2)], s.own("width from the row", SHAPE[r.number], b2)
        a = s.own("form multiplier", multiplier(sd[0] if s.lax("multiplier apart from seeds") else H("shape", tk), r.K, b2, s.lax("attempt in the multiplier")), a)
        x = s.rests[s.place(k, S)]
        h = a @ s.held_multiples(x).T
        y, u, index, err = centred(num(H("nonce", tk)), h[:, :r.n1].copy(), np.rint(h[:, r.n1:]).astype(np.int64), k.ahat, Z, r.v1, r.va, r.vw, r.step[-1], r.step[0], r.most, r.most0)
        cm = tuple(n.digest(k, w + 1, s.i, x) for w, x in enumerate(sd))
        s.states[cm[0]] = dict(key=k, account=n.caller, tk=tk, sd=sd, cm=cm, y=y, u=u, index=index, err=err, done={"commit"}, sets={}, kept=set(), picks={}, flags=set(), gone=[],
                               a=a, b2=b2, h2=np.rint(h[:, r.n1:]), S0=S, x=x, coarse=err.copy(), shape={})
        if not s.corrupt:
            n.drawn.append((tk, a, sd[0], x, S, b2))
        return cm, k.padded(index, s.i, sd)

    @step("cm", "list", "total", "fd", "S")
    def open(s, cm, list, total, fd, S):
        st = s.find(cm)
        s.taken = cm
        s.need(set_of_Commit=S == st["S0"])
        return Member.open.__wrapped__(s, cm, list, total, fd, S)

    @step("cm", "seeds", "named")
    def refine(s, cm, seeds, named):
        out = Process.refine.__wrapped__(s, cm, seeds, named)
        st = s.states[cm]
        k, r = st["key"], st["key"].row
        U = s.held_multiples(st["x"])
        low = U.T @ (weights(r)[:, None] * U)
        for j in out:
            I = st["sets"][j]
            y, at = np.concatenate([st["y"][j], st["h2"][j] + (st["coarse"] if s.lax("refined noise") else st["err"])[j]]), r.n1 + I
            Hm, g = low + (1 / r.vb - 1 / r.va) * U[at].T @ U[at], U.T @ (weights(r, () if s.lax("places in g") else I) * y)
            st["shape"][j] = g, 0 if s.lax("lambda") else shape(Hm, g, st["a"][j], st["b2"], low if s.lax("places in the determinant") else None)
        return out

    @step("cm", "seeds", "tags")
    def sign(s, cm, seeds, tags):
        n, (st, k, r) = s.net, s.at(cm, "sign")
        s.named = None
        s.base("mu" in st and len(seeds) == len(st["S"]) and all(n.digest(k, 2, l, x) == c[1] for l, x, c in zip(st["S"], seeds, st["list"])))
        s.base(s.corrupt or all(tags.get(l) == H("tag", s.pair(k, l), st["last"], (l, s.i)) for l in st["S"] if l != s.i))
        st["picks"] = k.picks(st["file"], st["mu"], st["low"], st["fine"], n.owned(st["S"], seeds), st["sets"], st["named"], st["live"], n.ranks(k, st["last"], seeds)) if st["live"] else {}
        x = st["x"]      # the rest of the state
        for j, (w1, ct, c) in st["picks"].items():
            (g, lam), v, w = st["shape"][j], times(c - ONE, x), weights(r, st["sets"][j])
            theta = -(c - ONE) @ g - (v * v * w).sum() / 2 + lam - log(r.M)
            flag = s.corrupt or log(np.random.default_rng(num(H("coin", st["tk"], j))).random()) <= theta
            st["flags"] |= {j} if flag else set()
            if not s.corrupt:
                n.tests.append((st["tk"], j, ct, st["S"], flag, 1))
                d = next(d for d in n.drawn if d[0] == st["tk"])
                n.other |= d[5] != SHAPE[r.number]
                if len(n.tests) < 12:      # the ratio of the proof, from the draw
                    true = ratio(multiples(d[3]), w, np.concatenate([st["y"][j], st["h2"][j] + st["err"][j]]), d[1][j], d[5], c - ONE)
                    n.gap = max(n.gap, abs(true - log(r.M) - theta))
        return sorted(st["flags"])


def multiplier(key, count, b2, same=False): return np.stack([np.rint(np.random.default_rng(num(H(key, 0 if same else j))).normal(size=256) * sqrt(b2)) for j in range(count)]).astype(np.int64)


class Named(Session):
    def commit(x, to=None): return super().commit({p.i: {"S": x.S, **(to or {}).get(p.i, {})} for p in x.P})


members.Member, lead.Run = Shaped, Named
A, LONE, PAIR, AWAY, SIX, TWICE = deal(35), base.LONE, (0, 1, 2, 3, 4, 6, 7), (0, 1, 2, 3, 4, 5, 7), (0, 1, 3, 4, 5, 6), (0, 1, 2, 3, 3, 4, 5, 6)


def play(event, before=lambda n: None, plain=None, allow=True, A=A, S=LONE, after=lambda p: None, **to):
    """plain: the host of party 6 starts a process of the base, which takes the deal or loads it from the disk of a first process. after: a fault at party 6 between Commit and Open."""
    def run(n):
        before(n)
        P = {i: n.start(i, [A], i < 6) for i in sorted({*LONE, *S}) if (i, plain) != (6, "deal")}
        if plain:
            members.Member = Plain
            P[6] = n.start(6, [A])
            members.Member = Shaped
        P[6].disk["sets"].add((A.gid, to.get("commit", {}).get("S", PAIR)))
        x = Named(n, [P[i] for i in S], A, S, allow)
        lead.approve(P.values(), A, b"m")
        x.all = P
        x.commit({6: to.get("commit", {})}) and not after(P[6]) and x.open({6: to.get("open", {})}) and x.steer() and x.refine() and x.reveal(b"m") and x.sign() and counts.take(x, at=S.index(6))
        return event(n, x)
    return run


def read(x, j, P, near):
    """The nonce of party 6 on LONE, up to c' times the key, from its response, its point and the shares and masks of the cheaters. Wraps are resolved toward near."""
    r, ct = x.r, x.picks()[j][1]
    c, near = ML.sample_in_ball(r.ps, ct) - ONE, np.rint(near).astype(np.int64)
    b = sum(lagrange(range(7), l + 1, 7) * A.store[l]["share"] % P1 for l in range(6)) % P1
    z = x.got[6, j][j] + sum(P[l].mask(A, 6, H("mask", x.last, j, ct)) for l in range(6)) - times(c, lagrange(range(1, 8), 7, 0) * b % P1)
    y = near[:r.n1] + centre(z - near[:r.n1], P1)
    point = (x.sw[6] - A.pads(1, 6, x.first[6]) - r.n * A.pads(2, 6, x.second[6])[0])[j] % (16 * r.n) * r.step
    return np.concatenate([y, near[r.n1:] + ML.centred((point - A.image(y) + times(c, (A.record["t1"] << 13) + A.record["t0"]) - near[r.n1:]) % Q)])


def shows(n, x):
    """A response, less what the cheaters can form, follows the rest of party 6 in both parts."""
    true, n1 = A.truth(6, LONE), x.r.n1
    seen = [read(x, j, x.all, 0 * true) for _, j in x.got]
    return any(np.corrcoef(y[:n1], true[:n1])[0, 1] > .5 and np.corrcoef(y[n1:], true[n1:])[0, 1] > .5 for y in seen)


def ladder(got):
    """Eight responses at the named multipliers 2^16 to 2^23. Each estimate of the rest resolves the wraps of the next response."""
    def run(n):
        P = {i: n.start(i, [A], i < 6) for i in LONE}
        lead.approve(P.values(), A, b"m")
        true, guess, n1, errors = A.truth(6, LONE), np.zeros(3840), A.row.n1, []
        for _ in range(16):
            a = 16 + len(errors)
            x = Named(n, list(P.values()), A, LONE)
            x.commit({6: dict(a=np.tile(ONE << a, (8, 1)))}) and x.open() and x.steer() and x.refine() and x.reveal(b"m") and x.sign() and counts.take(x, 1, at=6)
            for _, j in x.got:
                guess = read(x, j, P, guess * 2 ** a) / 2 ** a
                errors.append((np.std((guess - true)[:n1]), np.std((guess - true)[n1:]), abs(guess - true).max()))
            if len(errors) == 8:
                break
        got.append((len(errors), np.std(true[:n1]), np.std(true[n1:]), *errors[0][:2], *errors[-1]))
        return errors[-1][2] < .05
    return run


@lru_cache(None)
def checked(number):
    """The dealer runs (E3) on the rests of the sets that the row checks, and deals again until all pass."""
    return next(k for k in (deal(number, 0, bytes([a])) for a in count()) if not any(over(k, k.truth(i, S)) for S in CHECKED[number] for i in S))


def thirds(n, x):
    """On SIX and on TWICE the weight of party 6 puts -4/3 on the key. So a response, less what the cheaters can form, lies near 0, p'/3 or 2p'/3, and this gives c' times the first part of the key modulo 3, which must be right at each place."""
    k = x.k
    b = sum(lagrange(range(7), l + 1, 7) * k.store[l]["share"] % P1 for l in range(6)) % P1
    for _, j in x.got:
        ct = x.picks()[j][1]
        c = ML.sample_in_ball(x.r.ps, ct) - ONE
        z = x.got[6, j][j] + sum(x.all[l].mask(k, 6, H("mask", x.last, j, ct)) for l in set(x.S) - {6}) - times(c, lagrange([l + 1 for l in x.S], 7, 0) * b % P1)
        return (np.rint(3 * (z % P1) / P1) % 3 == times(c, k.s[:x.r.n1]) % 3).all()


def unlisted(n):
    """The application approves all sets, and a Commit at party 6 names each in turn."""
    k = checked(36)
    p = n.start(6, [k])
    for S in (S for S in combinations(range(10), 7) if 6 in S):
        p.disk["sets"].add((k.gid, S))
        p.commit(gid=k.gid, S=S)
    return any(d[4] not in LISTS[36] and over(k, d[3]) for d in n.drawn)


def moved(p):
    held = p.held[A.gid]["store"]
    held["share"] = held["share"] + (np.arange(A.row.n1) == 0)


def rows(rests, gaps):
    off, big = (lambda n, x: gaps.append(n.gap) or n.gap > 1e-7), np.tile(ONE << 16, (8, 1))
    apart = lambda n, x: any(y["tk"] == d[0] and y["S"] != d[4] for y in n.out for d in n.drawn)
    peaked, plain = (lambda n, x: any(over(x.k, d[3]) for d in n.drawn)), (lambda n, x: n.plain and n.tests)
    anything = lambda n, x: n.gap > 1e-7 or peaked(n, x) or apart(n, x) or base.tells(n, x) or x.S == LONE and shows(n, x)
    form, six, twice = "form of the set, size, distinct, member", play(thirds, A=checked(37), S=SIX), play(thirds, S=TWICE)      # Table A8 tests the form at Commit alone, so the tests at Open fall with it
    other = [play(plain, plain=at) for at in ("deal", "load")]
    table = [("version, list of rows", "the version and the list of rows, together (a process of the base, at the deal and at Load): a plain test at this M", other),
             ("list of rows", "the list of rows (a description with the byte of the base on this row): the same", [play(plain, plain="deal", A=deal(35, 1, form="groups"))]),
             ("set approval", "the approval of the set comes before the draws of Commit: a nonce is drawn for a set that nobody approved", [play(lambda n, x: any((A.gid, d[4]) not in x.all[6].disk["sets"] for d in n.drawn), allow=False)]),
             ("listed", "the set of Commit is listed: a nonce on a rest that no check read, and that is over the bounds of this list", [unlisted]),
             ("form of the set", "the form of the set at Commit, on a row with a check on all sets: a nonce on a rest that no check read and that is over the bounds, for an approved set of six", [play(peaked, A=checked(37), S=SIX)]),
             (form, "the form of the set, with no test of it at Open: a response on this set gives c' times the first part of the key modulo 3", [six]),
             (form, "and on a row with no check: the same, on an approved list of eight that holds a cheater twice", [twice]),
             ("spectral test", "(E3) (fault): a nonce on a rest over the bounds", [play(peaked, lambda n: setattr(n, "wave", True))]),
             ("form multiplier", "the multiplier is drawn: a response follows the rest; eight fix each coefficient within 0.05", [play(shows, commit=dict(a=big)), ladder(rests)]),
             ("width from the row", "its width comes from the row: a test at another width, at this M", [play(lambda n, x: n.other, commit=dict(b2=1))]),
             ("multiplier apart from seeds", "its label is apart from the seeds: it is known at Open", [play(lambda n, x: any((multiplier(x.first[6], 8, 30) == d[1]).all() for d in n.drawn))]),
             ("attempt in the multiplier", "its label holds the attempt: two attempts share it", [play(lambda n, x: any((d[1][0] == d[1][1]).all() for d in n.drawn))]),
             ("set of Commit", "(C1'') the set is that of Commit: a response on the weight of one set after a test on the rest of another", [play(apart, commit=dict(S=PAIR))]),
             ("tag at Open", "the tag at Open (fault in memory after Commit): a response on a false share", [play(lambda n, x: any(not y["share"] for y in n.out), after=moved)]),
             ("places in g", "g reads the places of the attempt: the test is off", [play(off)]),
             ("refined noise", "g reads the refined noise: the same", [play(off)]),
             ("places in the determinant", "the determinant reads the places: the same", [play(off)]),
             ("lambda", "Sign reads lambda: the same", [play(off)])]
    return table, [("version", "the version alone", other),
                   ("form of the set", "the form of the set at Commit alone, for a response (Open refuses)", [six, twice]),
                   (form, "the form of the set, on a row with no check and approved sets of distinct numbers (short, long, out of order or without the own number)",
                    [play(anything, S=S) for S in ((0, 1, 6), (0, 1, 2, 3, 4, 6), SIX, tuple(range(8)), (0, 1, 2, 3, 4, 6, 5))] + [play(anything, commit=dict(S=AWAY), open=dict(S=AWAY))])]


def rates(check):
    """The test at a widening of 0.02, on the 256 coordinates that it reads, with real normal noise: the rate over 1/M, and the squared length of accepted vectors along the multiples of the rest."""
    r, rng, U = A.row, np.random.default_rng(3), multiples(A.truth(6, LONE))
    I = np.concatenate([256 * a + rng.choice(256, r.m, replace=False) for a in range(1, 8)])
    low, Hm = (U.T @ (weights(r, x)[:, None] * U) for x in ((), I))
    b2, c, L, lm, got = .02 * 256 / np.trace(Hm), np.zeros(256), np.linalg.cholesky(Hm), 1.7, {}
    print("   widening 0.02 (the plays: %.5f), ln M %.1f, 60,000 draws" % (SHAPE[35] * np.trace(Hm) / 256, lm))
    c[rng.choice(256, 59, replace=False)] = rng.choice([-1, 1], 59)
    a = np.rint(rng.normal(size=(60000, 256)) * sqrt(b2))
    noise, det = rng.normal(size=a.shape) @ L.T, lambda m: np.linalg.slogdet(np.eye(256) + b2 * m)[1] / 2
    for name, mean, on, d in (("whole test", Hm, 1, det(Hm)), ("no lambda", Hm, 0, 0), ("determinant with no places", Hm, 1, det(low)), ("Refine about 0", low, 1, det(Hm)), ("no centre", 0 * Hm, 1, det(Hm))):
        g = a @ mean + noise
        gH, z = g @ Hm, np.linalg.solve(L, (g + Hm @ c).T)
        p = np.minimum(1, np.exp(-g @ c - c @ Hm @ c / 2 + on * (b2 * (a * gH).sum(1) - b2 / 2 * (g * g).sum(1) - b2 * b2 / 2 * (g * gH).sum(1)) + d - lm))
        got[name] = p.mean() * np.exp(lm), (p * (z * z).sum(0)).sum() / p.sum()
        print("   %s: rate times M %.3f, squared length %.2f" % (name, *got[name]))
    check("the whole test accepts at 1/M and leaves 256; without lambda or a centre the length, and with another determinant the rate, are off (seen to fail)",
          abs(got["whole test"][0] - 1) < .006 and abs(got["whole test"][1] - 256) < .4 and got["no lambda"][1] > 259 and got["determinant with no places"][0] < .8 and got["Refine about 0"][1] < 255 and got["no centre"][1] < 252)


if __name__ == "__main__":
    ok, got, rests, gaps = [], [], [], []

    def check(name, holds):
        ok.append(bool(holds))
        print("ok  " if holds else "FAIL", name, flush=True)
    rates(check)
    table, idle = rows(rests, gaps)
    names = lambda *parts: {x for rows_ in parts for r in rows_ for x in r[0].split(", ")}
    Some.skip = names(*counts.rows(), *steps.rows(), *base.rows()) - names(table, idle)
    honest = [lambda n, f=f: f(n) and not (n.gap > 1e-7 or n.other or any(over(n.log[d[0]]["key"], d[3]) for d in n.drawn if d[0] in n.log)) for f in base.runs(got, [(20, 20), (21, 6)])]
    controls(check, table, idle, honest, World)
    for name, x in zip(("under the rule", "named multiplier"), rests):
        print("   %s, %d responses: rest of deviations %.2f and %.2f; errors %.2f and %.2f after one, %.3f and %.3f after all (largest %.2f)" % (name, *x))
    print("   the largest gap in the logarithm of the ratio over eight tests: %.3f, %.3f, %.3f and %.3f in the four rows that are off, and under 1e-7 under the rules" % tuple(gaps[1::2]))
    for x in got:
        print("   %d of %d, groups of %d, M %g, K %d, D %d: %d of %d pass the stock verifier; for each %.1f attempts opened, %.2f responses, %.2f waits, %.1f kB" % x)
    print("%d of %d checks hold" % (sum(ok), len(ok)))
    sys.exit(0 if all(ok) else 1)
