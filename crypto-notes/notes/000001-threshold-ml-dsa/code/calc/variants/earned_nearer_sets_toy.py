"""The sampled check on all sets for Rime with earned responses on small groups, as messages between parties, for the stock ML-DSA-87 verifier (proofs/rime-earned-nearer.md, "The check on all sets").

Run: python3 earned_nearer_sets_toy.py   (about two minutes)

It extends rime_earned_groups.py by the check with two classes, in a run and in a deal.
Real: seeds, copies, rests, samples, the sums in 16 and 32 bits, sessions and the verifier. Ideal: hashes and signatures, and a box for the other steps of key generation, which deals seeds and shares on a coin.
Draws and the first term of a shift are in floating point, no pair is tested for admission, the name of a key does not hash its list of sets, and rows are not priced.
A party finishes a run only on the reply of round 3 of all ten, where a signature on the name of the key stands for com and agree.
With the end at a failure dropped, this reply leaves after a failed check too, which stands for the form with the check just before the string is written.
Plays run at 7 of 10 on groups of two, where parties 0 to 5 cheat, and the numbers of the keys are chosen so that a check fails where a play needs it.
The cheaters read messages and their own stores. For a test on a bad rest they try 24 sets, first those where the part that they know of the rest of a holder is longest.
Events are read from true values. A rest is "bad" if it fails the tests of both classes in exact arithmetic. A "verdict" is a result of a check that the cheaters see on a key that party 6 has loaded.
"""
import sys
from functools import lru_cache
from itertools import combinations

import numpy as np

import _rime_earned_counts as counts
import _rime_earned_dealt as D
import _rime_earned_lead as lead
import _rime_earned_steps as steps
import rime_earned_groups as G
from _inputs_kit import H, Party, Refused, controls, step
from _rime_earned_dealt import deal, numbers, rest
from _rime_earned_members import Groups, Member, Session, Some
from _rime_earned_public import ML, ONE, STRICT, num, row

TW = np.exp(1j*np.pi*np.arange(256)/256)
E0 = 172/2**16
# samples, counts and bounds on the norm for the lower and the upper class, places in the upper class, the step of a rounded rest, the bound on its error, and the bits of a sum of squares
CHECK = dict(n=(20, 80), levels=(1.13, 1.2), counts=((4, 1), (8, 0)), norm=(1.04, 1.12), quota=30, step=256, e0=E0, bits=32)
LOOSE = {**CHECK, "levels": (1.17, 1.25), "norm": (1.05, 1.12)}      # for the honest runs on row 0
rule = lambda k: LOOSE if k.row.number == 0 else CHECK
fft = lambda x: np.fft.fft(x*TW)
def weights(r): return np.repeat([1/r.v1, 1/r.vw, 1/r.va], [r.n1//256, 1, r.n2//256 - 1]), 1/r.vb - 1/r.va
def mean(r, k): w, d = weights(r); return (r.ps.tau - 1)*k.m0*(256*(w*np.repeat(r.dev, [7, 8])**2).sum() + r.nb*d*r.dev[1]**2)
@lru_cache(None)
def samples(label, number, count):
    """Pairs of a fit challenge, less its fixed term, and a set."""
    r, out, s = row(number), [], 0
    while len(out) < count:
        c, s = ML.sample_in_ball(r.ps, H(label, s)*2), s + 1
        if c[0] == 1 and r.passes(c - ONE): out.append((c - ONE, np.argsort(np.random.default_rng(num(H(label, "set", s))).random((7, 256)), 1)[:, :r.m]))
    return out
def shifts(r, X, pairs, grain=0, e0=E0, bits=32):
    """Squared shifts of the rests X. With a grain the refined part is summed in 16 bits on rounded rests, a sum of squares that passes its bits is a hit at each level, and the margin raises the root."""
    (w, d), X = weights(r), X.reshape(len(X), 15, 256); P, low = (abs(fft(X))**2*w[:, None]).sum(1)/256, X[:, 8:]; F, out = fft(np.rint(low*grain) if grain else low), []
    lift = np.sqrt(d*STRICT.get(r.number, (10*r.ps.tau/59,))[0]*59*e0) if grain else 0
    for c, I in pairs:
        f = fft(c); u = np.take_along_axis((np.fft.ifft(F*f)/TW).real, I[None], 2)
        if grain: u = (np.rint(u) + 2**15) % 2**16 - 2**15
        q = (u*u).sum((1, 2)); a = np.sqrt(d*q)/(grain or 1) + lift; out.append(np.where(q < 2.**bits - 1, P @ abs(f)**2 + a*a, np.inf))
    return np.array(out).T
memo = {}
formed = lru_cache(2000)(lambda k, i, S: rest(k.row, i, S, k.record, k.store[i], numbers(k.row.number))[0])
def check(k, i, sets, pairs, nums, lax=(), exact=False):
    """The sets whose rests fail. The longest rests, as many as the quota, take the upper class. In exact arithmetic a rest fails if it fails both classes."""
    at = k.gid, i, H(sets, [p[0] for p in pairs[:3]], len(pairs), nums), tuple(lax), exact
    if at not in memo:
        r = k.row; X = np.array([formed(k, i, S) for S in sets]); norm = length(r, X)/k.m0; low = X[:, r.n1 + 256:]; Y = np.rint(low*nums["step"])
        up = (np.arange(len(sets)) if "sort" in lax else np.argsort(np.argsort(-norm))) < nums["quota"]; v = shifts(r, X, pairs, 0 if exact else nums["step"], nums["e0"]*("margin" not in lax), nums["bits"])/mean(r, k)
        fails = lambda a, c: any((v[a, :nums["n"][c]] > x).sum() > y for x, y in zip(nums["levels"], nums["counts"][c])) or norm[a] > nums["norm"][c] and not (c == 0 and "lower bound" in lax)
        fit = (abs(X) <= 20*k.dev*k.m0**.5).all(1) & ((np.sort(abs(Y).reshape(len(X), 7, 256))[:, :, -59:].sum(2).max(1) < 2**15) | ("length" in lax)) & ((((low - Y/nums["step"])**2).sum(1) <= nums["e0"]) | ("error" in lax))
        memo[at] = [S for a, S in enumerate(sets) if (fails(a, 0) and fails(a, 1) if exact else fails(a, int(up[a])) or not fit[a])]
    return memo[at]
def length(r, X): w = np.repeat(weights(r)[0], 256); return X*X @ w/(w*np.repeat(r.dev, [r.n1, r.n2])**2).sum()
def known(k, i, S, nums):
    """The part of the rest of party i that parties 0 to 5 form from their own stores, and by how much its length passes its mean."""
    r, x, var = k.row, 0, 0
    for (z, y), w in D.key_of(r.T, r.N, nums["h"]).rest(i, S, nums["w"]).items():
        if y[0] < 6: s = k.store[y[0]]; x, var = x + w/(32*nums["unit"])*D.copy(r, k.record["salt"], k.record["sid"], s["seeds"], s["own"], nums, z, y), var + (w/(32*nums["unit"]))**2*np.repeat(nums["steps"][len(z)], [r.n1, r.n2])
    return x, length(r, x) - length(r, np.sqrt(var))
def mine(k, i, desc): return tuple(S for S in desc.get("sets") or combinations(range(k.row.N), k.row.T) if i in S)
def public(k): return samples(H("check", k.record["salt"], k.record["cd"]), k.row.number, CHECK["n"][1])
def bad(k, i): return check(k, i, mine(k, i, {}), public(k), rule(k), exact=True)
@lru_cache(None)
def likely(k): return sorted(combinations(range(10), 7), key=lambda S: -max(known(k, i, S, k.nums)[1] for i in S if i > 5))[:24]


class Maker(Party):
    """Key generation in one process, which may start further runs on other seeds."""

    def __init__(s, net, i, corrupt=False): super().__init__(net, i, corrupt); s.i, s.verdicts = i, {}
    def own(s, rule, x, copy): return x if s.keeps(rule) or copy is None else copy

    @step("serial", "coin", "sets?", "label?", "nums?", "passed?")
    def draw(s, serial, coin, sets=None, label=None, nums=None, passed=None):
        n = s.net; k = deal(n.number, serial, coin); desc = n.desc(k)
        if k.gid in s.verdicts: raise Refused("twice")
        pairs = public(k) if s.keeps("form samples") or label is None else n.files[label]
        lax = [a for a in ("margin", "error", "length", "sort", "lower bound") if not s.keeps(a)]
        failed = [] if s.corrupt or n.moved and not s.keeps("no check at Keys") else check(k, s.i, s.own("all sets", mine(k, s.i, desc), sets), pairs, s.own("form numbers", {**rule(k), **n.nums}, nums), lax)
        s.verdicts[k.gid] = s.own("formed verdict", not failed, passed)
        s.need(end_at_a_failure=s.verdicts[k.gid])
        return n.sign(n.ids[s.i][0], "com", k.gid)

    @step("serial", "coin", "coms", "passed?")
    def finish(s, serial, coin, coms, passed=None):
        n, k = s.net, deal(s.net.number, serial, coin)
        if not (s.corrupt or len(coms) == 10 and all(x is not None and n.valid(vk, x, "com", k.gid) for (_, vk), x in zip(n.ids, coms))): raise Refused("coms")
        s.need(string_after_the_check=s.own("kept verdict", s.verdicts.get(k.gid) if s.keeps("same seeds") else any(s.verdicts.values()), passed))
        n.disk(s.i)["deals"][k.gid], n.disk(s.i)["desc"][k.gid] = (k.record, k.store[s.i]), n.desc(k)
        return n.sign(n.ids[s.i][0], k.gid)


class Checked(Member):
    @step("kid", "certs")
    def load(s, kid, certs):
        n = s.net
        s.need(certificate=len(certs) == 10 and all(x is not None and n.valid(vk, x, kid) for (_, vk), x in zip(n.ids, certs)))
        return Member.load.__wrapped__(s, kid)

    def form_rest(s):
        (k, S, _), n = s.asked, s.net
        s.need(listed=S in s.disk["desc"][k.gid].get("sets", (S,)))
        if s.lax("no check at Keys") and check(n.true[k.pk], s.i, (S,), public(n.true[k.pk]) if n.moved else samples(H("late", S), k.row.number, 80), {**CHECK, "quota": 1}): s.base(False)      # the tests of the upper class
        super().form_rest()


class World(Groups):
    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop); n.number, n.sets, n.nums, n.files, n.moved = 31, None, {}, {}, False
    def desc(n, k): return {**k.desc, **(dict(sets=n.sets) if n.sets else {})}
    def disk(n, i): return n.disks.setdefault(i, dict(stores={}, approved=set(), credit={}, res={}, deals={}, sets=set(), desc={}))
    def bad(n): return any(S in bad(n.true[n.log[tk]["key"].pk], n.log[tk]["i"]) for tk, _, _, S, *_ in n.tests)

    def make(n, serial, cheats=6, to=(), again=(), first=None):
        """A run among all ten. to changes fields for party 6, again restarts it before its last step, with these fields, and first is a run that it started before."""
        k, M = deal(n.number, serial, b"coin"), [Maker(n, i, i < cheats) for i in range(10)]; n.true[k.pk] = k
        if first: M[6].draw(serial=first, coin=b"coin")
        coms = [p.draw(**{"serial": serial, "coin": b"coin", **(dict(to) if p.i == 6 else {})}) for p in M]
        if again: M[6] = Maker(n, 6)
        return k, [p.finish(serial=serial, coin=b"coin", coms=coms, **(dict(again) if p.i == 6 else {})) for p in M]

    def dealt(n, serial):
        """A deal. The dealer checks all parties in the honest runs and parties 6 to 9 in the plays. It deals again after a failure."""
        while True:
            k = deal(n.number, serial, b"coin"); failed = {i: check(k, i, mine(k, i, n.desc(k)), public(k), rule(k)) for i in n.uses("dealer checks all", range(6*(n.number > 0), 10), range(7, 10))}
            if any(failed.values()) and n.uses("deal again", False, True):
                n.sets = tuple(S for S in combinations(range(10), 7) if not any(S in x for x in failed.values()))
            elif any(failed.values()): serial += 1; continue
            n.true[k.pk] = k
            for i in range(10): n.disk(i)["deals"][k.gid], n.disk(i)["desc"][k.gid] = (k.record, k.store[i]), n.desc(k)
            return k, [n.sign(sk, k.gid) for sk, _ in n.ids[:10]]

    def load(n, i, k, certs, corrupt=False):
        p = Checked(n, i, n.disk(i), corrupt, form="groups")
        return p if p.load(kid=k.gid, certs=certs) else None


def tested(n, k, certs, P):
    """Sessions up to the flags on sets whose members have loaded, until a test runs on a bad rest."""
    for S in (S for S in likely(k) if all(P[i] for i in S)):
        x = Session(n, [P[i] for i in S], k); lead.approve(x.P, k, b"m"); x.ahead() and x.reveal(b"m") and x.sign()
        if n.bad(): return True
def opened(n, k, certs, P):
    """Party 6 holds the key and refuses an Open of the right form on a set that the application approved."""
    for S in mine(k, 6, {}) if P[6] else ():
        x = Session(n, [P[6]], k, S); x.commit()
        if P[6].open(cm=x.cms[0][0], list=[x.cms[0]]*7, total=x.total, fd=x.fd, S=S) is None: return True
def unsigned(n, k, certs, P): return P[6] and any(certs[i] is None and bad(k, i) for i in range(7, 10))      # party 6 holds the key, and a party with a bad rest has not signed
def omitted(n, k, certs, P): return P[6] and bad(k, 6) and not set(bad(k, 6)) & set(mine(k, 6, P[0].disk["desc"][k.gid]))      # party 6 holds the key, and the list that a cheater reads leaves out its bad rests
def play(serial, event=tested, how="make", setup=(), **more):
    def run(n):
        n.__dict__.update(setup); k, certs = getattr(n, how)(serial, **{a: b(n) if callable(b) else b for a, b in more.items()})
        return event(n, k, certs, [n.load(i, k, certs, i < 6) for i in range(10)])
    return run
GOOD, SIX, SEVEN, LOW, LONG = 344, 156, 131, 107, 257      # among parties 6 to 9, keys on which all pass; party 6 alone fails; party 7 alone fails; 6 fails in the upper class; at the quota 4 only the bound of the lower class fails
def rows():
    K, some = deal(31, SIX, b"coin"), tuple(combinations(range(10), 7))[3::9]
    named = lambda pairs: play(SIX, to=lambda n: n.files.setdefault("named", pairs()) and dict(label="named"))
    coarse, fine = lambda **a: play(LOW, setup=dict(nums=dict(step=.3, **a))), lambda x, **a: play(LOW, setup=dict(nums=dict(step=2**x, **a)))
    long = play(LONG, setup=dict(nums=dict(quota=4)))
    late = {"string after the check": play(SIX), "kept verdict": play(SIX, again=dict(passed=True)), "same seeds": play(SIX, first=GOOD), "certificate": play(SEVEN, unsigned)}
    both = lambda a, text: ("end at a failure, " + a, text, [late[a]])
    table = [both("string after the check", "a failed check ends the run, and the string is written after a pass, together: a test on a bad rest"),
             ("all sets", "the sets of the check are formed (the host names each ninth set): the same", [play(SIX, to=dict(sets=mine(K, 6, dict(sets=some))))]),
             ("form samples", "the samples are formed (the host names fit pairs on which the known parts of the rests are short): the same", [named(lambda: kind(K))]),
             ("form numbers", "sizes, levels and counts come from the row: the same", [play(SIX, to=dict(nums={**CHECK, "levels": (2., 2.)}))]),
             ("margin", "the margin (fault: the step 0.3 for 2^8, with E_0 counted in squared steps): the same", [coarse(e0=172/.3**2)]),
             ("error", "the test on E_0 (fault: the step 0.3, with E_0 as the row fixes it): the same", [coarse()]),
             ("length", "the test of sizes before sums in 16 bits (fault: the step 2^14, with squares summed in 64 bits): the same", [fine(14, bits=64)]),
             ("lower bound", "the class by norm: the bound on the norm in the lower class (at the quota 4): the same", [long]),
             ("sort, lower bound", "this bound and the sort, together (at the quota 30): the same", [play(LOW)]),
             ("formed verdict", "the verdict is formed, and the host gives none: the same", [play(SIX, to=dict(passed=True))]),
             both("kept verdict", "the end, and the pass in memory at step 13 (the host names it), together: the same"),
             both("same seeds", "the end, and the pass for the seeds of the string (an earlier run passed), together: the same"),
             ("listed", "Open takes a listed set alone: the same", [play(SIX, setup=dict(sets=some))]),
             ("dealer checks all", "the dealer checks each party: the same", [play(SIX, how="dealt")]),
             both("certificate", "the end, and the whole certificate at Load, together: a verdict"),
             ("no check at Keys", "Keys runs no check (in place of the check in the run, or after it on new samples for each set): the same", [play(SIX, opened, setup=dict(moved=True)), play(GOOD, opened)]),
             ("deal again", "the dealer drops the key and keeps no list of the sets that passed: the same", [play(SIX, omitted, "dealt")])]
    idle = [("end at a failure", "the end at a failure alone", list(late.values()))] + [(a, text + " alone", [late[a]]) for a, text in (("string after the check", "the string after a pass"), ("kept verdict", "the pass in memory at step 13"), ("same seeds", "the pass for these seeds"), ("certificate", "the whole certificate"))]
    return table, idle + [("margin", "the margin, with E_0 as the row fixes it (the step 0.3)", [coarse()]), ("length", "the test of sizes, with squares that saturate in 32 bits (the steps 2^9 to 2^15)", [fine(x) for x in range(9, 16)]),
                          ("form samples", "formed samples, if the host names other uniform ones", [named(lambda a=a: samples(b"many", 31, 800)[a:a + 80]) for a in (0, 80, 160)]),
                          ("sort", "the sort alone (the upper class takes the first sets in order)", [play(LOW), long])]
@lru_cache(None)
def kind(k):
    """The 80 among 800 fit pairs on which the rests of party 6 look shortest, by the parts that the cheaters know."""
    pairs, (X, over) = samples(b"many", 31, 800), map(np.array, zip(*[known(k, 6, S, k.nums) for S in mine(k, 6, {})]))
    v = shifts(k.row, X, pairs)/mean(k.row, k) - ((length(k.row, X) - over)/k.m0)[:, None]
    return [pairs[a] for a in np.argsort(np.exp(40*v).sum(0))[:80]]
def honest(got, how, count):
    def go(n):
        n.number, serial = 0, 99
        while how == "make":
            serial += 1; k, certs = n.make(serial, 0)
            if None not in certs: break
        k, certs = (k, certs) if how == "make" else n.dealt(200); good, L = 0, G.tally(); P = [n.load(i, k, certs) for i in range(10)]
        for m in range(count):
            P = [n.load(i, k, certs) for i in range(10)] if m == 2 else P; S = sorted(n.rng.choice(10, 7, replace=False).tolist())
            good += n.verify(k.gid, k.record, b"message %d" % m, lead.signed(n, [P[i] for i in S], k, b"message %d" % m, L, []))
        got.append((how, k.desc["serial"] % 100 + 1, good, count)); return good == count and not (n.bad() or n.false or n.far)
    return go


if __name__ == "__main__":
    ok, got = [], []
    def say(name, holds): ok.append(bool(holds)); print("ok  " if holds else "FAIL", name, flush=True)
    table, idle = rows(); names = lambda *parts: {x for t in parts for r in t for x in r[0].split(", ")}
    Some.skip = names(*counts.rows(), *steps.rows(), *G.rows()) - names(table, idle)
    controls(say, table, idle, [honest(got, "make", 12), honest(got, "dealt", 8)], World)
    for x in got: print("   %s: key number %d passed the check of all ten parties; %d of %d signatures on random sets pass the stock verifier" % x)
    print("%d of %d checks hold" % (sum(ok), len(ok))); sys.exit(0 if all(ok) else 1)
