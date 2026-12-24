"""Falls in Rime with earned responses, on dealt keys on small groups at the widths (0.7, 0.5), for the stock ML-DSA-87 verifier.

Run: python3 earned_adaptive_falls.py   (about three minutes)

It runs the processes of rime_earned_groups.py unchanged, but for one trial rule, tags on flags, and a name for the view in the label of a mask. A party that falls shows its store, and in some plays its states.
Keys, nonces, tests, masks modulo p' and signatures are at full size. The dealer, hashes, tags and samplers (rounded normals) are ideal, and the rows are not priced. Views and picks are public, and plays read them from states in place of a second hash.
"""
import sys
from itertools import combinations

import numpy as np

import _rime_earned_lead as lead
from _inputs_kit import H, controls, step
from _rime_capped_parts import Q, times
from _rime_earned_dealt import P1, SIZE, deal, lagrange
from _rime_earned_lead import approve, signed
from _rime_earned_members import Groups, Member, Session
from _rime_earned_public import ML, ONE, ROWS, centre, values



class Joined(Session):
    """Combine adds the offset before it centres modulo p', as the proof has it."""

    def summed(x, js, j):
        u = x.k.off(x.file, x.named[j], x.low[j])[0]
        return centre(sum(x.got[p.i, *js][j] for p in x.P) + u, P1), u
    def combine(x, js, j, pick=None): return x.k.combine(*(pick or x.picks()[j]), x.summed(js, j)[0])


lead.Run = Joined
ROWS.update({41: ("groups", 87, 7, 10, (106000, 36000, 16000, 55000), 34, (0.7, 0.5), 0, 1.2, 2, 3, 24, (8, 7), 8),
             42: ("groups", 87, 17, 25, (120000, 42000, 20000, 65000), 41, (0.7, 0.5), 0, 1.3, 30, 70, 560, (4, 3), 8),
             43: ("groups", 87, 7, 10, (106000, 34000, 15000, 55000), 27, (0.7, 0.5), 0, 1.28, 8, 1, 24, (1, 1), 1),
             44: ("groups", 87, 7, 10, (106000, 36000, 16000, 55000), 34, (0.7, 0.5), 0, 1.6, 8, 1, 24, (1, 1), 8)})
SIZE.update({41: 3, 42: 5, 43: 3, 44: 3})
NAMED = {"tags", "view in masks", "listed flags", "tags on flags"}
tally = lambda: dict.fromkeys(("attempts", "bytes", "live", "waits", "asked"), 0)


class Only(set):
    def add(s, x): return super().add(x) if x in NAMED else None


class Falls(Groups):
    full = True

    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.met = Only()


class Tagged(Member):
    """The trial rule: a signer responds only on flags that each co-signer has tagged toward it."""

    def bits(s, cm): return {l: H("bits", s.pair(s.states[cm]["key"], l), s.states[cm]["last"], s.i, l, sorted(s.states[cm]["flags"])) for l in s.states[cm]["S"] if l != s.i}

    @step("cm", "js", "flags")
    def respond(s, cm, js, flags):
        st = s.find(cm)
        others = [l for l in st["S"] if l != s.i]
        s.need(listed_flags=lambda: all(set(js) <= set(flags[l][0]) for l in others),
               tags_on_flags=lambda: all(flags[l][1] == H("bits", s.pair(st["key"], l), st["last"], l, s.i, flags[l][0]) for l in others))
        return Member.respond.__wrapped__(s, cm, js)


class Viewed(Member):
    """The label of a mask hashes the view while this rule stands."""

    @step("cm", "js")
    def respond(s, cm, js):
        st = s.find(cm)
        last, st["last"] = st["last"], s.net.uses("view in masks", st["last"])
        try:
            return Member.respond.__wrapped__(s, cm, js)
        finally:
            st["last"] = last


def flagged(n, k, S, cheats, kind=None, live=lambda x, i: x.live):
    """One session up to the flags. The cheaters tag the view of each honest signer, which is public."""
    P = [n.start(i, [k], i in cheats) for i in S]
    for p in P if kind else ():
        p.__class__ = kind
    approve(P, k, b"m")
    x = Joined(n, P, k)
    if not (x.ahead() and x.reveal(b"m", to={i: dict(live=live(x, i)) for i in S})):
        return None
    for a, t in zip(P, x.tags):
        t.update({p.i: H("tag", a.pair(k, p.i), p.states[c[0]]["last"], (a.i, p.i)) for p, c in zip(P, x.cms) if a.corrupt and p is not a})
    x.sign()
    return x


def joined(n, x, j, views):
    """Parties 5 and 6 answer. The cheaters strip the masks that they can form, add their own nonces and shares, and combine. Gives None if an answer is missing."""
    k, (w1, ct, c), z = x.k, x.picks()[j], x.k.off(x.file, x.named[j], x.low[j])[0]
    for i in (5, 6):
        if not isinstance(got := x.P[i].respond(cm=x.cms[i][0], js=[j]), dict):
            return None
        z = z + got[j] + sum(x.P[l].mask(k, i, H("mask", n.uses("view in masks", views[i]), j, ct)) for l in range(5))
    for l in range(5):
        z = z + x.P[l].states[x.cms[l][0]]["y"][j] + times(c - ONE, lagrange(range(1, 8), l + 1, 0) * k.store[l]["share"] % P1)
    sig = k.combine(w1, ct, c, centre(z, P1))
    return bool(sig) and n.verify(k.gid, k.record, b"m", sig)


def twins(signs=False, seen=None):
    """Two holders flag one input on two views, so that a set of T - 1 serves the proof only if it misses both. With signs a signature on this input must pass too.
    The row picks 1 of 1. The rank of a pick among k hashes the view, so it agrees on two views with chance 1/k. The sets that serve are a count on the two flags."""
    def play(n):
        k, S, C = deal(43), (0, 1, 2, 3, 4, 5, 6), {0, 1, 2, 3, 4}
        for _ in range(6):
            x = flagged(n, k, S, C, Viewed, lambda x, i: x.live[:-1] if i == 6 else x.live)
            if x and (both := set(x.flags.get(5, ())) & set(x.flags.get(6, ()))):
                a, b = (x.P[i].states[x.cms[i][0]] for i in (5, 6))
                said = {(5, a["last"]), (6, b["last"])}
                serve = [U for U in combinations(range(10), 6) if C <= set(U) and not any(all((i, v) in said for i in set(S) - set(U)) for v in (a["last"], b["last"]))]
                for j in sorted(both)[:4]:
                    if a["picks"][j][1] == b["picks"][j][1] and a["last"] != b["last"]:
                        got = not signs or joined(n, x, j, {5: a["last"], 6: b["last"]})
                        [] if seen is None else seen.append(got)
                        if got:
                            return len(serve) == 3
    return play


def waived(early, adds=True):
    """Party 6 refuses an attempt and falls, after the responses of party 5 or before them. The cheaters answer for it, and the stock verifier accepts.
    The coordinator adds the attempt to the list of party 6, under the tag that this party sent, or it hands on the true list."""
    def play(n):
        k, S = deal(44), (0, 1, 2, 3, 4, 5, 6)
        for _ in range(12):
            x = flagged(n, k, S, {0, 1, 2, 3, 4}, Tagged)
            js = sorted(set(x.flags[5]) - set(x.flags[6]) & x.P[6].states[x.cms[6][0]]["picks"].keys())[:3] if x and x.flags else []

            def fall():
                x.P[6].corrupt = True
                x.P[6].states[x.cms[6][0]]["flags"].update(js)
            if not js:
                continue
            if early:
                fall()
            told = {p.i: (sorted(p.states[c[0]]["flags"]), p.bits(c[0])) for p, c in zip(x.P, x.cms)}
            ask = lambda p, c, j: p.respond(cm=c[0], js=[j], flags={l: (sorted({*f, j}) if adds else f, t[p.i]) for l, (f, t) in told.items() if l != p.i})
            last = {j: ask(x.P[5], x.cms[5], j) for j in js}
            fall()
            for j in (j for j in js if isinstance(last[j], dict)):
                x.got.update({(p.i, j): last[j] if p.i == 5 else ask(p, c, j) for p, c in zip(x.P, x.cms)})
                if (sig := x.combine([j], j)) and n.verify(k.gid, k.record, b"m", sig):
                    return True
    return play


def pinned(n, k, S, stores):
    """After an honest signature: the nonce of each signer from its store and public values, as the adversary of the lower bound forms it."""
    P = [n.start(i, [k]) for i in S]
    approve(P, k, b"m")
    while True:
        x = Joined(n, P, k)
        x.ahead() and x.reveal(b"m") and x.sign()
        j = next((j for j in x.good[:1] if x.ask([j]) is True and x.combine([j], j)), None)
        if j is not None:
            break
    r, (_, ct, c), out = k.row, x.picks()[j], {}
    for a, i in enumerate(S):
        top, fine = k.pads(2, i, x.second[a])
        g = (x.sw[a][j] - k.pads(1, i, x.first[a])[j] - r.n * top[j]) % (16 * r.n) * r.step
        g[x.sets[j]] += centre(x.fines[a][j] - fine[j], r.nd) * r.fine
        y = x.got[i, j][j] - times(c - ONE, lagrange([l + 1 for l in S], i + 1, 0) * stores[i]["share"] % P1)
        for l in (l for l in S if l != i):
            v = values(2 ** 20, 1849, H("pair", k.gid, (min(i, l), max(i, l)), stores[i]["pair"][l]), H("mask", x.last, j, ct))
            y = y - (1 if i < l else -1) * v[v < P1][:r.n1]
        y = centre(y, P1)
        out[i] = y, centre(g - k.image(y), Q), g
    z = np.subtract(*x.summed([j], j))
    e = centre(k.image(z) - times(c - ONE, (k.t1 << 13) + k.t0) - sum(v[2] for v in out.values()), Q)
    size = max(max(abs(y).max() / np.sqrt(r.v1), (abs(m).max() - 2) / np.sqrt(r.vw)) for y, m, _ in out.values())
    found = np.concatenate([z - sum(v[0] for v in out.values()), -e - sum(v[1] for v in out.values())])
    return size, np.array_equal(found, times(c - ONE, k.s)), all(np.array_equal(out[p.i][0], p.states[cm[0]]["y"][j]) and abs(out[p.i][1] - p.states[cm[0]]["err"][j]).max() <= 2 for p, cm in zip(P, x.cms))


def runs(got, plan):
    def run(number, count):
        def go(n):
            k, good, L = deal(number), 0, tally()
            P = [n.start(i, [k]) for i in range(k.row.N)]
            for m in range(count):
                S = sorted(n.rng.choice(k.row.N, k.row.T, replace=False).tolist())
                sig = signed(n, [P[i] for i in S], k, b"message %d" % m, L, [])
                good += n.verify(k.gid, k.record, b"message %d" % m, sig) and not n.verify(k.gid, k.record, b"another", sig)
            got.append((k.row.T, k.row.N, k.nums["h"], k.row.M, good, count, L["attempts"] / count, L["bytes"] / count / 1e3))
            return good == count and not (any(n.over(i, k) for i in range(k.row.N)) or n.off() or n.uncovered() or n.twice() or n.false or n.far)
        return go
    return [run(*x) for x in plan]


if __name__ == "__main__":
    ok, got = [], []

    def check(name, holds):
        ok.append(bool(holds))
        print("ok  " if holds else "FAIL", name, flush=True)
    controls(check, [("tags", "(C9): two holders flag one input on two views, so 3 of 5 sets serve where the proof counts 4", [twins(), twins()]),
                     ("tags, view in masks", "(C9) and the view in masks, together: a signature on this input passes, a released win that these 3 sets serve", [twins(True), twins(True)]),
                     ("tags on flags", "tags on flags (a trial rule): a refusal is waived by a fall after the last honest response, on a list with the attempt added", [waived(False), waived(False)]),
                     ("listed flags", "its test that each list holds the attempt: the same, on the true list", [waived(False, False), waived(False, False)])],
             [("view in masks", "the view in masks alone", [twins(True), twins(True)])], runs(got, [(41, 12), (42, 2)]), Falls)
    seen = []
    alone = [twins(True, seen)(Falls(s, ["tags"])) for s in range(2)]
    check("with (C9) alone dropped both holders answer %d such attempts, and no sum passes, since their mask reads two views" % seen.count(False), not any(alone) and seen.count(False) > 9)
    early = [bool(waived(True)(Falls(s))) for s in range(2)]
    check("under the trial rule too, a fall before this response waives the refusal: %d of 2" % sum(early), all(early))
    k, other = deal(41), deal(41, 0, b"other")
    true = [pinned(Falls(s), k, S, k.store) for s, S in enumerate(((0, 1, 2, 3, 4, 5, 6), (1, 2, 4, 5, 7, 8, 9), (0, 2, 3, 5, 6, 8, 9)))]
    check("stores give each true nonce (its second part within 2), inside %.1f deviations, and the sum leaves c' s: %d of 3" % (max(x[0] for x in true), sum(x[1] and x[2] for x in true)), all(x[0] < 7.75 and x[1] and x[2] for x in true))
    false = pinned(Falls(9), k, (0, 1, 2, 3, 4, 5, 6), [other.store[i] if i == 3 else k.store[i] for i in range(10)])
    check("control seen to fail: with one store of another key the test meets %.0f deviations" % false[0], false[0] > 7.75 and not false[1] and not false[2])
    for x in got:
        print("   %d of %d, groups of %d, M %g: %d of %d pass the stock verifier; for each %.1f attempts opened, %.1f kB" % x)
    print("%d of %d checks hold" % (sum(ok), len(ok)))
    sys.exit(0 if all(ok) else 1)
