"""Rime with earned responses where its changes meet, as messages between parties, for the stock ML-DSA-87 verifier (proofs/rime-earned-nearer.md, "The join" and the end of "Rows and prices").

Run: python3 earned_nearer_join_toy.py   (about four minutes)

A dealt key on chained seeds has a menu of rows with lists, checks and multipliers. The file holds two vectors, and the pick ranks by admission.
Real: seeds, copies, rests, samples, multipliers, sessions and the verifier. Ideal: hashes, the dealer and its links. Draws and determinants are in floating point, a check has one class, and rows are not priced.
Plays run at 7 of 10 on groups of two, where parties 0 to 5 cheat and the dealer checks the four holders. Each must show nothing under all rules, and its event with the rule of its row dropped.
The numbers of the keys are chosen so that a rest fails where a play needs it. The cheaters read messages and their own stores. Where a play needs a set with such a rest, they try up to 24 sets.
At Commit one test of the size, the list and the approval stands for the test before Keys and for that in Keys.
Events are read from true values. A rest is "bad" if it fails the samples of its row in exact arithmetic. The rules of the single changes are played in their own toys.
"""
import sys
from functools import lru_cache
from itertools import combinations

from _earned_join_toy import ROWS, WAY, P, Round, World, deal
from _inputs_kit import controls
from _rime_earned_counts import take
from _rime_earned_lead import approve, signed
from rime_earned_groups import tally

import _rime_earned_lead as lead
lead.Run = Round
SEVEN, EIGHT, HOLDERS = list(combinations(range(10), 7)), list(combinations(range(10), 8)), range(6, 10)
LONE, PAIR, TWO = SEVEN[0], tuple(range(8)), (0, 1, 2, 3, 4, 6, 7)
LISTS = ((80, tuple(SEVEN[0:110:9])), (84, tuple(SEVEN[4:110:9])))
MORE = LISTS + ((82, (PAIR,)),)      # a list under a row on all sets
OTHER = 24      # at this number the keys with a missing or an empty list pass the check, and have a bad rest among the sets that are tried
def tried(a, sets): return lambda k: k.likely(a, sets)[:24]
def failing(k, a, part=0, sets=None): return [S for i in HOLDERS for S in k.fails(a, i, [S for S in sets if i in S] if sets else k.sets(a, i), exact=True)[part]]
def refused(k): return {a for a in (80, 82, 84) if any(x for i in HOLDERS for x in k.fails(a, i, k.sets(a, i)))}
outside = lambda a: tried(a, [S for S in SEVEN if S not in dict(LISTS)[a]])
WANT = dict(good=lambda k: not refused(k) and all(failing(k, a, b, outside(a)(k)) for a, b in ((80, 0), (80, 1), (84, 0))), crossed=lambda k: not refused(k) and failing(k, 84, 0, dict(LISTS)[80]),
            eight=lambda k: refused(k) == {82} and failing(k, 82, 0, tried(82, EIGHT)(k)), peaked=lambda k: refused(k) == {80} and failing(k, 80, 1) and not any(k.fails(80, i, k.sets(80, i))[0] for i in HOLDERS))
WANT["more"] = WANT["eight"]
@lru_cache(None)
def serial(name): return next(s for s in range(dict(good=39, crossed=56, eight=6, more=10, peaked=171)[name], 400) if WANT[name](deal(9, s, MORE if name == "more" else LISTS)))      # the first key from this number on that suits the play


def session(n, k, P_, a, S, to=(), allow=True, rows=()):
    """One session up to the responses. to changes fields of a step for all honest parties, and rows names another row to a party."""
    for i in S:
        P_[i] = P_.get(i) or n.start(i, [k], i < 6)
    if any((i, k.gid) not in n.loaded for i in S):
        return
    x, at = Round(n, [P_[i] for i in S], k.at(a), allow=allow), lambda step: {i: dict(to).get(step, {}) for i in S if i > 5}
    approve(x.P, k, b"m")
    [p.disk["sets"].add((k.gid, TWO)) for p in x.P]
    if x.commit({**at("commit"), **{i: dict(row=b, S=None) for i, b in dict(rows).items()}}) and x.open(at("open")) and x.steer() and x.refine() and x.reveal(b"m") and x.sign():
        [take(x, at=b) for b, i in enumerate(S) if i > 5]


def play(event, a, S, key="good", lists=LISTS, first=None, wave=False, allow=True, rows=(), tries=1, **to):
    def run(n):
        n.holders, n.wave, P_ = set(HOLDERS), wave, {}
        k = n.dealt(9, OTHER if key == "other" else serial(key), lists, HOLDERS)
        if k is None:
            return False
        if first:
            session(n, k, P_, first, LONE)
        for s in S(k) if callable(S) else [S] * tries:
            session(n, k, P_, a, s, to, allow, rows)
            if event(n, k):
                return True
    return run


def barred(n):
    """Party 6 holds the key and takes a Commit on row 81, but none on row 82, where a holder has a bad rest."""
    k = n.dealt(9, serial("eight"), LISTS, HOLDERS, True)
    p, n.caller = n.start(6, [k]), "lead"
    return p.commit(gid=k.gid, row=81) is not None and p.commit(gid=k.gid, row=82) is None and failing(k, 82)


flag = lambda name: lambda n, k: getattr(n, name)
bad, harm = flag("bad"), lambda n, k: n.bad or n.peaked or n.skew or n.lean or n.long or n.far or n.off() or n.uncovered() or n.twice() or any(n.over(i, k) for i in HOLDERS)


def rows():
    wide, empty = (LISTS[0], (84, LISTS[1][1] + (PAIR,))), (LISTS[0], (84, ()))
    bare = play(bad, 84, tried(84, SEVEN), "other", lists=empty)
    missing = [play(bad, 84, tried(84, SEVEN), "other", lists=LISTS[:1]), play(bad, 80, tried(80, SEVEN), "other", lists=LISTS[1:])]
    unnamed = lambda event: [play(event, a, LONE, commit=dict(S=None)) for a in (80, 83)]
    table = [("list for each listed row, empty list serves no set", "a missing list (row 84, row 80) is refused and serves no set, together: a test on a bad rest", missing),
             ("rows to check", "the dealer checks each row that has a check: the same, at another size", [play(bad, 82, tried(82, EIGHT), "eight")]),
             ("numbers of the row", "each row is checked on its own levels (row 82 for 8 signers took those of row 80 for 7): the same", [play(bad, 82, tried(82, EIGHT), "eight")]),
             ("spectral test in the check", "(E3) joins the check: a nonce on a rest over the bounds", [play(flag("peaked"), 80, tried(80, LISTS[0][1]), "peaked")]),
             ("one verdict", "one verdict for all rows (the dealer kept a key that failed one row and marked nothing): a test on a bad rest", [play(bad, 82, tried(82, EIGHT), "eight")]),
             ("one verdict", "the same rule (the dealer kept this key and barred the row): a verdict under a live key", [barred]),
             ("S with a multiplier, set of Commit, multiplier of the state", "Commit names the set on a row with a multiplier, (C1''), and Refine reads the multiplier of the state, together: a plain test at its M", unnamed(flag("skew"))),
             ("size at Commit, size at Open", "the size of the row at Commit and Open, together: a test leaves a part of the hidden key", [play(flag("lean"), 85, LONE)]),
             ("listed at Commit, listed at Open", "the list of the row at Commit and Open, together: a test on a bad rest", [play(bad, 80, outside(80))]),
             ("size at Open", "the size at Open, with no multiplier: a test leaves a part of the hidden key", [play(flag("lean"), 82, LONE)]),
             ("listed at Open", "the list at Open, with no multiplier: a test on a bad rest, also on a set of another list", [play(bad, 84, outside(84)), play(bad, 84, tried(84, LISTS[0][1]), "crossed")]),
             ("row of the state at Open", "size and list come from the row of the state: the same two", [play(bad, 84, outside(84), open=dict(row=81)), play(flag("lean"), 82, LONE, open=dict(row=81))]),
             ("pass under row", "a pass is kept under its row (fault in the rest, on a row with no check): a nonce on a rest over the bounds", [play(flag("peaked"), 83, LONE, first=81, wave=True)]),
             ("set of Commit", "(C1'') the set at Open is that of Commit: a test leaves a part of the hidden key", [play(flag("lean"), 83, LONE, commit=dict(S=TWO))]),
             ("approval at Commit", "the approval at Commit: a rest is drawn for a set that nobody approved", [play(flag("unasked"), 83, LONE, allow=False)]),
             ("size at Commit", "the size at Commit: a rest on the weights of a larger row stays in memory, and the row of the set tests on it", [play(flag("lean"), a, LONE, first=85) for a in (81, 83)]),
             ("listed at Commit", "the list at Commit: a nonce on a rest over the bounds", [play(flag("peaked"), 80, outside(80))]),
             ("list not empty, empty list serves no set", "an empty list is refused and serves no set, together: a test on a bad rest", [bare]),
             ("view row", "the view hashes the row: a holder with a multiplier and one with none answer one attempt", [play(lambda n, k: n.joined(), 83, TWO, rows={7: 81}, tries=3)])]
    idle = [("S with a multiplier", "the refusal of a Commit with no set, on a row with a multiplier", unnamed(harm)), ("S with a multiplier, set of Commit", "this and (C1''), on a Commit with no set", unnamed(harm)),
            ("S with a multiplier, multiplier of the state", "this refusal and that of Refine, on a Commit with no set", unnamed(harm)),
            ("sizes in lists", "the sizes of listed sets", [play(harm, 84, PAIR, lists=wide)]), ("no S without one", "the refusal of a set at Commit on a row with no multiplier", [play(harm, 81, LONE, commit=dict(S=PAIR))]),
            ("list not empty", "the refusal of an empty list alone", [bare]), ("empty list serves no set", "the reading of an empty or missing list alone", [bare, *missing]),
            ("list for each listed row", "the refusal of a missing list alone, or of a list under a row on all sets", [*missing, play(harm, 82, tried(82, EIGHT), "more", lists=MORE)]),
            ("size at Open, listed at Open", "size and list at Open, on a row with a multiplier", [play(harm, 85, LONE), play(harm, 80, outside(80))])]
    return table, idle


def runs(got, plan):
    """Honest runs on one key. The rows take turns, each signature has a random set (from the list, if there is one), and all parties start again at the fourth."""
    def run(menu, count, listed):
        def go(n):
            t, N, h, rs = P.MENUS[menu]
            some = lambda size: tuple(sorted(n.rng.choice(N, size, replace=False).tolist()))
            lists = tuple((a, tuple(sorted({some(t) for _ in range(listed)}))) for a in rs if WAY[a]["listed"])
            k = n.dealt(menu, 1, lists, range(N))
            L, good, P_ = {a: tally() for a in rs}, dict.fromkeys(rs, 0), [n.start(i, [k]) for i in range(N)]
            for m in range(count * len(rs)):
                P_, a = [n.start(i, [k]) for i in range(N)] if m == 3 else P_, rs[m % len(rs)]
                S = dict(lists)[a][m // len(rs) % len(dict(lists)[a])] if WAY[a]["listed"] else some(ROWS[a][2])
                sig = signed(n, [P_[i] for i in S], k.at(a), b"message %d" % m, L[a], [])
                good[a] += n.verify(k.gid, k.record, b"message %d" % m, sig) and not n.verify(k.gid, k.record, b"another", sig)
            for a in rs:
                r, w = k.at(a).row, WAY[a]
                got.append((t, N, h, max(len(x["seeds"]) for x in k.store), n.deals, r.size, "listed sets" if w["listed"] else "all sets" if w["check"] else "none", w["mult"], r.M, r.pick[1], r.pick[0], good[a], count, L[a]["attempts"] / count, n.picked[1] / n.picked[0]))
            return all(x == count for x in good.values()) and not (any(n.over(i, k) for i in range(N)) or n.off() or n.uncovered() or n.twice() or n.false or n.far or n.bad or n.peaked or n.skew)
        return go
    return [run(*x) for x in plan]


if __name__ == "__main__":
    ok, got = [], []

    def check(name, holds):
        ok.append(bool(holds))
        print("ok  " if holds else "FAIL", name, flush=True)
    table, idle = rows()
    controls(check, table, idle, runs(got, [(7, 5, 6), (8, 3, 3)][:int(sys.argv[1]) if len(sys.argv) > 1 else 2]), World)
    check("the limit on faults: on a row with a check the same fault in a rest passes all rules, and a nonce is drawn on a rest over the bounds", play(flag("peaked"), 80, LONE, wave=True)(World()))
    for x in got:
        print("   %d of %d, groups of %d on %d stored seeds at most, deal %d | %d sign, check %s, multiplier %d, M %g, pick %d of %d: %d of %d pass the stock verifier, at %.1f attempts | picks admitted on this key %.2f" % x)
    print("%d rows with %d plays, and %d idle rows" % (len(table), sum(len(x[2]) for x in table), len(idle)))
    print("%d of %d checks hold" % (sum(ok), len(ok)))
    sys.exit(0 if all(ok) else 1)
