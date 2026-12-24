"""Freshet: how many blocks cheaters keep out, and how long finality lags, under the rule of retirement.

Run: python3 attacks-freshet-retirement.py
Models: section 5 of the specification on timely links, view by view, with leaders in turn. One epoch has one session or
two in a row, and each has a corrupt coordinator, which left f honest parties out or spoiled entries of its table.
Votes, rows and signatures are counted by their senders, and cryptography is ideal. All honest parties know how each
earlier view ended. In each view the cheaters choose what they send, and whether its entry was spoiled.
Method: a search over all places and moves of the cheaters at N = 4 and 7, and one fixed strategy at all sizes.
The rule reads the last N views alone, so the search takes sessions of one to three turns.
Control: all honest parties hold a sound table. A variant of the rule counts failed views in a row, not in a turn.
"""
from functools import lru_cache
from itertools import combinations
from multiprocessing import get_context

FINAL, OPEN, SKIPPED = "final", "open", "skipped"


class Game:
    def __init__(self, n, bad, cheat, ends, turn=True):
        """cheat is "left out", "spoiled" or None. Session s serves the views below ends[s], from view 0 on."""
        self.n, self.bad, self.cheat, self.ends, self.turn = n, bad, cheat, ends, turn
        self.f = (n - 1) // 3
        self.t, self.m = n - self.f, min(self.f + 1, max(4, -(-self.f // 2)))
        self.out = self.f if cheat == "left out" else 0

    def session(self, view):
        return next((s for s, end in enumerate(self.ends) if view < end), None)

    def calls(self, s, view, past):
        """The honest signatures on a retirement of s, once the views before this one have ended as in past."""
        own = [how for back, how in enumerate(reversed(past), 1) if view >= back and self.session(view - back) == s]
        if not self.turn:
            own = own[: own.index(FINAL)] if FINAL in own else own
        counted = own.count(SKIPPED) > self.f or len(own) - own.count(FINAL) >= self.f + self.m
        return self.n - self.f if counted else self.out

    def moves(self, view, called, retired):
        """Each way in which the view can end, with the sessions that are then retired."""
        s, honest, found = self.session(view), self.n - self.f, set()
        records = view % self.n not in self.bad and s in called
        locked = s is not None and s not in retired and not records
        voters = honest - self.out * locked
        for proposes in {True, view % self.n not in self.bad}:
            for first in (0, self.f):
                for second in (0, self.f):
                    for spoiled in {False, locked and self.cheat == "spoiled"}:
                        if not proposes or voters + first < self.t:
                            found.add((SKIPPED, retired))
                        else:
                            how = OPEN if spoiled or voters + second < self.t else FINAL
                            found.add((how, retired | {s} if records else retired))
        return found

    def after(self, view, past, called, how):
        past += (how,)
        more = {s for s in range(len(self.ends)) if self.calls(s, view + 1, past) > self.f}
        return past[1 - self.n :], called | more

    def best(self, views, gain, spared):
        """The most that gain(view, how, running) sums to, over all moves that bring no call on the sessions spared."""

        @lru_cache(None)
        def value(view, past, called, retired, running):
            if called & spared:
                return -10**6
            if view == views:
                return 0
            return max(
                add + value(view + 1, *self.after(view, past, called, how), then, still)
                for how, then in self.moves(view, called, retired)
                for add, still in gain(view, how, running)
            )

        return value(0, (), frozenset(), frozenset(), 0)

    def play(self, views, pick, spared):
        """The ends of all views, if the cheaters take the first of pick(view) that brings no call on those spared."""
        past, called, retired, ends = (), frozenset(), frozenset(), []
        for view in range(views):
            moves = dict(self.moves(view, called, retired))
            safe = lambda how: how in moves and not self.after(view, past, called, how)[1] & spared
            how = next(how for how in pick(view) if safe(how))
            (past, called), retired = self.after(view, past, called, how), moves[how]
            ends.append(how)
        return ends


def barred(n, bad, start):
    """Counts the skipped views of honest leaders in the turn from this view on."""
    return lambda view, how, _: [(how == SKIPPED and view % n not in bad and start <= view < start + n, 0)]


def lag(view, how, running):
    """Counts one row of views with no finalization: 0 before it, 1 in it, 2 after it."""
    if how == FINAL or running == 2:
        return [(0, 2 if running else 0)]
    return [(1, 1)] if running else [(1, 1), (0, 0)]


def longest(ends):
    return max(len(row) for row in "".join("." if how == FINAL else "x" for how in ends).split("."))


def search(job):
    n, bad, cheat, ends = job
    last = frozenset({len(ends) - 1})
    kept = max(Game(n, bad, cheat, ends).best(start + n, barred(n, bad, start), last) for start in range(n, 2 * n + 1))
    return kept, Game(n, bad, cheat, ends).best(ends[-1], lag, last)


print("search over all places and moves; the last session is never called on")
for n in (4, 7):
    f, m = (n - 1) // 3, Game(n, (), None, ()).m
    print(f"N = {n}: f = {f}, 2f + 1 = {2 * f + 1}, f + m - 1 = {f + m - 1}, 2(f + m) - 1 = {2 * (f + m) - 1}, 3f + 2m - 1 = {3 * f + 2 * m - 1}")
    for cheat in ("left out", "spoiled", None):
        for ends in ((3 * n,), (2 * n, 3 * n)):
            with get_context("fork").Pool(4) as pool:
                found = pool.map(search, [(n, frozenset(c), cheat, ends) for c in combinations(range(n), f)])
            kept, late = map(max, zip(*found))
            print(f"  {cheat or 'control'}, {len(ends)} session(s): {kept} honest blocks kept out in a turn, lag {late}")

print("one strategy: fail each view from a chosen start, unless that brings a call on the last session (8N views, or 4N and 4N)")
for n in (4, 7, 10, 25, 100):
    f = (n - 1) // 3
    m = Game(n, (), None, ()).m
    honest_first = lambda bad, start: lambda v: (SKIPPED, FINAL) if v >= start and v % n not in bad else (FINAL,)
    spread, row = frozenset(range(2, 3 * f, 3)), frozenset(range(n - f, n))
    ends = Game(n, spread, "left out", (8 * n,)).play(8 * n, honest_first(spread, 0), {0})
    turns = {ends[k : k + n].count(SKIPPED) for k in range(0, 8 * n, n)}
    rows = Game(n, spread, "left out", (8 * n,), turn=False).play(8 * n, honest_first(spread, 0), {0})
    calm = Game(n, spread, None, (8 * n,)).play(8 * n, honest_first(spread, 0), {0}).count(SKIPPED)
    middle = frozenset(range(f))
    two = Game(n, middle, "left out", (4 * n, 8 * n)).play(5 * n, honest_first(middle, 4 * n - f - 1), {1})
    fail = lambda start: lambda v: (OPEN, SKIPPED, FINAL) if v >= start else (FINAL,)
    one = longest(Game(n, spread, "spoiled", (8 * n,)).play(8 * n, fail(n), {0}))
    lags = [longest(Game(n, bad, "spoiled", (4 * n, 8 * n)).play(6 * n, fail(4 * n - back), {1})) for bad, back in ((spread, f + m), (row, 2 * f + m))]
    print(
        f"N = {n}: kept out in each turn {sorted(turns)} (control {calm}; variant {rows[n : 2 * n].count(SKIPPED)}),"
        f" across two sessions {two[4 * n - f - 1 : 5 * n - f - 1].count(SKIPPED)} of {2 * f + 1};"
        f" lag {one}, across two {lags[0]}, with the cheaters leading the last views of the first {lags[1]}"
    )
