"""The rules on items (I1) to (I5) of proofs/cores.md and (J3) of proofs/cores-joined.md, searched over all schedules.

Run:  python3 cores_item_rules.py              (about four minutes)

Two honest parties hold one block. Batch 0 makes it, batches 1 and 2 carry it, and attempt b of batch b names it. The adversary orders all acts of
the functionality of section 1 on cores: join, enter, void, spoil, pass, fail, steps 7 and 8 on equal or split views, close, drop and restart.
Step 6 changes no item and is left out, and a second message is a fail, a drop or a close. The search visits each state that can be reached.
It looks for three harms, and under the rules as written also for a sentence of Lemma 1 that fails. Parts 2 and 3 drop rules and print a shortest
schedule for each harm. Of the fields that a party keeps with an item only the signer set varies. Key, places, preparers and the rule for openers stay
fixed, both parties prepare each batch, and no request names the block twice. The model has states and no values, so what a harm gives away is read from
the text. Each batch may be spoiled, as in the functionality. On the engine only a batch with a bare place can be (section 3 of the join).
"""
import sys
from collections import deque
from itertools import product

bad, BATCHES = [], range(3)
NONE, FREE, SPENT, DROPPED, HELPED, LOCKED, BOUND = 0, 1, 2, 3, 4, 10, 20      # the block at a party: LOCKED + b, BOUND + a, and HELPED at a helper
OUT, JOINED, ENTERED, PASSED, LOST, LOST_LATE = range(6)      # a party in a batch; LOST_LATE is a fail after its entry
AHEAD, READY, OPENED, CLOSED = range(4)      # a signer in an attempt; after its call of step 8 it counts as closed
NOBODY, ONE, ALL, NEVER = range(4)      # calls of step 7 or 8 in an attempt: none, one of two, all on one view, or no longer possible
TWICE, SHOWN, VOID = "two attempts read the block", "an attempt reads it, and a spoil shows it", "an attempt reads it, and a void attempt names it"
put = lambda t, i, v: t[:i] + (v,) + t[i + 1:]


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    if not holds:
        bad.append(name)


def search(sets, openers, drop=(), lemma=False):
    """sets: the honest signers of each batch. openers: those of them that open the block.
    Gives the number of states, a shortest schedule for each fault, and whether a carried block is ever read."""
    def faults(P, spoiled, void, read, calls, last):
        r = [a for a in BATCHES if read[a] == ALL]
        found = [TWICE] * (len(r) > 1) + [SHOWN] * bool(r and any(spoiled)) + [VOID] * bool(r and any(void))
        for a in BATCHES if lemma else ():
            if a != last and (a in r or (all(p[2][a] != OUT for p in P) and (calls[a] or any(P[i][3][a] in (READY, OPENED) for i in sets[a])))):
                found.append("a later batch goes on, and this attempt reads, is open or has a call of step 8")
            if calls[a] == ALL and a not in r:
                found.append("all call step 8 on one view, and the block is not read")
        return found

    def tidy(P, spoiled, void, read, calls, last):
        """Merges states with the same future: flags of a batch that nobody can pass any more move to the fourth place, and an opener that closed unopened ends the reading."""
        for b in BATCHES:
            if not any(p[2][b] in (OUT, JOINED, ENTERED) for p in P):
                P = tuple((x, k, put(runs, b, min(runs[b], LOST)), t) for x, k, runs, t in P)
                spoiled, void = (put(put(v, 3, 1), b, 0) if v[b] else v for v in (spoiled, void))
            shut = sum(P[i][3][b] == CLOSED for i in openers[b])
            if (read[b] == NOBODY and shut) or (read[b] == ONE and not any(P[i][3][b] in (AHEAD, READY) for i in openers[b])):
                read = put(read, b, NEVER)
        return P, spoiled, void, read, calls, last

    after = lambda count, n: (ALL,) if count == NOBODY and n == 1 else {NOBODY: (ONE,), ONE: (ALL, NEVER)}.get(count, (count,))      # one more call among n callers

    def acts(P, spoiled, void, read, calls, last):
        for b in BATCHES:
            on, entered, passed = all(p[2][b] != OUT for p in P), all(P[i][2][b] in (ENTERED, PASSED, LOST_LATE) for i in sets[b]), any(p[2][b] == PASSED for p in P)
            if on and not passed:
                yield f"spoil {b}", (P, put(spoiled, b, 1), void, read, calls, last)
                if any(P[i][2][b] in (ENTERED, LOST_LATE) for i in sets[b]):      # an honest entry shows void
                    yield f"void {b}", (P, spoiled, put(void, b, 1), read, calls, last)
            for i, (item, kept, runs, tries) in enumerate(P):
                new = lambda item, kept, run, tries, last=last: (put(P, i, (item, kept, put(runs, b, run), tries)), spoiled, void, read, calls, last)
                signs = i in sets[b]
                if runs[b] == OUT:
                    then = b if lemma and all(p[2][b] != OUT for j, p in enumerate(P) if j != i) else last
                    same = kept == sets[b] or ("keep" in drop and item == HELPED) or ("test" in drop and not signs)
                    fit = item == FREE or item >= BOUND or any(x in drop and y for x, y in (("lock", item >= LOCKED), ("dropped", item == DROPPED), ("spent", item == SPENT), ("helper", item == HELPED)))
                    if b == 0 or (not signs and same and item not in (NONE, DROPPED)):
                        yield f"P{i} joins {b}", new(item, kept, JOINED, tries, then)
                    elif signs and same and fit:
                        yield f"P{i} joins {b}", new(LOCKED + b, kept, JOINED, put(tries, item - BOUND, CLOSED) if item >= BOUND else tries, then)
                if runs[b] == JOINED and on and signs and tries[b] != CLOSED:
                    yield f"P{i} enters {b}", new(item, kept, ENTERED, tries)
                if runs[b] in (JOINED, ENTERED):
                    gone = item == LOCKED + b or (item == HELPED and not signs)
                    yield f"P{i} fails {b}", new(DROPPED if gone else item, kept, LOST + (runs[b] == ENTERED), put(tries, b, CLOSED))
                if runs[b] == (ENTERED if signs else JOINED) and entered and not spoiled[b]:
                    if signs:
                        now = BOUND + b if b == 0 or item == LOCKED + b or ("bind" in drop and item != NONE) else item
                        now = DROPPED if void[b] and now == BOUND + b else now
                        yield f"P{i} passes {b}", new(now, kept or sets[b], PASSED, put(tries, b, CLOSED if tries[b] == CLOSED or now == DROPPED or void[b] else READY))
                    else:
                        yield f"P{i} passes {b}", new(HELPED if b == 0 else item, kept or sets[b], PASSED, tries)
        for i, (item, kept, runs, tries) in enumerate(P):
            new = lambda item, tries, runs=runs, read=read, calls=calls: (put(P, i, (item, kept, runs, tries)), spoiled, void, read, calls, last)
            if item not in (NONE, SPENT, DROPPED):
                yield f"P{i} drops it", new(DROPPED, put(tries, item % 10, CLOSED) if item >= LOCKED else tries)
            yield f"P{i} restarts", new(NONE, tuple(AHEAD if r == OUT else CLOSED for r in runs), tuple(LOST + (r == ENTERED) if r in (JOINED, ENTERED) else r for r in runs))
            for a in BATCHES:
                if runs[a] != OUT and i in sets[a]:
                    yield f"P{i} closes {a}", new(FREE if item == BOUND + a or ("close" in drop and item == DROPPED) else item, put(tries, a, CLOSED))
                if tries[a] == READY and i in openers[a] and item == BOUND + a:
                    for v in after(read[a], len(openers[a])):
                        yield f"P{i} opens it in {a}", new(SPENT, put(tries, a, OPENED), read=put(read, a, v))
                if tries[a] == (OPENED if i in openers[a] else READY):
                    views = after(calls[a], len(sets[a])) if lemma else (NOBODY,)
                    if len(views) > 1 and len(openers[a]) > 1:      # two openers call on the views on which they opened
                        views = (ALL if read[a] == ALL else NEVER,)
                    for v in views:
                        yield f"P{i} checks {a}", new(item if item in (NONE, DROPPED) else SPENT, put(tries, a, CLOSED), calls=put(calls, a, v))

    start = (((NONE, (), (OUT,) * 3, (AHEAD,) * 3),) * 2, (0,) * 4, (0,) * 4, (NOBODY,) * 3, (NOBODY,) * 3, None)
    seen, todo, found, used = {start: None}, deque([start]), {}, False
    while todo:
        state = todo.popleft()
        for name in faults(*state):
            if name not in found:
                path, at = [], state
                while seen[at]:
                    at, act = seen[at]
                    path.append(act)
                found[name] = "; ".join(path[::-1])
        used = used or ALL in state[3][1:]
        for act, nxt in acts(*state):
            nxt = tidy(*nxt)
            if nxt not in seen:
                seen[nxt] = (state, act)
                todo.append(nxt)
    return len(seen), found, used


both = lambda drop=(), lemma=False: [search([(0, 1)] * 3, [o] * 3, drop, lemma) for o in ((0,), (0, 1))]      # both sign, and one of them or both open the block

print("1. The rules as written")
out = both(lemma=True)
check("no harm, and no sentence of Lemma 1 fails, in %s states with one opener and %s with two" % tuple(f"{x[0]:,}" for x in out), not any(x[1] for x in out))
check("a carried block is read in some schedule", all(x[2] for x in out))
out = both(("lock",), True)
check("control: if a locked block may join, a sentence of Lemma 1 no longer holds", all(set(x[1]) - {TWICE, SHOWN, VOID} for x in out))

print("\n2. One rule dropped, or two: states with one opener and with two, and a shortest schedule for each harm with two openers")
for drop, name in ((("lock",), "a locked block may join"), (("dropped",), "a dropped block may join"), (("close",), "a close frees a dropped block"), (("spent",), "a spent block may join"),
                   (("bind",), "a pass binds the block in any state"), (("lock", "bind"), "a locked block may join, and a pass binds it in any state"),
                   (("dropped", "bind"), "a dropped block may join, and a pass binds it in any state")):
    one, two = both(drop)
    check(f"{'control, ' * bool(two[1])}{name}: {one[0]:,} and {two[0]:,} states, with the same harms", set(one[1]) == set(two[1]) and (bool(two[1]) or drop == ("bind",)))
    for x in (TWICE, SHOWN, VOID):
        print(f"       {x}: {two[1].get(x, 'in no state')}", flush=True)

print("\n3. Signer sets that the request names: P0, P1 or both sign beside cheaters, all signers open, and a party outside the set helps")
for drop, name, harm in (((), "as written", False), (("helper",), "a party may sign on what it holds as a helper", False), (("keep", "test"), "a party keeps and tests no set where it helps", False),
                         (("keep", "helper"), "a helper keeps no set and may sign, but a signer of the block tests its set in each role", False),
                         (("test", "helper"), "a party tests no set where it helps and may sign on what it holds as a helper, but keeps the set and tests it as a signer", False),
                         (("keep", "test", "helper"), "control, a party keeps and tests no set where it helps, and may sign on what it holds as a helper", True)):
    runs = {s: search(s, s, drop, not drop) for s in product(((0,), (1,), (0, 1)), repeat=3)}
    hit = {s: x[1][TWICE] for s, x in runs.items() if TWICE in x[1]}
    check(f"{name}: {sum(x[0] for x in runs.values()):,} states over 27 choices of sets, two reads under {len(hit)} of them and any fault under {sum(bool(x[1]) for x in runs.values())}",
          bool(hit) == harm and (harm or not any(x[1] for x in runs.values())))
    for s in sorted(hit, key=lambda s: len(hit[s]))[:1]:
        print("     sets", s, "|", hit[s])
sys.exit(1 if bad else 0)
