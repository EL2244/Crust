"""A search over all schedules of the rules on items under (V4) and (V5) (proofs/serac-variants-joined.md, Tables B, C and E, and section 6).

Run:  python3 serac_variants_states.py        (about five minutes on four cores, under 6 GB; it needs a C compiler)

One, two or three honest signers hold one nonce, blocks from a batch of blocks alone and two kits, all free. The coordinator names up to three
batches. Each attempt names the nonce. In one stage there are three blocks, and a batch has one to three attempts on one block each. In two stages
there are four, and a batch has one or two attempts, each on block 0 or 1 and then on block 2 or 3. The coordinator picks each join, pass, fail,
close, drop, stage, kit and Release, at any signer and in any order.
The model has states and no values. It has no Top, which moves no item, and no void, which is a drop of a block. All replies are true and equal,
since this completes the most calls. Release waits for no verdict, as in the second kind and in step 4a of the ring. The first kind, where it
waits for the Mask of all honest signers on one kit, has fewer schedules, and the controls in one stage run in both kinds.
Rules, by their rows. B12: a join refuses a *spent* or *locked* item, and it does *close* and *lock*. B16: a pass binds only what is still *locked* to it.
With the lock left out a pass binds what is free. B19: a close leaves a *spent nonce*, a *spent block* and a *locked* item. C6, C8, C11: the test on
*bound* or *free*, the *mark* spent, the *close* of the set.
"""
import sys
from itertools import combinations, combinations_with_replacement, permutations
from multiprocessing import get_context

from _item_search import Party, search

FREE, SPENT, DROPPED, NONCE, KITS, bad = ("free",), ("spent",), ("dropped",), 4, (5, 6), []
RELEASE, MASK, OPEN = "a second Release on the nonce", "a second Mask on a kit", "a second opening of a block"


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


class Model:
    """batches: for each batch its attempts, and for each attempt its blocks by stage. drop: the rules that are left out."""

    def __init__(m, batches, drop=(), first_kind=False):
        m.batches, m.drop, m.first, m.bits = batches, drop, first_kind, {}
        m.attempts = [(r, i) for r, b in enumerate(batches) for i in range(len(b))]
        m.blocks = {a: batches[a[0]][a[1]] for a in m.attempts}
        m.named = [sorted({x for a in b for x in a} | {NONCE}) for b in batches]
        start = (tuple(FREE if x in KITS or any(x in n for n in m.named) else DROPPED for x in range(7)), ("none",) * len(m.attempts), ("none",) * len(batches), 0)
        m.party = Party(start, m.moves, m.twice)

    def bit(m, *call): return 1 << m.bits.setdefault(call, len(m.bits))

    def twice(m, state):
        for kind, items in (("opens", range(4)), ("releases", (NONCE,)), ("masks", KITS)):
            for x in items:
                if sum(bool(state[-1] & m.bit(kind, x, a)) for a in m.attempts if x >= NONCE or x in m.blocks[a]) > 1:
                    return f"one signer {kind} twice on an item"

    def close(m, items, phase, a):      # (I1) and section 3 of the variants
        phase[m.attempts.index(a)] = "closed"
        for x in m.blocks[a] + (NONCE,):
            if items[x][0] == "bound" and a in items[x][1]:
                rest = items[x][1] - {a}
                items[x] = ("bound", rest) if rest else FREE
            elif items[x] == SPENT and ("B19 spent nonce" if x == NONCE else "B19 spent block") in m.drop or items[x][0] == "locked" and "B19 locked" in m.drop:
                items[x] = FREE

    def moves(m, state):
        items0, phase0, batch0, calls = state
        on = lambda rule: rule not in m.drop
        new = lambda: (list(items0), list(phase0), list(batch0))
        done = lambda items, phase, batch, more=0: (tuple(items), tuple(phase), tuple(batch), calls | more)
        for r, named in enumerate(m.named):
            if batch0[r] == "none" and all(items0[x][0] in ("free", "bound") or items0[x][0] == "locked" and not on("B12 locked") or items0[x] == SPENT and not on("B12 spent") for x in named):
                items, phase, batch = new()
                for x in named:      # B12
                    for a in sorted(items[x][1]) if items[x][0] == "bound" and on("B12 close") else ():
                        m.close(items, phase, a)
                for x in named:
                    items[x] = ("locked", r) if on("B12 lock") else items[x]
                batch[r] = "joined"
                yield f"join {r}", done(items, phase, batch, m.bit("joins", r)), None
            if batch0[r] == "joined":
                items, phase, batch = new()
                for x in named:      # B16, pass
                    if items[x] == ("locked", r) or not on("B16 locked") or items[x] == FREE and not on("B12 lock"):
                        items[x] = ("bound", frozenset(a for a in m.attempts if a[0] == r and (x == NONCE or x in m.blocks[a])))
                for a in (a for a in m.attempts if a[0] == r):
                    phase[m.attempts.index(a)] = 0
                for a in (a for a in m.attempts if a[0] == r):
                    if not all(items[x][0] == "bound" and a in items[x][1] for x in m.blocks[a] + (NONCE,)):
                        m.close(items, phase, a)
                batch[r] = "passed"
                yield f"pass {r}", done(items, phase, batch), ("joins", r)
                items, phase, batch = new()
                for x in named:      # B16, fail
                    items[x] = DROPPED if items[x] != SPENT else SPENT
                batch[r] = "failed"
                yield f"fail {r}", done(items, phase, batch), None
        for x, was in enumerate(items0):      # B19, drop
            if was not in (SPENT, DROPPED):
                items, phase, batch = new()
                items[x] = DROPPED
                for a in sorted(was[1]) if was[0] == "bound" else ():
                    m.close(items, phase, a)
                yield f"drop item {x}", done(items, phase, batch), None
        for i, (a, at) in enumerate(zip(m.attempts, phase0)):
            if at in ("none", "closed"):
                continue
            items, phase, batch = new()
            m.close(items, phase, a)      # B19, and each refusal in Table C
            yield f"close {a}", done(items, phase, batch), None
            holds = lambda x: items0[x][0] == "bound" and a in items0[x][1]
            if isinstance(at, int):      # C6, and with the last stage C8 or E6
                x, last = m.blocks[a][at], at + 1 == len(m.blocks[a])
                for k in KITS if last else (None,):
                    if (holds(x) or not on("C6 bound")) and (k is None or items0[k] == FREE or items0[k] == SPENT and not on("C8 free")):
                        items, phase, batch = new()
                        items[x] = SPENT if on("C6 mark") else items[x]
                        more = m.bit("opens", x, a) | m.bit("reads", x, a[0])
                        if last:
                            items[k] = SPENT if on("C8 mark") else items[k]
                            more |= m.bit("masks", k, a)
                        phase[i] = ("masked", k) if last else at + 1
                        yield f"stage {at + 1} of {a}" + f" with kit {k}" * last, done(items, phase, batch, more), None
            elif at != "released" and (holds(NONCE) or not on("C11 bound")):      # C11 or E9
                items, phase, batch = new()
                others = sorted(items[NONCE][1] - {a}) if items[NONCE][0] == "bound" and on("C11 close") else ()
                items[NONCE] = SPENT if on("C11 mark") else items[NONCE]
                for b in others:
                    m.close(items, phase, b)
                phase[i] = "released"
                yield f"Release of {a}", done(items, phase, batch, m.bit("releases", NONCE, a) | m.bit("reads", NONCE, a[0])), ("masks", at[1], a) if m.first else None

    def run(m, signers, stop=(), short=True):
        every = lambda *calls: [sum(m.bit(*c) for c in calls)] * signers
        events = [(every(("joins", r)), r, sum(1 << x for x in named), True, None) for r, named in enumerate(m.named)]
        for a in m.attempts:      # complete calls: all honest signers on one attempt and, from the last stage on, on one kit
            events += [(every(("opens", x, a)), a[0], 1 << x, False, ("open", x, a)) for x in m.blocks[a][:-1]]
            events += [(every(("masks", k, a)), a[0], 1 << m.blocks[a][-1], False, ("mask", m.blocks[a][-1], a, k)) for k in KITS]
            events += [(every(("masks", k, a), ("releases", NONCE, a)), a[0], 1 << NONCE, False, ("release", NONCE, a)) for k in KITS]
        for h in range(signers):      # the call of one signer counts as a read for the two faults on order, since it may be the only honest opener
            events += [([m.bit("reads", x, r) * (g == h) for g in range(signers)], r, 1 << x, False, ("call",)) for r, named in enumerate(m.named) for x in named]

        def clash(a, b):
            if "call" in (a[0], b[0]) or a[2] == b[2]:
                return None
            return (RELEASE if a[1] == NONCE else OPEN) if a[1] == b[1] else MASK if a[0] == b[0] == "mask" and a[3] == b[3] else None
        assert len(m.bits) <= 64
        return search([m.party.short if short else m.party] * signers, lambda w: every(w), events, clash, stop)


def classes(requests, turns, n):
    """One list of n requests from each class under a renaming of blocks."""
    form = lambda batches: min(tuple(sorted(tuple(sorted(tuple(t[x] for x in a) for a in b)) for b in batches)) for t in turns)
    return sorted({form(b) for b in combinations_with_replacement(requests, n)})


ONE = [tuple((x,) for x in s) for n in (1, 2, 3) for s in combinations(range(3), n)], list(permutations(range(3)))
TWO = [((i, j),) for i in (0, 1) for j in (2, 3)] + [((0, j), (1, 5 - j)) for j in (2, 3)], [a + b for a in permutations((0, 1)) for b in permutations((2, 3))]
SECOND, met = (RELEASE, MASK, OPEN), lambda out: set().union(*(x[0] for x in out))


def job(x): return Model(*x[:3]).run(*x[3:])


def control(family, drop, first_kind):
    """The fewest batches on which two honest signers complete a second call, with the fault and a shortest schedule. Else the faults of other kinds."""
    for n in (1, 2, 3):
        lists = classes(*family, n)
        out = pool.map(job, [(b, drop, first_kind, 2) for b in lists], 1)
        if met(out) & set(SECOND):
            x = min(pool.map(job, [(b, drop, first_kind, 2, SECOND, False) for b, y in zip(lists, out) if y[0] & set(SECOND)], 1), key=lambda x: len(x[2]))
            return n, sorted(x[0] & set(SECOND))[0], x[2]
    return None, met(out), None


pool = get_context("fork").Pool(4)
print("1. All rules")
for name, family, runs in (("one stage", ONE, ((3, 1, False), (3, 2, False), (3, 2, True), (3, 3, True))), ("two stages", TWO, ((3, 1, False), (2, 2, False), (3, 2, True), (3, 3, True)))):
    for n, signers, short in runs:
        out = pool.map(job, [(b, (), False, signers, (), short) for b in classes(*family, n)], 1)
        check(f"{name}, {n} batches, {signers} honest: {len(out)} classes of requests, {sum(x[1] for x in out):,} states{' of short forms' * short}; faults: {', '.join(sorted(met(out))) or 'none'}", not met(out))

print("2. Controls, two honest signers: a rule is left out, or two that a plus joins. An attempt is (batch, number), and the kits are items 5 and 6")
for drop, want in (("B12 spent", 1), ("B19 spent nonce", 1), ("B19 spent block", 1), ("C6 mark", 1), ("C8 free", 1), ("C8 mark", 1), ("C11 mark", 1),
                   ("C11 bound + C11 close", 1), ("B12 close + C11 bound", 1), ("B12 close + C6 bound", 1), ("B12 lock + B16 locked", 1), ("B12 locked + B16 locked", 1),
                   ("C11 bound", 0), ("C11 close", 0), ("B12 close", 0), ("C6 bound", 0), ("B12 lock", 0), ("B12 locked", 0), ("B16 locked", 0), ("B19 locked", 0)):
    rules = tuple(drop.split(" + "))
    (n, fault, path), two = control(ONE, rules, False), control(TWO, rules, False)
    if n:
        first = control(ONE, rules, True)
        check(f"control, {drop}: {fault}, on {n} of 3 batches in {len(path)} moves, and in {len(first[2])} in the first kind; in two stages {two[1]}, on {two[0]} in {len(two[2])}; at one signer, in one stage: "
              + ", ".join(s for h, s in path if h == 0), want and first[:2] == (n, fault))
    else:
        check(f"control, {drop}: no second call completes on three batches, in one stage or two; other faults: {', '.join(sorted(fault | two[1])) or 'none'}", not want and not two[0])
pool.close()
sys.exit(1 if bad else 0)
