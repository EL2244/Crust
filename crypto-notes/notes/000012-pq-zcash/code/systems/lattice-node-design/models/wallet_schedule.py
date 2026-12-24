#!/usr/bin/env python3
"""The wallet's fixed schedule in profile N (Appendix E, profile N, Section 3). The output is in wallet_schedule.out.

A session reads k epochs. If w epochs are then waiting, it proves k' of them, and allows each note
ceil((k'+1)/w) steps. The program checks that this budget covers every note, and that after every session one more
Ext makes the note spendable. An epoch is written d if its tree is deeper than 14 and s otherwise.

What a session finds is the string of waiting epochs and the state of one note. There are few such states, and every
session ends in one of them. So trying each state with every string of up to KMAX epochs, and every birth, covers all
histories of sessions up to that length. The budget is per note, so this covers wallets with at most M live notes,
the number that a session serves."""
from itertools import product
from math import ceil

KMAX = 12
E, G = 4096, 128
UNBORN = None


def width(epochs):
    """The rule's w for these waiting epochs."""
    return 2 if 'd' in epochs else 3


def ext(epochs, te, started, end, w=None):
    """One Ext on a note whose first unread epoch is te; returns the new te. It reads no epoch from end on.
    A start spends read 0 on the commitment. With w given the step is Ext3 or Ext2 as w says, and otherwise
    it is Ext3 whenever the trees that it would read allow."""
    if w is None:
        w = width(epochs[te:min(te + 3 - (not started), end)])
    new = min(te + w - (not started), end)
    return new if w == 2 or 'd' not in epochs[te:new] else te  # Ext3 has no witness for a deep tree


def session(waiting, note, read, birth, rule):
    """One session. A note is (te, started), with epochs counted from the first waiting one.
    Returns the steps used, the budget, and the waiting epochs and note that it leaves."""
    epochs = waiting + read
    if note is UNBORN and birth is not None:
        note = (len(waiting) + birth, False)
    w = rule['width'](waiting, read)
    if len(epochs) < w:
        return 0, 0, epochs, note
    proved = len(epochs) - len(epochs) % w if rule['whole'] else len(epochs)
    budget, steps = rule['budget'](proved, w), 0
    if note is not UNBORN:
        te, started = note
        while te < proved and steps <= budget:
            te, started, steps = ext(epochs, te, started, proved, w if rule['fixed'] else None), True, steps + 1
        note = (te - proved, started)
    return steps, budget, epochs[proved:], note


def spendable(waiting, note):
    """At most one Ext brings te to e - 1, for the latest e, which has read every waiting epoch."""
    te, started = note
    return te == len(waiting) or ext(waiting, te, started, len(waiting)) == len(waiting)


def search(rule):
    """Returns the number of cases, the number of states, the cases that use the whole budget and the first failure."""
    todo, seen, cases, tight = [('', UNBORN)], {('', UNBORN)}, 0, 0
    while todo:
        waiting, note = todo.pop(0)
        for k in range(KMAX + 1):
            for read in map(''.join, product('sd', repeat=k)):
                for birth in [None] + (list(range(k)) if note is UNBORN else []):
                    steps, budget, left, after = session(waiting, note, read, birth, rule)
                    cases += 1
                    case = 'waiting "%s", note %s, read "%s", birth %s' % (waiting, note, read, birth)
                    if steps > budget:
                        return cases, len(seen), tight, 'over the budget: ' + case
                    if after is not UNBORN and not spendable(left, after):
                        return cases, len(seen), tight, 'not spendable: ' + case
                    tight += 0 < steps == budget
                    if (left, after) not in seen:
                        seen.add((left, after))
                        todo.append((left, after))
    return cases, len(seen), tight, None


RULE = dict(width=lambda waiting, read: width(waiting + read), budget=lambda k, w: ceil((k + 1) / w))
print('sessions of 0 to %d epochs, every string of depths, every birth' % KMAX)
total = 0
for whole, fixed in product((False, True), repeat=2):
    cases, states, tight, failure = search(dict(RULE, whole=whole, fixed=fixed))
    total += cases
    print('  proving %s, %s: %d states, %d cases, %d use the whole budget, %s' % (
        'whole groups of w' if whole else 'all waiting epochs', 'every step of width w' if fixed else 'widest steps',
        states, cases, tight, failure or 'the budget holds and every note is spendable'))
print('  %d cases in all' % total)

print('changed rules, proving all waiting epochs with the widest steps')
for name, change in (("budget ceil(k'/w)", dict(budget=lambda k, w: ceil(k / w))),
                     ('w = 3 at any depth', dict(width=lambda waiting, read: 3)),
                     ('w from the epochs just read', dict(width=lambda waiting, read: width(read))),
                     ('waiting for w + 1 epochs', dict(width=lambda waiting, read: width(waiting + read) + 1))):
    print('  %s: %s' % (name, search(dict(RULE, whole=False, fixed=False, **change))[3]))

# Heights. At each tip, R epochs are read, k is the least epoch that the default anchor has not closed, and e is the
# epoch of x or x + 64. A NOTE with te = R needs its T in the anchor, and a spend needs te >= e - 1.
cl = lambda j: (j + 1) * E - 1
for tip in range(10 * E, 11 * E):
    R = sum(cl(j) + E // 2 <= tip for j in range(12))
    h = 8 * ((tip - 10) // 8)
    x = (h + G + 1) // 64 * 64 - 1
    k = (h + 1) // E
    assert R in (k - 1, k) and cl(R - 1) + E // 4 <= h and R >= (x + 64) // E - 1 and x // E >= k
print('at every tip of an epoch, the last epoch read is filed under the default anchor, and is e - 2 or later')
