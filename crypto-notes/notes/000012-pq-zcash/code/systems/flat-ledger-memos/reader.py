#!/usr/bin/env python3
# Part 4.2 of Theorem 4 on a symbolic model: a payer that follows Parent, a miner that withholds and forks, and a reader
# with needs, heights, a top, drops, rounds and rewinds.
# One channel; number 0 is the first contact. A block is the tuple of numbers mined in it, so empty blocks are equal, as
# their roots are.
# The reader also follows the same plans as their payer would, by a need for each plan's input, which short lookups
# before requests raise.
# After each full session, every number mined below the previous tip, as lowered by rewinds, must have been seen in both
# roles. Each control removes one rule.
import random
from functools import lru_cache

G, BEHIND, PHI, LIFE, DEADLINE, TABLES = 2, 8, 3, 12, 6, (4, 8, 16, 32)
CONTROLS = {
    '-': 'all rules',
    'no-parent': 'the payer ignores the step of g',
    'no-window': 'the payer ignores numbers 8 apart',
    'reuse': 'the payer reuses a number whose plan may be mined',
    'start-at-tip': 'a new need starts at the end of the table',
    'one-round': 'a session runs one round',
    'short-table': 'a table reaches only the last tip',
    'fork-in-table': 'forks are looked for only within the table',
    'root-at-tip': 'the fork test uses the last tip, not the greatest height read',
    'keep-drops': 'a rewind keeps dropped numbers dropped',
}


@lru_cache(4096)
def ids(chain):
    return frozenset(x for b in chain for x in b)


class World:
    def __init__(s, seed, cut):
        s.r, s.cut, s.chain, s.top_length, s.plans = random.Random(seed), cut, (), 0, []

    def mined(s, p, chain):
        return p['id'] in ids(chain)

    def dead(s, p, chain):
        if s.mined(p, chain):
            return False
        off = p['stopped'] and all(a[: len(chain)] != chain[: len(a)] for a in p['anchors'])  # case (b)
        return off or len(chain) >= p['last'] + LIFE  # case (c)

    def verifies(s, p, anchor):
        return all(
            (
                s.mined(q, anchor)
                if k == 'mined'
                else s.dead(q, anchor) if k == 'dead' else s.mined(q, anchor) or s.dead(q, anchor)
            )
            for k, q in p['needs']
        )

    def request(s):
        anchor = s.chain[:-1]
        used = sorted({p['n'] for p in s.plans})
        for n in [used[-1] + 1 if used else 0] + used[-12:]:
            pre = []
            if n:
                reached = [p for p in s.plans if s.mined(p, anchor)]
                first = [p for p in reached if p['n'] == 0]
                parent = [p for p in reached if p['n'] >= n - G]
                if not first or not parent and s.cut != 'no-parent':
                    continue
                pre += [('mined', first[0])] + [('mined', q) for q in parent[:1]]
            elif used and not all(s.dead(p, anchor) for p in s.plans if p['n'] == 0):
                continue
            if s.cut != 'reuse':
                pre += [('dead', p) for p in s.plans if p['n'] == n]
            if s.cut != 'no-window':
                pre += [('either', p) for p in s.plans if p['n'] <= n - BEHIND] + [
                    ('dead', p) for p in s.plans if p['n'] >= n + BEHIND
                ]
            p = dict(
                id=(n, len(s.plans)),
                n=n,
                needs=pre,
                anchors=[anchor],
                last=len(anchor) + DEADLINE,
                stopped=False,
                held=s.r.random() < 0.3,
            )
            if s.verifies(p, anchor):
                s.plans.append(p)
                return

    def reprove(s):
        anchor = s.chain[:-1]
        for p in s.plans:
            if (
                not p['stopped']
                and not s.mined(p, anchor)
                and len(p['anchors'][0]) <= len(anchor) <= p['last']
                and anchor not in p['anchors']
                and s.verifies(p, anchor)
            ):
                p['anchors'].append(anchor)

    def block(s):
        can = [
            p
            for p in s.plans
            if not s.mined(p, s.chain)
            and any(s.chain[: len(a)] == a and len(s.chain) < len(a) + LIFE for a in p['anchors'])
        ]
        last = lambda p: len(s.chain) == max(len(a) for a in p['anchors']) + LIFE - 1
        s.chain += (
            tuple(p['id'] for p in can if (last(p) or s.r.random() < 0.05 if p['held'] else s.r.random() < 0.8)),
        )
        s.top_length = max(s.top_length, len(s.chain))

    def fork(s):
        old = len(s.chain)
        s.chain = s.chain[: max(s.top_length - s.r.randint(1, PHI), s.top_length - PHI, 0)]
        while len(s.chain) <= old:
            s.block()


class Reader:
    def __init__(s, cut):
        s.cut, s.view, s.tips, s.seen, s.needs, s.dropped, s.asked = cut, (), [0, 0], {}, {0: 0}, {}, {}
        s.own, s.found = {}, {}

    def top(s):
        t = 0 if 0 in s.seen else None
        while t is not None and any(t < n <= t + G for n in s.seen):
            t = max(n for n in s.seen if t < n <= t + G)
        return t

    def rewind(s, h):
        for n in [n for n, (b, _) in s.seen.items() if b >= h]:
            del s.seen[n]
            s.needs[n] = h
        for n in [n for n, b in s.dropped.items() if b >= h and s.cut != 'keep-drops']:
            del s.dropped[n]
            s.needs[n] = h
        t = s.top()
        s.needs = {n: min(b, h) for n, b in s.needs.items() if n == 0 or t is not None and n <= t + G}
        for x in [x for x, b in s.found.items() if b >= h]:
            del s.found[x]
            s.own[x] = h
        s.own = {x: min(b, h) for x, b in s.own.items()}
        s.view = s.view[:h]
        s.asked.clear()
        s.tips = [min(x, h) for x in s.tips]

    def test_fork(s, chain, lo=0):
        diff = [h for h in range(lo, s.tips[-1] if s.cut == 'root-at-tip' else len(s.view)) if chain[h] != s.view[h]]
        if diff:
            s.rewind(diff[0])

    def look_own(s, chain, start):
        for x, h in list(s.own.items()):
            found = [b for b in range(max(h, start), len(chain)) if x in chain[b]]
            if found:
                s.found[x] = found[0]
                del s.own[x]
            else:
                s.own[x] = len(chain)
        s.view = chain

    def short(s, chain):
        s.test_fork(chain)
        s.look_own(chain, 0)

    def session(s, chain):
        reach = lambda: len(chain) - next(
            (x for x in TABLES if len(chain) - x <= s.tips[-1 if s.cut == 'short-table' else -2]), len(chain)
        )
        s.test_fork(chain, max(reach(), 0) if s.cut == 'fork-in-table' else 0)
        start, previous = max(reach(), 0), s.tips[-1]
        s.look_own(chain, start)
        while True:
            hits = {}
            for n, h in list(s.needs.items()):
                found = [(b, x) for b in range(max(h, start), len(chain)) for x in chain[b] if x[0] == n]
                if found:
                    hits[n] = found[0]
                    s.needs[n] = found[0][0]
                else:
                    s.needs[n] = len(chain)
                    s.asked[n] = s.asked.get(n, set()) | {len(chain)}
            for n, (b, x) in sorted(hits.items(), key=lambda y: y[1]):
                s.seen[n] = (b, x)
                del s.needs[n]
                for m in range(1, s.top() + G + 1):
                    if m not in s.seen and m not in s.needs and m not in s.dropped:
                        s.needs[m] = len(chain) if s.cut == 'start-at-tip' else min([b] + list(s.needs.values()))
            t = s.top()
            for n in [
                n
                for n in s.needs
                if t is not None and 0 < n <= t - BEHIND and sum(x > s.seen[t][0] for x in s.asked.get(n, ())) >= 2
            ]:
                s.dropped[n] = s.seen[t][0]
                del s.needs[n]
            if s.cut == 'one-round' or all(h >= previous for h in s.needs.values()):
                break
        s.tips = [previous, len(chain)]
        got = {x for _, x in s.seen.values()}
        return sum(x not in got or x not in s.found for b in chain[:previous] for x in b)


def run(seed, cut):
    w, reader, missed = World(seed, cut), Reader(cut), 0
    for step in range(200):
        x = w.r.random()
        if x < 0.45:
            if cut != 'fork-in-table':
                reader.short(w.chain)
            known = len(w.plans)
            w.request()
            for p in w.plans[known:]:
                reader.own[p['id']] = len(reader.view)
        elif x < 0.55:
            w.reprove()
        elif x < 0.58 and w.plans:
            w.r.choice(w.plans)['stopped'] = True
        elif x < 0.80:
            w.block()
        elif x < 0.86:
            w.fork()
        else:
            missed = max(missed, reader.session(w.chain))
    return missed > 0, sum(len(b) for b in w.chain)


if __name__ == '__main__':
    for cut, what in CONTROLS.items():
        rs = [run(seed, cut) for seed in range(200)]
        print(
            '%-55s runs with a missed note %4d of %d; notes mined %d'
            % (what, sum(a for a, _ in rs), len(rs), sum(b for _, b in rs)),
            flush=True,
        )
