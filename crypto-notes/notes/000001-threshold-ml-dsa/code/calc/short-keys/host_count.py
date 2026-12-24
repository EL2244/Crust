"""Nilas under the host's count: the small terms, and the ledger on random schedules of resets.

Run: python3 host_count.py

Part 1 evaluates the terms of proofs/short-keys-count.md. Part 2 lets a random schedule direct each request to any
version of a run, repeat each yes of the store and supply all seeds, and tests the claims on single use and on the budget.
In its control the call of Reveal is dropped.
"""
from fractions import Fraction as Fr
from math import log2, pi
import random


def lsum(*xs):
    m = max(xs)
    return m + log2(sum(2.0 ** (x - m) for x in xs))


def part1():
    qh, qs, qt, u, nid, cap, tt = 128, 64, 64, 40, 20, 13, log2(129)
    link = lsum(qh - 256, qt + log2(3 + 2.0 ** (2 * qh - 257)) - 256)
    nilas = lsum(2 * qh - 512, nid + qh - 512, qh + qs - 384, u + qh + cap + tt - 512, u + 1 + cap + lsum(qh, cap) - 2262)
    print('classical, log2, at Q_h = 2^128, Q_s = Q_t = 2^64, U = 2^40, n_id = 2^20')
    print(f'link {link:.1f}; in one machine {nilas:.1f}, under a key {lsum(nilas, link):.1f}')
    q, qc = 128, 80
    s = lsum(q, qc)
    print('quantum, log2, at Q = 2^128, Q_c = 2^80: in one machine and under a key')
    for name, lists in (('one list of 25', 0), ('2^15 lists of 25', 15)):
        for d in (40, 64):
            links = log2(25) + lists
            col = 2 + 2 * lsum(1 + (1 + d + q) / 2, qc / 2) + s - 512
            x = lsum(1 + (d + q + qs - 384) / 2, log2(2 * pi) + (log2(3) + s - 512) / 2 + lsum((d + q) / 2, qc))
            e = log2(3) + qc + qs - 384
            sett = lambda w: lsum((s + w) / 2, log2(3) + s + w)
            xn, en = log2(5) + (d + q + qs - 512) / 2, log2(5) + qc + qs - 512
            srch = 2 * lsum(1 + (d + q) / 2, qc / 2) + u - 384
            out = []
            for keyed in (False, True):
                under, beside = [u + 1 + sett(cap - 2262), e, en, srch], [x, xn]
                if keyed:
                    under += [lsum(qc, links) + links - 256, qt - 255]
                    beside += [1 + (d + q + links - 256) / 2]
                out.append(lsum(col, 2 * lsum(lsum(*under) / 2, *beside)))
            print(f'{name:16s} D=2^{d}: ' + ' '.join(f'{v:.1f}' for v in out))
    print(f'one image of a share under two matrices: {256 + max(-39 * j - 6 * (256 - j) * log2(8380417) for j in range(257)):.0f}')


class Store:
    """Counts by name, and the digest of each yes, which the schedule may repeat."""

    def __init__(self):
        self.count, self.yes = {}, {}

    def call(self, name, count, digest):
        if self.count.get(name, -1) == count:
            self.count[name] = count + 1
            self.yes[name, count] = digest
        return self.yes.get((name, count)) == digest


def nilas(rng, drop):
    """One run after Finish, two roots. Returns the most Reveals of one token and the largest sum of answered charges over B."""
    budget, worst, cap = 40, 9, 12
    store, charge, bound_to, answered = Store(), {}, {}, set()
    store.count['run'] = 0
    versions = [dict(count=0, made=0, tokens=frozenset(), bound=frozenset(), rev=0, ans=0, led=(0, 0))]
    for _ in range(600):
        v = dict(rng.choice(versions[-6:] if rng.random() < 0.7 else versions))
        move = rng.random()
        if move < 0.3 and v['made'] < cap:
            v['tokens'] |= {(v['made'], rng.randrange(2))}
            v['made'] += 1
        elif move < 0.65 and v['tokens'] and v['rev'] < cap:
            old = store.yes.get(('run', v['count']))
            rq = old if old and old[0] in v['tokens'] and rng.random() < 0.8 else (rng.choice(sorted(v['tokens'])), rng.randrange(3))
            if drop != 'Reveal' and not store.call('run', v['count'], rq):
                continue
            v.update(count=v['count'] + 1, tokens=v['tokens'] - {rq[0]}, bound=v['bound'] | {rq}, rev=v['rev'] + 1)
            bound_to.setdefault(rq[0], set()).add(rq)
        elif v['bound']:
            rq = rng.choice(sorted(v['bound']))
            c = charge.setdefault(rq, (rng.randint(1, worst), rng.randint(1, worst)))
            v['bound'] -= {rq}
            if all(l + worst * (v['rev'] - v['ans'] - 1) + e <= budget for l, e in zip(v['led'], c)):
                v.update(led=tuple(l + e for l, e in zip(v['led'], c)), ans=v['ans'] + 1)
                answered.add(rq)
        versions.append(v)
    spent = max(sum(charge[rq][r] for rq in answered) for r in (0, 1))
    return max((len(b) for b in bound_to.values()), default=0), Fr(spent, budget)


def schedules(name, play, drops):
    print(f'{name}: call dropped; most requests on one token; largest spend over the budget, in 300 schedules')
    for drop in drops:
        runs = [play(random.Random(k), drop) for k in range(300)]
        uses, spent = max(r[0] for r in runs), max(r[1] for r in runs)
        holds = uses <= 1 and spent <= 1
        print(f"  {drop or 'none'}: {uses}; {float(spent):.2f}; {'holds' if holds else 'broken'}, {'ok' if holds == (drop is None) else 'FAIL'}")


if __name__ == '__main__':
    part1()
    schedules('Nilas', nilas, (None, 'Reveal'))
