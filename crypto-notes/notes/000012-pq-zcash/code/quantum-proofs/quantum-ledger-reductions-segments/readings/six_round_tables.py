#!/usr/bin/env python3
# The tables and figures of Sections S1 ("The gain"), S3 and S6: the quantum bounds for six-round wallet proofs,
# with ideal values for the hash. An entry a (b) is for hash bound Y and then R. Logarithms are to base 2.
import os, sys
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../shared/ledger-readings'))
from six_round import FIX, LOADS, SETS, P, clp, col, level, lg, mul, show, total, use

CAPS, FORTY = LOADS['caps'], LOADS['time']   # log N, units a step, log steps a transaction, log steps of the reader
LEDGER = {'pins': 'N', 'key': 'K'}
REWINDING = {'Section 4': ('n', 0), 'flat energy': ('f', 1), 'clock': ('nc', 0)}   # the library's name; with hits or not
SHARE = P(-8)                                # a term's share of the bound at the fixed choices
FIXED_Q = {'base': 54, 'middle': 62, 'strict': 128}

def log1(x):
    return '%.1f' % lg(x)

def pair(f):
    return '%s (%s)' % (f('Y'), f('R'))

def reach(name, ledger, way, target=.5, load=CAPS, **options):
    "log q at which the tuned bound reaches the target, rounded down; '-' if it is above the target down to about 2^30"
    engine, hits = REWINDING[way]
    return pair(lambda h: level(name, load, h, engine, target, rt=LEDGER[ledger], hit=hits and ledger == 'pins', **options))

def least(name, ledger, way):
    engine, hits = REWINDING[way]
    return pair(lambda h: log1(min(total(name, x, CAPS, h, engine, LEDGER[ledger], hit=hits) for x in (20, 28, 34, 40, 46, 52))))

def fixed(name, ledger, way, **options):
    "The programs of the reduction at the fixed choices, with names so wide that their term does not count"
    engine = REWINDING[way][0]
    choices = list(FIX[engine])
    if ledger == 'key': choices[5] = 1 / 16
    return use(SETS[name], FIXED_Q[name], CAPS, 'Y', engine, choices, 'E' if ledger == 'pins' else 'K', w={'gw': 600}, **options)

def width(term):
    return next(s for s in range(64, 999) if term(s) <= SHARE)

def text(line):
    return line

def reach_row(a):
    ledger, way = a
    cells = [reach('base', *a), reach('middle', *a), reach('wide', *a) if ledger == 'pins' else '',
             reach('middle', *a, P(-10)), least('middle', *a)]
    return '%-18s | ' % ('%s, %s' % a) + ' | '.join('%-13s' % c for c in cells)

def load_row(a):
    label, ledger, way, load = a
    return '%-44s | base %s | middle %s' % (label, reach('base', ledger, way, load=load), reach('middle', ledger, way, load=load))

def classical_row(a):
    "The most further classical steps, each asking both oracles, that keep the bound within 1/2"
    name, x = a
    def most(h):
        y = 62
        while total(name, x, (*CAPS, y + 1), h, 'nc', 'N') <= .5: y += 1
        return y
    return 'pins, clock, %s set, beside 2^%d queries: log of further classical steps %s' % (name, x, pair(most))

def width_rows(a):
    name, ledger, way = a
    o, S = fixed(*a), SETS[name]
    error = max(e * P(-b) for e, b in zip(S['ep'], S['b']))
    c1, tg, te, t2 = o['c1'], o['tg'], o['te'], o['t2']
    rows = ['%s set, %s, %s, q = 2^%d: main term %.2f q^2 eps; log of the slowdown %s'
            % (name, ledger, way, FIXED_Q[name], o['main'] / P(2 * FIXED_Q[name]) / error, log1(o['K'])),
            '  entry game    | %s, %s | %s | %s' % (log1(c1[0]), log1(tg[0]), log1(SHARE / o['wd']), pair(lambda h: width(lambda s: o['wd'] * clp(c1, tg, s, h)))),
            "  Fill's game   | %s, %s | %s | %s" % (log1(te[0]), log1(t2[0]), log1(SHARE / o['wn']), pair(lambda h: width(lambda s: o['wn'] * clp(te, t2, s, h))))]
    if way != 'flat energy':
        rows.append('  Find          | %s | %s | %d' % (log1(te[0]), log1(SHARE / o['wc']), width(lambda s: o['wc'] * col(te, s, 'Y'))))
    else:
        rows.append('  Peek          | %s | %s | %d' % (log1(7 / 2 * c1[0]), log1(SHARE / o['wh']), width(lambda s: o['PK'](s, 'Y'))))
    rows.append('  nullifiers    | %s | -8.0 | %d' % (log1(c1[0] / 2), width(lambda s: col(mul(.5, c1), s, 'Y'))))
    rows.append('  names         |  |  | %d' % width(lambda s: o['res'] * P(600 - s)))
    return '\n'.join(rows)

def layer_row(depth):
    def entry(history):
        return ', '.join(str(level('wide', CAPS, 'P', REWINDING[way][0], .5, dep=depth, hit=REWINDING[way][1], pin=history, w={'gw': 264}))
                         for way in ('clock', 'flat energy'))
    return '%d | ' % depth + ' | '.join(entry(h) for h in ('zid', 'sid', 'tree'))

def key_layer_row(depth):
    return 'key, middle set, clock, names of 32 bytes, log D_q = %d: %s' % (depth, level('middle', CAPS, 'P', 'nc', rt='K', dep=depth))

def sessions_row(name):
    o, k = fixed(name, 'pins', 'clock', pin='tree'), 2 * P(CAPS[0])
    return ('the game with many sessions, %s set, q = 2^%d: log of weight %s, sessions %s, stages %s and %s; bits needed %s'
            % (name, FIXED_Q[name], log1(o['wd']), log1(k), log1(o['c1'][0]), log1(o['tg'][0]),
               pair(lambda h: width(lambda s: o['wd'] * clp(o['c1'], o['tg'], s, h, k)))))

def tree_row(name):
    return 'no zid, clock, %s set: 1/2 at %s' % (name, reach(name, 'pins', 'clock', pin='tree'))

if __name__ == '__main__':
    for name, S in SETS.items():
        print('%s set: columns %d of %d, -log of the errors by round after grinding %s, block proofs %d'
              % (name, S['t'], S['l'], ['%.2f' % (b - lg(e)) for e, b in zip(S['ep'], S['b'])], S['kap']))
    head = lambda s: (text, '\n' + s)
    show([head('Where the bound reaches 1/2: base 1/2 | middle 1/2 | wide 1/2 | middle 2^-10 | middle, least value')]
         + [(reach_row, ('pins', w)) for w in REWINDING] + [(reach_row, ('key', w)) for w in ('Section 4', 'clock')]
         + [head('Other loads, at 1/2')]
         + [(load_row, ('pins, clock, 512 times the units a step', 'pins', 'clock', (38, 4096, 26, 70))),
            (load_row, ('pins, clock, 512 times the honest steps', 'pins', 'clock', (38, 8, 35, 70))),
            (load_row, ('pins, Section 4, forty-year setting', 'pins', 'Section 4', FORTY)),
            (classical_row, ('middle', 60))]
         + [head('The fixed choices: program | log of times | log of gap or probability | bits needed')]
         + [(width_rows, (s, 'pins', w)) for s in ('middle', 'base') for w in ('clock', 'flat energy', 'Section 4')]
         + [(width_rows, ('middle', 'key', 'clock')), (width_rows, ('strict', 'pins', 'clock'))]
         + [head('Parallel attackers, log q D_q at 1/2 under Y, pins, wide set, names of 33 bytes; clock, flat energy\nlog D_q | zid | with sid | no zid')]
         + [(layer_row, d) for d in (32, 40, 48)] + [(key_layer_row, d) for d in (40, 48)]
         + [head('Section S6')] + [(sessions_row, 'base')] + [(tree_row, s) for s in ('base', 'middle', 'wide')])
