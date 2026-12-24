#!/usr/bin/env python3
# Steps and bytes of a sync service (Section 6 and Appendices A and B), counted from the construction.
# Private reads are priced by the channel wallet's cost model, at ten payments a second.
import os, sys
from math import ceil
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'wallets', 'file-keeping-wallet'))
from channel_wallet_reads import G, history, lists, rd, tables
from lookup_cost import E, EP, HEADERS, Y, pow2

RATE, CACHE, VALUE, PATH = 10, 81e3, 32, 2e3   # payments a second; bytes of a cache, a listed value and a path read in the clear
LANE, PAGE, SERVED, ROWS, LIFTS = 112, 8, 4, 4095, 98
OWN_ROWS, BACK, PAY = 16383, 928, 2            # rows of Own's table; values in a backward chain; steps of a payment
YEAR = round(Y)

def roster(notes): return max(8, pow2(notes))
def derive(n, k): return ceil(n / PAGE) * ceil(k / LANE)      # each lane advances one list, and a step holds a page of eight
def bind(n): return ceil(n / PAGE)
def serve(n, k):
    """(Serve steps, Join steps, rows) for n lists of k values, gathered into one cache. A Serve takes four lists and 4,095 rows,
    and every Serve after the first needs a Join. Public lifts are counted apart."""
    s = ceil(n / SERVED) * ceil(SERVED * k / ROWS)
    return s, s - 1, n * k
def own(n, k):
    "(Own steps, Join steps, rows) for local sync of n notes over k epochs"
    s = ceil(n / PAGE) * ceil(PAGE * k / OWN_ROWS)
    return s, s, n * k
mb = lambda x: '%.2f MB' % (x / 1e6)

print('== steps')
print('derive a note-year, full lanes: backward %.3f, forward %.3f' % (YEAR / BACK, YEAR / (8 * LANE)))
print('service, 8 notes proved every epoch, steps a note-year: backward %.0f, forward %.0f' % (YEAR / 8, 4 * YEAR / 8))
print('the backward chain needs no more steps for a page of eight lists up to %d epochs' % (BACK // 8))
for notes, years in ((12, 1), (8, 10)):
    n, k = roster(notes), round(years * Y)
    s, o = serve(n, k), own(n, k)
    back = 2 * ceil(n * k / BACK)
    print('%d notes, %d epochs, %d lists: wallet %d Derive + %d Join; service %d Serve + %d Join on %d rows; local sync %d Own + %d Join on %d rows; backward chain, wallet %d steps'
          % (notes, k, n, derive(n, k), bind(n), *s, *o, back))
T = {l.split(':')[0]: float(l.split()[-7][:-1]) for l in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'times.out')) if 'inner' in l}
D, J = T['Derive, 824 values'], T['Join']
print('seconds, from times.out: 12 notes, a year: wallet %.1f, service %.1f, local sync %.1f; 8 notes, ten years: wallet %.1f, service %.1f, local sync %.1f'
      % (2 * D + 2 * J, 4 * T['Serve, 412 rows'] + 3 * J, 2 * T['Own, 824 rows'] + 2 * J, 10 * D + J, 4 * T['Serve, 2052 rows'] + 3 * J, T['Own, 8216 rows'] + J))
lifts = ceil(round(10 * Y) / LIFTS)
print('public lifts over ten years: %d Serve + %d Join, %.1f s' % (lifts, lifts, lifts * (T['Serve, 4 rows'] + J)))
print('window, 8 lists: %d Derive a year in advance; service 2 Serve + 2 Join an epoch; on return 1 Join and the payment' % derive(8, YEAR))

print('== a year offline, 12 notes')
n = roster(12)
one = history(RATE, n)
session = n * YEAR * VALUE + CACHE
print('private reads of one epoch tree: %s for 16 requests, %s for 8; a year: %s, %s; in the clear, 12 notes: %s' % (mb(one), mb(history(RATE, 8)), mb(Y * one), mb(Y * history(RATE, 8)), mb(12 * YEAR * PATH)))
print('session: %s; with the last 1 or 2 epochs read privately: %s to %s' % (mb(session), mb(session + one), mb(session + 2 * one)))
print('late start, 2 or 3 epochs more: %s to %s' % (mb(session + 3 * one), mb(session + 5 * one)))
first, every = derive(8, YEAR) + 1 + 2 + PAY, derive(n, YEAR) + bind(n) + 2 + PAY
print('wallet steps, session rules: %d to the first payment, %d for all notes' % (first, every))
print('wallet steps, late start: %d to the first payment, %d for all notes' % (first + 2, derive(n, YEAR) + bind(n) + 2 * sum(own(n, 3)[:2]) + PAY))
print('replacing a lost base, oldest note 1 or 10 years old: session %s, %s; late start %s a year' % (mb(session), mb(n * round(10 * Y) * VALUE + 2 * CACHE), mb(Y * one)))
part = {k: Y * rd(k, t, G[k], 1)[0] for k, t in tables(RATE, 1, 30, 12, 1).items()}
rest = dict(headers=Y * HEADERS / EP, spends=part.pop('words'), memos=part.pop('memo') + part.pop('first') + part.pop('repeats'))
rest['other lists and paths'] = sum(part.values()) + Y * lists(RATE) / EP
other = sum(rest.values())
print('other reads:', ', '.join('%s %.2f GB' % (k, v / 1e9) for k, v in rest.items()))
local = other + Y * one
for name, a in (('session rules', (session + one, session + 2 * one)), ('late start', (session + 3 * one, session + 5 * one))):
    print('total %.2f GB by local sync, %.2f GB under the %s: saves %.1f to %.1f%%' % (local / 1e9, (other + a[1]) / 1e9, name, *[100 * (Y * one - x) / local for x in a[::-1]]))
print('share saved at other loads:', ', '.join('%g a second %.1f%%' % (r, 100 * (Y - 2) * history(r, n) / (Y * (history(r, n) + sum(rd(k, t, G[k], 1)[0] for k, t in tables(r, 1, 30, 12, 1).items()) + (HEADERS + lists(r)) / EP))) for r in (1, 10, 100)))

print('== a restore on a ten-year chain, two notes')
k = round(10 * Y)                              # ten years are split between two services, so two caches come back
print('absence data: session %s to %s; local sync %s in batches of eight, %s in the clear' % (mb(8 * k * VALUE + 2 * CACHE + history(RATE, 8)), mb(8 * k * VALUE + 2 * CACHE + 2 * history(RATE, 8)), mb(k * history(RATE, 8)), mb(2 * k * PATH)))
t = tables(RATE, 1, 30, 2, 1)
print('headers %.1f GB, spends %.2f GB, paths %.2f GB' % (k * HEADERS / EP / 1e9, k * rd('words', t['words'], G['words'], 1)[0] / 1e9, k * rd('paths', t['paths'], G['paths'], 1)[0] / 1e9))
posts = RATE * E / 30 * 4128
print('posts: %.1f GB for four epochs, %.0f GB a year' % (4 * posts / 1e9, Y * posts / 1e9))
