# scan_tables.py merge RUN...: the least value, entry by entry, of several outputs of "scan.sh run" (this makes scan.out).
# scan_tables.py: the tables of D.3, D.8 and G.6, and of Appendix D of the standard-parts design, from the medians in scan.out.
import sys, re, os
pair = re.compile(r'([\d.]+)/([\d.]+)')
if sys.argv[1:2] == ['merge']:
    for lines in zip(*(open(f).read().splitlines() for f in sys.argv[2:])):
        found = [pair.findall(l) for l in lines]; n = iter(range(99))
        def mid(_): i = next(n); return '/'.join('%.1f' % min(float(f[i][k]) for f in found) for k in (0, 1))
        print(pair.sub(mid, lines[0]).replace('of 512 runs', 'of 512 runs, each the least of %d passes' % len(found)))
    sys.exit()
T, isa = {}, None
for l in open(os.path.dirname(os.path.abspath(__file__)) + '/scan.out'):
    if l.startswith('#'): isa = l.split()[1]
    elif ' | ' in l:
        v = [float(b) for a, b in pair.findall(l)]
        T[isa, l[:26].strip()] = dict(zip('scan paid dec decpaid enc fill addr keys ownout credit open'.split(), v), ct=int(l.split(' ct ')[1].split()[0]))
day, year = 100 * 86400, 100 * 86400 * 365.25
four = ['MK', 'MKs', 'L34', 'D87']
def row(name, f, names=four): print('%-58s' % name, ' | '.join(f(k) for k in names))
print('sealed-cell D.3 (MK | MKs | L34 | D87)')
row('body, bytes', lambda k: str(2 + 192 + 592 + T['avx2', k]['ct'] + 1 + 4))
for i in ('avx512', 'avx2', 'sse2'): row('cell scan, us, ' + i, lambda k: '%.0f' % T[i, k]['scan'])
for i in ('avx512', 'avx2', 'sse2'): row('Dec, us, ' + i, lambda k: '%.0f' % T[i, k]['dec'])
row("a day's scan at 100 a second, avx2, minutes", lambda k: '%.1f' % (T['avx2', k]['scan'] * day / 6e7))
row('restoring eight accounts, avx2, ms a cell', lambda k: '%.2f' % (8 * T['avx2', k]['scan'] / 1e3))
for i in ('avx512', 'avx2'): row('restoring a year at 100 a second, core-days, ' + i, lambda k: '%.0f' % (8 * T[i, k]['scan'] * year / 864e8))
row('Enc, avx2, us', lambda k: '%.0f' % T['avx2', k]['enc'])
row('Fill, avx2, us', lambda k: '%.0f' % T['avx2', k]['fill'])
row('payment against filler, greatest gap of scan medians, %', lambda k: '%.1f' % max(100 * abs(T[i, k]['paid'] / T[i, k]['scan'] - 1) for i in ('avx512', 'avx2', 'sse2')))
for i in ('avx512', 'avx2'):
    print('%s: 64 keys, cell scan %.0f (MK) and %.0f (MKs) us; each further key %.1f us; MKs/MK %.2f' % (i, T[i, 'MK g=64']['scan'], T[i, 'MKs g=64']['scan'],
          (T[i, 'MK g=64']['scan'] - T[i, 'MK']['scan']) / 56, T[i, 'MKs']['scan'] / T[i, 'MK']['scan']))
print('whole calls, cell scan in us (avx512 | avx2 | sse2), and the ratio to form S')
for k in T:
    if k[0] == 'avx2' and ', ' in k[1] and k[1].startswith('MK'):
        row(k[1], lambda i: '%.0f (%.1f)' % (T[i, k[1]]['scan'], T[i, k[1]]['scan'] / T[i, k[1].split()[0]]['scan']), ('avx512', 'avx2', 'sse2'))
row('restoring a year, MK form K, avx2, core-days', lambda b: '%.0f (%s)' % (8 * T['avx2', 'MK form K, ' + b]['scan'] * year / 864e8, b), ('note 000003', 'AWS-LC', 'ml-kem'))
check = 43.255 + (7500 - 1536) * (43.255 - 19.844) / (1536 - 512)  # ms, from the sealed blocks of ledger/bench.out
print('block check scaled to 7,500 payments: %.2f s, %.1f core-days a year' % (check / 1e3, check * year / 7500 / 864e5))
print('sealed-cell D.8, level D, avx2, us a cell')
row('Own, Out and the answer up to Open', lambda k: '%.0f' % (T['avx2', k]['ownout'] + T['avx2', k]['open']))
row('of which the answer', lambda k: '%.0f' % T['avx2', k]['open'])
row('Own, Out and the whole of Credit', lambda k: '%.0f' % (T['avx2', k]['ownout'] + T['avx2', k]['credit']))
print('level S under MKs, avx2: %.1f s a day at one a second, %.1f core-days a day at 50,000' % (T['avx2', 'MKs']['scan'] * 86400 / 1e6, T['avx2', 'MKs']['scan'] * 5e4 / 1e6))
print('standard-parts Appendix D, padded KS (g = 1 | 2 | 4 | 8)')
for b in ('note 000003', 'AWS-LC', 'ml-kem crate', 'own'):
    for i in ('avx512', 'avx2'):
        ks = ['KS g=%d, %s' % (g, b) for g in (1, 2, 4, 8)]; plain = T[i, 'KS plain g=4, ' + b]
        row('%s, %s: cell scan, ms' % (b, i), lambda k: '%.3f' % (T[i, k]['scan'] / 1e3), ks)
        row('  restoring eight accounts over a year, core-days', lambda k: '%.0f' % (8 * T[i, k]['scan'] * year / 864e8), ks)
        print('  g=4: plain %.3f ms, padding adds %.0f%%; Enc %.0f us; Fill %.0f us, plain %.0f; 1,536 cells under 8 accounts %.2f s (L34 %.2f); against L34 %.2f' % (
            plain['scan'] / 1e3, 100 * (T[i, ks[2]]['scan'] / plain['scan'] - 1), T[i, ks[2]]['enc'], T[i, ks[2]]['fill'], plain['fill'],
            8 * 1536 * T[i, ks[2]]['scan'] / 1e6, 8 * 1536 * T[i, 'L34']['scan'] / 1e6, T[i, ks[2]]['scan'] / T[i, 'L34']['scan']))
