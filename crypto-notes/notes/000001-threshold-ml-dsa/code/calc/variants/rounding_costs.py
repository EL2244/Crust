"""Bytes of the secret rounding and of a signature on each engine, for the smoothed rounding and for the capped window: controls and tables.

Run: python3 rounding_costs.py
"""
import sys

import _rounding_costs as RC
from _leaders_rows import TABLE
from _rounding_costs import *

sh = lambda d, ks: ' '.join('%s %s' % (k, ('%.3g' % d[k] if isinstance(d[k], float) else d[k])) for k in ks.split() if k in d)
res = []
def check(name, got, want, tol): ok = all(abs(g/w - 1) <= tol for g, w in zip(got, want)); res.append(ok); print('ok  ' if ok else 'FAIL', name, [round(g, 2) for g in got], 'within %g%% of' % (100*tol), want)
def nunatak():
    p1 = lowpass(2*cell(14) + 32*196 + 127)*0.9961; p2 = (1 - (2*cell(16) + 16*196)/q)**NZ; (dy, ey), (dw, ew) = adder(16, 3, 3), adder(14, 4, 3); a = 1/(p1*p2); o = a*p1; fl = a*(1 + p1)
    D = a*(192*dw + 4*TAG + 2*PT + CD + 2*KT/32) + o*160*dy; Eq = a*(192*ew + CE) + o*160*ey
    return (D + 2*Eq + a*800 + o*(8096 + TAG) + a*3872 + 1344 + 3680 + TAG + 1920 + 2*MAC*fl)/1e3, (Eq + a*3872 + 1344 + 3680 + TAG + 1920 + MAC*fl)/1e3
check('Nunatak, all three and busiest, with the share of hints of nunatak_costs.out', nunatak(), (157.8, 57.4), 0.01)
def leaders(f, b, bp, ur, uy, fy, A, n):
    e = Eng(2*f+1, f, f+1); T = f+1; ands = A*(f*(bp+3) - 1)*192 + n*(f*(b+2) - 1)*160; lead = n*25*160 + A*((50 + ur)*192 + uy*160)
    each = (n + 2*A)*T*E + n*T*480/e.M + A/32*(e.fixed(32*ands*8/A, 32*f*NW*50) - 1100 + T*8096); B = (uy + fy + 3)*160
    return e.busiest(1, (ands, f*lead, lead, each), A*(768 + 4416 + E*f) + n*(3680 + E*f) + B*(f/2 + 1), 0)[0]/1e3
check('Nunatak with leaders at its attempts, against nunatak_leaders_costs.out,', [leaders(*x, TABLE[x[0]][0], TABLE[x[0]][3]) for x in ((2,19,15,4,4,5), (3,19,14,5,5,3), (4,19,14,5,6,2), (6,20,14,4,4,4))], tuple(round(TABLE[f][1]) for f in (2, 3, 4, 6)), 0.05)
def otc(T, silent):
    out = []
    for b in range(15 + int(log2(T-1)), 18 + int(log2(T-1))):
        for b2 in range(13 + int(log2(T-1)), 16 + int(log2(T-1))):
            F = lambda x: ceil((T-1)*(q/2**x + 4)) + 2; py = exp(-NZ*(16*196 + F(b))/q); pr = 0.995*exp(-NW*(32*196 + F(b2))/q); out.append(ot(T, b2, 'window', 1/(pr*py), silent, b, 1/py))
    return min(out)
check('Nunatak on oblivious transfer, MB, against ot_bytes.out,', [otc(3, False), otc(17, False), otc(3, True), otc(17, True)], (18.6, 225.9, 4.4, 45.8), 0.03)
e = Eng(25, 8, 17, 'keys', 2, 5); check('a packed AND on pair keys, 8 of 25 corrupt, bits, against the engine of proofs/seed-engine-large.md,', [e.show + e.mask], (0.627,), 0.08)
bad = abs(leaders(2,19,10,4,4,5,TABLE[2][0],TABLE[2][3])/TABLE[2][1] - 1) > 0.05; res.append(bad); print('ok  ' if bad else 'FAIL', 'control of the control: five places fewer miss the row')
print('== the smoothed rounding, one attempt with its release, b = 6, 7, 8')
for n in ['three', 'three, own'] + list(SET) + [(k, T) for k in ('ot', 'silent', 'squares') for T in (3, 17)]:
    print(n, '|', ' | '.join(sh(coarse(n, b), 'kB helper down shows code secs noise') for b in (6, 7, 8)))
print('== the capped window, at margin m')
for m in (196, 166, 119, 90, 75):
    print('m', m)
    for own in (False, True):
        for lean in (True, False): print('  three, own %d' % own, sh(three_window(m, own, lean=lean), 'kB all D E1 E2 A rounds b r how'))
    for n, e in SET.items(): print(' ', n, '|', sh(window(e, m), 'kB helper A rounds b r how code shows cut ahead after down secs'), '| fast', sh(window(e, m, lean=False), 'kB rounds'), '| y reused', sh(window(e, m, reuse=True), 'kB'), '| blocks 3, 6: %.3g %.3g, %.3g %.3g' % (window_blocks(e, m, 3) + window_blocks(e, m, 6)), '| K 128', sh(window(e, m, K=128), 'kB'))
    for T in (3, 17): print('  OT', T, ['%.3g' % x for x in ot_window(T, m)], 'silent', ['%.3g' % x for x in ot_window(T, m, True)], 'squares %.2f MB' % ((squares(T, 'window') + 0.006)/(0.976*lowpass(32*m + 256))))
print('== once per key, kB from a party on seeds: seeds sent and stored; s2 by digits; s2 by gates; s1 and t; tag keys')
for N, f in ((5, 2), (7, 3), (9, 4), (13, 6), (17, 8), (25, 12), (25, 8)):
    print(N, f, '%.1f %.1f; %.1f; %.0f; %.1f; %.0f' % (comb(N, f)*(N-f-1)*32/N/1e3, comb(N-1, f)*32/1e3, 4*23*192/1e3 + 6, (20*47 + 12 + 25 + 25*(f+1) + 28 + 46*(f+1)/N)*192*1.03/1e3 + 25, (3680 + Z + 4416)/1e3, N*8.096))
print('== a first signature on a batch of 8 attempts, kB (signs with 1 - (1 - p)^8)')
for n in ('3 of 5', '5 of 9', '7 of 13', '9 of 17', '13 of 25, keys of 3', '17 of 25, f 8, keys of 2, packed 5'):
    print(n, [round(window(SET[n], m, K=8)['first']) for m in (196, 119)])
x = [(c['batch'], 32*c['helper']) for c in (coarse(n, 7) for n in ('3 of 5', '7 of 13', '5 of 7, f 2'))]
res.append(all(abs(b/h - 1) < 1e-9 for b, h in x[:2]) and x[2][0] < 0.9*x[2][1])
print('ok  ' if res[-1] else 'FAIL', 'where each window holds all parties, a batch of 32 smoothed attempts is 32 times what a helper sends for one: %.0f and %.0f kB; control: two spare parties let signers take Shows over, %.0f against %.0f' % (x[0][0], x[1][0], *x[2]))
print('== the two schedules: kB and rounds with stages where they save; with no stages')
for n in SET: print(n, '|', '; '.join('%d: %.0f in %.1f, %.0f in %.1f' % (m, window(SET[n], m)['kB'], window(SET[n], m)['rounds'], window(SET[n], m, lean=False)['kB'], window(SET[n], m, lean=False)['rounds']) for m in (196, 166, 119, 90, 75)))
print('bytes received over bytes sent at m = 196: %.1f to %.1f, and %.1f and %.1f on all seeds at 17 of 25' % (tuple(f(window(e, 196)['down']/window(e, 196)['kB'] for n, e in SET.items() if '25, f 8, seeds' not in n) for f in (min, max)) + tuple(window(SET[n], 196)['down']/window(SET[n], 196)['kB'] for n in ('17 of 25, f 8, seeds', '17 of 25, f 8, seeds, packed 5'))))
print('== rows on dealt or packed wires: elements of 37 bytes and a seed for each support in each batch; codes whose rows all have f + 1 ones (no such seeds)')
FULL = {(25, 8): [(4, [1,1,2,2,2,4,4,4,7,7,7,7,8,8,9,9,9,10,10,12,12])], (25, 12): [(3, [1]*4 + [2]*4 + [3]*3 + [4]*4 + [5]*3 + [6]*3 + [7]*3)]}
class Full(Eng):
    def nets(s, places, public): return [network(k, c, s.f, places, public) for k, c in FULL[s.M, s.f]]
up, upc, upf = [], [], []
for n, e in SET.items():
    if e.M < 25 or e.T == 25 or (e.mode == 'seeds' and e.k == 1): continue
    w, c = window(e, 196), coarse(n, 8); RC.E = 37; w2, c2 = window(e, 196), coarse(n, 8); RC.E = 32; seed = (e.mode == 'keys')*4*(e.M-e.f-1)*32/32/1e3
    up.append((w2['kB'] + seed*w2['A'])/w['kB'] - 1); upc.append((c2['kB'] + seed)/c['kB'] - 1); x = window(Full(e.N, e.f, e.T, e.mode, e.g, e.k), 196)['kB']; upf.append(x/w['kB'] - 1)
    print(n, '| window %.0f, +%.1f%%; smoothed %.1f, +%.1f%%; full rows %.0f, +%.1f%%' % (w['kB'], 100*up[-1], c['kB'], 100*upc[-1], x, 100*upf[-1]))
res.append(max(up + upc) < 0.025 and max(upf) < 0.06); print('ok  ' if res[-1] else 'FAIL', 'the wider field and the seeds add under 2.5%, and full rows under 6%')
life = lambda N, f: (N-f)/N*120000**2*(1/36 - 1/4096)
print('batches of 32 with no reports that end a key at margin 196:', [(N, f, round(life(N, f)/(32*640), -2)) for N, f in ((5, 2), (13, 6), (25, 12), (25, 8))])
print('%d of %d checks hold' % (sum(res), len(res))); sys.exit(0 if all(res) else 1)
