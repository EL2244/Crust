"""bitsum.py JSON...: sums of bits.py, against the model: acceptance given the opened shifts, law of the noise, sizes of the nonces."""
import sys, os, json, collections, numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)) + '/../ref'); from coin import F, A
C = collections.Counter(); noise = []; sh = []; xs = [[], []]; bad = []
for f in sys.argv[1:]:
    d = json.load(open(f)); C.update(d['C']); noise += d['noise']; sh += d['shifts']; xs[0] += d['xs'][0]; xs[1] += d['xs'][1]; bad += d['bad']
n = C['B 00'] + C['B 10'] + C['B 01'] + C['B 11']; a = C['B 10'] + C['B 01']
print('batches %d phases %d signed %d refused %d none %d no pair %d; %.2f signatures a batch, %.3f rounds, %.3f nonces a signature' % (C['batches'], C['phases'], C['signed'], C['refused'], C['none'], C['no pair'], C['signed'] / C['batches'], C['rounds'] / C['signed'], C['spent'] / C['signed']))
print('positions %d accept %d (%.4f +- %.4f) side 1 %d side 2 %d both %d' % (n, a, a / n, (a / n * (1 - a / n) / n) ** .5, C['B 10'], C['B 01'], C['B 11']))
for k in ('pos', 'slot'): print(k, ['%d: %d/%d/%d' % (j, C['%s %d B 10' % (k, j)], C['%s %d B 01' % (k, j)], sum(C['%s %d B %s' % (k, j, b)] for b in ('00', '01', '10', '11'))) for j in range(5) if C['%s %d B 00' % (k, j)]])
print('void %d of %d (%.4f; model 0.1007); live 10/01/11/00 %s (model .4141 .4141 .1719 0); full lists empty %d of %d' % (C['void'], C['kits'], C['void'] / C['kits'], [C['live ' + x] for x in ('10', '01', '11', '00')], C['none of full'], C['list 3']))
g = np.random.default_rng(2); m = 2000000; Fa, Aa = np.array(F[::-1]), np.array(A); PP = 16291530649
ab = lambda l, u: len(l) - np.searchsorted(np.sort(l), u, 'right')
u = g.integers(0, 1 << 50, m); fine = lambda: (15 - ab(Aa, g.integers(0, 1 << 50, m))) * (1 << 23) + g.integers(0, 1 << 23, (3, m)).sum(0)
n1, n2 = ab(Fa, u), ab(Fa, (1 << 50) - 1 - u); E1, E2 = (n1 - 1) * (1 << 27) + fine(), (n2 - 1) * (1 << 27) + fine(); r1, r2 = g.integers(0, PP, m), g.integers(0, PP, m)
mod = (E1 + (r1 & (1 << 27) - 1))[n1 > 0]; edges = np.quantile(mod, np.linspace(0, 1, 21)); edges[0], edges[-1] = -1, 1 << 40
for s in (0, 1):
    x = np.array([v for t, _, v in noise if t == s]); h = np.histogram(x, edges)[0]; print('noise of side %d: %d values, chi2 (19) %.1f, largest %.3fe9' % (s + 1, len(x), ((h - len(x) / 20) ** 2).sum() / (len(x) / 20), x.max() / 1e9))
def bit(t, nn, E, r):
    v = (t + E + r) % PP; lo = r >> 27 << 27; up, dn = (v - lo) % PP, (v - np.minimum(lo + (1 << 27), PP) + 1) % PP
    return (nn > 0) & (1546657819 <= dn) & (dn <= up) & (up < 5496951294)
k = 4000; p = []; both = 0
for i, (t1, t2) in enumerate(sh):
    o = g.integers(0, m - k); z = slice(o, o + k); b1, b2 = bit(t1, n1[z], E1[z], r1[z]), bit(t2, n2[z], E2[z], r2[z]); p.append((b1 != b2).mean()); both += (b1 & b2).mean()
s = np.array(sh, float); print('shifts: mean %.3f sd %.3f e9, correlation %.3f; acceptance given the shifts %.4f +- %.4f; both bits expected %.2f' % (s.mean() / 1e9, s.std() / 1e9, np.corrcoef(s.T)[0, 1], np.mean(p), np.std(p) / len(p) ** .5, both)); print('full lists empty, expected from this rate: %.1f' % (C['list 3'] * (1 - np.mean(p)) ** 3))
if xs[0]: print('deviation of x: %.0f and %.0f (model 256343, 362524), %d nonces' % (np.mean(xs[0]) ** .5, np.mean(xs[1]) ** .5, len(xs[0])))
print('faults', bad); sys.exit(bool(bad))
