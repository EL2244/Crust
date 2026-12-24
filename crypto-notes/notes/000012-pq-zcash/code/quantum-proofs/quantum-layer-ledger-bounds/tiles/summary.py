# Totals and invariants over the output lines of the exhaustive checker, read from standard input.
import re, sys, collections

n = st = ch = 0
bad = []
c = collections.Counter()
for l in sys.stdin:
    g = lambda k: int(re.search(r'\b' + k + r'=?(\d+)', l).group(1))
    n += 1
    st += g('states')
    ch += g('chains')
    E, G, L, D, X, k, H = [g(x) for x in "E G L D X k H".split()]
    B = min(map(int, re.findall(r'b(\d+)', re.search(r'Q\[(.*?)\]', l).group(1))))
    if 'DOUBLE' in l or 'inv=[]' not in l:
        bad.append(l)
    s1 = 'stuck=no' not in l
    s2 = 'sync=no' not in l
    c['B*E>=G+L', B * E >= G + L, 'paused', s1] += 1
    c['B*E>=G+L+D', B * E >= G + L + D, 'sync-paused', s2] += 1
    c['frag<=X+1', g('frag') <= X + 1] += 1
    c['win-bound', g('win') <= X + 1 + -(-(2 * G + L + D) // E)] += 1
    c['cov<=(2k+1)U', g('cov') <= (2 * k + 1) * (H // E)] += 1
print('configs', n, 'chain states', ch, 'states', st, 'violations', len(bad), *bad[:3])
for x in sorted(c):
    print('  ', x, c[x])
sys.exit(bool(bad))
