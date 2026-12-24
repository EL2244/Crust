# summary.py < bench_runs.out : the median of each figure over the passes of bench.sh, and the comparisons that the
# pages quote
import re, sys, collections, statistics

R = collections.defaultdict(lambda: collections.defaultdict(list))
cpu = set()
for l in sys.stdin:
    if l.startswith('model name'):
        cpu.add(l.split(':')[1].strip())
        continue
    assert 'REFUSED' not in l
    n, a, o, rest = l.split(None, 3)
    for k, v in re.findall(r'([a-z]+) \(?([0-9.]+)', rest):
        R[n, a, o][k].append(float(v))
    R[n, a, o]['less'].append(float(re.search(r'\(([0-9]+)', rest)[1]))
    lo, hi = re.search(r'runs ([0-9]+)-([0-9]+)', rest).groups()
    R[n, a, o]['lo'].append(int(lo))
    R[n, a, o]['hi'].append(int(hi))
M = {
    k: {f: statistics.median(x) for f, x in v.items()} | {'lo': min(v['lo']), 'hi': max(v['hi'])} for k, v in R.items()
}
print(
    'One core of',
    *cpu,
    '; medians of',
    min(len(v['wallet']) for v in R.values()),
    'to',
    max(len(v['wallet']) for v in R.values()),
    'passes of 21 proofs. Times in ms, a try in ns, memory in MB. wallet = without grinding + expected grinding',
)
print(
    '%-22s %-8s %-6s %8s %6s %6s %6s %10s %6s %6s %6s %6s %6s %6s %6s'
    % tuple('set-K cpu oracle upload wallet less grind runs first try check relay packed rehash memory'.split())
)
for k, m in M.items():
    print(
        '%-22s %-8s %-6s %8d %6d %6d %6d %10s %6d %6.1f %6.2f %6.2f %6s %6.2f %6d'
        % (
            *k,
            m['upload'],
            m['less'] + m['grinding'],
            m['less'],
            m['grinding'],
            '%d-%d' % (m['lo'], m['hi']),
            m['first'],
            m['try'],
            m['check'],
            m['relay'],
            '%.2f' % m['packed'] if 'packed' in m else '-',
            m['rehash'],
            m['memory'],
        )
    )
w = lambda k: M[k]['less'] + M[k]['grinding']
pc = lambda a, b: '%+.0f%%' % (100 * a / b - 100)
print('\nThe chain against keyed BLAKE3: grinding, whole wallet, Check, relay')
for n, a, o in M:
    if o == 'chain':
        x, y = (n, a, o), (n, a, 'BLAKE3')
        print(
            '%-22s %-8s %+4d ms  %+4d ms %5s  %5s  %5s'
            % (
                n,
                a,
                M[x]['grinding'] - M[y]['grinding'],
                w(x) - w(y),
                pc(w(x), w(y)),
                pc(M[x]['check'], M[y]['check']),
                pc(M[x]['relay'], M[y]['relay']),
            )
        )
print('\nAgainst set W at K = 256: wallet, Check, relay, relay on the packed encoding, memory')
for o in 'BLAKE3', 'chain':
    y = 'W-256', 'gfni', o
    for n in 'A-256 A-full-tables-256 A-tape-256 A-S0-256 A-S0-wide-256 base-256'.split():
        x = n, 'gfni', o
        print(
            '%-22s %-6s %5s %5s %5s %5s  x%.2f'
            % (
                n,
                o,
                pc(w(x), w(y)),
                pc(M[x]['check'], M[y]['check']),
                pc(M[x]['relay'], M[y]['relay']),
                pc(M[x]['packed'], M[y]['relay']) if 'packed' in M[x] else '-',
                M[x]['memory'] / M[y]['memory'],
            )
        )
print(
    '\nWithout grinding, on BLAKE3: SHA-2 signer over SHAKE',
    *[
        '%+d ms' % (M['base-sha2-%d' % k, 'gfni', 'BLAKE3']['less'] - M['base-%d' % k, 'gfni', 'BLAKE3']['less'])
        for k in (128, 256)
    ],
    '; 32-bit symbols, with grinding %+d ms'
    % (w(('A-S0-wide-256', 'gfni', 'BLAKE3')) - w(('A-S0-256', 'gfni', 'BLAKE3'))),
)
x = 5 * 2**20 + 2**21 - (2**19 + 4 * 2**18 + 2**20)
print(
    'Grinding 20 bits in five rounds and 21 in the last, base set on the chain, computed from the time of a try:',
    *['%s +%.2f s' % (a, x * M['base-256', a, 'chain']['try'] / 1e9) for a in ('gfni', 'avx512bw', 'avx2')],
)
