# run.py N [steps=k] [s0=first seed] [halt=1] [uns=1,..] [opt=..] [var=a,b] [drop=..] [off=..] [mut=..] [ct=1] [show=k]
# [tail=k] [j=processes]
import sys, collections, multiprocessing as mp, re
import env, func, sim, real, pub

a = dict(x.split('=') for x in sys.argv[2:])
S = lambda k: set(a.get(k, '').split(',')) - {''}
func.VAR |= S('var')
func.DROP |= S('drop')
sim.OFF |= S('off')
real.MUT |= S('mut')
pub.PM |= S('mut')
env.HALT |= S('halt')
env.UNS |= S('uns')
env.OPT |= S('opt')
st = int(a.get('steps', 120))
s0 = int(a.get('s0', 0))


def kind(m):  # the kind of a mismatch: its words up to the first term, and that term's outer function
    if m.startswith('answer of'):
        return m.split(':')[0]
    o = []
    for w in m.split():
        h = re.match(r'[\w.:]*', w).group()
        if h != w or w[0].isdigit():
            return ' '.join(o + [h] * (h.isalpha() and w[len(h)] == '('))
        if w not in ('w0', 'w1'):
            o.append(w)
    return ' '.join(o)


def one(sd):
    m, e = env.run(sd, st)
    return sd, m, e.ct + e.F.ct, e.eq.tests, (e.tr, e.mk) if m else None


if __name__ == '__main__':
    with mp.Pool(int(a.get('j', 2))) as p:
        R = p.map(one, range(s0, s0 + int(sys.argv[1])), 4)
    ct = collections.Counter()
    cl = collections.defaultdict(list)
    for sd, m, c, t, tr in R:
        ct += c
        ct['tests'] += t
        if m:
            cl[kind(m)].append((len(tr[0]), sd, m, tr))
    print(
        pub.LED,
        pub.FORM,
        *[k + '=' + v for k, v in a.items() if k in ('opt', 'var', 'drop', 'off', 'mut', 'steps', 's0', 'uns', 'halt')],
        '| scripts',
        len(R),
        'mismatch',
        sum(map(len, cl.values())),
    )
    if cl:
        print(
            '    ' + '; '.join('%s %d' % (k, len(v)) for k, v in sorted(cl.items(), key=lambda x: (-len(x[1]), x[0])))
        )
    if a.get('ct'):
        print(dict(sorted(ct.items())))
    for k, v in cl.items():
        for n, sd, m, tr in sorted(v, key=lambda x: x[:2])[: int(a.get('show', 0))]:
            print('--', sd, m[:400])
            print({k: ''.join(x[0] for x in v if v[x]) for k, v in tr[1].items()})
            for x in tr[0][-int(a.get('tail', 40)) :]:
                print('  ', str(x)[:330])
