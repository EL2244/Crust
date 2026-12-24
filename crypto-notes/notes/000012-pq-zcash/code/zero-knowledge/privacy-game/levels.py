"""Each scripted witness again with U, D, N off: a seen Pay or Redo becomes unseen and is shown by Build(block)."""

from driver import *

for mod in ('recursive:Recursive', 'recursive_memos:RecursiveMemos'):
    for name, c, ms, want in plug({'mod': mod}).CASES:
        if want != 'won' or 'minus' not in c:
            continue
        g, r = start({**c, 'mod': mod, 'level': ''})
        log = []
        for j, m in enumerate(ms):
            if m[:2] == ('build', 'merge'):
                m = ('build', 'block') + m[2:]
            l = [m]
            if m[0] in ('pay', 'redo') and ms[j + 1 : j + 2] != [('block', (2,))]:
                w = g.w0
                u = w.nu if m[0] == 'pay' else m[1]
                l.append(('build', 'block') + tuple(((u, len(w.vers[d].get(u, []))),) for d in (0, 1)))
            for x in l:
                if r == 'same':
                    r = g.do(x) if g.w0.allowed(x) else 'refused'
                    log.append(x)
        print(mod, name, c['p'], r, '; '.join(map(fmt, log)))
