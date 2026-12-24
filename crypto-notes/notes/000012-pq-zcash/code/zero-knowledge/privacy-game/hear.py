"""Hear accepts what Serve answers on closed epochs."""

from driver import *

for mod, p in (
    ('recursive:Recursive', {'svc': True, 'exp': 'far'}),
    ('recursive_memos:RecursiveMemos', {'svc': True, 'plain': True}),
):
    ok = 0
    n = 0
    for k in range(1, 9):
        g, r = start({'mod': mod, 'p': p})
        g.do(('wait', k))
        e = ep(g.w0.L['h'])
        for S_ in ((e - 1,), tuple(range(0, e))):
            h = g.clone()
            h.do(('ask', (A_, S_), (Y_, S_)))
            h.do(('hear', 0, 0))
            n += 2
            ok += sum(un(l[0].view[-1], 't')[1] == C(1) for l in h.cls[0])
    print(mod, 'Hear accepts Serve on closed epochs:', ok, 'of', n)
