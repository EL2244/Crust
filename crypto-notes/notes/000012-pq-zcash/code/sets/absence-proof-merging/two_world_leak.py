#!/usr/bin/env python3
# Sessions open at wakes (x0 = base index, moved on the grid): two-world test with overflow, late notes, lies, loss, rollback, clones. view = asks to all services (equality pattern).
# a / b / c: pairs told apart / of these with equal classes / of these also with equal entries (session, note, from); n pairs.
import random, copy
DL = [0]; G, U, N = 6, 4, 20
def run(notes, ev, late):
    view = []; ent = []; hc = [0]; dev = {0: dict(x=None, s=None, last=None, cov=set())}; snap = {}
    def word(l, f):
        return ('jd', l['i'], f) if l['t'] is None else ('n', l['t'], f)
    tab = lambda s, a, b: [[word(l, f) for f in range(a, b)] for l in s['L']]
    for t, d, op in ev:
        if op == 'clone': dev[1] = copy.deepcopy(dev[0]); continue
        if op == 'snap': snap = copy.deepcopy(dev[0]); continue
        if op == 'back': dev[0] = copy.deepcopy(snap); continue
        if op == 'loss': dev[0] = dict(x=None, s=None, last=None, cov=set()); continue
        if d not in dev: continue
        w = dev[d]; live = {k for k, n in enumerate(notes) if n[0] + late.get(k, 0) <= t + 1 < n[1]}
        wake = w['last'] is None or t - w['last'] >= 2; w['last'] = t
        if w['s'] is None and not wake:
            if t % G == 0: w['x'] = t; w['cov'] = set(live)
            continue
        if w['s'] is None:
            x = w['x']; x0 = x if x is not None else G * (min([notes[k][0] for k in live] + [t]) // G)
            if x0 >= t: w['x'] = t; w['cov'] = set(live); continue
            e = sorted(k for k in live if x is None or k in w['cov'] or notes[k][0] >= x); n = U
            while n < len(e): n *= 2
            w['s'] = dict(x0=x0, te=x0, h=hc[0], L=[dict(t=k, i=None) for k in e] + [dict(t=None, i=i) for i in range(n - len(e))]); hc[0] += 1
            ent += [(d, w['s']['h'], k, x0) for k in e]
        s = w['s']
        if s['te'] == s['x0'] < t: view.append(('hand', s['h'], s['te'], t, tab(s, s['te'], t))); s['te'] = t
        if op: view.append(('again', s['x0'], s['te'], 0, tab(s, s['x0'], s['te'])))
        if op == 3: continue
        if op != 2: view.append(('close', s['h'], t, 0, []))
        w['x'] = s['te']; w['last'] = s['te']; w['cov'] = set(live); w['s'] = None
    occ = {}; lanes = {}
    for a, v in enumerate(view):
        for j, ws in enumerate(v[4]):
            key = (v[1] if v[0] == 'hand' else ('r', a), j); lanes.setdefault(key, [])
            for y in ws: lanes[key].append((a, y)); occ.setdefault(y, []).append((a, key))
    col = {k: hash(k[0]) for k in lanes}
    for _ in range(3): col = {k: hash((col[k], tuple((a, y[2], tuple(sorted((b, col[o]) for b, o in occ[y]))) for a, y in ws))) for k, ws in lanes.items()}
    hs = lambda k: {(a, b) for y, o in occ.items() if y[0] in k for _, p in o for _, q in o for a, b in [(p[0], q[0])] if type(a) is int and type(b) is int and a < b}
    DL[0] += bool(hs(['jd']) - hs(['n']))
    mined = any(y[0] == 'n' and y[2] >= notes[y[1]][1] - 1 for y in occ)    # spend mined in epoch k shows at most nf_(k-1) .. nf_(k+1)
    return tuple(v[:4] + (len(v[4]),) for v in view), tuple(sorted(col.values())), ent, mined
for name in ['kept', 'loss', 'rollback', 'clone']:
    r = random.Random(7); c = {k: [0] * 4 for k in ['birth', 'spend', 'extra']}; mn = 0
    for _ in range(12000):
        notes = [[b, b + r.choice([99, r.randrange(2, 9)])] for b in sorted(r.randrange(1, N - 3) for _ in range(r.randrange(1, 2 * U)))]
        ev = []; on = [r.random() < .5, r.random() < .5]; a, b = sorted(r.sample(range(1, N), 2))
        for t in range(N):
            if t == a: ev += [(t, 0, {'kept': 'snap', 'loss': 'loss', 'rollback': 'snap', 'clone': 'clone'}[name])]
            if t == b and name == 'rollback': ev += [(t, 0, 'back')]
            ev += [(t, d, r.choice([1, 2, 3]) if r.random() < .15 else 0) for d in (0, 1) if on[d] or r.random() < .5 or t == 0]
        late = {0: 4} if r.random() < .3 else {}
        k = r.randrange(len(notes)); w = [list(n) for n in notes]; kind = r.choice(list(c))
        if kind == 'birth':
            w[k][0] += 1
            if w[k][0] + 1 >= w[k][1]: continue
        elif kind == 'spend':
            if w[k][1] > N: continue
            w[k][1] += 1
        else: w.append([r.randrange(1, N - 3), 99])
        p, q = run(notes, ev, late), run(w, ev, late); mn += p[3]; y = c[kind]; y[3] += 1
        if p[:2] != q[:2]:
            y[0] += 1
            if p[0] == q[0]:
                y[1] += 1; y[2] += p[2] == q[2]
    print(name, {k: '%d/%d/%d of %d' % tuple(v) for k, v in c.items()}, 'mined word listed', mn, 'runs with two tables linked by decoys only', DL[0], 'of', 2 * sum(v[3] for v in c.values())); DL[0] = 0
