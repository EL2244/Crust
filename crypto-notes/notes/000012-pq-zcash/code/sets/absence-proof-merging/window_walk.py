#!/usr/bin/env python3
# Random walk of the window rules; time in indices c (t = c - 1), forms live to e + 1, miners hold, bar or mine any live form.
# Mode 'rules' keeps every rule. Controls drop one: unl (picks prefer unlisted notes), no-chain, no-keep, replay-live, no-pad, short-link, forget.
# loss: the disk goes and the payment in flight is typed again; name: the user names unlisted notes; rk: a retry keeps a random input.
# counts runs with: dbl an act paid twice; s2live / s2mined a second service got a live word / a word of a mined form; out a form linked to the window's handle outside the stated closure;
# unw a form released AFTER the hand, linked at release, user not asked; retro a MINED form released before the hand and linked by it; over two tables list one name; late an unasked mined form linked only at the end;
# late-tables linked through other tables; payW a payment inside the window; retyped, LOSS-DBL a payment typed again after a loss, and paid twice
import random
N, g, TH = 26, 4, 3
def run(r, ct):
    cs = set(ct.split('+')); on = lambda c: c not in cs
    born = {k: 0 for k in range(r.randrange(2, 6))}; spent = {}; forms = []; acts = []; x = 1; tab = None; W = 0; last = 1; tabs = []; hit = set(); np = 0; done = False; listed = set()
    alive = lambda f, c: f['m'] is None and c <= f['e'] + 1 and not any(k in spent for k in f['in'])
    wd = lambda f: {('n', k, j) for k in f['in'] for j in (f['e'], f['e'] + 1)}
    def linked(viaT):
        S = set(tabs[w0]['w']) if w0 is not None else set(); L = set(); P = set(); ch = True
        while ch:
            ch = False
            for i, f in enumerate(forms):
                if i not in L and (wd(f) & S or f['p'] in P): L.add(i); S |= wd(f); P.add(f['p']); ch = True
            if viaT:
                for T in tabs:
                    if T['w'] & S and not T['w'] <= S: S |= T['w']; ch = True
        return L
    w0 = None
    def words(keys, a, b, pad): return {('n', k, f) if f < pad(k) else ('p', k, f) for k in keys for f in range(a, b)} | {('d', 0, f) for f in range(a, b)}
    def release(a, p, ins, c, asked):
        f = dict(a=a, p=p, e=c, m=None, ask=asked, post=w0 is not None); f['in'] = ins; forms.append(f)
        if w0 is not None and len(forms) - 1 in linked(False) and not asked: hit.add('unw')
    for c in range(2, N):
        t = c - 1
        if r.random() < .25: born[len(born)] = c
        for sub in range(2):
            for f in forms:      # miners
                if alive(f, c) and r.random() < .35:
                    f['m'] = c
                    for k in f['in']: spent[k] = f
                    born[len(born)] = c
                    if any(y is not f and y['a'] == f['a'] and y['m'] is not None for y in forms): hit.add('dbl')
            if sub or r.random() < .45: continue
            live = [k for k in born if k not in spent]
            if tab is not None:  # fetch
                if r.random() < .2:   # miss: replay to a second service
                    b = min(W, t) if on('replay-live') else W
                    pad = (lambda k: 99) if not on('no-pad') else (lambda k: spent[k]['e'] if k in spent and spent[k]['m'] < c else 99)
                    ws = words(tab['k'], tab['x0'], b, pad); tabs.append(dict(w=ws, re=True, c=c))
                    if any(y[0] == 'n' and y[2] >= t for y in ws): hit.add('s2live')
                elif c >= W: x = W; tab = None
                elif not on('forget'): x = t; tab = None; W = 0; listed = set()
                elif r.random() < .15 and not any(alive(f, c) for f in forms):
                    tabs[w0]['w'] |= words(tab['k'], W, W + g, lambda k: W if k in spent else 99); W += g
            if tab is None and t - max(last, W) >= TH and x < t: tabs.append(dict(w=words(live, x, t, lambda k: 99), re=False, c=c)); x = t
            elif tab is None and t % 6 == 0: x = max(x, t)
            last = t
            if not done and tab is None and r.random() < .3 and not any(f['m'] is None and f['e'] >= t - 1 for f in forms) and not any(alive(f, c) for f in forms):
                x = max(x, t); W = (c // g + r.randrange(1, 3)) * g; tab = dict(k=list(live), x0=x); listed = set(live); done = True
                tabs.append(dict(w=words(live, x, W, lambda k: 99), re=False, c=c)); w0 = len(tabs) - 1
                if any(forms[i]['m'] is not None for i in linked(False)): hit.add('retro')
                if any(alive(forms[i], c) for i in linked(False)): hit.add('unw')
            if 'loss' in cs and tab is not None and r.random() < .15:   # loss: the act is typed again, first note in order, nothing known
                u = [f for f in forms if alive(f, c) and not any(y['a'] == f['a'] and y['m'] is not None for y in forms)]
                if u:
                    hit.add('retyped')
                    if any(min(live) not in f['in'] for f in u): hit.add('LOSS-DBL')
                return hit
            # payments
            un = [a for a in acts if not any(f['a'] == a and f['m'] is not None for f in forms)]
            L = linked(False) if on('no-chain') else set()
            hot = {k for i in L for k in forms[i]['in'] if c <= forms[i]['e'] + (1 if on('short-link') else 0)} | (listed if c < W else set())
            m = r.random()
            if un and m < .3:     # new form of the last plan
                f = [f for f in forms if f['a'] == un[-1]][-1]
                if not any(k in spent for k in f['in']): release(f['a'], f['p'], f['in'], c, bool(set(f['in']) & hot) or any(forms[i]['p'] == f['p'] for i in L))
            elif m < .75:
                a = un[-1] if un and m < .55 else len(acts)
                if a == len(acts): acts.append(a)
                lf = [f for f in forms if f['a'] == a and alive(f, c)]; keep = set()
                if on('no-keep'):
                    for f in lf:
                        if not keep & set(f['in']): keep.add(r.choice(f['in']) if 'rk' in cs else min(f['in']))
                busy = {k for f in forms if alive(f, c) and f['a'] != a for k in f['in']}
                cold = [k for k in live if k not in hot and k not in busy and k not in keep]; warm = [k for k in live if k in hot and k not in busy and k not in keep]; n = r.randrange(1, 3)
                pool = (warm if keep & hot else cold) if keep else cold if len(cold) >= n else warm
                if on('unl'): pool = sorted(cold + warm)
                if 'name' in cs and not keep and pool and pool[0] in hot and cold: pool = cold   # the user says no and names unlisted notes
                ins = sorted(keep | set(sorted(pool)[:max(0, n - len(keep))]))
                if 'loss' in cs and busy: ins = []   # one act alive at a time
                if ins and w0 is not None and c < W: hit.add('payW'); (set(ins) & listed) or hit.add('payW-unlisted')
                if ins: np += 1; release(a, np, ins, c, bool(set(ins) & hot))
                elif not [f for f in forms if f['a'] == a]: acts.pop()
    M = set().union(*[wd(f) for f in forms if f['m'] is not None])
    if any(i != w0 and T['w'] & M for i, T in enumerate(tabs)): hit.add('s2mined')
    fr = [T['w'] for T in tabs if not T['re']]
    if any(a & b for i, a in enumerate(fr) for b in fr[:i]): hit.add('over')
    if w0 is not None:
        A, B = linked(False), linked(True)
        if any(forms[i]['post'] and not forms[i]['ask'] and forms[i]['m'] is not None for i in A): hit.add('late')
        if any(forms[i]['post'] and not forms[i]['ask'] and forms[i]['m'] is not None for i in B - A): hit.add('late-tables')
        x0 = min(y[2] for y in tabs[w0]['w']); Wf = max(y[2] for y in tabs[w0]['w']) + 1; K = {y[1] for y in tabs[w0]['w'] if y[0] == 'n'}
        D = {i for i, f in enumerate(forms) if wd(f) & tabs[w0]['w']}
        if D != {i for i, f in enumerate(forms) if set(f['in']) & K and x0 - 1 <= f['e'] < Wf}: hit.add('out')
    return hit
import collections
from multiprocessing import Pool
def job(ct):
    r = random.Random(3); c = collections.Counter(); n = 40000
    for _ in range(n): c.update(run(r, ct))
    return ct, n, dict(sorted(c.items()))
if __name__ == '__main__':
    with Pool() as p:
        for x in p.imap(job, 'rules unl no-chain no-keep replay-live no-pad short-link forget loss loss+unl loss+name loss+rk'.split()): print(*x, flush=True)
