"""scen.py SCEN NAME SCRIPT ARGS...: scenarios for the runner (calls.h). SCRIPT (../replay.py on traces, ../plays.py, ../edge/*.py) runs, and calls of entries are
written down with the store before the call and the secrets of another party (B; the own ones if there is none), as changed pages. Taken: at most CAP (4) calls of each
form (entry, state, step or kind, lengths of input, reveals and reply); steps before the commit point only if FULL lists places: each round of these. One file for each size of store and such place."""
import sys, os, struct, runpy, atexit, numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)) + '/..'); import cproc
S, N = sys.argv[1:3]; os.makedirs(S, exist_ok=True); CAP = int(os.environ.get('CAP', 4)); seen, F, real, peers = {}, {}, cproc.Lib.entry, {}; FULL = os.environ.get('FULL', '').split(',')
def pages(old, new):
    n = new.size // 4096 * 4096; at = [4096 * int(i) for i in np.flatnonzero((old[:n].view(np.uint64).reshape(-1, 512) != new[:n].view(np.uint64).reshape(-1, 512)).any(1))] + [n]
    for a in at: old[a:a + 4096] = new[a:a + 4096]
    return b''.join(struct.pack('<QQ', a, new[a:a + 4096].size) + new[a:a + 4096].tobytes() for a in at)
def few(k, n): seen[k] = seen.get(k, 0) + 1; return seen[k] <= n
def entry(s, e, store, inp=b'', msg=b'', priv=b'', coins=b'', inplace=False):
    x = [bytes(y) for y in (inp, msg, priv, coins)]; size = store[0].size, store[1].size; st = int(store[0][0]) if size[0] else 0; early = st < 3 and e in ('j_firste', 'j_stepe')
    form = e, st, size, x[0][1:2 + (e == 'j_free')] if e in ('j_phase', 'j_free') else x[0][65:66] + x[0][197:198] if 'hear' in e else store[0][8738:8746].tobytes() * early, len(x[0])
    B = peers.setdefault(size, {}); size += (form[3][0],) * early if early else ()
    if early and str(size[2]) not in FULL: size = size[:2] + (-1,)
    if size not in F: F[size] = dict(f=open(f'{S}/{N}-{len(F)}.sc', 'wb'), n={}, at=[np.zeros(n, np.uint8) for n in size[:2] + size[1:2]]); F[size]['f'].write(bytes(24))
    g = F[size]; me = hash(store[1][1568:18088].tobytes() + x[2]); take = (not early or str(size[2]) in FULL) and few(form, 1 << 30 if size[1] < 1 << 23 else 1 if early else 16 * CAP)
    o = next((y for k, y in reversed(B.items()) if k != me and y[0] is not store and (not size[0] or y[0][0][0] == st) and (len(y[1]), len(y[2])) == (len(x[2]), len(x[3]))), (store, x[2], x[3]))
    if take: was = [y.copy() for y in store]; was.append(was[1] if o[0] is store else o[0][1])
    B.pop(me, None); B[me] = store, x[2], x[3]
    if len(B) > 3: del B[next(iter(B))]
    r = real(s, e, store, inp, msg, priv, coins, inplace)
    if take and few((form, len(r[0]), tuple(y if len(y) == 8 else len(y) for y in s.reveals)), CAP):
        g['n'][e] = g['n'].get(e, 0) + 1; g['n']['B'] = g['n'].get('B', 0) + (o[0] is not store)
        g['f'].write(struct.pack('<32s', e.encode()) + b''.join(struct.pack('<Q', len(y)) + y for y in [*map(pages, g['at'], was), *x, *o[1:]]))
    return r
def end():
    for size, g in F.items():
        f, n = g['f'], sum(g['n'].values()) - g['n'].get('B', 0); f.seek(0); f.write(struct.pack('<QQQ', *size[:2], n)); f.close(); print(os.path.basename(f.name), size, g['n'])
        if not n: os.remove(f.name)
cproc.Lib.entry = entry; atexit.register(end); sys.argv = sys.argv[3:]; sys.path.insert(0, os.path.dirname(os.path.abspath(sys.argv[0]))); runpy.run_path(sys.argv[0], run_name='__main__')
