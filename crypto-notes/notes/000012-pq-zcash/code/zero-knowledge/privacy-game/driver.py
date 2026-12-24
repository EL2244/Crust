"""Search engine for the plug-ins, used by attack_recursive.py and attack_logged.py.  usage: SCRIPT MOD:Class "{cfg}" CMD args      (NP = processes, default 2)
cfg: p = dict of plug-in arguments; extra = clause names ('all' = P.ALL); minus = names left out; level, inband, off, check, weak as in the engine.
CMD: ex MENU:DEPTH.. | rnd RUNS LEN | first SECS | del SECS [names] | plants SECS [names] | sens RUNS LEN [names] | served RUNS | cases
Plug-in extras: E, VMAX, F0, START, CL, ALL, PATHS (pick paths into an upload), OPATH (into an opening), LABELS, PLANTS, CASES,
rs(w) heights worth naming as r, adv(w) list of move lists, radv(w, R) one random move list, why (reason of the last refusal)."""

import sys, os, time, random, itertools, importlib
from multiprocessing import Pool, Value
from extension import *
import extension, moves
from moves import H, AD, K, O, IN, SL, OP, A_, B_, R_, Y_, plans, pairs, asks, forget

FOUND = Value('b', 0, lock=False)
MOD = None
MENUS, ORDER, MOVES = {}, [], {}
CAP = int(os.environ.get('CAP', 40))


def use(menus, order, rmove, s2plan, steps):
    MENUS.update(menus)
    ORDER[:] = order
    MOVES.update(rmove=rmove, s2plan=s2plan, steps=steps)


def fmt(m):
    return 'wait %d' % m[1] if m[0] == 'wait' else 'A:%s%r' % (m[1], m[2:]) if m[0] == 'x' else moves.fmt(m)


def plug(cfg):
    mod, cl = cfg.get('mod', MOD).split(':')
    P = getattr(importlib.import_module(mod), cl)(**cfg.get('p', {}))
    game.E, game.VMAX = P.E, P.VMAX
    return P


def start(cfg):
    P = plug(cfg)
    k = {a: b for a, b in cfg.items() if a in ('level', 'inband', 'off', 'check', 'weak')}
    k.setdefault('inband', getattr(P, 'inband', None))
    ex = cfg.get('extra', ())
    ex = [c for c in (P.ALL if ex == 'all' else ex) if c not in cfg.get('minus', ())]
    g = XGame(P, **k)
    for m in P.START:
        r = g.do(m)
        g.cls = g.cls[-1:]
        if r != 'same':
            return g, r
    # the opening is equal on both sides: fix its small coins
    g.cls = [tuple(l[:1] for l in g.cls[0])]
    g.n0 = len(g.log)
    for l in g.cls[0]:
        l[0].extra = tuple(ex)
        l[0].wt = Fr(1)
    return g, 'same'


def play(g, ms, i=None):
    g = g.clone(i)
    for m in ms:
        try:
            r = g.do(m)
        except (IndexError, KeyError):
            return g, 'skip'
        if r != 'same':
            return g, r
    return g, 'same'


def waits(w):
    return [[('tick',)], [('wait', 1)]] + [[('wait', k)] for k in getattr(w.P, 'WAITS', ())]


def blocks(w):
    n = len(w.pool)
    return [[('block', (j,))] for j in range(max(2, n - 3), n)] + ([[('block', ((n - 2, n - 1),))]] if n >= 4 else [])


def redos(w, fs):
    return [[m] for m in (('redo', u, r, f) for u in range(2, w.nu) for r in w.P.rs(w)[:2] for f in fs) if w.allowed(m)]


def node(g, i, ms, menu, d, cnt, stop):
    top = len(sym.TAB)
    g2, r = play(g, ms, i)
    cnt[0] += 1
    cnt[2] += r == 'skip'
    res = None
    if r not in ('same', 'skip'):
        res = (r, g2.log)
    elif r == 'same' and d > 1:
        res = dfs(g2, menu, d - 1, cnt, stop)
    forget(top)
    return res


def dfs(g, menu, d, cnt, stop):
    for i, c in enumerate(g.cls):
        if len(c[0]) + len(c[1]) > CAP:
            cnt[3] += 1
            continue
        for ms in menu(c[0][0]):
            if time.time() > stop or FOUND.value:
                cnt[1] = 1
                return None
            res = node(g, i, ms, menu, d, cnt, stop)
            if res:
                return res


def job(a):
    cfg, name, d, ms, stop = a
    cnt = [0, 0, 0, 0]
    if time.time() > stop or FOUND.value:
        return [0, 1, 0, 0], None
    g, _ = start(cfg)
    return cnt, node(g, 0, ms, MENUS[name], d, cnt, stop)


def exhaustive(pool, cfg, name, d, secs):
    g, r = start(cfg)
    tot, best, stop = [0, 0, 0, 0], None, time.time() + secs
    if r != 'same':
        return tot, (r, g.log)
    for cnt, res in pool.imap_unordered(
        job, [(cfg, name, d, ms, stop) for ms in MENUS[name](g.w0)], 8 if d == 1 else 1
    ):
        tot = [x + y for x, y in zip(tot, cnt)]
        if res and (not best or len(res[1]) < len(best[1])):
            best = res
            FOUND.value = 1
    FOUND.value = 0
    return tot, best


def shrink(cfg, res):
    g, r = start(cfg)
    if r != 'same':
        return res
    ms = res[1][g.n0 :]
    again = True

    def wins(l):
        h = g.clone()
        try:
            for m in l:
                h.cls = [c for c in h.cls if c[0][0].allowed(m)]
                if not h.cls or h.size > 400:
                    return None
                y = h.do(m)
                if y != 'same':
                    return h.log[g.n0 :] if y == res[0] else None
        except (IndexError, KeyError):
            return None

    while again:
        again = False
        for i, j, x in [(i, j, x) for i in range(len(ms)) for j in range(len(ms), i, -1) for x in ([], [('tick',)])]:
            c = wins(ms[:i] + x + ms[j:]) if j - i > len(x) else None
            if c:
                ms, again = c, True
                break
    return res[0], ms


def line(cfg, res):
    res = res and shrink(cfg, res)
    return res[0] + ': ' + '; '.join(map(fmt, res[1])) if res else 'none found'


def rrun(a):
    cfg, seed, steps = a
    R = random.Random(seed)
    extension.RND.seed(seed)
    top = len(sym.TAB)
    g, r = start(cfg)
    done = Counter()
    n0 = g.n0
    tries = 0
    while len(g.log) < steps + n0 and r == 'same' and tries < 60 * steps:
        tries += 1
        try:
            ms = MOVES['rmove'](g.w0, R)
            if not g.w0.allowed(ms[0]):
                continue
        except (IndexError, KeyError):
            continue
        g2, r2 = play(g, ms)
        if r2 == 'skip':
            continue
        if r2 == 'same':
            g2.cls = [R.choice(g2.cls)]
            if g2.size > max(CAP // 2, g.size):
                done['capped'] += 1
                continue
        for m in ms:
            done[m[0] + ('*' if m[0] in ('pay', 'ask', 'addr', 'build', 'wake') and m[-1] != m[-2] else '')] += 1
        if ms[0][0] in ('pay', 'redo', 'build') and FAIL in g2.w0.view[len(g.w0.view) :][:1]:
            done['idle ' + ms[0][0]] += 1
        g, r = g2, r2
    w = g.w0
    done.update(landed=len(w.landed) - 2, taken=w.ngive, epochs=ep(w.P.height(w.L)))
    res = (r, g.log, seed) if r != 'same' else None
    forget(top)
    return done, res


# one world, bare game: S2 in every state; S3 = admitted seen queries that fail
def served(a):
    cfg, seed = a
    R = random.Random(seed)
    extension.RND.seed(seed)
    top = len(sym.TAB)
    w = start(cfg)[0].w0
    out = Counter()
    ex = {}
    for _ in range(300):
        try:
            ms = MOVES['rmove'](w, R)
            m = ms[0]
            if m[0] == 'pay':
                m = ms[0] = ('pay', m[1], m[1])
            if not w.allowed(m) or m[0] in ('pick', 'maul'):
                continue
            w2 = w.clone()
            w.P.why = ''
            w2 = w2.one(m)[0]
            why = w.P.why
            q = m[1] if m[0] == 'pay' else w.plan[0][m[1]] if m[0] == 'redo' else None
            if m[0] in ('addr', 'ask', 'pay', 'redo'):
                dom = (
                    not q
                    or q[1]
                    and all(o[1][0] in 'ha' for o in outs(q) if isinstance(o[1], tuple))
                    and all(isinstance(o[1], tuple) for o in outs(q))
                    and ep(q[4] if m[0] == 'pay' else m[2]) >= ep(w.P.height(w.L)) - 1
                    and not (m[0] == 'redo' and m[1] in w.landed)
                )
                if dom:
                    k = 'S3 %s: %s' % (m[0], why if w2.view[len(w.view)] == FAIL else 'ok')
                    out[k] += 1
                    ex[k] = min(ex.get(k, 'x' * 999), fmt(m), key=len)
            for x in ms[1:]:
                w2 = w2.one(x)[0]
            w = w2
            q = MOVES['s2plan'](w, R)
            if w.well(0, q, q[4], q[3]) and w.allowed(('qpay', 0, w.nu, q)):
                k = 'S2 ' + (S2(w, q, R.randrange(3)) or 'ok')
                k += ' f=%d' % q[3] * ('not valid' in k)
                out[k] += 1
                ex[k] = min(ex.get(k, 'x' * 999), fmt(('pay', q, q)), key=len)
        except (IndexError, KeyError):
            continue
    forget(top)
    return out, ex


def first(pool, cfg, secs, hint=None):  # menus by rising cost, then random runs
    n = 0
    stop = time.time() + secs
    for name, d in sorted([x for x in ORDER if x[0] in MENUS], key=lambda x: x[0] != hint):
        if time.time() > stop:
            break
        c, res = exhaustive(pool, cfg, name, d, min(secs / 3, stop - time.time()))
        n += c[0]
        if res:
            return res, '%s:%d, %d sequences' % (name, d, n)
    stop = time.time() + secs
    s = 0
    while time.time() < stop:
        bad = [x[1] for x in pool.map(rrun, [(cfg, s + j, MOVES['steps']) for j in range(8)]) if x[1]]
        s += 8
        if bad:
            return min(bad, key=lambda x: len(x[1])), 'random, %d runs' % s
    return None, '%d sequences, %d runs' % (n, s)


def main():
    global MOD
    MOD = sys.argv[1]
    cfg = eval(sys.argv[2])
    cfg['mod'] = MOD
    what = sys.argv[3]
    arg = sys.argv[4:]
    P = plug(cfg)
    tag = '%s %s' % (MOD, sys.argv[2])
    HINT = getattr(P, 'HINT', {})
    MENUS.update(getattr(P, 'MENUS', {}))
    # P.CASES: (name, cfg changes, moves, expected)
    if what == 'cases':
        for name, c, ms, want in P.CASES:
            c = {**cfg, **c, 'p': {**cfg.get('p', {}), **c.get('p', {})}}
            g, r = start(c)
            n = len(g.w0.view)
            for j, m in enumerate(ms):
                if not g.w0.allowed(m):
                    r = 'refused' + ' EARLY' * (j < len(ms) - 1)
                    break
                r = g.do(m)
                if r != 'same':
                    r += ' EARLY' * (j < len(ms) - 1)
                    break
            bits = [
                ' '.join(sym.show(t, 1) for t in l[0].view[n:] if TAB[t][0] == 'c' and t != C('valid'))
                for l in g.cls[0]
            ]
            print(
                '%-3s %-7s %s %s: %s  {%s | %s}'
                % (
                    'ok' if r == want else 'BAD',
                    r,
                    name,
                    {k: v for k, v in c.items() if k != 'mod'},
                    '; '.join(map(fmt, ms)),
                    *bits,
                )
            )
        sys.exit()
    with Pool(int(os.environ.get('NP', 2))) as pool:
        if what == 'ex':
            for name, d in (x.split(':') for x in arg):
                n, res = exhaustive(pool, cfg, name, int(d), float(os.environ.get('SECS', 300)))
                print(
                    '%s menu %s depth %s: %d sequences%s (%d void, %d classes over cap), %s'
                    % (tag, name, d, n[0], ' CUT' * bool(n[1] and not res), n[2], n[3], line(cfg, res)),
                    flush=True,
                )
        if what == 'first':
            res, n = first(pool, cfg, float(arg[0]), *arg[1:])
            print(tag, line(cfg, res), '[%s]' % n)
        if what in ('del', 'plants'):
            for x in arg[1:] or (P.ALL if what == 'del' else P.PLANTS):
                c = {
                    **cfg,
                    'extra': 'all',
                    **({'minus': (x,)} if what == 'del' else {'p': {**cfg.get('p', {}), 'plant': x}}),
                }
                # a weakened clause
                if '-' in x:
                    c['extra'] = [x if y == x.split('-')[0] else y for y in P.ALL]
                    c['minus'] = ()
                res, n = first(pool, c, float(arg[0]), HINT.get(x))
                print('%s %s %-14s %s [%s]' % (tag, what, x, line(c, res), n), flush=True)
        # how often random runs find a deleted clause or a plant
        if what == 'sens':
            out = []
            for y in arg[2:] or P.ALL + P.PLANTS:
                c = {
                    **cfg,
                    'extra': 'all',
                    **({'minus': (y,)} if y in P.CL else {'p': {**cfg.get('p', {}), 'plant': y}}),
                }
                out.append(
                    '%s %d'
                    % (y, sum(bool(z[1]) for z in pool.map(rrun, [(c, s, int(arg[1])) for s in range(int(arg[0]))])))
                )
            print(tag, 'wins in %s random runs of %s:' % tuple(arg[:2]), ', '.join(out))
        if what == 'served':
            tot, ex = Counter(), {}
            for o, e in pool.map(served, [(cfg, s) for s in range(int(arg[0]))]):
                tot += o
                for k in e:
                    ex[k] = min(ex.get(k, 'x' * 999), e[k], key=len)
            print(tag, 'served')
            [print('  %6d %s%s' % (tot[k], k, '' if k.endswith('ok') else '   e.g. ' + ex[k])) for k in sorted(tot)]
        if what == 'rnd':
            tot, bad = Counter(), []
            s0 = int(os.environ.get('SEED', 0))
            for done, res in pool.imap_unordered(rrun, [(cfg, s0 + s, int(arg[1])) for s in range(int(arg[0]))]):
                tot += done
                bad += [res] * bool(res)
            print(
                '%s random: %s runs of %s queries, %d won; %s'
                % (tag, arg[0], arg[1], len(bad), ' '.join('%s %d' % x for x in sorted(tot.items())))
            )
            for b in sorted(bad, key=lambda x: len(x[1]))[: int(os.environ.get('SHOW', 1))]:
                print('  seed', b[2], line(cfg, b))
