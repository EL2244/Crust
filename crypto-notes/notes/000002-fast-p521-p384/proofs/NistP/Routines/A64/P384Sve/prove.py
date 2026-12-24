"""Certificates for the parts of carved functions (not trusted).  Needs svex and stagex on PATH."""
import concurrent.futures, hashlib, os, re, shutil, subprocess, sys
from carve import Element, p, U, LIMB, WORD, M64
num = lambda x: hex(x) if x >= 0 else '-' + hex(-x)
T = (0, U + U // 32)


def spec(name, fn, i, o):
    t = 'spec %s %s %s\n' % (name, fn, hex(p))
    for w, s in (('in', i), ('out', o)):
        t += ''.join('%s range %s %s : %d\n' % (w, num(r[0]), num(r[1]), j) for at, _, rs, *_ in s for j, r in zip(at, rs or []))
        t += ''.join('%s elem %s\n' % (w, ' '.join('%d*%s' % (j, num(c)) for j, c in zip(at, ws))) for at, ws, *_ in s)
        t += ''.join('%s sum %s %s : %s\n' % (w, num(x[3][0]), num(x[3][1]), ' '.join('%d*%s' % (j, num(c)) for j, c in zip(*x[:2]))) for x in s if x[3:] and x[3])
        t += ''.join('%s dvd 255 : v%d\n' % (w, at[0]) for at, ws, rs, *_ in s if rs == [(0, 255)])
    return t + 'end\n'


def wider(x):
    """a bound from a small set, so that parts share their certificates: a multiple of a product's largest limb"""
    return -(-x // T[1]) * T[1]


def run(*a, limit=120):
    r = subprocess.run(['timeout', str(limit), *a], capture_output=True, text=True)
    return r.returncode, r.stdout + r.stderr


class Parts:
    def __init__(s, dir, jobs=16):
        s.fns, s.items, s.dir, s.jobs = {}, {}, dir, jobs
        os.makedirs(dir, exist_ok=True)

    def prove(s, todo, round=False):
        s.round, todo = round, [e for e in todo if e.kind != 'call']
        for e in todo:
            e.known = False
        while todo:
            now = [e for e in todo if all(getattr(x, 'known', x.made is True or x.kind == 'call') for x in e.made[1])]
            todo, new = [e for e in todo if e not in now], {}
            for e in now:
                g, ins = e.made
                g.id, at = 0, 0
                fn = s.fns.setdefault(g.text(), len(s.fns))
                i = [(list(range(a, a + len(x.nodes))), x.weights, x.ranges, x.total) for x in ins for a in [at] if (at := at + len(x.nodes))]
                e.key = (fn, str(i), str(e.weights), str(e.ranges or round), e.total)
                if e.key not in s.items:
                    new[e.key] = (g, i, [(list(range(len(e.nodes))), e.weights, e.ranges, e.total)], e.kind)
            with concurrent.futures.ThreadPoolExecutor(s.jobs) as pool:
                if why := ''.join(pool.map(s.search, new.items())):
                    sys.exit(why)
            for e in now:
                e.ranges, e.known = s.items[e.key][2][0][2], True

    def search(s, item):
        key, (g, i, o, kind) = item
        text = g.text().replace('fn 0 part', 'fn 0 f') + spec('f', 'f', i, o)
        d = '%s/%s' % (s.dir, hashlib.sha256(text.encode()).hexdigest()[:20])
        words = kind == 'carry' or any(w[0] == 'op' and w[1] in ('umulh', 'adc', 'sbb') for w in g.body)
        if not os.path.exists(d + '/done'):
            os.makedirs(d, exist_ok=True)
            open(d + '/fn', 'w').write(text[:text.index('spec f')])
            open(d + '/specs', 'w').write(text[text.index('spec f'):])
            open(d + '/chains', 'w').close()
            log = ''
            for tool in (['svex', d + '/fn', d + '/specs', d], ['stagex', d + '/fn', d + '/specs', d + '/chains', d])[::-1 if words else 1][:1 + words]:
                rc, out = run(*tool)
                log += '%s %s %s %s' % (kind, d, tool[0], out)
                if not rc:
                    break
            if os.environ.get('V'):
                print(log, end='', flush=True)
            if rc:
                return log
            open(d + '/done', 'w').close()
        (at, ws, rs, total), = o
        if not rs:
            n = lambda x: int(x, 0) if '^' not in x else (-1)**(x[0] == '-') << int(x.split('^')[1])
            found = {int(m[3]): (n(m[1]), n(m[2])) for m in re.finditer(r'out range (\S+) (\S+) : (\d+)', open(d + '/f.spec').read())}
            lo, hi = min(r[0] for r in found.values()), max(r[1] for r in found.values())
            most = wider(max(-lo, hi))
            rs = [found[a] for a in at] if not s.round else [T if T[0] <= lo and hi <= T[1] else (-most, most)] * len(at)
        s.items[key] = (key[0], i, [(at, ws, rs, total)], open(d + '/f.cert').read())
        return ''
