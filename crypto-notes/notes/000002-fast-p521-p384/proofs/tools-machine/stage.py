#!/usr/bin/env python3
"""stage.py check|lean FILE.stages [-o DIR] [NAME..]

Proves that pieces of assembly compute formulas on field elements (format: STAGES.md).
  check   runs the tools and says for each stage whether it is proved
  lean    the same, and writes DIR/<File>.lean with the theorems and DIR/<file>/ with the certificates; DIR lies under NistP/
Needs symx, symx64, stagex, lanex and svex (lake build).
Nothing here is trusted: Lean checks the certificates against the statements in the written file."""
import os, re, resource, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', '..', 'formulas', 'tools'))
import formula as F
from exe import exe

MOD = {
    'p384': 2**384 - 2**128 - 2**96 + 2**32 - 1, 'p521': 2**521 - 1,
    'n384': 0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973,
    'n521': int('1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa'
                '51868783bf2f966b7fcc0148f709a5d03bb5c9b8899c47aebb6fb71e91386409', 16), '0': 0, 'w576': 2**576, 'w30': 2**30, 'w700': 2**700}
LEANMOD = {'p384': 'params384.p', 'n384': 'params384.n', 'p521': 'params521.p', 'n521': 'params521.n', '0': '0', 'w576': '(2 ^ 576)', 'w30': '(2 ^ 30)', 'w700': '(2 ^ 700)'}
FULL = (0, 2**64 - 1)


def num(s):
    if not re.fullmatch(r'[0-9a-fx^*+\-()pn]+', s):
        raise ValueError('number: ' + s)
    return eval(s.replace('^', '**'), {'__builtins__': {}}, {k: v for k, v in MOD.items()})


def rng(s):
    lo, hi = s.split('..')
    return num(lo), num(hi)


def ranges(ws, named):
    out = []
    for w in ws:
        if w in named:
            out += named[w]
            continue
        m = re.fullmatch(r'(.*[0-9a-f)])x(\d+)', w)
        out += [rng(m.group(1))] * int(m.group(2)) if m and not m.group(1).endswith('..0') and not re.search(r'[-+*^(.]0$', m.group(1)) else [rng(w)]
    return out


def words(ws):
    out = []
    for w in ws:
        if w[-3:] in ('.lo', '.hi'):
            out += [x + w[-3:] for x in words([w[:-3]])]
            continue
        m = re.fullmatch(r'\[(\w+)([+-]\w+)?\](?:x(\d+)(?::(-?\d+))?)?', w)
        if m:
            d, n, st = int(m.group(2) or '0', 0), int(m.group(3) or 1), int(m.group(4) or 8)
            out += ['[%s%+d]' % (m.group(1), d + st * i) for i in range(n)]
            continue
        m = re.fullmatch(r'i(\d+)x(\d+)(?::(-?\d+))?', w)
        if m:
            out += ['i%d' % (int(m.group(1)) + int(m.group(3) or 1) * i) for i in range(int(m.group(2)))]
            continue
        m = re.fullmatch(r'v(\d+)x(\d+)', w)
        out += ['v%s.%d' % (m.group(1), i) for i in range(int(m.group(2)))] if m else [w]
    return out


# ---- expressions as tuples: ('c', n) ('v', i) ('+', a, b) ('-', a, b) ('*', a, b) ('neg', a) ('sq', a)
def conv(e, idx, m):
    t, s = e[0], lambda x: conv(x, idx, m)
    if t == 'n':
        return ('c', e[1])
    if t == 'v':
        if e[1] not in idx:
            raise ValueError('unknown name ' + e[1])
        return idx[e[1]] if isinstance(idx[e[1]], tuple) else ('v', idx[e[1]])
    if t in '+-':
        return (t, s(e[1]), s(e[2]))
    if t == 'neg':
        return ('neg', s(e[1]))
    if t == 'br':
        return s(e[1])
    if t == '*':
        c, fs = 1, []
        for x in map(s, e[1]):
            if x[0] == 'c':
                c *= x[1]
            else:
                fs.append(x)
        if not fs:
            return ('c', c)
        r = fs[0]
        for x in fs[1:]:
            r = ('*', r, x)
        return r if c == 1 else ('*', ('c', c), r)
    if t == '^':
        b = s(e[1])
        if b[0] == 'c':
            return ('c', b[1] ** e[2])
        if e[2] == 1:
            return b
        r = ('sq', s(('^', e[1], e[2] // 2)))
        return ('*', b, r) if e[2] % 2 else r
    if t == 'div':
        d = s(e[2])
        assert d[0] == 'c', 'division by a number only'
        a, k = s(e[1]), pow(d[1], -1, m)
        return ('c', a[1] * k % m) if a[0] == 'c' else ('*', ('c', k), a)
    if t == '/':
        from prover import unhalf
        return s(unhalf(e))
    if t == 'sel':
        c, u, v = map(s, e[1:])
        return ('+', v, ('*', c, ('-', u, v)))
    raise ValueError('expression ' + repr(e))


def parse(s, idx, m):
    s = re.sub(r'0x[0-9a-f]+', lambda k: str(int(k.group(0), 16)), s)
    return conv(F.parse_expr(re.sub(r"\.(\d+)", r"_w\1", s), True), idx, m)


def prefix(e):
    t = e[0]
    if t == 'c':
        return hex(e[1]) if e[1] >= 0 else '-' + hex(-e[1])
    if t == 'v':
        return 'v%d' % e[1]
    return ' '.join([t] + [prefix(x) for x in e[1:]])


def lnum(c, power='2 ^ %d'):
    a = abs(c)
    s = str(a) if a < 1024 else power % (a.bit_length() - 1) if a & (a - 1) == 0 else hex(a)
    return s if c >= 0 else '-(%s)' % s if ' ' in s else '-' + s


def lean(e, power='2 ^ %d'):
    t = e[0]
    if t == 'c':
        return '.const (%s)' % lnum(e[1], power)
    if t == 'v':
        return '.var %d' % e[1]
    if t == '*' and e[1][0] == 'c':
        return '.smul (%s) (%s)' % (lnum(e[1][1], power), lean(e[2], power))
    return '.%s %s' % ({'+': 'add', '-': 'sub', '*': 'mul'}.get(t, t), ' '.join('(%s)' % lean(x, power) for x in e[1:]))


def linear(e):
    """{index: coefficient, None: constant} or None"""
    t = e[0]
    if t == 'c':
        return {None: e[1]}
    if t == 'v':
        return {e[1]: 1}
    a = [linear(x) for x in e[1:]]
    if None in a:
        return None
    if t == 'neg':
        return {k: -v for k, v in a[0].items()}
    if t in '+-':
        r = dict(a[0])
        for k, v in a[1].items():
            r[k] = r.get(k, 0) + (v if t == '+' else -v)
        return r
    if t == 'sq':
        a = a * 2
    for x, y in (a, a[::-1]):
        if set(x) <= {None}:
            return {k: v * x.get(None, 0) for k, v in y.items()}
    return None


def used(e, acc):
    if e[0] == 'v':
        if e[1] not in acc:
            acc.append(e[1])
    elif e[0] != 'c':
        for x in e[1:]:
            used(x, acc)
    return acc


def rename(e, m):
    return ('v', m[e[1]]) if e[0] == 'v' else e if e[0] == 'c' else (e[0],) + tuple(rename(x, m) for x in e[1:])


_formulas, _reps = {}, []


def formula(fid):
    if fid not in _formulas:
        if not _reps:
            _reps.append(F.load_reps())
        f = F.parse_formula(F.find_formula(fid), _reps[0])
        ins, outs = f.ins + f.extra_inputs(), f.outs + list(f.probes())
        idx, lines = {v: i for i, v in enumerate(ins)}, []
        for l in f.real_lines():
            lines.append(conv(l['expr'], idx, 0))
            idx[l['var']] = len(idx)
        camel = lambda s: ''.join(w[:1].upper() + w[1:] for w in s.split('-'))
        _formulas[fid] = (ins, lines, [idx[v] for v in outs], 'NistP.Formulas.%s.%s' % (camel(f.family), camel(f.id)),
                          'Formulas.%s' % fid.replace('-', '_'), [l['var'] for l in f.real_lines()])
    return _formulas[fid]


class Side:
    def __init__(s):
        s.places, s.range, s.names, s.elems, s.sums, s.rels, s.dvds, s.lanes = [], {}, {}, [], [], [], [], False

    def word(s, place):
        if re.fullmatch(r'i\d+', place) and not s.lanes:
            return int(place[1:])
        if place not in s.places:
            s.places.append(place)
        return s.places.index(place)

    def parts(s):
        """the words, and for each place its word and part (0 the word, 1 and 2 its signed halves)"""
        whole = [p[:-3] if p[-3:] in ('.lo', '.hi') else p for p in s.places]
        bases = list(dict.fromkeys(whole))
        return bases, [(int(w[1:]) if w[0] == 'i' else bases.index(w), {'.lo': 1, '.hi': 2}.get(p[-3:], 0)) for w, p in zip(whole, s.places)]

    def line(s, ws, st, file):
        if ws[0] == 'tie':
            r, e = rng(ws[1]), parse(' '.join(ws[3:]), s.names, st.m)
            l = linear(e)
            if l is None:
                s.rels.append((e, r))
            else:
                c = l.pop(None, 0)
                s.sums.append(([(k, v) for k, v in l.items() if v], (r[0] - c, r[1] - c)))
            return
        if ws[0] == 'dvd':
            for w in ws[3:]:
                w = w.replace('.', '_w')
                for k, i in s.names.items():
                    if '_w' in k and (k == w or k.rsplit('_w', 1)[0] == w) and (('v', i), num(ws[1])) not in s.dvds:
                        s.dvds.append((('v', i), num(ws[1])))
            return
        if ws[0] == 'cong':
            s.dvds.append((parse(' '.join(ws[3:]), s.names, st.m), num(ws[1])))
            return
        if ws[0] == 'bound':
            s.sums.append((dict((n, p) for n, _, p in s.elems)[ws[1]], rng(ws[2])))
            return
        name, fmt, rest = ws[0], ws[1], ws[2:]
        k = rest.index(':') if ':' in rest else len(rest)
        idx = [s.word(p) for p in words(rest[:k])]
        if '@f' in fmt:     # doubles that hold integer multiples of 2^e
            fmt, e = fmt.split('@f')
            e = [int(x) for x in e.split(',')]
            idx = [(1075 + e[j % len(e)] << 24) + i for j, i in enumerate(idx)]
        rs = ranges(rest[k + 1:], file.rng)
        if fmt == 'bit':
            rs = [(0, 1)]
        if fmt == 'mask':
            rs = [(-1, 0)]
        if len(rs) == 1:
            rs = rs * len(idx)
        assert not rs or len(rs) == len(idx), 'ranges of ' + name
        for j, i in enumerate(idx):
            s.names['%s_w%d' % (name, j)] = i
            if rs:
                old = s.range.get(i, rs[j])
                s.range[i] = (max(old[0], rs[j][0]), min(old[1], rs[j][1]))
        if fmt == 'word':
            return
        m = re.fullmatch(r'(\w+)(?:([*/])(.*))?', fmt)
        w = [1] if fmt == 'bit' else [-1] if fmt == 'mask' else file.fmt[m.group(1)] if m.group(1) in file.fmt else \
            [1 << int(m.group(1)[1:]) * j for j in range(len(idx))]
        assert len(w) >= len(idx), 'weights of ' + name
        plain = list(zip(idx, w))
        if m.group(2):
            c = num(m.group(3))
            c = c if m.group(2) == '*' else pow(c, -1, st.m)
            w = [x * c if m.group(2) == '*' else x * c % st.m for x in w]
        s.elems.append((name, list(zip(idx, w)), plain))
        e = ('c', 0)
        for i, c in zip(idx, w):
            t = ('v', i) if c == 1 else ('*', ('c', c), ('v', i))
            e = t if e == ('c', 0) else ('+', e, t)
        s.names[name] = e

    def spec(s, t):
        fe = lambda e: ' '.join('%d*%s' % (i, prefix(('c', w))) for i, w in e)
        n = lambda x: prefix(('c', x))
        return ['%s range %s %s : %d' % (t, n(r[0]), n(r[1]), i) for i, r in sorted(s.range.items()) if r != FULL or t == 'out'] + \
               ['%s sum %s %s : %s' % (t, n(r[0]), n(r[1]), fe(e)) for e, r in s.sums] + \
               ['%s rel %s %s : %s' % (t, n(r[0]), n(r[1]), prefix(e)) for e, r in s.rels] + \
               ['%s dvd %s : %s' % (t, n(d), prefix(e)) for e, d in s.dvds] + \
               ['%s elem %s' % (t, fe(e)) for _, e, _ in s.elems]


class Stage:
    def __init__(s, name, label):
        s.entry, s.fn = False, label[1:] if label[0] == '=' else name
        s.name, s.label, s.job, s.uses, s.m, s.mod = name, label, [], [], None, None
        s.i, s.o, s.body, s.doc, s.raw, s.opts, s.given = Side(), Side(), [], [], False, [], False
        s.merge, s.by, s.lanes, s.whole = False, None, False, False

    def halves(s): return any(p[-3:] in ('.lo', '.hi') for p in s.i.places + s.o.places)

    def chain(s):
        """variables, applications (formula id or None, Slp, arguments, results), results"""
        idx = {n: k for k, (n, _, _) in enumerate(s.i.elems)}
        n, apps = len(s.i.elems), []
        s.flags = []
        for lhs, rhs in s.body:
            rhs, flip, names = rhs.partition(' flip')
            m = re.fullmatch(r'call\s+([\w-]+)\s*\((.*)\)', rhs)
            if m:
                ins, lines, outs = formula(m.group(1))[:3]
                args = [parse(a, idx, s.m) for a in F.split_top(m.group(2))]
                for x in ins[len(args):]:
                    args.append(('c', pow({'half': 2, 'third': 3}[x], -1, s.m)))
                assert len(args) == len(ins) and len(lhs) == len(outs), 'arguments or results of ' + m.group(1)
                s.flags.append([v in names.split() for v in formula(m.group(1))[5]])
                apps.append((m.group(1), (len(ins), lines, outs), args, lhs))
            else:
                e = parse(rhs, idx, s.m)
                vs = used(e, [])
                s.flags.append([bool(flip)])
                apps.append((None, (len(vs), [rename(e, {v: k for k, v in enumerate(vs)})], [len(vs)]), [('v', v) for v in vs], lhs))
            for x in lhs:
                idx[x] = n
                n += 1
        return apps, [('v', idx[x]) for x, _, _ in s.o.elems]


    def program(s):
        """the chain as one straight-line program, if the search is to follow it"""
        if not s.given:
            return []
        apps, res = s.chain()
        env, out = list(range(len(s.i.elems))), []
        new = lambda e: out.append(e) or len(s.i.elems) + len(out) - 1
        for _, (n, lines, outs), args, _ in apps:
            loc = [env[a[1]] if a[0] == 'v' else new(rename(a, env)) for a in args]
            for e in lines:
                loc.append(new(rename(e, loc)))
            env += [loc[i] for i in outs]
        return ['line ' + prefix(e) for e in out] + ['outs ' + ' '.join(str(env[e[1]]) for e in res)]


class File:
    def __init__(f, path):
        f.path, f.files, f.fmt, f.rng, f.stages, f.lenient = path, [], {}, {}, [], False
        f.table, f.namespace, f.imports, f.code, f.kernel = None, None, [], None, False
        st, doc = None, []
        for k, raw in enumerate(open(path), 1):
            if raw.startswith('##'):
                doc.append(raw[2:].strip())
            line = re.split(r'(^|\s)#', raw)[0].strip()
            ws = line.split()
            try:
                if not ws:
                    continue
                if st is None:
                    if ws[0] == 'file':
                        f.files += [os.path.join(os.path.dirname(os.path.abspath(path)), w) for w in ws[1:]]
                    elif ws[0] == 'table':
                        f.table = os.path.join(os.path.dirname(os.path.abspath(path)), ws[1])
                    elif ws[0] == 'namespace':
                        f.namespace = ws[1]
                    elif ws[0] == 'code':
                        f.code = ws[1:]
                    elif ws[0] == 'seg':
                        st = Stage(ws[1], ws[2])
                        st.raw = True
                    elif ws[0] == 'merge':
                        st = Stage(ws[1], ws[2])
                        st.raw = st.merge = True
                    elif ws[0] == 'entry':
                        st = Stage(ws[1], ' '.join(ws[2:]))
                        st.raw = st.entry = True
                    elif ws[0] == 'kernel':
                        f.kernel = True
                    elif ws[0] == 'lenient':
                        f.lenient = True
                    elif ws[0] == 'fmt':
                        f.fmt[ws[1]] = [num(w) for w in ws[2:]]
                    elif ws[0] == 'rng':
                        f.rng[ws[1]] = ranges(ws[2:], f.rng)
                    elif ws[0] == 'stage':
                        st = Stage(ws[1], ws[-1])
                        st.doc, doc = doc, []
                    else:
                        raise ValueError('not understood')
                elif ws == ['end']:
                    f.stages.append(st)
                    st = None
                elif ws[0] == 'by':
                    st.by, st.raw, st.given = line.split(None, 3)[1:], False, True
                elif st.raw:
                    st.job.append(line)
                elif ws == ['lanes']:
                    st.lanes = st.i.lanes = st.o.lanes = True
                elif ws == ['whole']:
                    st.whole = True
                elif ws == ['given']:
                    st.given = True
                elif ws[0] == 'opt':
                    st.opts.append(line)
                elif ws[0] == 'mod':
                    st.mod, st.m = ws[1], MOD[ws[1]]
                elif ws[0] in ('in', 'out'):
                    (st.i if ws[0] == 'in' else st.o).line(ws[1:], st, f)
                elif '=' in ws:
                    k2 = ws.index('=')
                    st.body.append((ws[:k2], ' '.join(ws[k2 + 1:])))
                else:
                    st.job.append(line)
                    if ws[0] == 'use':
                        st.uses += ws[1:]
            except Exception as e:
                sys.exit('%s:%d: %s' % (path, k, e))

    def jobs(f):
        quiet = lambda l: l.startswith('quiet ')
        return ''.join('%s %s %s\n%s%send\n%s' % (
            'merge' if s.merge else 'entry' if s.entry else 'seg', s.name, s.label, ''.join(' %s\n' % l for l in s.job + ['kernel'] * f.kernel if not quiet(l)),
            '' if s.raw else ' in %s\n out %s\n' % (' '.join(s.i.parts()[0]), ' '.join(s.o.parts()[0])),
            ''.join('%s %s\n' % (l, s.name) for l in s.job if quiet(l))) for s in f.stages if s.fn == s.name)

    def calls(f, s):
        return [u for u in s.uses if any(t.name == u and t.m is not None for t in f.stages)]

    def specs(f, one=None):
        return ''.join('spec %s %s %s\n%s%s\nend\n' % (
            s.name, s.label if f.table else s.fn, hex(s.m), 'use %s\n' % ' '.join(f.calls(s)) if f.calls(s) else '',
            '\n'.join(s.opts + s.i.spec('in') + s.o.spec('out') + s.program())) for s in f.stages if s.m is not None and one in (None, s))

    def chains(f):
        out = []
        for s in f.stages:
            if not s.body:
                continue
            apps, res = s.chain()
            out.append('chain %s %d' % (s.name, len(s.i.elems)))
            for fl, (_, (n, lines, outs), args, _) in zip(s.flags, apps):
                out += ['app %d' % n] + ['flags ' + ' '.join(str(int(b)) for b in fl)] * any(fl)
                out += ['line ' + prefix(e) for e in lines] + ['outs ' + ' '.join(map(str, outs))]
                out += ['arg ' + prefix(e) for e in args]
            out += ['res ' + prefix(e) for e in res] + ['end']
        return '\n'.join(out) + '\n'


def run(f, dir, only):
    os.makedirs(dir, exist_ok=True)
    for n, t in (('jobs', f.jobs()), ('specs', f.specs()), ('chains', f.chains())):
        open(os.path.join(dir, n), 'w').write(t)
    for s in f.stages:
        if s.by:
            open(os.path.join(dir, s.name + '.spec'), 'w').write(f.specs(s))
            only = only or [t.name for t in f.stages if not t.by]
    if f.table:
        return search(f, f.table, dir, only or [s.name for s in f.stages if s.m is not None])
    a64 = any(open(p).read().startswith('#include "fastp_asm_a64.h"') for p in f.files)
    r = subprocess.run([os.environ.get('SYMX') or exe('symx64' if a64 else 'symx'), dir + '/jobs', dir + '/code'] + ['-l'] * f.lenient + f.files, capture_output=True, text=True)
    if r.returncode or 'check false' in r.stdout:
        sys.exit(r.stdout + r.stderr)
    return search(f, dir + '/code.fn', dir, only or [s.name for s in f.stages if s.m is not None])


def search(f, fns, dir, names):
    rc, lanes = 0, [s for s in f.stages if s.lanes and s.name in names]
    if lanes:
        open(dir + '/parts', 'w').write(''.join('%s %s %s\n' % (s.name, t, ' '.join('%d:%d' % p for p in d.parts()[1])) for s in lanes if s.halves() for t, d in (('in', s.i), ('out', s.o))))
        cert = lambda s: '%s/%s.cert' % (dir, s.name)
        for s in lanes:
            if os.path.exists(cert(s)): os.remove(cert(s))
        subprocess.run([exe('lanex'), fns, dir + '/specs', dir + '/chains', dir] + ([s.name for s in lanes if not s.whole] or ['-']))
        for s in lanes:     # the other search, on the function on halves
            if os.path.exists(cert(s)) or not (f.table and s.halves()): continue
            one = lambda n, w: open('%s/one.%s' % (dir, n), 'w').write(re.search(r'^%s %s .*?^end\n' % (w, s.name), open('%s/%s' % (dir, n)).read(), re.M | re.S)[0])
            one('specs', 'spec'), one('chains', 'chain')
            open(dir + '/one.parts', 'w').write(''.join(l.replace(s.name, s.label, 1) for l in open(dir + '/parts') if l.split()[0] == s.name))
            subprocess.run([exe('lanex'), 'lift', fns, dir + '/one.parts'], stdout=open(dir + '/one.fn', 'w'))
            if s.whole: subprocess.run([exe('svex'), dir + '/one.fn', dir + '/one.specs', dir, dir + '/one.chains', s.name])
            else: subprocess.run([exe('stagex'), dir + '/one.fn', dir + '/one.specs', dir + '/one.chains', dir, s.name])
            for n in 'specs chains parts fn'.split(): os.remove(dir + '/one.' + n)
        rc |= not all(os.path.exists(cert(s)) for s in lanes)
    whole = [s.name for s in f.stages if s.whole and not s.lanes and s.name in names]
    if whole:
        rc |= subprocess.run([exe('svex'), fns, dir + '/specs', dir, dir + '/chains'] + whole).returncode
    rest = [n for n in names if n not in [s.name for s in lanes] + whole]
    if rest:
        rc |= subprocess.run([exe('stagex'), fns, dir + '/specs', dir + '/chains', dir] + rest).returncode
    return rc


def main(a):
    resource.setrlimit(resource.RLIMIT_DATA, (int(os.environ.get('STAGE_GB', 6)) << 30,) * 2)   # a search can run away
    op, path, rest = a[0], a[1], a[2:]
    out = None
    if rest[:1] == ['-o']:
        out, rest = rest[1], rest[2:]
    f = File(path)
    base = os.path.basename(path).split('.')[0]
    if op == 'check':
        return run(f, out or '/tmp/stage-%d/%s' % (os.getuid(), base), rest)
    if op != 'lean' or not out or 'NistP' not in os.path.abspath(out).split(os.sep):      # the path gives the name of the module
        sys.exit(__doc__)
    rc = run(f, os.path.join(out, base), rest)
    import stage_lean
    stage_lean.write(sys.modules[__name__], f, out, base)
    return rc


if __name__ == '__main__':
    if len(sys.argv) < 3:
        sys.exit(__doc__)
    sys.exit(main(sys.argv[1:]))
