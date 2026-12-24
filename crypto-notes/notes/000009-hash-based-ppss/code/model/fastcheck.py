#!/usr/bin/env python3
"""Tests fast.c against the Python code that it replaces, also under AddressSanitizer and UndefinedBehaviorSanitizer.

1. Both versions of search.py run the same random operations and must give the same results.
2. Python, C and C with sanitizers run the smaller searches of verdicts.txt and must print the stored lines and the same attacks.
3. Faults planted in fast.c must be found by step 1.
Needs gcc and the Python headers.  The output is fastcheck.out."""
import gc, os, random, re, subprocess, sys, sysconfig, tempfile, types
from multiprocessing.pool import ThreadPool
HERE = os.path.dirname(os.path.abspath(__file__)); STATES, COST = {'two': 15000, 'lin': 1000, 'one': 1000}, 1      # step 2: the largest sets and attacks

def engine(c):
    if not c: sys.modules['fast'] = None
    m = types.ModuleType('search'); exec(compile(open(HERE + '/search.py').read(), 'search.py', 'exec'), m.__dict__)
    assert bool(m._C) == c; sys.modules.pop('fast'); return m

def operations(rounds):
    E = engine(True), engine(False); P = E[0].P; rng = random.Random(2); pick = rng.choice
    show = lambda x: (x.v, x.g, x.m, hash(x), repr(x)) if hasattr(x, 'g') else [show(y) for y in x] if type(x) is list else x
    def both(f, *a):      # each argument is a pair: its value for C and for Python
        out = []
        for i, e in enumerate(E):
            try: out.append(f(e, *[x[i] for x in a]))
            except e.ModelError as x: out.append('error: %s' % x)
        assert show(out[0]) == show(out[1]), (show(out[0]), show(out[1])); return out
    def term(pool, d, sets=True, dicts=True):
        r = rng.random()
        if d == 0 or r < 0.4: return pick(pool) if r < 0.15 else [pick((0, 1, 2, -1, -2, True, None, '', '-', 'a', 2**63 + 10**9, 2**64 + 10**10))] * 2
        kind = pick([tuple, tuple, list] + [frozenset] * sets + [dict] * dicts) if sets else tuple; flat = kind in (frozenset, dict)
        xs = [term(pool, d - 1, not flat and sets, not flat and dicts) for _ in range(rng.randrange(3))]
        if kind is dict: ys = [term(pool, d - 1) for _ in xs]; return [{x[i]: y[i] for x, y in zip(xs, ys)} for i in (0, 1)]
        return [kind(x[i] for x in xs) for i in (0, 1)]
    def canon(x):
        if type(x) is dict: return 'd', frozenset((canon(k), canon(v)) for k, v in x.items())
        if type(x) in (tuple, list, frozenset): return type(x) is frozenset, (frozenset if type(x) is frozenset else tuple)(map(canon, x))
        return getattr(x, 'v', x)
    def dicts(x): return [id(x)] + [i for v in x.values() for i in dicts(v)] if type(x) is dict else [i for v in x for i in dicts(v)] if type(x) is tuple else []
    seen = {}, {}
    for n in range(rounds):
        pool = {m: [both(lambda e: e.sym((n, i), m)) for i in range(pick((3, 8, 120)))] + [both(lambda e: e.const(c, m)) for c in (0, 1, 2, P - 1)] for m in (P, 2)}
        for m in pool: pool[m].append(both(lambda e, xs: sum(xs[1:], xs[0]), list(zip(*pool[m]))))      # a long row
        K = [e.Know() for e in E]
        for _ in range(150):
            m = pick((P, P, 2)); a, b = pick(pool[m]), pick(pool[pick((m,) * 9 + (P + 2 - m,))])
            c = pick((0, 1, 2, P - 1, P, 2**63, 2**64 - 1) + (-1, -P, -2**63, 2**64, -2**70, 2**62 + 1) * (m == P))
            new = [both(lambda e, a, b: a + b, a, b), both(lambda e, a, b: a - b, a, b), both(lambda e, a, b: a * b, a, b), both(lambda e, a: a + c, a), both(lambda e, a: a * c, a),
                   both(lambda e, a, b: e.oracle('h', a, (b, c), m=m), a, b), both(lambda e, a: e.V(c, a.g, m), a) if not a[0].g else a]
            both(lambda e, a, b: [a == b, a != b, a == c, a != c, a == a.v, a == 'x', a == None], a, b)
            pts = rng.sample(range(6), rng.randrange(1, 5)); ys = [pick(pool[P]) for _ in pts]; x0 = rng.randrange(6)
            new.append(both(lambda e, ys: e.interp(dict(zip(pts, ys)), x0), list(zip(*ys))))
            for x in new:
                if hasattr(x[0], 'g'):
                    both(lambda e, k, x: [k.knows(x), k.reduce(x.g, x.m)], K, x)
                    if rng.random() < 0.3: pool[x[0].m].append(x)
            if rng.random() < 0.4: both(lambda e, k, x: k.add(x), K, pick(pool[m])); both(lambda e, k: [k.rows, k.recomputing().rows], K)
            t = term([x for x in pool[m] if x[0].v < P], 3); both(lambda e, t: e.leaves(t), t)
            for i, e in enumerate(E):
                u = e.clone(t[i]); assert u == t[i] and not set(dicts(u)) & set(dicts(t[i])), 'clone'
                h, k = e.hz(t[i]), canon(t[i]); assert seen[i].setdefault(h, k) == k and seen[i].setdefault(('of', k), h) == h, ('hz', i, t[i], seen[i][h])
    e = E[0]; a, b, c = [x[0] for x in pool[P][:3]]; long = sum((e.sym(('long', i)) for i in range(200)), a); k = e.Know(); k.add(a + b * 3); t = {1: (a, {2: b}), '': frozenset({c})}
    def counts(): gc.collect(); return [sys.getrefcount(x) for x in (e._E, e.P, e.V, a, a.g, a.v, long, t, t[1], t[''])]
    def loop():
        for _ in range(5000):
            (a + b, a - b, a * b, a * 5, a + 2**70, a == 3, (a + c).v, e.V(3), e.interp({1: a, 2: b}, 0), k.knows(long), k.reduce(long.g, P), k.reduce((a + c).g, P), e.clone(t), e.hz(t), e.leaves(t[1][:1] + (t[''],)))
            try: e.leaves(t[1])
            except e.ModelError: pass
    loop(); n, blocks = counts(), sys.getallocatedblocks(); loop(); assert n == counts() and sys.getallocatedblocks() < blocks + 100, 'reference counts'

def search(c, title, line):
    sys.modules['search'] = engine(c); sys.path.insert(0, HERE)
    import field, tickets, verdicts
    _, cls, sizes, _ = next(s for s in tickets.SUITES + field.SUITES if s[0] == title); name = line.split()[0]
    print(verdicts.protocol(cls, int(name), sizes[int(name) - 1]) if name.isdigit() else verdicts.change(cls, sizes, name, True))

PLANTS = {'wrong shift in a product': ('(u64)(t >> 61)', '(u64)(t >> 62)'), 'sum not reduced': ('t += U(o); if (t >= m) t -= m;', 't += U(o);'),
          'negative integer misread': ('r < 0 ? r + a->cm : r', 'r < 0 ? -r : r'), 'unknown input taken as known': ('if (t <= 0) { res', 'if (t < 0) { res'),
          'keys of a dict not hashed': ('mix(mix(a) ^ b)', 'mix(b)'), 'dict in a tuple not copied': (' && u != &PyTuple_Type) continue', ') continue'),
          'reference not taken': ('r->m = Py_NewRef(like->m)', 'r->m = like->m'), 'reference not released': ('PyDict_SetItem(g, k, o); Py_DECREF(o);', 'PyDict_SetItem(g, k, o);'),
          'heap buffer too short': ('PyMem_Malloc(2 * r->cap', 'PyMem_Malloc(r->cap'), 'stack buffer too short': ('En buf[48]', 'En buf[47]'),
          'signed overflow': ('i64 r = x % (i64)a->cm', 'i64 r = (x - (i64)a->cm) % (i64)a->cm')}

if __name__ == '__main__':
    a = sys.argv[1:]
    if a: operations(int(a[1])) if a[0] == 'operations' else search(a[0] == 'c', a[1], a[2]); sys.exit()
    src = open(HERE + '/fast.c').read(); tmp = tempfile.TemporaryDirectory(); pool = ThreadPool()
    asan = subprocess.check_output(['gcc', '-print-file-name=libasan.so'], text=True).strip()
    def build(name, san, edit=('', '')):
        """The environment in which search.py finds this build."""
        assert edit[0] in src; d = os.path.join(tmp.name, name); os.mkdir(d); open(d + '/fast.c', 'w').write(src.replace(*edit))
        subprocess.run(['gcc', '-shared', '-fPIC', '-I' + sysconfig.get_paths()['include'], d + '/fast.c', '-o', d + '/fast.so']
                       + (['-O1', '-g', '-fsanitize=address,undefined', '-fno-sanitize-recover=all'] if san else ['-O2']), check=True)
        env = dict(os.environ, PYTHONPATH=d, PYTHONSAFEPATH='1', PYTHONHASHSEED='1')
        return dict(env, LD_PRELOAD=asan, ASAN_OPTIONS='detect_leaks=0', PYTHONMALLOC='malloc') if san else env
    def run(env, *a): return subprocess.run([sys.executable, __file__, *a], env=env, text=True, capture_output=True)
    plain, san = build('plain', False), build('san', True); bad = 0
    def say(ok, text, r=None):
        global bad
        bad += not ok; print('ok  ' if ok else 'FAIL', text, flush=True)
        if not ok and r: print(r.stderr[-2000:], file=sys.stderr)
    for name, env in (('C', plain), ('C with sanitizers', san)): r = run(env, 'operations', '100'); say(r.returncode == 0, 'operations, Python against ' + name, r)
    jobs = []
    for line in open(HERE + '/verdicts.txt').read().splitlines():
        if line[0] == '#': title = line[2:]
        x = re.search(r'cost \d, (\d+) states', line); y = re.search(r'cost (\d), set', line)
        if x and int(x[1]) <= STATES[title[:3]] or y and int(y[1]) <= COST: jobs.append((title, line))
    def three(job):
        r = [run(plain, 'python', *job), run(plain, 'c', *job), run(san, 'c', *job)]
        return next((x for x in r if x.returncode or x.stdout != r[0].stdout or not x.stdout.endswith(job[1] + '\n')), None)
    wrong = [(j, r) for j, r in zip(jobs, pool.map(three, jobs, 1)) if r]
    for j, r in wrong: say(False, j[1], r)
    say(not wrong, '%d lines of verdicts.txt (%d parameter sets, %d changes) in Python, C and C with sanitizers' % (len(jobs), sum('walks' in j[1] for j in jobs), sum('walks' not in j[1] for j in jobs)))
    def plant(n): return [run(build('%s %s' % (n, s), s, PLANTS[n]), 'operations', '20') for s in (False, True)]
    for n, (p, s) in zip(PLANTS, pool.map(plant, PLANTS, 1)):
        say(p.returncode or s.returncode, 'planted fault found%s: %s' % (' by a sanitizer' if re.search('AddressSanitizer|runtime error', s.stderr) else '', n))
    sys.exit(bad > 0)
