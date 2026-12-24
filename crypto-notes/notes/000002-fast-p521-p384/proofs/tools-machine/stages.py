#!/usr/bin/env python3
"""stages.py: the parts of verify.sh that are not single commands.
  run COMMAND..   runs it, and pauses Lean processes while memory is short (Linux)
  part I N        the I-th of N lists of modules that no other imports: with their imports, the lists take about the same time (times.txt)
  parts N         the times of all N lists
  times [LOG..]   writes times.txt from logs of lake build (default: the records times.*, which verify.sh keeps)
  record NAME     writes .lake/record/NAME: one line for each compiled module, with a SHA-256 of it, of all that it imports and of its sources;
                  for build* and audit also libs.NAME, the SHA-256 of each compiled checker (shared library)
  replay [I N]    leanchecker on the I-th of N parts of the modules (1 <= I <= N), but for those that a record replay* already has
  own             a SHA-256 of code/small, go, their proofs and tools, without the records of the audit
  joined          the number of parts of the audit, if what they wrote is what their records name
  verdict         is every module of the records audit* in a record replay* and, with the checkers that it loads, in a record build*,
                  and are the sources as they are now?
Records can be copied between machines: compiled modules don't depend on the directory of the build.  The libraries hold the
place of the toolchain, which has to be the same on all machines.  stages_controls.py seeds faults for these checks."""
import collections, concurrent.futures, functools, glob, hashlib, json, os, re, shutil, signal, subprocess, sys, tempfile, threading, time
import fresh

os.chdir(os.path.join(os.path.dirname(os.path.realpath(__file__)), '..'))
sys.setrecursionlimit(100000)
GIB = 1 << 20      # in kB
CORES = len(os.sched_getaffinity(0)) if hasattr(os, 'sched_getaffinity') else os.cpu_count()
mods = sorted(f[:-5].replace('/', '.') for d in ('NistP', 'Fastp') for f in glob.glob(d + '/**/*.lean', recursive=True) if '/test/' not in f)
ISA = '../../000015-processor-model/lean/'
text = lambda m: fresh.home(m) + m.replace('.', '/') + '.lean'
mods += re.findall(r'"(Isa\.[\w.]+)"', open(ISA + 'lakefile.toml').read().split('name = "IsaBytes"')[0])      # its shared libraries hold these
imports = {}
for m in mods:      # the list grows by the modules of other notes that are imported
    imports[m] = re.findall(r'^(?:public )?import\s+((?:NistP|Fastp|Isa|Standards|Forms|Theorems)\.\S+)', re.sub(r'/-.*?-/', '', open(text(m)).read(), flags=re.S), re.M)
    mods += [i for i in imports[m] if fresh.home(i) and i not in mods[-400:] and i not in imports]
mods.sort()
olean = lambda m: fresh.home(m) + '.lake/build/lib/lean/%s.olean' % m.replace('.', '/')
under = functools.cache(lambda m: frozenset().union(*({i} | under(i) for i in imports.get(m, []))))      # all that it imports
compiled = set(re.findall(r'^roots = \["(\S+)"\]\nprecompileModules = true', open('lakefile.toml').read(), re.M)) | {'Isa.Word'}      # the checkers: Lean loads them as native code; Isa.Word stands for the libraries of Isa
shared = lambda: sorted(f for e in ('so', 'dylib', 'dll') for l in ('*Isa', '*IsaModel', 'lean/*') for f in glob.glob(ISA + '.lake/build/lib/%s.%s' % (l, e)))
library = lambda m: next(iter(shared()), None) if m == 'Isa.Word' else next((f for e in ('so', 'dylib', 'dll') for f in glob.glob('.lake/build/lib/*Checkers__%s.%s' % (re.sub('[._]', '__', m[6:]), e))), None)
needs = lambda m: under(m) & compiled | {'Isa.Word' for i in under(m) if i.startswith('Isa.')}
RECORD = '.lake/record/'


def field(path, name):
    return int(re.search(r'^%s:\s+(\d+)' % name, open(path).read(), re.M)[1])


def below(pid):
    kids = [int(k) for f in glob.glob('/proc/%d/task/*/children' % pid) for k in open(f).read().split()]
    return kids + [x for k in kids for x in below(k)]


def available():
    """Available memory in kB: MemAvailable, and within the limit of the container's cgroup, if it has one, what the group
    has not used (other tenants of the machine do not count against it)."""
    limit = stat = None
    for line in open('/proc/self/cgroup') if os.path.exists('/proc/self/cgroup') else ():
        p = line.strip().split(':')[2]
        for f, s in (('/sys/fs/cgroup/memory%s/memory.limit_in_bytes' % p, '/sys/fs/cgroup/memory%s/memory.stat' % p),
                     ('/sys/fs/cgroup%s/memory.max' % p, '/sys/fs/cgroup%s/memory.stat' % p)):
            if os.path.exists(f) and os.path.exists(s) and open(f).read().strip().isdigit() and (limit is None or int(open(f).read()) // 1024 < limit):
                limit, stat = int(open(f).read()) // 1024, s

    def free():
        mem = field('/proc/meminfo', 'MemAvailable')
        if limit is None: return mem
        st = dict(l.split()[:2] for l in open(stat) if l.strip())
        keys = ('anon', 'shmem', 'kernel') if 'anon' in st else ('total_rss', 'total_shmem')      # cgroup v2, v1
        return min(mem, limit - sum(int(st.get(k, 0)) for k in keys) // 1024)
    return free


def govern():
    """The largest process is left room to grow to 12 GiB: short of that, nothing new starts and only small processes run beside it.
    Below 4 GiB of available memory it runs alone; below 2 the largest of the paused ones is ended (it is built again later)."""
    paused, seen, avail = set(), set(), available()
    while os.path.exists('/proc/meminfo'):
        time.sleep(0.2)
        try:
            size = {p: field('/proc/%d/status' % p, 'RssAnon') for p in below(os.getpid())
                    if open('/proc/%d/comm' % p).read().strip() in ('lean', 'leanchecker')}
            free = avail()
            order = sorted(size, key=size.get, reverse=True)
            paused &= set(size)
            room = max(5 * GIB, 12 * GIB - max(size.values(), default=0))
            stop = {p for p in order[1:] if free < room and (p not in seen or size[p] > 2 * GIB) or free < 4 * GIB}
            go = set(order[:1]) | set([p for p in order if p in paused and free > GIB + (room if size[p] > 2 * GIB or size[p] < GIB / 4 else 4 * GIB)][:1])
            if free < 2 * GIB and len(order) > 1 and order[1] in paused and size[order[1]] > GIB: os.kill(order[1], signal.SIGKILL); time.sleep(2)
            for p in stop - paused: os.kill(p, signal.SIGSTOP)
            for p in go & paused: os.kill(p, signal.SIGCONT)
            paused, seen = (paused | stop) - go, set(size)
        except (OSError, TypeError, ValueError):      # a process has just ended
            pass


def digest(f):
    h = hashlib.sha256()
    with open(f, 'rb') as i:
        while b := i.read(1 << 22): h.update(b)
    return h.hexdigest()


source = lambda m: fresh.digest([text(m)] + fresh.reads(text(m)))
own = lambda: [f for d in ('NistP/Small', 'NistP/SmallBase', 'NistP/Routines', 'NistP/GoSmall', 'NistP/Machine/include', 'Fastp', 'tools-aeneas', '../code/small', '../go') for f in glob.glob(d + '/**', recursive=True, include_hidden=True)
               if os.path.isfile(f) and not re.search(r'\.md$|small/(target|build)/|Routines/.*(target/|(?<!/recode)\.(abi64|cert|con|fn|spec|script|probes)$)|__pycache__/|Trace/\.d', f)]      # all that the proofs of code/small and go read, and their tools
beside = lambda: {'%s %s\n' % (digest(f), f) for f in ['THEOREMS.md', 'BASIS.txt', 'TRUSTED.txt', *glob.glob('theorems/*'), 'lakefile.toml', *glob.glob('tools/*.*'), *(f for f in glob.glob('tools-machine/**', recursive=True) if os.path.isfile(f) and f[-3:] != '.md'), 'generated.tar.xz', 'lake-manifest.json', *{fresh.home(r) + 'lakefile.toml' for r in fresh.NOTES}, *glob.glob('scripts/*.*'),
                                                              'statements.txt', *own()] if '__pycache__' not in f}


def lines():
    have = [m for m in mods if os.path.exists(olean(m))]
    with concurrent.futures.ThreadPoolExecutor(CORES) as pool:
        own = dict(zip(have, pool.map(digest, map(olean, have))))
    manifest = json.load(open('lake-manifest.json')); manifest['packages'] = [p for p in manifest['packages'] if '000014' not in p.get('dir', '')]      # its modules count by their own keys
    pinned = digest('lean-toolchain') + hashlib.sha256(json.dumps(manifest, indent=1).encode()).hexdigest() + ''.join(digest(f) for f in sorted(glob.glob('tools-aeneas/l[ei]*')))      # and the library of Aeneas

    @functools.cache
    def key(m):
        return hashlib.sha256(' '.join([pinned, own.get(m, 'missing')] + [key(i) for i in imports.get(m, [])]).encode()).hexdigest()
    return {m: '%s %s %s %s\n' % (key(m), own[m], source(m), m) for m in have}


def libraries():
    """One line for each compiled checker.  Where Lake has kept what it gave Lean for a module, that has to be the checkers below the module."""
    have = {m: library(m) for m in sorted(compiled) if library(m)}
    isa = set(map(os.path.basename, shared()))
    for m in mods:
        f = fresh.home(m) + '.lake/build/ir/%s.setup.json' % m.replace('.', '/')
        if os.path.exists(f) and os.path.exists(olean(m)):
            got = {os.path.basename(x) for x in (x if isinstance(x, str) else x['path'] for x in json.load(open(f))['dynlibs']) if os.path.basename(x) not in isa}
            if got != {os.path.basename(have.get(i, i)) for i in needs(m) - {'Isa.Word'}}: sys.exit('%s loads other libraries than those of its imports' % m)
    return ['%s %s\n' % (fresh.digest(shared()) if m == 'Isa.Word' else digest(f), m) for m, f in have.items()]


def times(logs):
    """Seconds by module, with its C code; of several readings the least."""
    best, total = {}, collections.Counter()
    for m, c, t, u in re.findall(r'Built ((?:NistP|Fastp|Isa|Standards|Forms|Theorems)[\w.]+?)(:c\.o)? \(([\d.]+)(ms|s)\)', ''.join(open(f).read() for f in logs)):
        best[m, c] = min(best.get((m, c), 1e9), float(t) / (1000 if u == 'ms' else 1))
    for (m, _), t in best.items(): total[m] += t
    return total


def weights():
    """Seconds: as measured; for a new module the mean of its directory, or of all the certificates or all the rest."""
    f = 'tools-machine/times.txt'
    known = {m: int(t) for t, m in (l.split() for l in open(f) if l[0] != '#')} if os.path.exists(f) else {}
    near = collections.defaultdict(list)
    kinds = lambda m: (m.rpartition('.')[0], bool(re.match(r'NistP\.Routines', m)))
    for m, t in known.items():
        for k in kinds(m): near[k].append(t)
    guess = lambda m: next((sum(near[k]) // len(near[k]) for k in kinds(m) if near[k]), 1 + 4 * kinds(m)[1])
    return {m: max(1, known[m] if m in known else guess(m)) for m in mods}


def parts(n, w):
    """Lists of modules, and the weight of each with all that it imports."""
    bit = {m: 1 << k for k, m in enumerate(mods)}
    cone = {m: sum(bit[i] for i in under(m) if i in bit) | bit[m] for m in set(mods) - set(sum(imports.values(), []))}
    planes = [(1 << k, sum(bit[m] for m in mods if w[m] >> k & 1)) for k in range(max(w.values()).bit_length())]
    weight = lambda s: sum(v * (s & p).bit_count() for v, p in planes)
    have, lists, left = [0] * n, [[] for _ in range(n)], sorted(cone)
    cost = [{m: weight(cone[m]) for m in left} for _ in range(n)]      # what the part would have to build for it
    while left:      # the lightest part takes what costs it least, compared with the others
        p = min(range(n), key=lambda q: weight(have[q]))
        m = max(left, key=lambda m: min((cost[q][m] for q in range(n) if q != p), default=0) - cost[p][m] * bool(have[p]))
        left.remove(m); lists[p].append(m); have[p] |= cone[m]
        cost[p] = {x: weight(cone[x] & ~have[p]) for x in left}
    union = lambda l: functools.reduce(int.__or__, (cone[x] for x in l), 0)
    while True:      # then the heaviest part gives away what lowers the larger of the two most
        p = max(range(n), key=lambda q: weight(have[q]))
        once = twice = 0
        for m in lists[p]: twice |= once & cone[m]; once |= cone[m]
        moves = [(max(weight(have[p] & (twice | ~cone[m])), weight(have[q] | cone[m])), m, q) for m in lists[p] for q in range(n) if q != p]
        best, m, q = min(moves, default=(weight(have[p]), 0, 0))
        if best >= weight(have[p]): return lists, list(map(weight, have))
        lists[p].remove(m); lists[q].append(m); have[p] = union(lists[p]); have[q] |= cone[m]


def faults(lists):
    """Modules that the lists name twice, and modules that no list builds."""
    named = collections.Counter(m for l in lists for m in l)
    return sorted({m for m, k in named.items() if k > 1} | set(mods) - set(named).union(*map(under, named)))


def part(i, n):
    lists, _ = parts(n, weights())
    if faults(lists): sys.exit('named twice or left out: ' + ' '.join(faults(lists)))
    return lists[i - 1]


def read(pattern):
    return {l for f in glob.glob(RECORD + pattern) for l in open(f)}


def away():
    """The modules that are not built here, and that a part of the audit (records audit.*) saw built from the present sources."""
    return {m for _, _, s, m in map(str.split, read('audit.*')) if m in imports and not os.path.exists(olean(m)) and s == source(m)}


def check(ms, own, olean=olean):
    """leanchecker on exactly these modules; None, or a complaint.  It takes a name as a prefix and looks for it among all compiled files on
    the search path.  So it gets a directory in which only these modules are files; those below them, by the sources, are symbolic links,
    which it follows for imports but does not count as modules of that directory.  It has to name each of the modules once."""
    path = sorted((p for p in os.environ['LEAN_PATH'].split(':') if not os.path.realpath(p).startswith(tuple(os.path.realpath(fresh.home(r) + '.lake/build') for r in ('NistP', *fresh.NOTES)))), key=lambda p: '/mathlib/' not in p)
    if any(glob.glob(p + '/%s*' % r) for p in path for r in ('NistP', 'Fastp', *fresh.NOTES)): return 'another NistP on the search path'
    with tempfile.TemporaryDirectory(dir='.lake', prefix='replay.') as d:
        place = lambda m: os.path.join(d, m.replace('.', '/') + '.olean')
        for m in set(ms).union(*map(under, ms)):
            os.makedirs(os.path.dirname(place(m)), exist_ok=True)
            if glob.glob(olean(m) + '.[sp]*'): return m + ' has further parts, which the records do not cover'
            if m not in ms: os.symlink(os.path.abspath(olean(m)), place(m))
            else:
                try: os.link(olean(m), place(m))
                except OSError: shutil.copy(olean(m), place(m))
        r = subprocess.run(['leanchecker', '-v', *sorted({m.split('.')[0] for m in ms})], capture_output=True, text=True,
                           env=dict(os.environ, LEAN_NUM_THREADS='1', LEAN_PATH=':'.join(path[:1] + [os.path.abspath(d)] + path[1:])))
        if r.returncode: return r.stderr[-500:] or 'ended with %d' % r.returncode
        if sorted(re.findall(r'^replaying (\S+)$', r.stdout, re.M)) != sorted(ms): return 'replayed were: ' + ' '.join(r.stdout.split()[1::2])
        if any(digest(place(m)) != own[m] for m in ms): return 'a compiled module has changed'


def replay(i=1, n=1):
    now, done = lines(), read('replay*')
    bad = [m for m in mods[i - 1::n] if m not in now or not under(m) <= set(now)]
    todo = sorted((m for m in mods[i - 1::n] if m not in bad and now[m] not in done), key=lambda m: -os.path.getsize(olean(m)))
    own, out = {m: l.split()[1] for m, l in now.items()}, open(RECORD + 'replay.%d.%d' % (i, n), 'a')

    def one(ms):
        why = check(ms, own)
        if not why: out.write(''.join(now[m] for m in ms)); out.flush()
        return [(m, why) for m in ms if why]
    groups, size = [], 0
    for m in todo:      # the search takes seconds, so small modules share a process; the large ones go first
        if not groups or len(groups[-1]) == 16 or size > 40e6: groups.append([]); size = 0
        groups[-1].append(m); size += os.path.getsize(olean(m))
    for jobs in (int(os.environ.get('JOBS', CORES)), 2):
        with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
            failed = sum(pool.map(one, groups), [])
        groups = [[m] for m, _ in failed]
    print('part %d of %d: %d modules, %d not built, %d refused' % (i, n, len(mods[i - 1::n]), len(bad), len(failed)), *map(': '.join, failed), sep='\n')
    return bool(failed)


def verdict():
    audit, libs, loaded = read('audit*'), read('libs.audit*'), set()
    twice = {m for l in (audit, libs) for m, k in collections.Counter(x.split()[-1] for x in l).items() if k > 1}      # two parts of the audit saw different files
    for f in glob.glob(RECORD + 'build*'):      # a module counts where it was built with the checkers that the audit has seen
        same = {l.split()[1] for l in libs & read('libs.' + glob.escape(os.path.basename(f)))}
        loaded |= {l for l in open(f) if needs(l.split()[-1]) <= same}
    left = {'audit': set(mods) - {l.split()[-1] for l in audit} | twice | {'unjudged' for _ in [0] if not os.path.exists(RECORD + 'audit')}, 'build': audit - read('build*'), 'replay': audit - read('replay*'),
            'checkers': (audit & read('build*')) - loaded,
            'sources': {m for _, _, s, m in map(str.split, audit) if m not in imports or s != source(m)} | beside() ^ read('files')}
    for k, v in left.items(): print('%s: %d left (%d modules)' % (k, len(v), len(mods)), *sorted(x.split()[-1] for x in v)[:20])
    return any(left.values())


def record(name):
    open(RECORD + name, 'w').write(''.join(sorted(beside()) if name == 'files' else lines().values()))
    if name.startswith(('build', 'audit')): open(RECORD + 'libs.' + name, 'w').write(''.join(libraries()))


if __name__ == '__main__':
    op, *args = sys.argv[1:] or ['']
    os.makedirs(RECORD, exist_ok=True)
    threading.Thread(target=govern, daemon=True).start()
    if op == 'run': sys.exit(subprocess.run(args).returncode)
    elif op == 'part': print(*part(*map(int, args)))
    elif op == 'parts': print(*('%.1f' % (t / 3600) for t in parts(int(args[0]), weights())[1]), 'hours; the whole: %.1f' % (sum(weights().values()) / 3600))
    elif op == 'times': open('tools-machine/times.txt', 'w').write('# seconds in a build (stages.py times)\n' + ''.join(
        '%d %s\n' % (round(t), m) for m, t in sorted(times(args or glob.glob(RECORD + 'times.*')).items()) if m in imports))
    elif op == 'record': record(args[0])
    elif op == 'replay': sys.exit(replay(*map(int, args)))
    elif op == 'own': print(hashlib.sha256(''.join('%s %s\n' % (digest(f), f) for f in sorted(own()) if not re.search(r'Small/(statements(-\d+)?|expected|basis|gate/lint)\.txt$', f)).encode()).hexdigest())
    elif op == 'joined':
        n = len(glob.glob(RECORD + 'audit.*'))
        if any(subprocess.run(['sha256sum', '-c', '--quiet', RECORD + 'said.%d' % i]).returncode or not os.path.exists(RECORD + 'audit.%d' % i) for i in range(1, n + 1)): print('parts-differ')
        elif n: print(n)
    elif op == 'verdict': sys.exit(verdict())
    else: sys.exit(__doc__)
