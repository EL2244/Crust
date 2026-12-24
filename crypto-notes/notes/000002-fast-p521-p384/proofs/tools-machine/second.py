#!/usr/bin/env python3
"""second.py: replays the compiled modules with two kernels other than Lean's own: lean4lean (Lean's kernel written
again in Lean, after the same design) and nanoda (a kernel written apart, in Rust). Run in proofs/, after a build.
  build            fetches the pinned sources (or takes them from the folder SECOND_SRC), checks their SHA-256, edits
                   and builds both checkers and the exporter into .lake/second/bin; versions in .lake/record/second-tools
  controls         seeded faults, each of which must be refused or get no verdict, and sound modules that must pass;
                   .lake/record/second-controls
  run [I N [J M]] [library|nistp|MODULE..]   the I-th of N parts of all modules (or the J-th of M pieces of it) (NistP's and the library's modules under
                   them), of the library's or NistP's alone, or the modules named: each checker checks each module on top of its imports; one line each in
                   .lake/record/second.I.N; for nanoda also .lake/second/feed/MODULE.json.gz
  (no argument)    all four: build, controls, run and link
  link             joins nanoda's modules: each constant taken as given was checked in a module earlier in the order of
                   imports, with the same statement or definition; a name has one meaning; the theorems of
                   THEOREMS.md (and theorems/*.md) were checked; which axioms there are. Prints the summary and writes .lake/record/second-link
A verdict is pass, refused (the checker or the rules on axioms below said no) or none (no verdict: a limit of time,
memory or stack, or a tool that failed). Only pass counts. The rules on axioms, for both checkers: a module's own axioms
are propext, Classical.choice, Quot.sound, those in BARRED (which Lean's core declares), and axioms that native_decide
or bv_decide made for an own constant (they stand for compiled evaluations, which neither checker repeats), and in
Aeneas's library those in AENEAS; and no constant but those in USE_BARRED names one in USE_BARRED.
Environment: JOBS (modules at once, default a sixth of the cores), NANODA_THREADS (4), SECOND_TIMEOUT (seconds per
module and checker, 14400), NANODA_STACK_MB (8192), NANODA_GB (120; 0 for no cap). What a pass covers and what it does not is in second/README.md."""
import concurrent.futures, functools, glob, gzip, hashlib, json, os, re, resource, shutil, subprocess, sys, tarfile, threading, time, urllib.request

HERE = os.path.dirname(os.path.realpath(__file__))
PROOFS = os.path.dirname(HERE)
W = os.path.join(PROOFS, '.lake', 'second')
BIN = os.path.join(W, 'bin')
FEED = os.path.join(W, 'feed')      # the controls write elsewhere
RECORD = os.path.join(PROOFS, '.lake', 'record')
SOURCES = {      # GitHub's archives of the commits; lean4export's tag v4.34.0 is 076e8e5
    'lean4lean': ('https://github.com/digama0/lean4lean/archive/8223d223ed98661882e95d9d6a7126df7097cd76.tar.gz',
                  '3997571396f3232cabbd784fff6cf527a99370dd5874df72e6ea256fc1ce1ba0'),
    'lean4export': ('https://github.com/leanprover/lean4export/archive/076e8e57707e813375e8f9da8bf989799ace9680.tar.gz',
                    '6841a09bbb920432388c6f260e3c43db3b9f73589b20658e0341c3b65104eb29'),
    'nanoda': ('https://github.com/ammkrn/nanoda_lib/archive/418320295890faed83a96fd97907b12a3b6728c2.tar.gz',
               'f84eb185d4a5594aad18e4b8adbac636e3ace08b671d705dbd6acdbfb834eae6'),
}
STANDARD = {'propext', 'Classical.choice', 'Quot.sound'}
BARRED = {'sorryAx', 'Lean.ofReduceBool', 'Lean.ofReduceNat', 'Lean.trustCompiler'}
USE_BARRED = BARRED | {'Lean.reduceBool', 'Lean.reduceNat'}      # as Replay.lean and feed.py have them
AENEAS = {      # axiom: the module of Aeneas's library that declares it
    'Aeneas.Std.get_target': 'Aeneas.Std.Target',
    'Aeneas.Std.get_target.spec': 'Aeneas.Std.Target',
    'Aeneas.Std.target_feature_enabled': 'Aeneas.Std.Target',
    'Aeneas.Std.core.slice.Slice.get_unchecked_SliceIndexUsizeSlice_spec': 'Aeneas.Std.Slice',
    'Aeneas.Std.core.sync.atomic.AtomicBool': 'Aeneas.Std.Core.Atomic',
    'Aeneas.Std.core.sync.atomic.AtomicU32': 'Aeneas.Std.Core.Atomic',
    'Aeneas.Std.core.panic.panic_info.PanicInfo': 'Aeneas.Std.Core.Panic',
    'Aeneas.Std.core.pin.Pin': 'Aeneas.Std.Core.Pin',
    'Aeneas.Std.core.pin.helper.PinHelper': 'Aeneas.Std.Core.Pin',
    'Aeneas.Command.Decompose.TestsRec.recAxOp': 'Aeneas.Command.Decompose.TestsRec',
}
NATIVE = re.compile(r'\._native\.(native_decide|bv_decide)\.ax_[^.]*$')
TIMEOUT = int(os.environ.get('SECOND_TIMEOUT', 4 * 3600))


def sha(f):
    h = hashlib.sha256()
    with open(f, 'rb') as i:
        while b := i.read(1 << 22): h.update(b)
    return h.hexdigest()


def sh(cmd, cwd=None, **kw):
    print('+', ' '.join(cmd), flush=True)
    subprocess.run(cmd, cwd=cwd, check=True, **kw)


def build():
    src = os.environ.get('SECOND_SRC', os.path.join(W, 'src'))
    os.makedirs(src, exist_ok=True); os.makedirs(BIN, exist_ok=True)
    b = os.path.join(W, 'build')
    shutil.rmtree(b, ignore_errors=True); os.makedirs(b)
    lines = []
    for name, (url, want) in SOURCES.items():
        f = os.path.join(src, name + '.tar.gz')
        if not os.path.exists(f):
            print('fetching', url, flush=True)
            urllib.request.urlretrieve(url, f + '.part'); os.rename(f + '.part', f)
        if sha(f) != want: sys.exit('%s: SHA-256 %s, not the pinned %s' % (f, sha(f), want))
        with tarfile.open(f) as t:
            top = t.getnames()[0].split('/')[0]
            t.extractall(b, filter='data')
        os.rename(os.path.join(b, top), os.path.join(b, name))
        lines.append('%s %s %s' % (name, url, want))
    toolchain = open(os.path.join(PROOFS, 'lean-toolchain')).read()
    # lean4lean and lean4export: the Lean that the proofs pin, batteries from the proofs' packages, the drivers beside this file
    shutil.copytree(os.path.join(PROOFS, '.lake', 'packages', 'batteries'), os.path.join(b, 'batteries'),
                    ignore=shutil.ignore_patterns('.lake', '.git'))
    for name, exe, root, text in (('lean4lean', 'second-replay', 'SecondReplay', 'Replay.lean'),
                                  ('lean4export', 'xport', 'Xport', 'Xport.lean')):
        d = os.path.join(b, name)
        open(os.path.join(d, 'lean-toolchain'), 'w').write(toolchain)
        t = open(os.path.join(d, 'lakefile.toml')).read()
        if name == 'lean4lean':
            t, n = re.subn(r'(name = "batteries"\n)git = .*\nrev = .*\n', r'\1path = "../batteries"\n', t)
            if n != 1: sys.exit('lean4lean: its lakefile requires batteries otherwise than expected')
            os.remove(os.path.join(d, 'lake-manifest.json'))
            sh([sys.executable, os.path.join(HERE, 'edit.py'), os.path.join(HERE, 'second', 'lean4lean.edits'), d])
        open(os.path.join(d, 'lakefile.toml'), 'w').write(t + '\n[[lean_exe]]\nname = "%s"\nroot = "%s"\nsupportInterpreter = true\n' % (exe, root))
        shutil.copy(os.path.join(HERE, 'second', text), os.path.join(d, root + '.lean'))
        env = {k: v for k, v in os.environ.items() if not k.startswith(('LEAN_', 'LAKE_'))}      # not the proofs' own
        sh([os.environ.get('LAKE', 'lake'), 'build', exe], cwd=d, env=dict(env, LAKE_ARTIFACT_CACHE='false'))
    def install(f, name):      # by a new name and a rename, so that a running copy is not written over
        shutil.copy(f, os.path.join(BIN, name + '.new')); os.replace(os.path.join(BIN, name + '.new'), os.path.join(BIN, name))
    install(os.path.join(b, 'lean4lean', '.lake', 'build', 'bin', 'second-replay'), 'lean4lean')
    install(os.path.join(b, 'lean4export', '.lake', 'build', 'bin', 'xport'), 'xport')
    # nanoda: the edits beside this file, and the crates of its Cargo.lock
    d = os.path.join(b, 'nanoda')
    sh([sys.executable, os.path.join(HERE, 'edit.py'), os.path.join(HERE, 'second', 'nanoda.edits'), d])
    sh(['cargo', 'build', '--release', '--locked'], cwd=d)
    install(os.path.join(d, 'target', 'release', 'nanoda_bin'), 'nanoda_bin')
    for f in ('lean4lean.edits', 'nanoda.edits', 'Replay.lean', 'Xport.lean', 'feed.py'):
        lines.append('second/%s %s' % (f, sha(os.path.join(HERE, 'second', f))))
    for f in ('lean4lean', 'xport', 'nanoda_bin'):
        lines.append('bin/%s %s' % (f, sha(os.path.join(BIN, f))))
    lines.append('lean ' + toolchain.strip())
    lines.append(subprocess.run(['rustc', '--version'], capture_output=True, text=True, cwd=d).stdout.strip())
    os.makedirs(RECORD, exist_ok=True)
    open(os.path.join(RECORD, 'second-tools'), 'w').write('\n'.join(lines) + '\n')
    print('\n'.join(lines))


# ---- one module

def limits(program):
    """No limit on the main stack; nanoda's memory capped at NANODA_GB gigabytes of address space (its threads'
    stacks included), so that one module cannot take a shared machine's memory; a module that needs more gets no
    verdict, and can be run alone with a higher cap."""
    resource.setrlimit(resource.RLIMIT_STACK, (resource.RLIM_INFINITY, resource.RLIM_INFINITY))
    if program.endswith('nanoda_bin') and os.environ.get('NANODA_GB', '120') != '0':
        cap = int(os.environ.get('NANODA_GB', '120')) << 30
        resource.setrlimit(resource.RLIMIT_AS, (cap, cap))


def pipeline(cmds, log):
    """Runs commands joined by pipes. Returns their exit statuses, their peak memory in MiB, the seconds, the last one's
    output (with its errors), and whether the time ran out. The errors of the others go to LOG.N.err."""
    t0, procs, prev = time.time(), [], None
    for i, c in enumerate(cmds):
        last = i == len(cmds) - 1
        err = subprocess.STDOUT if last else open('%s.%d.err' % (log, i), 'wb')
        p = subprocess.Popen(c, stdin=prev.stdout if prev else subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=err,
                             preexec_fn=lambda c=c: limits(c[0]))
        if prev: prev.stdout.close()
        procs.append(p); prev = p
    killer = threading.Timer(TIMEOUT, lambda: [p.kill() for p in procs]); killer.start()
    out = procs[-1].stdout.read().decode(errors='replace')
    res = [os.wait4(p.pid, 0) for p in procs]
    killer.cancel()
    late = time.time() - t0 >= TIMEOUT
    return [os.waitstatus_to_exitcode(r[1]) for r in res], [r[2].ru_maxrss // 1024 for r in res], time.time() - t0, out, late


def policy(module, axioms, barred):
    """What the rules on axioms refuse, or ''. AXIOMS: (name, shape, whether it hangs on an own constant)."""
    bad = []
    for name, shape, owner in axioms:
        if name in STANDARD or name in BARRED or AENEAS.get(name) == module: continue
        m = NATIVE.search(name)
        if m and owner and (shape == 'native' or shape == 'bool' and m[1] == 'bv_decide'): continue
        bad.append('axiom %s (%s)' % (name, shape))
    bad += ['%s names %s' % (n, u) for n, u in barred if n not in USE_BARRED]
    return '; '.join(bad)[:600]


def feed_of(m):
    return os.path.join(FEED, m + '.json.gz')


def log_of(m):
    f = os.path.join(W, 'log', m)
    os.makedirs(os.path.dirname(f), exist_ok=True)
    return f


def l4l(m):
    codes, mem, secs, out, late = pipeline([[os.path.join(BIN, 'lean4lean'), m]], log_of(m))
    axioms = [(l.split()[1], l.split()[2], l.split()[3] == 'true') for l in out.splitlines() if l.startswith('AXIOM ')]
    barred = [tuple(l.split()[1:3]) for l in out.splitlines() if l.startswith('BARRED ')]
    done = re.search(r'^REPLAYED %s (\d+) of (\d+) constants, (\d+) declarations added, (\d+) duplicates' % re.escape(m), out, re.M)
    refused = re.search(r'^REFUSED .*', out, re.M)
    if late:
        v, detail = 'none', 'time out'
    elif done and codes == [0]:
        why = policy(m, axioms, barred)
        v, detail = ('refused', why) if why else ('pass', '%s of %s constants, %s declarations, %s duplicates' % done.groups())
    elif refused and codes == [1]:
        v = 'none' if re.search(r'deterministic timeout|deep recursion|excessive memory|maximum recursion', refused[0]) else 'refused'
        detail = refused[0]
    else:
        v, detail = 'none', 'exit %s; %s' % (codes, out[-300:])
    return v, '-', secs, max(mem), detail


def nanoda(m, tamper=None):
    """TAMPER, for the controls: a command put between the exporter and feed.py."""
    cfg = os.path.join(W, 'nanoda.json')
    json.dump({'use_stdin': True, 'unsafe_permit_all_axioms': True, 'unpermitted_axiom_hard_error': False,
               'nat_extension': True, 'string_extension': True, 'num_threads': int(os.environ.get('NANODA_THREADS', 4)),
               'print_success_message': True, 'print_axioms': False}, open(cfg + '.%d' % threading.get_ident(), 'w'))
    os.replace(cfg + '.%d' % threading.get_ident(), cfg)
    feed, log = feed_of(m), log_of(m)
    os.makedirs(os.path.dirname(feed), exist_ok=True)
    tiers = []
    for tier in (0, 1, 2):
        if os.path.exists(feed): os.remove(feed)
        tiers.append(tier)
        cmds = [[os.path.join(BIN, 'xport'), m, str(tier)]] + ([tamper] if tamper else []) + [
            [sys.executable, os.path.join(HERE, 'second', 'feed.py'), feed], [os.path.join(BIN, 'nanoda_bin'), cfg]]
        codes, mem, secs, out, late = pipeline(cmds, log)
        errs = ' | '.join(open('%s.%d.err' % (log, i), errors='replace').read()[-300:] for i in range(len(cmds) - 1))
        checked = re.search(r'^Checked (\d+) declarations with no errors, (\d+) taken as given$', out, re.M)
        rec = json.load(gzip.open(feed, 'rt')) if os.path.exists(feed) and not any(codes[:-1]) else None
        if late:
            return 'none', tier, secs, max(mem), 'time out'
        if rec is None:
            return 'none', tier, secs, max(mem), 'not exported: exit %s; %s' % (codes, errs)
        if codes[-1] == 0 and checked and int(checked[1]) == len(rec['own']):
            why = policy(m, [(n, s, o) for n, s, o in rec['axioms']], rec['barred'])
            if why: return 'refused', tier, secs, max(mem), why
            e = rec['end']
            return 'pass', tier, secs, max(mem), '%d checked, %d given (%d stated, %d hidden), %d duplicates, tiers %s, feed %s' % (
                len(rec['own']), e['given'], e['stated'], e['hidden'], e['duplicates'], tiers, sha(feed)[:16])
        judged = codes[-1] == 101 and 'overflowed its stack' not in out and 'memory allocation' not in out
        if judged and tier < 2 and (rec['end']['stated'] or rec['end']['hidden']):
            continue      # refused while some given values were left out: again with them
        return 'refused' if judged else 'none', tier, secs, max(mem), 'exit %s; %s' % (codes, out[-400:])


# ---- all modules

def paths():
    """Goes on under lake env, for the paths of the modules."""
    if 'LEAN_PATH' not in os.environ:
        lake = os.environ.get('LAKE', 'lake')
        os.execvp(lake, [lake, 'env', sys.executable, os.path.realpath(__file__), *sys.argv[1:]])


def nistp():
    return sorted(f[len(PROOFS) + 1:-5].replace('/', '.') for f in glob.glob(os.path.join(PROOFS, 'NistP', '**', '*.lean'), recursive=True) if '/test/' not in f[len(PROOFS):])


def library(mods):
    """The library modules under the modules, as the exporter reads their imports."""
    direct = set()
    for m in mods:
        t = re.sub(r'/-.*?-/', '', open(os.path.join(PROOFS, m.replace('.', '/') + '.lean')).read(), flags=re.S)
        direct |= {x for x in re.findall(r'^(?:public )?import\s+(\S+)', t, re.M) if not x.startswith('NistP')}
    r = subprocess.run([os.path.join(BIN, 'xport'), '--closure', *sorted(direct)], capture_output=True, text=True, check=True)
    return [x for x in r.stdout.split() if not x.startswith('NistP')]


def files(m):
    return sorted(f for p in os.environ['LEAN_PATH'].split(':') for f in glob.glob(os.path.join(p, m.replace('.', '/') + '.olean*'))
                  if not f.endswith('.hash'))


def keys():
    """The key of a NistP module as stages.py records it (its build, imports and sources); of a library module, its files."""
    subprocess.run([sys.executable, os.path.join(HERE, 'stages.py'), 'record', 'second-keys'], check=True)
    known = {l.split()[-1]: ' '.join(l.split()[:3]) for l in open(os.path.join(RECORD, 'second-keys'))}
    def key(m):
        if m not in known: known[m] = 'library %s -' % hashlib.sha256(''.join(sha(f) for f in files(m)).encode()).hexdigest()
        return known[m]
    return key


def run(args):
    k = 0      # I N [J M]: the J-th of M pieces of the I-th of N parts
    while k < len(args) and args[k].isdigit(): k += 1
    if k not in (0, 2, 4): sys.exit('run: I N, or I N J M')
    i, n, j, sub = (list(map(int, args[:k])) + [1, 1, 1, 1])[:4] if k else (1, 1, 1, 1)
    named = args[k:]
    todo = (library(nistp()) if named == ['library'] else nistp() if named == ['nistp'] else named) or library(nistp()) + nistp()
    named = named if named not in (['library'], ['nistp']) else []
    key = keys()
    size = {m: sum(os.path.getsize(f) for f in files(m)) for m in todo}
    if not named: todo = sorted(todo, key=size.get, reverse=True)[i - 1::n][j - 1::sub]
    out = os.path.join(RECORD, 'second.%d.%d' % (i, n) + ('.%d.%d' % (j, sub) if sub > 1 else ''))
    passed = {tuple(l.split()[:5]) for f in glob.glob(os.path.join(RECORD, 'second.[0-9]*')) for l in open(f) if l.split()[5:6] == ['pass']}
    lock, counts = threading.Lock(), {}
    tools = {c: ' [%s]' % ' '.join(sha(os.path.join(BIN, b))[:12] for b in bs) for c, bs in
             (('lean4lean', ['lean4lean']), ('nanoda', ['xport', 'nanoda_bin']))}      # the tools, in each line

    def one(m):
        for name, f in (('lean4lean', l4l), ('nanoda', nanoda)):
            if (*key(m).split(), m, name) in passed: continue
            v, tier, secs, mem, detail = f(m)
            line = '%s %s %s %s %s %d %d %s' % (key(m), m, name, v, tier, round(secs * 1000), mem, ' '.join(detail.split()) + tools[name])
            with lock:
                open(out, 'a').write(line + '\n')
                counts[name, v] = counts.get((name, v), 0) + 1
                if v != 'pass': print(line[:500], flush=True)
        return m

    os.environ.setdefault('NANODA_STACK_MB', '8192')
    with concurrent.futures.ThreadPoolExecutor(int(os.environ.get('JOBS', max(1, os.cpu_count() // 6)))) as pool:
        list(pool.map(one, todo))
    print('part %d of %d (%d of %d): %d modules;' % (i, n, j, sub, len(todo)), ', '.join('%s %s %d' % (a, b, c) for (a, b), c in sorted(counts.items())))
    return any(v != 'pass' for (_, v) in counts)


# ---- joining the modules

def join(recs, given=None):
    """From nanoda's records of modules: names with two statements or definitions; imports without a record; and the
    constants taken as given that no module earlier in one order of the modules, in which each comes after its
    imports, checked with the same hash. If there are none, the modules are checked as one file would be. GIVEN reads the list of a
    module's given constants, where the records don't hold it."""
    home_s, home_f, meaning = {}, {}, {}
    for m, r in recs.items():
        for name, s, f, k in r['own']:
            home_s.setdefault(s, set()).add(m); home_f.setdefault(f, set()).add(m)
            meaning.setdefault(name, set()).add((s, None if k == 'thm' else f))      # proofs of one statement may differ
    clash = sorted(n for n, v in meaning.items() if len(v) > 1)
    order, seen, missing = [], set(), set()
    def visit(m, stack):
        if m in seen: return
        if m in stack: raise SystemExit('import cycle through ' + m)
        for x in recs[m]['end']['imports']:
            if x in recs: visit(x, stack | {m})
            else: missing.add(x)
        seen.add(m); order.append(m)
    sys.setrecursionlimit(1000000)
    for m in sorted(recs): visit(m, frozenset())
    pos = {m: k for k, m in enumerate(order)}
    unmet = [(m, name) for m in order for k, h, name in (given(m) if given else recs[m]['given'])
             if not any(pos[x] < pos[m] for x in (home_s if k == 'S' else home_f).get(h, ()))]
    return clash, missing, unmet


def latest(now):
    """Of each module and checker, a line of the records second.*.* that passed, or else the last one (fields: key,
    hash, sources, module, checker, verdict, tier, ms, MiB, detail). A line counts only if its key is the present one."""
    best = {}
    for f in sorted(glob.glob(os.path.join(RECORD, 'second.[0-9]*'))):
        for l in open(f):
            p = l.rstrip('\n').split(' ', 9)
            if now.get(p[3]) != ' '.join(p[:3]): continue
            if best.get((p[3], p[4]), [''] * 6)[5] != 'pass': best[p[3], p[4]] = p
    return best


def link():
    mods = sorted(library(nistp()) + nistp())
    key = keys()
    with concurrent.futures.ThreadPoolExecutor(8) as pool: list(pool.map(key, mods))
    best = latest({m: key(m) for m in mods})
    lines = []
    def say(s): print(s); lines.append(s)
    for c in ('lean4lean', 'nanoda'):
        vs = [best[m, c][5] for m in mods if (m, c) in best]
        say('%s: %d modules, %d pass, %d refused, %d no verdict, %d not run' % (
            c, len(mods), vs.count('pass'), vs.count('refused'), vs.count('none'), len(mods) - len(vs)))
        for m in mods:
            if (m, c) in best and best[m, c][5] != 'pass': say('  %s %s %s' % (m, best[m, c][5], best[m, c][9][:300]))
    tiers = {}
    for m in mods:
        if (m, 'nanoda') in best and best[m, 'nanoda'][5] == 'pass': tiers[best[m, 'nanoda'][6]] = tiers.get(best[m, 'nanoda'][6], 0) + 1
    say('nanoda, modules passed by tier: ' + ', '.join('%s %d' % x for x in sorted(tiers.items())))
    read = lambda m: json.load(gzip.open(feed_of(m), 'rt'))
    recs = {m: dict(read(m), given=None) for m in mods if (m, 'nanoda') in best and best[m, 'nanoda'][5] == 'pass'}
    other = [m for m, r in recs.items() if not best[m, 'nanoda'][9].startswith('%d checked, %d given' % (len(r['own']), r['end']['given']))
             or any(h != sha(feed_of(m))[:16] for h in re.findall(r' feed (\w+)', best[m, 'nanoda'][9]))]
    say('feeds that are not those of the records: %d %s' % (len(other), other[:10]))
    clash, missing, unmet = join(recs, lambda m: read(m)['given'])      # read twice: the lists of given constants are too long to keep
    say('names with more than one statement or definition: %d %s' % (len(clash), clash[:10]))
    say('imports that nanoda did not pass: %d %s' % (len(missing), sorted(missing)[:10]))
    say('constants taken as given that no earlier module checked so: %d %s' % (len(unmet), unmet[:10]))
    status = ''.join(open(f).read() for f in [os.path.join(PROOFS, 'THEOREMS.md')] + sorted(glob.glob(os.path.join(PROOFS, 'theorems', '*.md'))))
    heads = re.findall(r'^\| \[?\x60([^\x60]+)\x60\]? ?\((?:\.\./)?(NistP/[^)]+)\.lean\)', status, re.M)
    by_mod = {m: {n for n, *_ in r['own']} for m, r in recs.items()}      # some of them are definitions
    lost = [h for h, f in heads if not any(n == h or n.endswith('.' + h) for n in by_mod.get(f.replace('/', '.'), ()))]
    say('headline theorems of THEOREMS.md: %d, not checked by nanoda: %d %s' % (len(heads), len(lost), lost[:10]))
    # axioms
    ax = {}
    for m, r in recs.items():
        for name, shape, _ in r['axioms']:
            kind = name if name in STANDARD | BARRED else 'compiled evaluations' if NATIVE.search(name) else "Aeneas's library" if AENEAS.get(name) == m else 'other'
            ax.setdefault(kind, []).append(name)
    say('own axioms by kind: ' + ', '.join('%s %d' % (k, len(v)) for k, v in sorted(ax.items())))
    # do both checkers count the same constants?
    count = lambda d: int(re.match(r'(\d+) of', d)[1])
    differ = [m for m in recs if (m, 'lean4lean') in best and best[m, 'lean4lean'][5] == 'pass'
              and count(best[m, 'lean4lean'][9]) != len(recs[m]['own']) + recs[m]['end']['duplicates']]
    say('modules where the checkers count other constants: %d %s' % (len(differ), differ[:10]))
    audit = os.path.join(RECORD, 'audit')
    same = os.path.exists(audit) and set(open(audit)) == set(open(os.path.join(RECORD, 'second-keys')))
    say('the build is that of the record audit' if same else 'not the build of the record audit')
    ok = same and not (other or clash or missing or unmet or lost or not heads or differ or 'other' in ax) and all(
        (m, c) in best and best[m, c][5] == 'pass' for m in mods for c in ('lean4lean', 'nanoda'))
    say('second kernels: ' + ('all modules pass, joined' if ok else 'NOT all pass'))
    open(os.path.join(RECORD, 'second-link'), 'w').write('\n'.join(lines) + '\n')
    return not ok


# ---- controls

CONTROLS = [      # module, text, verdict each checker must give
    ('ZzGood', 'theorem zz_good : 12 &&& 10 = 8 := by decide\n', 'pass'),
    ('ZzBad', 'import Lean\nset_option debug.skipKernelTC true in\ntheorem zz_bad : False := by run_tac do '
              '(← Lean.Elab.Tactic.getMainGoal).assign (.const \x60\x60True.intro [])\n', 'refused'),
    ('ZzAxiom', 'axiom zz_given : False\ntheorem zz_axiom : False := zz_given\n', 'refused'),
    ('ZzAeneas', 'axiom Aeneas.Std.get_target.spec : False\n', 'refused'),
    ('ZzSorry', 'theorem zz_sorry : False := sorry\n', 'refused'),
    ('ZzChanged', None, 'refused'),
    ('ZzBlock', 'mutual\ninductive ZzA | leaf (b : ZzB) | node (l r : ZzA)\ninductive ZzB | mk (n : Nat)\nend\n', 'pass'),
]
CHANGED = '''import %s
import Lean
open Lean Elab Command in
set_option debug.skipKernelTC true in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo v) := env.find? \x60%s | throwError "no theorem"
  let bump (e : Expr) := e.replace fun
    | .lit (.natVal n) => if n ≥ 2 then some (.lit (.natVal (n + 1))) else none
    | _ => none
  -- a proof that only names lemmas (as decide +kernel's does) is unfolded until it holds a number
  let mut value := v.value
  for _ in [0:4] do
    if bump value != value then break
    value := value.replace fun
      | .const n us => match env.find? n with
        | some (.thmInfo w) => some (w.value.instantiateLevelParams w.levelParams us)
        | _ => none
      | _ => none
  if bump value == value then throwError "no number to change"
  addDecl (.thmDecl { v with name := \x60zz_changed, value := bump value })
'''
# between the exporter and feed.py: the proof of an own theorem given to the next own theorem of another statement
SWAP = [sys.executable, '-c', '''import json, sys
meta, first, done = 0, None, False
for l in sys.stdin:
    j = json.loads(l)
    meta += 'meta' in j
    if meta == 2 and 'thm' in j and not done:
        t = j['thm']
        if first is None: first = t
        elif t['type'] != first['type']:
            t['value'], done = first['value'], True; l = json.dumps(j) + chr(10)
    sys.stdout.write(l)
sys.exit(0 if done else 3)
''']
# the flag isRec of the last own inductive type turned over
FLIP = [sys.executable, '-c', '''import json, sys
ls = sys.stdin.readlines()
k = max(i for i, l in enumerate(ls) if l.startswith('{"inductive"'))
j = json.loads(ls[k]); t = j['inductive']['types'][-1]; t['isRec'] = not t['isRec']; ls[k] = json.dumps(j) + chr(10)
sys.stdout.writelines(ls)
''']
CUT = [sys.executable, '-c', 'import sys; sys.stdout.writelines(sys.stdin.readlines()[:-2])']


def controls(args):
    """args: a module of the proofs and one of its theorems whose proof holds a number of 2 or more."""
    real, thm = args if args else ('NistP.Spec.P384', 'NistP.params384_check')
    global FEED
    d = os.path.join(W, 'controls'); FEED = os.path.join(d, 'feed')
    shutil.rmtree(d, ignore_errors=True); os.makedirs(d)
    for m, text, _ in CONTROLS:
        open(os.path.join(d, m + '.lean'), 'w').write(text or CHANGED % (real, thm))
        r = subprocess.run(['lean', '-o', os.path.join(d, m + '.olean'), os.path.join(d, m + '.lean')], capture_output=True, text=True)
        if r.returncode: sys.exit('%s did not compile: %s' % (m, (r.stdout + r.stderr)[-1000:]))
    os.environ['LEAN_PATH'] = d + ':' + os.environ['LEAN_PATH']
    rows = [(m, c, want, f(m)) for m, _, want in CONTROLS for c, f in (('lean4lean', l4l), ('nanoda', nanoda))]
    rows += [(real, 'lean4lean', 'pass', l4l(real)), (real, 'nanoda', 'pass', nanoda(real)),
             (real + ', a proof swapped', 'nanoda', 'refused', nanoda(real, SWAP)),
             ('ZzBlock, the flag isRec turned over', 'nanoda', 'refused', nanoda('ZzBlock', FLIP)),
             ('ZzGood, cut by two lines', 'nanoda', 'none', nanoda('ZzGood', CUT))]
    lines, bad = [], 0
    for m, c, want, (v, tier, secs, mem, detail) in rows:
        ok = v == want
        bad += not ok
        lines.append('%s %s: %s, expected %s%s; %s' % (m, c, v, want, '' if ok else ' (WRONG)', ' '.join(detail.split())[:300]))
    # the join of the records, on made-up records: one sound, four with a fault each
    rec = lambda imports, own, given: {'end': {'imports': imports}, 'own': own, 'given': given}
    S, T = '11' * 16, '22' * 16
    cases = [('sound', {'B': rec([], [('b', S, T, 'thm')], []), 'A': rec(['B'], [('a', T, S, 'thm')], [('S', S, 'b')])}, (0, 0, 0)),
             ('a given hash changed', {'B': rec([], [('b', S, T, 'thm')], []), 'A': rec(['B'], [], [('S', S[:-1] + '2', 'b')])}, (0, 0, 1)),
             ('a given constant checked later', {'B': rec(['A'], [('b', S, T, 'thm')], []), 'A': rec([], [], [('S', S, 'b')])}, (0, 0, 1)),
             ('a name with two statements', {'B': rec([], [('b', S, T, 'thm')], []), 'A': rec([], [('b', T, S, 'thm')], [])}, (1, 0, 0)),
             ('an import without a record', {'A': rec(['B'], [], [])}, (0, 1, 0))]
    for name, recs, want in cases:
        got = tuple(map(len, join(recs)))
        bad += got != want
        lines.append('join, %s: %s names, %s imports, %s givens refused, expected %s%s' % (name, *got, want, '' if got == want else ' (WRONG)'))
    lines.append('controls: %d of %d as expected' % (len(rows) + len(cases) - bad, len(rows) + len(cases)))
    print('\n'.join(lines))
    open(os.path.join(RECORD, 'second-controls'), 'w').write('\n'.join(lines) + '\n')
    return bad > 0


if __name__ == '__main__':
    op, *args = sys.argv[1:] or ['all']
    if op in ('all', 'controls', 'run', 'link'): paths()
    if op == 'all': build(); c = controls([]); r = run([]); sys.exit(link() or c or r)
    elif op == 'build': build()
    elif op == 'controls': sys.exit(controls(args))
    elif op == 'run': sys.exit(run(args))
    elif op == 'link': sys.exit(link())
    else: sys.exit(__doc__)
