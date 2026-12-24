#!/usr/bin/env python3
"""check.py [options] [FOLDER]...: builds folders of this development, and tests that their statements mean what they seem to say.
With no folder it takes all of lean/. Axioms, bounds on steps, the lock on statements and the kernels are checked by tools/lean.

  --ties       check lean/ties (the proofs about Rust code), after a check of lean/
  --tops       check only what the theorems of the TOPS.txt files import, and not every module of the folders
  --controls   run the controls: small developments that must fail in the stated stages alone, and three with no fault that must pass (no lake build runs)
  --build      stop after the build and the first look at the object files
  --strict     fail on a closed claim of a Statement file that no theorem proves or reads and that is not marked Open: or Premise:, as a check of all folders does
  --vectors    after the build, and in place of the audit, run the scripts of run/ (with --ties, ties/test/*-vectors.sh and *run.sh; some need cargo), which compare models with test vectors and code.
               They run only if no module was refused ahead of the build, at their default settings but for the counts of jobs and the folders AENEAS, FAST_WORK
               and PACKAGES. The check does not lint what they build beyond the checked modules
  --script NAME  with --vectors, run this script alone
  --sandbox    run Lean under Landlock and a filter of system calls (sandbox.py; Linux 6.12 or later, x86-64). Mathlib and Aeneas's library
               are built outside it, the scripts and the controls run outside it, and modules found up to date are not built again
  --jobs N     processes at once (default: half of the processors). Up to four scripts of --vectors run at once, each told a quarter of N
               for its builds and compiled plays. Some of them build or play more programs side by side

Stages: layout (the files that lake reads name the modules that this script reads, and no link or unknown file but notes and logs lies beside them), lint (lint.py), build (lake build of
what the lint let pass, with no error and no sorry), objects (Objects.lean, a first look at the object files) and audit (Audit.lean, on the object files).
Some controls also run audit and replay of tools/lean, as the stages axioms and replay. The last line begins with PASS or FAIL, unless the arguments are refused.
The modules of note 000014 that ours import pass through the same stages.
The script trusts what lies in the folders .lake and in tools/aeneas/library: the packages and the object files that lake finds up to date. It guards against slips, and not against a hostile author, with --sandbox or without: README.md says what passes."""
import argparse, atexit, functools, hashlib, importlib.util, json, os, re, resource, shlex, shutil, subprocess, sys, tempfile, threading, time
from concurrent.futures import ThreadPoolExecutor
from multiprocessing import Pool
here = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location('lint', here + '/lint.py')  # by its path, so that no folder of that name takes its place
lint = sys.modules.get('lint') or sys.modules.setdefault('lint', importlib.util.module_from_spec(spec))
if not hasattr(lint, 'lex'): spec.loader.exec_module(lint)

def run(cmd, started=lambda pid: None, **kw):
    with subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, errors='replace', **kw) as p:
        started(p.pid); out = p.communicate()[0]
    return subprocess.CompletedProcess(cmd, p.returncode, re.sub('[\x00-\x08\x0b-\x1f\x7f-\x9f]', '?', out))  # control characters removed
def lean(*a):
    """The call of one of our Lean programs. Under --sandbox it can write no file."""
    return ([sys.executable, '-IS', here + '/sandbox.py'] if getattr(args, 'sandbox', False) else [SYSROOT + '/bin/lean']) + ['--run', *a]
def memory():
    """Total and free memory in GB. The page cache, which holds the mapped libraries, counts as free."""
    try:
        info = {l.split(':')[0]: int(l.split()[1]) / 2**20 for l in open('/proc/meminfo')}
        total, used = info['MemTotal'], info['AnonPages'] + info.get('Shmem', 0)
        if os.path.exists('/sys/fs/cgroup/memory.max') and read('/sys/fs/cgroup/memory.max').strip().isdigit():
            stat = dict(l.split() for l in open('/sys/fs/cgroup/memory.stat'))
            total, used = int(read('/sys/fs/cgroup/memory.max')) / 2**30, (int(stat['anon']) + int(stat['shmem'])) / 2**30
        return total, total - used
    except (OSError, KeyError, ValueError): return 1, 1
gate = threading.Lock(); running = []; places = threading.Semaphore(os.cpu_count())  # --jobs sets the number of places
def owed(job):
    """The memory in GB that a running process is still expected to take."""
    try: return max(0, job[0] - int(re.search(r'RssAnon:\s*(\d+)', read('/proc/%d/status' % job[1])).group(1)) / 2**20)
    except (OSError, TypeError, AttributeError): return job[0] if job[1] is None else 0
def heavy(cmd, need=4, **kw):
    """Runs a process that loads the libraries and is expected to take need GB. It waits for a free place. Beside other such processes, and where
    memory() can read the system's figures, it also waits until a quarter of the memory, and 12 GB at least, stay free of what they hold and are expected to take.
    Mapped files are not counted."""
    job = [need, None]
    with places:
        with gate:
            while running and memory()[0] > 1 and memory()[1] - sum(map(owed, list(running))) < max(12, memory()[0] / 4): time.sleep(1)
            running.append(job); time.sleep(0.4)
        try: return run(cmd, started=lambda pid: job.__setitem__(1, pid), **kw)
        finally: running.remove(job)
def read(path): return open(path, encoding='utf-8').read()
def walk(base, folder, name):
    return sorted(os.path.join(r, f) for r, _, fs in os.walk(os.path.join(base, folder)) for f in fs if name(f))
def listed(path):
    return [l.split() for l in read(path).split('\n') if l.strip() and not l.startswith('#')] if os.path.exists(path) else []
def tops_under(base, folder):
    return [(l[0], l[1]) for p in walk(base, folder, lambda f: f == 'TOPS.txt') for l in listed(p)]
def lint_one(item): return lint.lint(item[0], lint.source(item[1]))[1]

MATHLIB = 'd13f23b723b8a846827a245b89c10fc7d3f11612'; TOOLCHAIN = 'leanprover/lean4:v4.34.1'
PINS = '4711d6e72aa7349a'  # of the names and revisions of all packages in lake-manifest.json, so that a change of any shows here
PLACES = {'mathlib': 'leanprover-community/mathlib4', 'plausible': 'leanprover-community/plausible', 'LeanSearchClient': 'leanprover-community/LeanSearchClient',
    'importGraph': 'leanprover-community/import-graph', 'proofwidgets': 'leanprover-community/ProofWidgets4', 'aesop': 'leanprover-community/aesop',
    'Qq': 'leanprover-community/quote4', 'batteries': 'leanprover-community/batteries', 'Cli': 'leanprover/lean4-cli'}
BESIDE = {False: {'standards': '../../000014-standards/lean'},  # what lean and ties take from folders
    True: {'aeneas': '../../../../tools/aeneas/library', 'standards': '../../../000014-standards/lean', 'threshold_mldsa': '..'}}
PATHS = lambda ties: '|'.join(r'\[\[require\]\]\nname = "%s"\npath = "%s"\n' % (k, re.escape(v)) for k, v in BESIDE[ties].items())
HEAD = r'name = "\w+"\n%sversion = "[0-9.]+"\nleanOptions = \{ autoImplicit = false, linter\.deprecated = false \}\ndefaultTargets = \[("\w+"(, )?)*\]\n(%s|\[\[lean_lib\]\]\nname = "(?P<lib>[A-Z]\w*)"\nglobs = \["(?P=lib)\.\+"\]\n)*'
LAKEFILE = {False: HEAD % ('', r'\[\[require\]\]\nname = "mathlib"\ngit = "https://github\.com/leanprover-community/mathlib4"\nrev = "%s"\n|' % MATHLIB
                           + PATHS(False) + r'|\[\[lean_lib\]\]\nname = "Theorems"\nsrcDir = "\.\./\.\./000014-standards/theorems"\nglobs = \["Theorems\.\+"\]\n'
                           + r'|\[\[lean_exe\]\]\nname = "fips204-vectors"\nsrcDir = "run"\nroot = "\w+"\n'),
            True: HEAD % (r'packagesDir = "\.\./\.lake/packages"\n', PATHS(True))}
STANDARDS = (r'name = "standards"\ndefaultTargets = \[("\w+"(, )?)*\]\nleanOptions = \{autoImplicit = false\}\n'
    r'(\[\[lean_lib\]\]\nname = "(?P<lib>[A-Z]\w*)"\nglobs = \["(?P=lib)\.\+"\]\n(leanOptions = \{(linter\.\w+ = false(, )?)*\}\n)?)*')
BESIDE_MODULES = {False: ['.git', '.gitignore', '.lake', 'basis.txt', 'check', 'check.sh', 'claims.lock', 'claims.txt', 'lake-manifest.json', 'lakefile.toml', 'lean-toolchain', 'run', 'ties'],
    True: ['.gitignore', '.lake', 'lake-manifest.json', 'lakefile.toml', 'lean-toolchain', 'test']}
IDLE = re.compile(r'.*\.(md|log)|nohup\.out|core(\.\d+)?|\.DS_Store|\.vscode|\.ties-control-[\d-]+')  # what nothing here reads
PROGRAMS = ['Audit.lean', 'Objects.lean', 'Reach.lean', '__pycache__', 'allowed.txt', 'bounds.py', 'check.py', 'claims.py', 'controls', 'lint.py', 'sandbox.py', 'voids.py', 'voids.txt']
SETTINGS = '''BATCH CASE CASES CFLAGS CHANGE CODE FAST_EDITS FAST_FIRST FAST_SECONDS FAST_UNDER FIRST KEEP_MODULES KEM_CALL KEYS LATTICE LEANC LEAN_PATH ONLY REQUESTS
    PLANTS RATE RECORDS REPLAY_POINTS RUNS SEEDS SIX VECTORS from planted'''.split()  # what the scripts of --vectors and their programs read from the environment
PASSED = ['AENEAS', 'FAST_WORK', 'PACKAGES', 'RELEASE']  # these name folders for ties/test/fast/run.py and run/kernel/show.sh, and are passed on
def layout(base, ties=False, whole=True):
    """Faults in the files that tell lake what to build. Each library is the folder of its name (Theorems lies in note 000014), with no options, and each package comes from its known place."""
    at = lambda f: os.path.join(base, f)
    out = ['%s is a link' % at(f) for f in [''] + sorted(os.listdir(base)) if os.path.islink(at(f).rstrip('/'))]
    if whole:  # beside the folders of modules lie known files alone
        out += ['%s is no known part of this folder' % f for f in sorted(os.listdir(base)) if f not in BESIDE_MODULES[ties] + lint.folders(base) and not IDLE.fullmatch(f)]
        out += ['check/%s is no known part of the check' % f for f in sorted(os.listdir(here)) if f not in PROGRAMS + ['.DS_Store']]
    if os.path.exists(at('lakefile.toml')):
        text = ''.join(l + '\n' for l in lint.source(at('lakefile.toml')).split('\n') if l and not re.fullmatch(r'# [ -~]*', l))
        end = re.match(LAKEFILE[ties], text, re.A); end = end.end() if end else 0
        if end < len(text): out.append('lakefile.toml has a line outside the known forms, at or after: ' + text[end:].replace('\n', ' ')[:60])
    out += ['%s lies in no folder of modules' % f for f in sorted(os.listdir(base)) if f.lower().endswith('.lean')]
    if whole: out += ['%s is missing' % f for f in ('lakefile.toml', 'lake-manifest.json', 'lean-toolchain') if not os.path.isfile(at(f))]
    if os.path.exists(at('lean-toolchain')) and lint.source(at('lean-toolchain')).rstrip('\n') != TOOLCHAIN: out.append('lean-toolchain names another release of Lean')
    if os.path.exists(at('lakefile.toml')):
        out += ['lakefile.toml names a library %s, as the libraries do' % x for x in re.findall(r'(?m)^name = "(\w+)"', read(at('lakefile.toml'))) if x in LIBRARIES]
    tracked = run(['git', '-c', 'safe.bareRepository=explicit', '-c', 'core.fsmonitor=false', 'ls-files'], cwd=base, env=dict(os.environ, LC_ALL='C')) if shutil.which('git') and not out else None  # what the script trusts must not come with the sources
    if tracked and 'bare repository' in tracked.stdout: out.append('a repository lies among the sources')
    elif not out and (not tracked or tracked.returncode and 'not a git repository' not in tracked.stdout):
        print('  note: git gave no list of files in %s, so the test that .lake is not under version control did not run' % base)
    if tracked and not tracked.returncode: out += ['%s is under version control' % f for f in tracked.stdout.split('\n') if re.search(r'(^|/)(\.lake|__pycache__)/|\.pyc$', f)][:3]
    if os.path.exists(at('lake-manifest.json')):
        m = json.load(open(at('lake-manifest.json'), encoding='utf-8')); packages = '../.lake/packages' if ties else '.lake/packages'
        if m.get('lakeDir', '.lake') != '.lake' or m.get('packagesDir') != packages: out.append('lake-manifest.json moves the folders of lake')
        theirs = at(packages + '/mathlib/lake-manifest.json')  # Mathlib names the revisions of what it needs
        revs = {p['name']: p['rev'] for p in json.load(open(theirs))['packages']} if os.path.exists(theirs) else {}
        for p in m['packages']:
            n = p['name']
            known = p.get('dir') == BESIDE[ties].get(n) if p['type'] == 'path' else not p.get('subDir') and p['url'] == 'https://github.com/' + PLACES.get(n, '') \
                and re.fullmatch('[0-9a-f]{40}', p['rev']) and p['rev'] == dict(revs, mathlib=MATHLIB).get(n, p['rev'])
            if not known or p.get('configFile') not in ('lakefile.lean', 'lakefile.toml') or p.get('manifestFile') != 'lake-manifest.json':
                out.append('lake-manifest.json takes %s from an unknown place' % n)
        pins = sorted('%s %s' % (p['name'], p['rev']) for p in m['packages'] if p['type'] == 'git')
        if whole and hashlib.sha256(' '.join(pins).encode()).hexdigest()[:16] != PINS: out.append('lake-manifest.json names other revisions')
    return out
def standards(base=lint.STANDARDS):
    """The same for the project of note 000014, which has no packages."""
    at = lambda f: os.path.join(base, f)
    if not all(os.path.isfile(at(f)) for f in ('lakefile.toml', 'lake-manifest.json')): return ['%s holds no project' % base]
    text = ''.join(l + '\n' for l in lint.source(at('lakefile.toml')).split('\n') if l)
    out = ['%s is a link, or lies in no folder of modules' % at(f) for f in sorted(os.listdir(base)) if os.path.islink(at(f)) or f.lower().endswith('.lean')]
    if not re.fullmatch(STANDARDS, text, re.A): out.append('%s has a line outside the known forms' % at('lakefile.toml'))
    named = set(re.findall(r'(?m)^name = "(\w+)"', text))
    if named & (LIBRARIES | lint.OURS) != set(lint.SHARED[:2]): out.append('%s names other libraries' % at('lakefile.toml'))
    out += ['%s is a link, or lies in no folder of modules' % f for f in [lint.THEOREMS, lint.THEOREMS + '/Theorems.lean'] if os.path.islink(f) or os.path.isfile(f)]
    m = json.load(open(at('lake-manifest.json'), encoding='utf-8'))
    if m['packages'] or m.get('lakeDir', '.lake') != '.lake': out.append('%s names packages or moves the folders of lake' % at('lake-manifest.json'))
    return out
LIBRARIES = set(re.findall(r'`(\w+)', re.search(r'def libraries : List Name := \[(.*?)\]', read(here + '/Audit.lean'), re.S).group(1))) | {'Cache', 'Archive', 'Counterexamples'}
class Tree:
    """The sources under some folders, with their imports."""
    def __init__(self, bases):
        self.bases = bases; self.path = {}; self.faults = []; self.needs = {}; tops = [(b, d) for b in bases for d in ({lint.STANDARDS: lint.SHARED[:2], lint.THEOREMS: lint.SHARED[2:]}.get(b) or lint.folders(b))]
        for b, d in tops:  # a path gives one name and a name one path, and no link leads out of the walk
            if [x for _, x in tops].count(d) > 1 or d in LIBRARIES: self.faults.append('%s is the name of another folder or library' % d)
            for r, ds, fs in os.walk(os.path.join(b, d)):
                self.faults += ['%s is a link' % os.path.relpath(p, b) for p in [r] + [os.path.join(r, f) for f in ds + fs] if os.path.islink(p)]
                self.faults += ['%s is no name of a list of theorems' % os.path.relpath(os.path.join(r, f), b) for f in fs if f.lower().startswith('tops') and not f.endswith('.lean') and f != 'TOPS.txt']
                if any(len(l) < 2 for l in listed(r + '/TOPS.txt')): self.faults.append('%s/TOPS.txt has a line that names no module' % os.path.relpath(r, b))
                if 'TOPS.txt' in fs and any(c == '\r' or lint.unseen(c) for c in set(lint.source(r + '/TOPS.txt'))):
                    self.faults.append('%s/TOPS.txt holds a character that does not show' % os.path.relpath(r, b))
                for p in (os.path.join(r, f) for f in fs if f.lower().endswith('.lean')):
                    parts = os.path.relpath(p, b)[:-5].split(os.sep)
                    if p.endswith('.lean') and all(re.fullmatch(r'[A-Za-z_][A-Za-z0-9_]*', x) for x in parts): self.path.setdefault('.'.join(parts), p)
                    else: self.faults.append('%r is no plain name of a module' % os.path.relpath(p, b))
        if len({m.lower() for m in self.path}) < len(self.path): self.faults.append('two modules differ in capitals alone')
        self.roots = sorted({m.split('.')[0] for m in self.path})
    def imports(self, m):
        if m not in self.needs: self.needs[m] = [i for i in lint.imports(lint.source(self.path[m])) if i in self.path]
        return self.needs[m]
    def ordered(self, tops):
        """The modules that tops import, each after its own imports."""
        out = []; seen = set(); todo = [(m, False) for m in sorted(tops) if m in self.path]
        while todo:
            m, ready = todo.pop()
            if ready: out.append(m)
            elif m not in seen: seen.add(m); todo += [(m, True)] + [(i, False) for i in self.imports(m)]
        return out
    def closure(self, tops): return set(self.ordered(tops))
    def heads(self, modules): return sorted(modules - {i for m in modules for i in self.imports(m)})

LETTER = 'A-Za-z_\u03b1-\u03ba\u03bc-\u03fb\u0391-\u039f\u03a1\u03a2\u03a4-\u03a9\u1f00-\u1ffe\u2100-\u214f\U0001d49c-\U0001d59f\u00c0-\u00d6\u00d8-\u00f6\u00f8-\u017f'
PART = "[%s][%s0-9'!?\u2080-\u2089\u2090-\u209c\u1d62-\u1d6a\u2c7c]*" % (LETTER, LETTER)  # a part of a name, as Lean reads it
@functools.cache
def marks(path):
    """The words after each open of a file (some are too many), the tactics that the file declares, the namespaces that it opens whole, and
    the names that it opens one by one, as in open N (x), each after its namespace."""
    s = re.sub('[\u00ab\u00bb]|_root_[.]', '', lint.source(path)); name = r'%s(?:\.%s)*' % (PART, PART); whole = set(); named = set()
    code = re.sub('(?<![.])(?=\u00ab)|(?<=\u00bb)(?![.])', ' ', lint.source(path))
    code = lint.lex(re.sub('\u00ab(\\w+)\u00bb', '\u214f\\1', code), 'braces')[0].replace('_root_.', '')  # under this mark a quoted name is no keyword
    code = re.sub(r'0[xX][0-9a-fA-F]+(?=open\s)', r'\g<0> ', code)
    word = r"(?!(?:scoped|in|hiding|renaming|open|def|abbrev|theorem|lemma|instance|structure|class|inductive|namespace|section|variable|end|omit|include|set_option|unseal|seal|universe)(?![\w'.!?]))" + name
    # After a dot, open counts only where in follows on its line: elsewhere it is mostly a member of a type. Names before in may begin a line.
    start = r"(?<![%s\u2080-\u2089\u2090-\u209c])(?:(?<!\.)|(?=open [^\n=]* in\s))open" % LETTER
    forms = [start + r"(?=\s+(%s(?:(?: +|\s*\n +)%s)*)\s*(?:\(([^)]*)|(renaming))?)" % (word, word), start + r"(?=\s+(%s(?:\s+%s)*)\s+in\s()??()??)" % (word, word)]
    for m in (m for form in forms for m in re.finditer(form, code)):
        words = m[1].replace('\u214f', '').split(); last = words.pop() if m[2] is not None or m[3] else None
        whole |= set(words); named |= {last + ' ' + w for w in re.findall(name, (m[2] or '').replace('\u214f', ''))}
    after = {w for l in re.findall(r'(?<![^\W\d])open\s(?!scoped\b)((?:.|\n[ \n])*)', s) for w in re.findall(name, l)}
    return sorted(after | whole | {x.split()[0] for x in named}), re.findall(r'(?m)^macro "(\w+)"', s), sorted(whole), sorted(named)
def spelled(tree, modules):
    """What the audit needs of the text: the namespaces that each module opens, and the modules that use a tactic of ours."""
    new = [(k, w) for k in modules for w in marks(tree.path[k])[1] if w in lint.TACTICS]  # the lint refuses all others; a dot before one may be a bullet
    def uses(m, k, w):
        if w not in read(tree.path[m]) or k not in tree.closure([m]): return False
        code = ' ' + lint.lex(lint.source(tree.path[m]), 'braces')[0]  # the two further readings part a word from a number before it
        return any(re.search(r"(?<![\w'])(?<![\w']\.)%s(?![\w'])" % w, x) for x in (code, lint.RUN.sub(lint.tails, code), lint.RUN2.sub(lint.tails2, code)))
    rows = [(kind, m, marks(tree.path[m])[k]) for kind, k in (('open', 0), ('whole', 2), ('named', 3)) for m in modules]
    return ['%s %s %s' % (kind, m, ' '.join(words)) for kind, m, words in rows if words] + ['tactic ' + m for m in modules if any(uses(m, *x) for x in new)]

def audit(tree, loads, tops, env, builds):
    """Loads the modules together. Modules that declare one name cannot be loaded together, so the list is then split at that name.
    Two theorems with one name and type are the exception: Lean loads both modules and keeps one proof."""
    with tempfile.NamedTemporaryFile('w', suffix='.job') as job:
        lines = ['root ' + r for r in tree.roots] + ['load ' + m for m in loads] + ['build ' + b for b in builds] + ['source ' + b for b in tree.bases]
        lines += ['allow ' + l[0] for l in listed(here + '/allowed.txt')] + ['top %s %s' % t for t in tops] + spelled(tree, tree.closure(loads))
        job.write('\n'.join(lines) + '\n'); job.flush()
        p = heavy(lean(here + '/Audit.lean', job.name), env=env); out = p.stdout.split('\n')
    clash = re.search(r"already contains '.*' from (\S+)", p.stdout)
    if (clash or 'failed to read file' in p.stdout[-600:]) and len(loads) > 1:  # the second when the system maps no more files
        a = [m for m in loads if clash and clash.group(1) in tree.closure([m])]; b = [m for m in loads if m not in a]
        if not a or not b: a, b = loads[:len(loads) // 2], loads[len(loads) // 2:]
        first = tree.closure(a); parts = [(a, [t for t in tops if t[1] in first]), (b, [t for t in tops if t[1] not in first])]
        with ThreadPoolExecutor(2) as ex: return [l for r in ex.map(lambda x: audit(tree, *x, env, builds), parts) for l in r]
    if clash and clash.group(1) not in tree.path: return ['PROBLEM name: %s, a library' % clash.group(0)]
    out += ['PROBLEM top: %s lies in %s, which is no module of this development' % t for t in tops if t[1] not in tree.path]
    if not any(l.startswith('DONE ') for l in out): out.append('PROBLEM the audit did not end: ' + p.stdout[-400:].replace('\n', ' | '))
    elif p.returncode and not any(l.startswith('PROBLEM ') for l in out): out.append('PROBLEM the audit failed: ' + p.stdout[-400:])
    return out

def objects(tree, modules, env):
    """Returns (module, problem) pairs for object files that do not fit their sources (Objects.lean)."""
    def part(ms, tries=3):
        with tempfile.NamedTemporaryFile('w', suffix='.job') as job:
            job.write(''.join(' '.join([m] + lint.imports(lint.source(tree.path[m]))) + '\n' for m in ms)); job.flush()
            said = heavy(lean(here + '/Objects.lean', job.name), need=1, env=env).stdout; out = said.split('\n')
        left = [m for m in ms if 'SEEN ' + m not in out]; found = [(l.split()[1], l[8:]) for l in out if l.startswith('PROBLEM ')]
        if left and tries: return found + part(left[1:] + left[:1], tries - 1)  # a process that stopped early: the module at which it stopped goes last
        return found + [(m, '%s was not read: %s' % (m, said[-200:].replace('\n', ' | '))) for m in left]
    ms = sorted(modules)
    with ThreadPoolExecutor(args.jobs) as ex: return sum(ex.map(part, [ms[k:k + 200] for k in range(0, len(ms), 200)]), [])

def strangers(lines, modules):
    """The audit must load the modules that the other stages read, and no other module of ours."""
    loaded = {l.split()[1] for l in lines if l.startswith('MODULE ')}
    return ['%s was not loaded' % m for m in sorted(modules - loaded)[:3]] + ['%s was loaded, and the other stages do not read it' % m for m in sorted(loaded - modules)[:3]]

def twins(lines):
    """Definitions of Statement files outside Proof/ that a file of another kind declares again: with another value where a top theorem
    reads its form, and with any value as a closed proposition of a proof file."""
    at = {}
    for l in lines:
        if l.startswith(('NAME ', 'CLAIM ')): f = l.split(); at.setdefault(f[1], set()).add((f[2], f[3] == 'true', f[4] if f[0] == 'NAME' else None))
    part = lambda m, x: x in m.split('.'); stated = lambda m: part(m, 'Statement') and not part(m, 'Proof')
    return sorted({'%s of %s is declared again in %s' % (c, m, n) for c, xs in at.items() for m, _, h in xs if h and stated(m)
                   for n, read, k in xs if not stated(n) and (read and k != h or not k and part(n, 'Proof'))})

def borrowed(lines):
    """Among the modules that one folder loads, a row of allowed.txt serves one definition, and its copies under Ml87."""
    at = {}
    for l in lines:
        if l.startswith('ALLOWED ') and not l.split()[2].startswith('Ml87.'): at.setdefault(l.split()[1], set()).add(l.split()[2])
    return sorted('%s of allowed.txt is declared in %s' % (c, ' and '.join(sorted(ms))) for c, ms in at.items() if len(ms) > 1)

def unproved(lines):
    """Returns all claims and those that no audit found proved, read by a top theorem or marked Open: or Premise:. Each part of a proved
    conjunction is proved, and so are a conjunction of proved claims and a claim that a theorem draws from proved claims.
    A claim is a name with its module, since modules that are never loaded together may share names."""
    loads = []
    for part in '\n'.join(lines).split('\nDONE '):
        claims, rules = ([l.split()[1:] for l in part.split('\n') if l.startswith(k)] for k in ('CLAIM ', 'RULE '))
        loads.append((claims, rules, {c[0]: (c[0], c[1]) for c in claims}))
    proved = {(c[0], c[1]) for claims, _, _ in loads for c in claims if c[2] == 'proved'}; size = -1
    while size < len(proved):
        size = len(proved)
        for claims, rules, at in loads:
            proved.update(at[c] for c, *premises in rules if c in at and all(at.get(p) in proved for p in premises))
            for c, m, _, shape, *parts in claims:
                if (c, m) in proved: proved.update(at[p] for p in parts if p in at)
                elif shape == 'whole' and all(at.get(p) in proved for p in parts): proved.add((c, m))
    every = {x for _, _, at in loads for x in at.values() if 'Statement' in x[1].split('.')}
    return every, sorted(every - proved - {(c[0], c[1]) for claims, _, _ in loads for c in claims if c[2] != 'unproved'})

def sandbox():
    """The settings under which lake calls sandbox.py in place of lean: a copy of the toolchain's folder by links, with another bin/lean."""
    d = tempfile.mkdtemp(); os.mkdir(d + '/bin')
    for f in [x for x in os.listdir(SYSROOT) if x != 'bin'] + ['bin/' + x for x in os.listdir(SYSROOT + '/bin') if x != 'lean']: os.symlink(SYSROOT + '/' + f, d + '/' + f)
    with open(d + '/bin/lean', 'w') as f: f.write('#!/bin/sh\nexec %s -IS %s/sandbox.py %s"$@"\n' % (shlex.quote(sys.executable), shlex.quote(here), '' if args.sandbox else '--open '))
    os.chmod(d + '/bin/lean', 0o755); open(d + '/log', 'w').close()
    box = dict(LAKE_OVERRIDE_LEAN='true', LEAN_SYSROOT=d, SANDBOX_SYSROOT=SYSROOT, SANDBOX_LOG=d + '/log')
    if not args.sandbox: return box
    with open(d + '/Try.lean', 'w') as f: f.write('#eval IO.FS.writeFile "%s/written" ""\n#eval IO.Process.run {cmd := "true"}\n' % d)  # both must fail, and the write must pass with no sandbox
    said = run([d + '/bin/lean', d + '/Try.lean'], env=dict(os.environ, **box)).stdout; held = said.count(': error') == 2 and not os.path.exists(d + '/written')
    run([SYSROOT + '/bin/lean', d + '/Try.lean'])
    if not held or not os.path.exists(d + '/written'): raise OSError('the sandbox does not hold on this machine: ' + said[-200:])
    return box

def check_folders():
    """One lint and one build serve all folders. The audit runs for each folder."""
    tree = Tree([lint.ROOT, lint.STANDARDS] + [lint.THEOREMS] * ('"Theorems"' in read(lint.ROOT + '/lakefile.toml')) + ([PROJECT] if args.ties else [])); env = dict(os.environ, LEAN_PATH=LEAN_PATH, LEAN_SYSROOT=SYSROOT)
    builds = [b + '/.lake/build/' for b in (lint.ROOT, lint.ROOT + '/ties', lint.STANDARDS)]
    named = {b: re.findall(r'(?m)^\[\[lean_lib\]\]\nname = "(\w+)"', read((lint.ROOT if b == lint.THEOREMS else b) + '/lakefile.toml')) for b in tree.bases}; libraries = named[PROJECT]
    each = sorted({'/'.join(m.split('.')[:2 if m.startswith('Refine.') else 1]) for m, p in tree.path.items() if p.startswith(PROJECT + '/')})
    folders = [d.rstrip('/') for d in args.folders or each]; tops = {}; modules = {}; found = {}
    under_ = lambda d: {m for m, p in tree.path.items() if (m + '.').startswith(d.replace('/', '.') + '.') and p.startswith(PROJECT + '/')}
    faults = tree.faults + ['no module lies under %s' % d for d in folders if not under_(d)]
    if faults or not folders: print(''.join('  layout: %s\n' % x for x in faults[:30]) + 'fail layout'); return False
    listed_tops = {t for d in lint.folders(PROJECT) for t in tops_under(PROJECT, d)}
    for d in folders:
        own = under_(d)
        tops[d] = sorted(set(tops_under(PROJECT, d)) | {t for t in listed_tops if t[1] in own})
        modules[d] = tree.closure({t[1] for t in tops[d]} | (set() if args.tops else own))  # a listed theorem may lie in a folder beside this one
        serves = any(i in own for m in tree.path if m not in own for i in tree.imports(m))
        found[d] = [] if tops[d] or serves or ('/' in d and not args.ties) else ['tops: no TOPS.txt names a theorem, and no other folder imports this one']
        if d.split('/')[0] not in libraries: found[d].append('build: lakefile.toml names no such library')
        if not modules[d]: found[d].append('tops: no TOPS.txt names a theorem here')
    lost = listed_tops - {t for ts in tops.values() for t in ts} if not args.folders else set()
    if lost: print(''.join('  layout: %s is listed where no folder of modules takes it\n' % t[0] for t in sorted(lost)[:30]) + 'fail layout'); return False
    every = set().union(*modules.values()); at = {m: [] for m in every}; seconds = {}; clock = [time.time()]
    def done(stage):
        use = resource.getrusage(resource.RUSAGE_CHILDREN)
        print('%s: %.0f s; so far %.0f core-seconds, largest process %d MB with mapped files' % (
            stage, time.time() - clock[0], use.ru_utime + use.ru_stime, use.ru_maxrss // (2**20 if sys.platform == 'darwin' else 1024)), flush=True); clock[0] = time.time()

    with Pool(args.jobs) as pool:
        for m, r in zip(sorted(every), pool.map(lint_one, [(m, tree.path[m]) for m in sorted(every)], 8)):
            at[m] += ['lint: %s: %s' % (m, x) for x in r]
    for m in every:  # lake would pass over an import of no library, and Lean would take an old object file
        if m.split('.')[0] not in named[next(b for b in tree.bases[::-1] if tree.path[m].startswith(b + '/'))]: at[m].append('build: lakefile.toml names no library for ' + m)
    clean = set()  # compiling a module runs what it holds, so a module that the lint refuses is not built
    for m in tree.ordered(every):
        if not at[m] and set(tree.imports(m)) <= clean: clean.add(m)
    done('lint')
    programs = lambda: [hashlib.sha256(open(p, 'rb').read()).digest() for p in walk(here, '.', lambda f: f.endswith(('.lean', '.py', '.txt'))) + [tree.path[m] for m in sorted(every)]]
    kept = programs()

    def sweep(building):  # lake writes a file of about 5 MB for each module that it compiles, and needs it during that compile alone
        for b in builds:
            for f in walk(b, 'ir', lambda f: f.endswith('.setup.json')):
                try:
                    if not building or os.path.getmtime(f.replace('/ir/', '/lib/lean/', 1)[:-10] + 'trace') > os.path.getmtime(f): os.remove(f)
                except FileNotFoundError: pass  # not yet compiled, or the other sweep took it
    building = threading.Event()
    def sweeper():
        while not building.wait(120): sweep(True)
    threading.Thread(target=sweeper, daemon=True).start()
    box = sandbox(); atexit.register(shutil.rmtree, box['LEAN_SYSROOT'])
    if args.sandbox: run(['lake', 'build', '+Mathlib'] + ['+Aeneas'] * args.ties, cwd=PROJECT, env=dict(os.environ, LEAN_NUM_THREADS=str(args.jobs)))  # the libraries are trusted, and built outside
    def lay(lines, last=None):
        for l in lines:
            x = re.fullmatch(r'. \[\d+/\d+\] (?:Built|Replayed|Building|Running) (\S+?)(?::\w+)?(?: \(([\d.]+)(m?s)\))?', l)
            if x:
                last = x.group(1)
                if x.group(2): seconds[last] = float(x.group(2)) / (1000 if x.group(3) == 'ms' else 1)
            elif last in at and (l.startswith('error:') and l != 'error: build failed' or re.search('declaration uses .sorry', l)) and 'build: ' + l[:300] not in at[last]:
                at[last].append('build: ' + l[:300])
    build = lambda jobs: run(['lake', 'build', '+Mathlib'] + ['+' + m for m in tree.heads(todo)], cwd=PROJECT, env=dict(os.environ, LEAN_NUM_THREADS=str(jobs), **box))
    todo = clean; log = ''
    while True:  # lake may not reach the imports of a module that fails, so it is called again on the others
        p = build(args.jobs) if todo else run(['true']); built = set()
        if re.search(r'(?m)^error: Lean exited with code (137|-?9)$', p.stdout):  # the system killed a process for memory; what Lean itself said stands
            lay(l for l in p.stdout.split('\n') if not l.startswith('error: Lean exited')); log += p.stdout; p = build(max(1, args.jobs // 4))
        lay(p.stdout.split('\n')); log += p.stdout
        for m in tree.ordered(every):  # the other stages read only what this build made or found up to date
            if m in clean and not any(x.startswith('build: error') for x in at[m]) and set(tree.imports(m)) <= built: built.add(m)
            elif not at[m]: at[m].append('build: %s was not built, since an import failed' % m)
        if not p.returncode: break
        failed = set(re.findall(r'(?m)^- (.+?)(?::\S+)?$', p.stdout.rpartition('logged failures:')[2]))
        ours = (clean - built) | set(re.findall(r"bad import '(\S+)'", ' '.join(x for m in at for x in at[m])))  # with the imports that have no file
        if built == todo or not (p.stdout.rstrip().endswith('error: build failed') and failed and failed <= ours):  # lake was stopped, or failed elsewhere
            building.set(); sweep(False); print(''.join('  %s\n' % x for m in sorted(at) for x in at[m] if x.startswith('build: error'))[:3000] + p.stdout[-2000:]); return False
        todo = built
    building.set(); sweep(False)
    if args.sandbox:  # each module that lake compiled went through the sandbox
        inside = {os.path.realpath(x) for x in read(box['SANDBOX_LOG']).split('\n') if x}
        made = {m for m in re.findall(r'(?m)^. \[\d+/\d+\] Built (\S+)', log) if m in tree.path}
        print('sandbox: %d modules compiled in it, and %d found up to date' % (len(made), len(built - made)))
        if any(os.path.realpath(tree.path[m]) not in inside for m in made): print('  build: a module was compiled outside the sandbox'); return False
    if programs() != kept: print('  build: the sources or the files of the check changed during the build'); return False
    done('build')
    if args.sandbox: env['SANDBOX_SYSROOT'] = SYSROOT
    for m, x in objects(tree, built, env): at[m].append('objects: ' + x); built.discard(m)
    for m in tree.ordered(every):  # the later stages load no object file that failed, and none above it
        if m in built and not set(tree.imports(m)) <= built: built.discard(m); at[m].append('objects: %s was not checked, since an import failed' % m)
    done('objects')

    said = []; audited = [] if args.build or args.vectors else folders
    def audit_folder(d):
        ms = modules[d] & built; lines = audit(tree, tree.heads(ms), tops[d], env, builds) if ms else []
        found[d] += ['audit: ' + x for x in [l[8:] for l in lines if l.startswith('PROBLEM ')] + strangers(lines, ms) + twins(lines) + borrowed(lines)]
        said.append(lines)
        return [l[4:] for l in lines if l.startswith('TOP ')]
    with ThreadPoolExecutor(max(1, args.jobs // 4)) as ex: shown = dict(zip(audited, ex.map(audit_folder, audited)))
    claims, open_ = unproved([l for lines in said for l in lines])
    for c, m in open_:
        if tree.path[m].startswith(PROJECT + '/'): at[m].append('claim: %s in %s has no proof, and its comment does not begin with Open: or Premise:' % (c, m))
    under = tree.closure({t[1] for ts in tops.values() for t in ts})
    for d in audited: print('audited %s: %s' % (d, '; '.join(found[d][:3])[:300] or 'no problem'), flush=True)
    for x in sorted({l[8:] for lines in said for l in lines if l.startswith('ALLOWED ')}): print('  note: allowed.txt serves %s of %s' % tuple(x.split()))
    done('audit')

    good = True
    for d in folders:
        problems = found[d] + [x for m in sorted(modules[d]) for x in at[m]]
        mine = lambda m: (m + '.').startswith(d.replace('/', '.') + '.')
        notes = ['%s lies under no top theorem' % m for m in sorted(modules[d] - under) if mine(m)]
        if args.folders and not args.strict:  # another folder may hold the proof
            notes += [x for x in problems if x.startswith('claim: ') and mine(x.split()[3])]; problems = [x for x in problems if not x.startswith('claim: ')]
        for x in notes: print('  note: ' + x)
        good &= not problems
        if d in shown and len(shown[d]) != len(tops[d]) and not problems: problems = ['audit: some top theorems were not shown']; good = False
        problems.sort(key=lambda x: 'sorry' in x or 'since an import failed' in x)
        for l in shown.get(d, []) + problems[:30]: print('  ' + l)
        if len(problems) > 30: print('  and %d more problems' % (len(problems) - 30))
        print('%s %s: %d tops, %d modules, %d lines, %.0f s of compiling in this run' % (
            'fail' if problems else 'pass', d, len(tops[d]), len(modules[d]),
            sum(read(tree.path[m]).count('\n') for m in modules[d]), sum(seconds.get(m, 0) for m in modules[d])))
    def script(path):
        start = time.time(); p = run(['bash', path], cwd=PROJECT, env=dict(plain, **dict.fromkeys(('JOBS', 'LEAN_NUM_THREADS', 'CARGO_BUILD_JOBS'), str(args.jobs if args.script else max(1, args.jobs // 4)))))
        with open('%s/.lake/%s.log' % (PROJECT, os.path.basename(path)), 'w') as f: f.write(p.stdout)
        said = [l for l in p.stdout.split('\n') if re.search(r'(?i)error|not seen|did not|no case|too few|not found|no such', l)] or p.stdout.split('\n')[-4:]
        if p.returncode: print(''.join('  script: %s: %s\n' % (os.path.basename(path), l[:200]) for l in said[:5]), end='')
        print('%s %s: %.0f s' % ('fail' if p.returncode else 'pass', os.path.relpath(path, lint.ROOT), time.time() - start), flush=True)
        return p.returncode == 0
    plain = {k: v for k, v in os.environ.items() if k not in SETTINGS}
    if args.vectors and clean != every: print('  script: none was run, since a module was refused ahead of the build')
    elif args.vectors:
        if len(plain) < len(os.environ): print('  note: the scripts run without ' + ', '.join(sorted(set(os.environ) - set(plain))))
        if set(PASSED) & set(plain): print('  note: the scripts run with ' + ', '.join(sorted(set(PASSED) & set(plain))))
        home = PROJECT + ('/test/' if args.ties else '/run/'); ends = ('-vectors.sh', 'run.sh') if args.ties else '.sh'
        with ThreadPoolExecutor(max(1, min(4, args.jobs // 4))) as ex:
            good &= all(list(ex.map(script, [home + f for f in scripts(home, ends)])))
        sweep(False)
    return good

def scripts(home, ends): return [args.script] if args.script else [f for f in sorted(os.listdir(home)) if f.endswith(ends)]

def check_control(name):
    """EXPECT has one line 'stage text' for each stage that must report the fault. All other stages that run must be silent.
    The check is of the folder Control. A character that would not last in a file is written as its number, as in \u27e6000D\u27e7,
    and a file LINKS lists links to make."""
    out = tempfile.mkdtemp(); base = tempfile.mkdtemp(); home = os.path.join(here, 'controls', name)
    for p in walk(home, '.', lambda f: True):
        q = os.path.join(base, os.path.relpath(p, home)); os.makedirs(os.path.dirname(q), exist_ok=True)
        with open(q, 'w', encoding='utf-8', newline='') as f: f.write(re.sub('\u27e6([0-9A-F]{4})\u27e7', lambda x: chr(int(x.group(1), 16)), read(p)))
    for link, target in listed(base + '/LINKS'): os.symlink(target, os.path.join(base, link))
    tree = Tree([base]); lint.OURS |= set(tree.roots); env = dict(os.environ, LEAN_PATH=out + ':' + LEAN_PATH, LEAN_SYSROOT=SYSROOT)
    modules = tree.closure(m for m in tree.path if m.startswith('Control.')); found = {'layout': layout(base, whole=os.path.exists(base + '/WHOLE.md')) + tree.faults, 'build': []}
    todo = [os.path.relpath(os.path.join(r, f), base) for d in lint.folders(base) if '.' not in d
            for r, _, fs in os.walk(os.path.join(base, d), followlinks=True) for f in fs if f.endswith('.lean')]
    while todo:  # all that lake could find is compiled, each file once its imports are there
        later = []
        for f in todo:
            o = os.path.join(out, f[:-5] + '.olean'); os.makedirs(os.path.dirname(o), exist_ok=True)
            p = run([SYSROOT + '/bin/lean', '-DautoImplicit=false', '-o', o, f], cwd=base, env=env)
            if re.search(r'object file .* does not exist|unknown module prefix', p.stdout): later.append(f); continue
            found['build'] += [l for l in p.stdout.split('\n') if ': error' in l or re.search('declaration uses .sorry', l)]
        if later == todo: found['build'].append('an import is missing: ' + later[0]); break
        todo = later
    found['lint'] = ['%s: %s' % (m, x) for m in sorted(modules) for x in lint_one((m, tree.path[m]))]
    found['objects'] = [x for _, x in objects(tree, {m for m in modules if os.path.exists(out + '/' + m.replace('.', '/') + '.olean')}, env)]
    if found['objects']: modules = set()
    lines = audit(tree, sorted(modules), tops_under(base, '.'), env, [out + '/']) if modules else []
    found['audit'] = [l[8:] for l in lines if l.startswith('PROBLEM ')] + strangers(lines, modules) + twins(lines) + borrowed(lines)
    found['claim'] = ['%s has no proof' % c for c, _ in unproved(lines)[1]]
    with open(out + '/claims.txt', 'w') as f:
        f.write('source %s\nmodules %s\n' % (' '.join(tree.bases), ' '.join(tree.path[m][:-5] for m in modules)) + ''.join('claim %s %s\n' % t[::-1] for t in tops_under(base, '.')))
    shutil.copy(lint.ROOT + '/lean-toolchain', out)
    expect = {l[0]: ' '.join(l[1:]) for l in listed(home + '/EXPECT')}
    for stage, word in ('axioms', 'audit'), ('replay', 'replay'):  # these run where EXPECT names them, and on the sound developments
        if stage in expect or not expect:
            p = run([sys.executable, lint.ROOT + '/../../../tools/lean/check.py', '-C', out, word], env=dict(env, JOBS='2'))
            found[stage] = p.stdout.split('\n')[:-1] if p.returncode else []
    shutil.rmtree(out); shutil.rmtree(base)
    wrong = [s for s in {*found, *expect} if (s in expect) != bool(found.get(s)) or s in expect and not any(expect[s] in x for x in found[s])]
    said = '; '.join('%s: %s' % (s, next((x for x in xs if expect.get(s, '') in x), xs[0])[:110]) for s, xs in found.items() if xs)
    return not wrong, '%s %s: %s' % ('WRONG (%s)' % ', '.join(wrong) if wrong else 'as expected', name, said or 'no stage objects')

def check_controls():
    with ThreadPoolExecutor(min(args.jobs, 4)) as ex: results = list(ex.map(check_control, sorted(os.listdir(here + '/controls'))))
    p = run([sys.executable, here + '/check.py', lint.folders(lint.ROOT)[0] + '/NoSuchPart'])  # a mistyped folder
    seen = p.returncode == 1 and 'layout: no module lies under' in p.stdout
    results.append((seen, '%s mistyped-folder: %s' % ('as expected' if seen else 'WRONG', p.stdout.strip().replace('\n', ' | ')[-110:])))
    for _, line in results: print(line)
    return all(r[0] for r in results)

if __name__ == '__main__':
    ap = argparse.ArgumentParser(usage=__doc__); ap.add_argument('folders', nargs='*')
    for f in ('--ties', '--tops', '--controls', '--build', '--vectors', '--strict', '--sandbox'): ap.add_argument(f, action='store_true')
    ap.add_argument('--jobs', type=int, default=max(1, os.cpu_count() // 2))
    ap.add_argument('--script')
    args = ap.parse_args()
    if args.script and not args.vectors: ap.error('--script serves --vectors')
    if args.jobs < 1: ap.error('--jobs takes a number above 0')
    places = threading.Semaphore(args.jobs)
    if args.controls and (args.folders or args.ties or args.vectors or args.tops or args.strict or args.build):
        ap.error('--controls runs the controls alone, with no folder and none of --ties, --vectors, --tops, --strict and --build')
    args.sandbox &= not args.controls; PROJECT = lint.ROOT + ('/ties' if args.ties else '')
    try:
        faults = [x for b in {lint.ROOT, PROJECT} for x in layout(b, b != lint.ROOT)] + standards()  # ahead of the first call of lake, which reads these files
        if faults: print(''.join('  layout: %s\n' % x for x in faults) + 'fail layout\nFAIL'); sys.exit(1)
        if os.path.exists(PROJECT + '/.lake/package-overrides.json'): print('  note: .lake/package-overrides.json takes packages from other places')
        LEAN_PATH, SYSROOT = (subprocess.run(['lake', 'env', 'printenv', v], cwd=PROJECT, stdout=subprocess.PIPE, text=True, check=True)
                              .stdout.strip().split('\n')[-1] for v in ('LEAN_PATH', 'LEAN_SYSROOT'))
        good = check_controls() if args.controls else check_folders()
    except Exception as e: print('  script: %s: %s' % (type(e).__name__, e)); good = False
    short = [x for x, y in (('no audit', args.build or args.vectors), ('tops alone', args.tops), ('in the sandbox', args.sandbox)) if y and not args.controls]
    print(('PASS' if good else 'FAIL') + (' (%s)' % ', '.join(short) if short else '')); sys.exit(0 if good else 1)
