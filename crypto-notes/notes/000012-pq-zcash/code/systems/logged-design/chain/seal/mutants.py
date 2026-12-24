"""mutants.py [FILE ..] [-- RUN ..] : switches off the verifier's tests one at a time, and lists those that no test case needs (after ../build.sh).
A test is needed if some input is refused with it, and without it is accepted or makes the verifier crash. RUN names an entry of RUNS.
mutants_kept.txt gives the reason for each test that stays although no case needs it. J = jobs."""
import glob, os, re, shutil, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
here = os.path.dirname(os.path.abspath(__file__)); chain = os.path.dirname(here); top = chain + '/build/mutants'
RUNS = {'back': ('-include cheats.h test_back.cpp back.cpp', '{} 500 2 1; {} 900 2; {} 1800 2; {} 6300 2 99'),      # sources of a program (None: the chain's library), and commands run in chain/
        'front': ('-fsanitize=address test_front.cpp', '{}'),
        'lists': ('-fsanitize=address test_lists.cpp back.cpp', 'python3 seal/dump_items.py Q 64 {}-items; {} {}-items build/lib {}-work'),
        'seal-Q': (None, 'python3 seal/test_seal.py Q 20'),
        'seal-M': (None, 'python3 seal/test_seal.py M 20')}
PROVER = 'cheats.h code.h constants.h field.h front_prove.h judged.h levels_prove.h reader.h stages_prove.h stand_in.h'.split()
cut = (sys.argv + ['--']).index('--'); files, runs = sys.argv[1:cut], sys.argv[cut + 1:] or list(RUNS); tests = []

def split(s, op):      # at op outside brackets
    s = re.sub(r' &&\s+', ' && ', s) if op == ' && ' else s
    parts = ['']; d = i = 0
    while i < len(s):
        if not d and s.startswith(op, i): parts.append(''); i += len(op); continue
        d += (s[i] in '([{') - (s[i] in ')]}'); parts[-1] += s[i]; i += 1
    return parts
FORMS = [(r'(?<!void )\bneed\(', None), (r'\bok &?= (?!true|false)', None), (r'\breturn (?=[^;]* && )(?![^;]* \? )', None),
         (r'\bif \(', r'\) (\{ )?(return (false|nullptr|\{\});|refused = true|ok = false)')]      # what must hold, or what refuses
def mutate(s, name):
    out = ''; i = 0
    for m in re.finditer('|'.join(f[0] for f in FORMS), s):
        if m.start() < i or '//' in s[s.rfind('\n', 0, m.start()) + 1:m.start()]: continue
        then = FORMS[3][1] if m.group() == 'if (' else None; e = m.end() + min(len(split(s[m.end():m.end() + 999], c)[0]) for c in ');')
        if then and not re.match(then, s[e:]) or re.search(r'\(int b\) \{ $|bool (stacked|one)\(|folded = |int g\) ->', s[:m.start()].split('\n  ///')[-1] if name == 'program.h' else s[max(0, m.start() - 160):m.start()].split(';')[-1]): continue      # not tests
        parts = []
        for c in split(s[m.end():e], ' || ' if then else ' && '):
            tests.append((name, ' '.join(c.split()))); parts.append(('((%s) && !mutant::passes(%d))' if then else '((%s) || mutant::passes(%d))') % (c, len(tests)))
        out += s[i:m.end()] + (' || ' if then else ' && ').join(parts); i = e
    return out + s[i:]
WRAP = '''
int seal_verify(int n, const seal_item* x, const u8* p, size_t len, int, u8* last) { Fenced f(p, len); return !judged([&] { return !plain_verify(n, x, f.p, len, 1, last); }); }
long seal_sites(int n, const seal_item* x) { long r; judged([&] { return (r = plain_sites(n, x)) >= 0; }); return r; }
int seal_init(const char* a, const char* b, const u8* c, int d, const unsigned* e, int f, const u8* g, const u8* h, const u8* i, const u8* j, int k, u8* l, u8* m) {
  return !judged([&] { return !plain_init(a, b, c, d, e, f, g, h, i, j, k, l, m); });
}
'''
shutil.rmtree(top, ignore_errors=True); os.makedirs(top + '/marks'); shutil.copytree(here, top + '/seal'); shutil.copytree(chain + '/build/lib', top + '/lib'); os.symlink(chain + '/node', top + '/node')
for f in sorted(glob.glob(here + '/*.h')) + [here + '/library.cpp']:
    n = os.path.basename(f); s = open(f).read()
    if n not in PROVER and (n in files or not files): s = mutate(s, n)
    if n == 'library.cpp': s, k = re.subn(r'\n(int|long) seal_(verify|sites|init)\(', r'\nstatic \1 plain_\2(', s); assert k == 3, n; s += WRAP
    if n == 'oracle.h': assert 'inline int threads' in s and '; c = j; if' in s, n; s = s.replace('inline int threads', 'int threads __attribute__((weak))').replace('; c = j; if', '; if (j >= 0) c = j; if')      # without grinding, the first nonce counts
    open(top + '/seal/' + n, 'w').write(s)
G = 'g++ -std=c++17 -O2 -march=native -fno-strict-aliasing -w -pthread -DMUTANTS -D_GLIBCXX_ASSERTIONS -include judged.h '
jobs = [G + '%s -o ../%s -ldl' % (RUNS[r][0], r) for r in runs if RUNS[r][0]]
if any(not RUNS[r][0] for r in runs): jobs.append(G + '-shared -fPIC -fvisibility=hidden library.cpp back.cpp -o ../lib/libseal.so -ldl')
env = dict(os.environ, MUTANTS=top + '/marks', LD=top + '/lib', THR=os.environ.get('THR', '2'), ASAN_OPTIONS='detect_leaks=0:detect_stack_use_after_return=0')
run = lambda c, d: subprocess.run(['bash', '-c', 'ulimit -s 262144; set -e; ' + c], cwd=d, env=env, stdout=subprocess.DEVNULL).returncode
with ThreadPoolExecutor(int(os.environ.get('J', 2))) as pool:
    assert not any(pool.map(lambda c: run(c, top + '/seal'), jobs))
    assert not any(pool.map(lambda r: run(RUNS[r][1].replace('{}', top + '/' + r), chain), runs))
kept = {tuple(l.split('\t')[:2]): l.split('\t')[2].strip() for l in open(here + '/mutants_kept.txt')}
missed = [t for i, t in enumerate(tests) if t not in kept and not os.path.exists('%s/marks/%d' % (top, i + 1))]; stay = sum(t in kept for t in tests)
print('tests', len(tests), 'needed', len(tests) - stay - len(missed), 'kept', stay, 'missed', len(missed))
for t in missed: print('missed', *t)
