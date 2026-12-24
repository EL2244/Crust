# Plants one fault at a time in a crate's source and reports which test notices it.
# The faults are drawn by rule and not by hand: an integer changed by one, or an operator replaced by a neighbour.
# Usage: mutants.py l34 | wrappers [COUNT [JOBS]]; prints mutants.out of that crate. Needs about 30 s a mutant and job.
import sys, os, re, random, shutil, subprocess, tempfile, concurrent.futures as cf
code = os.path.abspath(os.path.dirname(os.path.abspath(__file__)) + '/../../..')
SETS = {  # crate, files, lines to skip, binary, tests in order (name, arguments, input), a digest of ordinary outputs
    'l34': ('shared/cell-prototype/delivery', ['src/gauss.rs', 'src/code.rs'],
            r'^(//|use |mod |pub const TAGS|    /// )|\(tests\)|pub fn secret|pub fn noise|not\(target_feature|_: \(\) = assert', 'self_test',
            [('quick', ['l34', 'quick'], ''), ('slow', ['l34', 'slow'], '')], (['l34', 'digest'], '')),
    'wrappers': ('shared/sealed-cells/kem', ['src/mk.rs', 'src/ks.rs', 'src/pad.rs', 'src/mlkem.rs', 'src/keccak.rs', 'src/hash.rs'],
                 r'^\s*(//|use |#\[)|assert', 'kem_io',
                 [('self-test', [], 'self-test MK\nself-test MKs\nself-test KS\nself-test KSplain\n')], ([], 'digest\n')),
}
crate, files, skip, binary, tests, digest = SETS[sys.argv[1]]
count, jobs = (int(x) for x in (sys.argv[2:] + ['150', '4'][len(sys.argv) - 2:]))
SWAP = {' + ': ' - ', ' - ': ' + ', ' ^ ': ' | ', ' & ': ' | ', ' | ': ' & ', ' << ': ' >> ', ' >> ': ' << ', ' += ': ' -= ', ' -= ': ' += ',
        ' ^= ': ' |= ', ' |= ': ' ^= ', ' < ': ' <= ', ' > ': ' >= ', ' == ': ' != ', ' * ': ' + '}
UNUSED = {'src/mlkem.rs': ('impl OwnDk', '/// The portable'), 'src/mk.rs': ('/// The decapsulation keys',), 'src/keccak.rs': ('impl Lanes for u64', 'impl Lanes for __m256i')}
def sites():
    for f in files:
        off = False
        for n, line in enumerate(open(f'{code}/{crate}/{f}').read().split('\n')):
            if not line.startswith((' ', '}')): off = line.startswith(UNUSED.get(f, ())) or off and f == 'src/mk.rs' or off and line.startswith(('pub struct Crate', 'impl MlKem for Crate'))
            if off or re.search(skip, line): continue
            text = line.split(' // ')[0]
            quoted = lambda p: text[:p].count('"') % 2
            for m in re.finditer(r'(?<![\w.])\d+(?![\w.]|\.\d)', text):
                if not quoted(m.start()):
                    for d in (1, -1):
                        if int(m[0]) + d >= 0: yield f, n, m.start(), m[0], str(int(m[0]) + d)
            for a, b in SWAP.items():
                for m in re.finditer(re.escape(a), text):
                    if not quoted(m.start()): yield f, n, m.start(), a, b
def work(todo):
    d = tempfile.mkdtemp(); out = []
    for part in ('shared', 'delivery/lwe-diversified-addresses', 'rust-toolchain.toml'):
        if os.path.isdir(f'{code}/{part}'): shutil.copytree(f'{code}/{part}', f'{d}/{part}', ignore=shutil.ignore_patterns('target', 'build'))
        else: shutil.copy(f'{code}/{part}', f'{d}/{part}')
    env = dict(os.environ, RUSTFLAGS='-C target-cpu=native', CARGO_TARGET_DIR=d + '/target')
    build = lambda: subprocess.run(['cargo', 'build', '-q', '-j2', '--release', '--bin', binary], cwd=f'{d}/{crate}', env=env, capture_output=True).returncode == 0
    def run(args, text):
        try: r = subprocess.run([f'{d}/target/release/{binary}'] + args, input=text, text=True, capture_output=True, timeout=600)
        except subprocess.TimeoutExpired: return None
        return r.stdout if r.returncode == 0 else None
    assert build() and all(run(*t[1:]) for t in tests); true = run(*digest)
    for f, n, p, a, b in todo:
        path = f'{d}/{crate}/{f}'; src = open(path).read(); lines = src.split('\n'); line = lines[n]
        lines[n] = line[:p] + b + line[p + len(a):]; open(path, 'w').write('\n'.join(lines))
        if build():
            verdict = next((t[0] for t in tests if run(*t[1:]) is None), None) or ('missed' if run(*digest) != true else 'same outputs')
            out.append(f'{verdict:13} {f}:{n + 1} {line[max(0, p - 24):p + len(a) + 16].strip()!r}: {a.strip()} -> {b.strip()}')
            print(out[-1], file=sys.stderr, flush=True)
        open(path, 'w').write(src)
    shutil.rmtree(d); return out
todo = random.Random(2).sample(list(sites()), count)
with cf.ThreadPoolExecutor(jobs) as pool: out = sorted(sum(pool.map(work, [todo[i::jobs] for i in range(jobs)]), []))
print('\n'.join(out))
print(f'{len(out)} of {count} mutants compile;', ', '.join(f'{v} {sum(x.startswith(v) for x in out)}' for v in [t[0] for t in tests] + ['missed', 'same outputs']))
