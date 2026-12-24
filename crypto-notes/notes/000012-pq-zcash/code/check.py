#!/usr/bin/env python3
"""Reruns the programs and compares what they print with the saved .out files.

    python3 check.py [quick|full] [-j JOBS] [--keep DIR] [--python] [--mutants [--list]] [FOLDER ...]

The commands are the rows of runs.tsv. A row builds, prints a saved file, writes saved files, measures times or tries a
command that has no saved output; the last two only have to run. An output marked ~ holds times and is not compared. 'quick' (the default) leaves out the rows that took more than a minute, and
'full' runs them all. A FOLDER such as keys or keys/hash-ring-signature limits the check to the folders under it.
Each folder runs in its own copy of the code and the pages, so the saved files are not touched; --keep leaves the copies in DIR.
--python keeps only the rows that run a Python program, in folders that need no build.
--mutants keeps the rows behind the outputs that mutants.md links. With RECORD set, it stores a record for each folder
in ../results/mutants-code, and --list prints their names.
"""

import argparse, csv, glob, os, platform, re, shlex, shutil, signal, subprocess, sys, tempfile, threading, time
from concurrent.futures import ThreadPoolExecutor

CODE = os.path.dirname(os.path.abspath(__file__))
NOTE = os.path.dirname(CODE)
NUMBER = re.compile(r'[-+]?\d+\.?\d*(?:e[-+]?\d+)?')
KILLED = re.compile(r'(^|\d )Killed\b')
QUICK = 60


def close(a, b):
    """Equal, or floating-point values that differ by rounding only."""
    if a == b:
        return True
    if not re.search('[.e]', a + b):
        return False
    x, y = float(a), float(b)
    return max(abs(x), abs(y)) < 1e-9 or abs(x - y) <= 1e-9 * max(abs(x), abs(y))


def compare(saved, new, varies):
    """'same', 'varies' (only where the pattern varies matches), or the first line that differs."""

    def differs(old, now):
        old, now = ([l for l in t.split('\n') if l.strip()] for t in (old, now))
        for a, b in zip(old, now):
            if NUMBER.sub('#', a).split() != NUMBER.sub('#', b).split() or not all(
                map(close, NUMBER.findall(a), NUMBER.findall(b))
            ):
                return b[:120]
        return len(old) != len(now) and f'{len(now)} lines in place of {len(old)}'

    first = differs(saved, new)
    if not first:
        return 'same'
    if varies and new.strip():
        first = differs(*(re.sub(varies, '', t, flags=re.M) for t in (saved, new)))
    return first or 'varies'


def rows():
    with open(os.path.join(CODE, 'runs.tsv'), newline='') as f:
        for r in csv.DictReader(f, delimiter='\t', quoting=csv.QUOTE_NONE):
            r['timed'] = [o[:-1] for o in r['outputs'].split() if o[-1] == '~']
            r['outputs'], r['after'], r['seconds'] = (
                r['outputs'].replace('~', '').split(),
                r['after'].split(),
                int(r['seconds']),
            )
            yield r


def free_memory():
    """Returns the free share of the memory, of the control group if it has a limit."""
    try:
        used = dict(l.split() for l in open('/sys/fs/cgroup/memory.stat'))
        return 1 - (int(used['anon']) + int(used['shmem'])) / int(open('/sys/fs/cgroup/memory.max').read())
    except (OSError, ValueError):
        info = dict(l.split()[:2] for l in open('/proc/meminfo'))
        return int(info['MemAvailable:']) / int(info['MemTotal:'])


def run(row, folder, slots):
    """Runs one command, and returns its exit status, time, output and one line of its errors: the shell's
    report that a program was killed, as a rule for want of memory, or else the last line."""
    with slots, tempfile.TemporaryFile() as out, tempfile.TemporaryFile() as err:
        for _ in range(720):  # up to an hour
            if free_memory() > 0.4:
                break
            time.sleep(5)
        start = time.time()
        p = subprocess.Popen(
            # safe: the command is a row of runs.tsv, and the folder is quoted
            ['bash', '-c', f"cd {shlex.quote(row['directory'])} || exit; {row['command'] or 'exit 1'}"],
            cwd=folder,
            stdout=out,
            stderr=err,
            stdin=subprocess.DEVNULL,
            start_new_session=True,
            env=dict(os.environ, LC_ALL='C.UTF-8', MPLBACKEND='Agg'),
        )
        try:
            status = p.wait(600 + 10 * row['seconds'])
        except subprocess.TimeoutExpired:
            status = 'too long'
        try:
            os.killpg(p.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        p.wait()
        out.seek(0), err.seek(0)
        errors = err.read().decode(errors='replace').strip().split('\n')
        killed = [l for l in errors if KILLED.search(l)]
        return status, time.time() - start, out.read().decode(errors='replace'), (killed or errors)[-1][:160]


def check(name, table, work, slots, keep, report):
    top = os.path.join(work, name.replace('../', '').replace('/', '-'))
    os.makedirs(top)
    written = {os.path.normpath(f'code/{name}/{o}').split('/')[0] for r in table for o in r['outputs'] + ['.']}
    with slots:
        for entry in os.listdir(NOTE):
            if entry in ('code', 'notes') or entry in written:  # some programs draw the figures of the pages
                # tar copies side by side, which Python's threads do not
                without = [f'--exclude={p}' for p in ('outside', 'target', '.lake', '_build', '__pycache__')]
                pack = subprocess.Popen(['tar', 'chC', NOTE, '--format=posix', *without, entry], stdout=subprocess.PIPE)
                subprocess.check_call(['tar', 'xC', top], stdin=pack.stdout)
                if pack.wait():
                    raise OSError('cannot copy ' + entry)
                for cache in ('.lake', '_build'):  # Mathlib and compiled Lean modules are shared
                    if os.path.exists(os.path.join(NOTE, entry, cache)):
                        os.symlink(os.path.join(NOTE, entry, cache), os.path.join(top, entry, cache))
            else:
                os.symlink(os.path.join(NOTE, entry), os.path.join(top, entry))
    folder = os.path.normpath(os.path.join(top, 'code', name))
    done = {o: threading.Event() for r in table for o in r['outputs']}

    def one(row):
        for o in row['after']:
            if o in done:
                done[o].wait()
        before = {o: os.stat(os.path.join(folder, o)).st_mtime_ns for o in row['outputs']}
        status, seconds, text, error = run(row, folder, slots)
        if row['kind'] in ('build', 'times', 'try'):
            report(name, row['command'][:60], 'runs' if status == 0 else f'FAILS ({status}) {error}', seconds)
            [done[o].set() for o in row['outputs']]
            return
        for o in row['outputs']:
            path = os.path.join(folder, o)
            if row['kind'] == 'writes':
                written = os.path.exists(path) and os.stat(path).st_mtime_ns != before[o]
                text = open(path, errors='replace').read() if written else ''
            elif keep:
                open(path + '.new', 'w').write(text)
            verdict = compare(
                open(os.path.join(CODE, name, o), errors='replace').read(),
                text,
                '.+' if o in row['timed'] else row['varies'],
            )
            if status != 0:
                verdict = f'FAILS ({status}) {error}'
            elif verdict not in ('same', 'varies'):
                verdict = f'FAILS (killed) {error}' if KILLED.search(error) else f'DIFFERS, {verdict}'
            report(name, o, verdict, seconds)
            done[o].set()

    for row in table:
        if row['kind'] == 'build':
            one(row)
    with ThreadPoolExecutor(64) as pool:
        list(pool.map(one, [r for r in table if r['kind'] in ('prints', 'writes')]))
    for row in table:  # last, since other programs read the saved times
        if row['kind'] in ('times', 'try'):
            one(row)
    if not keep:
        shutil.rmtree(top, ignore_errors=True)


def altering(table, name):
    """The rows that write an output of mutants.md, with the builds and rows that they come after."""
    need = {os.path.relpath(p, name) for p in re.findall(r'\]\((\S+\.out)\)', open(CODE + '/mutants.md').read())}
    keep = []
    for r in reversed(table):
        if need & set(r['outputs']):
            need |= set(r['after'])
            keep.insert(0, r)
    return keep and [r for r in table if r['kind'] == 'build'] + keep


def reads(name, table):
    """The folder, the places outside it that its commands and files name and, if they name Lean, the standards."""
    home, found = os.path.join(CODE, name), set()
    texts = [(os.path.join(home, r['directory']), r['command']) for r in table]
    for p in glob.glob(home + '/**/*', recursive=True):
        if p.endswith(('.sh', '.py', '.toml', '.h', '.c', '.cpp', 'Makefile')) and '/target/' not in p:
            texts.append((os.path.dirname(p), open(p, errors='replace').read()))
    for at, text in texts:
        found |= {os.path.join(at, p) for p in re.findall(r'(?:\.\./)+[\w-]+/[\w./-]+', text)}
        found |= {os.path.join(NOTE, 'lean', p) for p in re.findall(r'[\w-]+/[\w-]+(?=/[\w/-]+\.lean)', text)}
    tops = {os.path.join(*os.path.relpath(p, NOTE).split('/')[:3]) for p in found if os.path.exists(p)}
    tops = {p for p in tops if p.startswith(('code/', 'lean/')) and p.count('/') == 2}
    if any(re.search(r'\b(lake|lean)\b', text) for _, text in texts):
        imported = [sys.executable, NOTE + '/lean/build.py', '--standards']
        tops |= {'lean/shared/standards', *subprocess.check_output(imported, text=True).split()}
    return sorted({'code/' + name} | tops)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('what', nargs='*')
    parser.add_argument('-j', type=int, default=max(1, (os.cpu_count() or 2) // 2))
    parser.add_argument('--keep')
    parser.add_argument('--python', action='store_true')
    parser.add_argument('--mutants', action='store_true')
    parser.add_argument('--list', action='store_true')
    args = parser.parse_intermixed_args()
    full = 'full' in args.what
    wanted = [w.rstrip('/') for w in args.what if w not in ('quick', 'full')]
    listed = {os.path.normpath(os.path.join(CODE, r['folder'], o)) for r in rows() for o in r['outputs']}
    saved = {
        p
        for top in ('code/**', 'lean/**/tools')
        for p in glob.glob(f'{NOTE}/{top}/*.out', recursive=True)
        if not p.endswith('/a.out')
    }
    odd = sorted(saved - listed) + sorted(p for p in listed if not os.path.exists(p))
    odd += [os.path.join(CODE, r['folder'], '(a row has no command)') for r in rows() if not r['command'].strip()]
    odd = [
        p
        for p in odd
        if not wanted
        or any(os.path.normpath(p).startswith(os.path.normpath(os.path.join(CODE, w)) + '/') for w in wanted)
    ]
    if odd:
        sys.exit('runs.tsv and the saved files disagree on:\n' + '\n'.join(os.path.relpath(p, CODE) for p in odd))
    tables = {}
    for r in rows():
        if not r['command'].strip():
            sys.exit(f"runs.tsv has no command for {r['folder']} {' '.join(r['outputs'])}")
        if not wanted or any((r['folder'] + '/').startswith(w + '/') for w in wanted):
            tables.setdefault(r['folder'], []).append(r)
    if not tables:
        sys.exit('no rows of runs.tsv are under ' + ' '.join(wanted))
    if args.mutants:
        tables = {name: rest for name, table in tables.items() if (rest := altering(table, name))}
    record = {name: 'mutants-code/' + name.replace('/', '-') for name in tables}
    if args.list:
        return print(*record.values(), sep='\n')
    if args.python:
        for name, table in tables.items():
            other = set()
            for r in table:
                if not r['command'].startswith('python3 ') or other & set(r['after']):
                    other |= set(r['outputs'] or [r['command']])
            built = any(r['kind'] == 'build' for r in table)
            keep = [r for r in table if not other & set(r['outputs'] or [r['command']])]
            tables[name] = [] if built else [r for r in keep if not (other and r['kind'] == 'try')]
    if not full:
        for name, table in list(tables.items()):
            slow = set()
            for r in table:  # a row also waits for the slow rows that it comes after
                if r['kind'] != 'build' and r['seconds'] > QUICK or slow & set(r['after']):
                    slow |= set(r['outputs'] or [r['command']])
            slow_build = any(r['kind'] == 'build' and r['seconds'] > 5 * QUICK for r in table)
            keep = [r for r in table if r['kind'] == 'build' or not slow & set(r['outputs'] or [r['command']])]
            # try rows use what all the earlier ones have built
            keep = [r for r in keep if r['kind'] != 'times' and not (slow and r['kind'] == 'try')]
            tables[name] = [] if slow_build or all(r['kind'] == 'build' for r in keep) else keep
    if platform.machine() != 'x86_64':
        print('About half of the folders need x86-64, and will fail here.', file=sys.stderr)
    # lets rustup install the pinned toolchain before the parallel runs
    if shutil.which('cargo') and not args.python:
        subprocess.run(['cargo', '-V'], cwd=CODE, stdout=subprocess.DEVNULL, check=False)
    for name, value in dict(
        MATHLIB=os.path.join(NOTE, 'lean'),
        ELAN_TOOLCHAIN=open(CODE + '/lean-toolchain').read().strip(),
        OPENBLAS_NUM_THREADS='1',
        OMP_WAIT_POLICY='passive',
        OPENSSL='openssl',
    ).items():
        os.environ.setdefault(name, value)
    # the C sources ship inside the blake3 crate
    if 'BLAKE3' not in os.environ and shutil.which('cargo') and not args.python:
        subprocess.run(['cargo', 'fetch', '-q', '--locked'], cwd=CODE + '/shared/blake3-proof', check=False)
        home = os.environ.get('CARGO_HOME', os.path.expanduser('~/.cargo'))
        os.environ['BLAKE3'] = max(glob.glob(home + '/registry/src/*/blake3-1*/c'), default='')
    counts, said, lock = {}, {}, threading.Lock()

    def report(name, what, verdict, seconds):
        with lock:
            key = verdict.split()[0].strip(',')
            counts[key] = counts.get(key, 0) + 1
            said.setdefault(name, []).append(f'{what}\t{verdict}')
            print(f'{name}\t{what}\t{seconds:.0f} s\t{verdict}', flush=True)

    work = args.keep or tempfile.mkdtemp()
    os.makedirs(work, exist_ok=True)
    # a few programs use the code of another note
    for other in glob.glob(os.path.dirname(NOTE) + '/[0-9]*'):
        if other != NOTE and not os.path.lexists(os.path.join(work, os.path.basename(other))):
            os.symlink(other, os.path.join(work, os.path.basename(other)))
    slots = threading.Semaphore(args.j)
    order = sorted((n for n in tables if tables[n]), key=lambda n: -max(r['seconds'] for r in tables[n]))
    with ThreadPoolExecutor(args.j) as pool:
        list(pool.map(lambda n: check(n, tables[n], os.path.abspath(work), slots, args.keep, report), order))
    if not args.keep:
        shutil.rmtree(work, ignore_errors=True)
    print(', '.join(f'{n} {k}' for k, n in sorted(counts.items())))
    for name in said if args.mutants and full and os.environ.get('RECORD') else []:
        verdict = 'PASS' if all(l.endswith(('\tsame', '\tvaries', '\truns')) for l in said[name]) else 'FAIL'
        table = [l for l in open(CODE + '/mutants.md') if f']({name}/' in l]
        command = [NOTE + '/../../tools/check/record.py', 'write', 'mutants', f'results/{record[name]}.txt', verdict]
        subprocess.run([sys.executable, *command, *reads(name, tables[name])], cwd=NOTE, check=True, text=True, input=''.join(table) + '\n'.join(sorted(said[name])))
    bad = set(counts) - {'same', 'varies', 'runs'}
    if bad and args.j > 1:
        print('Commands that run side by side can exhaust the memory. Try such a folder with -j 1.', file=sys.stderr)
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
