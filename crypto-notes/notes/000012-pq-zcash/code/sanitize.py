#!/usr/bin/env python3
"""Reruns compiled programs under the address and undefined-behavior sanitizers. dynamic.sh calls it.

    python3 sanitize.py [-j JOBS] [-s SECONDS] [--keep DIR] [--set SET] [FOLDER ...]

The rows of runs.tsv run as under check.py, with other compilers first on the path. These add $SANITIZE to every C and
C++ build for this processor, and the address sanitizer and the debug assertions to this note's Rust. Local variables
in C and C++ and heap memory start with a pattern. Left out are rows of more than SECONDS (default 300), rows that need
them or a build of more than five times as long, timings, and rows that only run Python. sanitize.tsv lists the
exceptions, and sanitize.supp the places where one check is off. A SET is a design of sanitize.txt, or a folder such as
keys, which stands for all under it that no design takes.
"""

import argparse, csv, fnmatch, functools, glob, os, re, resource, shutil, subprocess, sys, tempfile, threading
from concurrent.futures import ThreadPoolExecutor

sys.dont_write_bytecode = True
import check

CC = r'''#!/bin/bash
real=%s
case " $* " in *" -S "* | *" -E "* | *" -M "* | *" -MM "* | *-target[=\ ]* | *" -nostdlib "* | *" --version "* | *" -print-"*) exec $real "$@" ;; esac
case "$LINKING_RUST$CARGO_MANIFEST_DIR" in 1* | */registry/*) exec $real "$@" ;; esac
more=()
case " $* " in *" -shared "*) touch "$SHARED_MARK" ;; esac
case "$real $* " in *clang*" -shared "* | *clang*" -fPIC "*) more=(-fno-sanitize=function,vptr) ;; esac
for a; do [ "$a" = -static ] || more+=("$a"); done
case "$real $* " in *" -c "*) LINK= ;; *clang* | *" -shared "*) LINK="-x none $LINK" ;; *) LINK="-x none $LINK ${0%%/*}/report.o" ;; esac
more+=($SANITIZE -g1 -include ${0%%/*}/memalign.h -fsanitize-recover=undefined $FEWER -ftrivial-auto-var-init=pattern $MORE_C $LINK)
# -O1 compiles faster, but some intrinsics get their constants only from the optimizer.
case " $* " in *" - "*) ;; *) $real "${more[@]}" -O1 2> /dev/null && exit ;; esac
exec $real "${more[@]}"
'''
RUSTC = r'''#!/bin/bash
case "$CARGO_MANIFEST_DIR $* " in */registry/* | *" build_script_"* | *" proc-macro "* | *" -vV "* | *" --print"* | *aarch64*) ;;
  *) set -- "$@" -Zsanitizer=address -Cdebug-assertions=on -Coverflow-checks=off -Cdebuginfo=1 -Cforce-frame-pointers=yes $MORE_RUST ;; esac
case " $* " in *" cdylib "*) touch "$SHARED_MARK" ;; esac
LINKING_RUST=1 RUSTC_BOOTSTRAP=1 exec %s "$@"
'''
# Python has to start with the sanitizers' libraries before it loads a library built with them.
SITE = r'''import ctypes, os, sys
sys.path[:] = [p for p in sys.path if p != os.path.dirname(__file__)]
os.environ["PYCRYPTODOME_DISABLE_DEEPBIND"], os.RTLD_DEEPBIND = "1", 0
start = os.getcwd()
def restart():
    os.chdir(start)
    os.execve(sys.executable, sys.orig_argv, dict(os.environ, LD_PRELOAD=os.environ["SANITIZER_LIBRARIES"]))
if os.environ.pop("LD_PRELOAD", None) is None:
    if os.path.exists(os.environ["SHARED_MARK"]):
        restart()
    load = ctypes.CDLL.__init__
    def init(self, name, *rest, **named):
        if name and os.path.isfile(name) and b"__asan_init" in open(name, "rb").read():
            restart()
        load(self, name, *rest, **named)
    ctypes.CDLL.__init__ = init
'''
REPORT = re.compile(r'ERROR: \w+Sanitizer.*|runtime error: .*')
UNDEFINED = f'halt_on_error=0:suppressions={check.CODE}/sanitize.supp'
BUILDS = re.compile(r'cargo|cc |\+\+ |build\.sh')
CALLS = re.compile(r'subprocess|ctypes|os\.system|popen')


@functools.cache
def modules():
    found = {}
    for top, folders, files in os.walk(check.CODE):
        folders[:] = [f for f in folders if f not in ('outside', 'target')]
        for name in files:
            if name.endswith('.py'):
                found.setdefault(name[:-3], []).append(os.path.join(top, name))
    return found


def only_python(row):
    """The command runs Python files that start no program and load no library."""
    if not re.match(r'(\w+=\S+ )*python3 [^|;&]*$', row['command']):
        return False
    folder = os.path.normpath(os.path.join(check.CODE, row['folder']))
    todo, seen = [os.path.join(folder, row['directory'], w) for w in re.findall(r'\S+\.py', row['command'])], set()
    while todo:
        path = todo.pop()
        if path in seen:
            continue
        if not os.path.exists(path):  # a path made by the shell, or into the Lean proofs, which the runs do not copy
            return False
        seen.add(path)
        text = open(path).read()
        if CALLS.search(text):
            return False
        for names in re.findall(r'^\s*(?:from|import) ([\w, ]+)', text, re.M):
            for name in re.findall(r'\w+', names):
                todo += [p for p in modules().get(name, ()) if p.startswith((folder + '/', check.CODE + '/shared/'))]
    return True


# GCC's library for undefined behavior writes to standard error only. This copies its reports into the log.
COPY = r'''#include <stdio.h>
__attribute__((weak)) void __ubsan_get_current_report_data(const char **, const char **, const char **, unsigned *, unsigned *, char **);
void __sanitizer_report_error_summary(const char *), __sanitizer_print_stack_trace(void);
void __ubsan_on_report(void) {
    const char *kind, *message, *file;
    char *address, text[999];
    unsigned line, column;
    __ubsan_get_current_report_data(&kind, &message, &file, &line, &column, &address);
    snprintf(text, sizeof text, "%s:%u:%u: runtime error: %s", file, line, column, message);
    __sanitizer_report_error_summary(text);
    __sanitizer_print_stack_trace();
}
'''
# Programs with a planted fault, each of which must be reported.
PLANTED_C = 'int *malloc(long); int main(int n, char **v) { int *p = malloc(8); return FAULT; }'
PLANTED_RUST = 'fn main() { let v = vec![1u8; 2]; let n = std::env::args().count(); println!("{}", unsafe { FAULT }) }'
LOAD = '''python3 -c 'import ctypes; ctypes.CDLL("./a.so").main(1, 0)' '''
CONTROLS = [
    *(
        f"{cc} -O2 -w -include string.h -DFAULT='{fault}' a.c && ./a.out"
        for cc in ('gcc', 'clang')
        for fault in ('p[n + 1]', 'n << 31 + n', '-n << n', '*(int *)((char *)p + n)', '!memcpy(p, v[n], n - 1)')
    ),
    *(f"cc -O2 -w -DFAULT='{fault}' -shared -fPIC a.c -o a.so && {LOAD}" for fault in ('p[n + 1]', 'n << 31 + n')),
    "sed 's/FAULT/*v.as_ptr().add(n + 1)/' a.rs > b.rs && rustc -O b.rs && ./b",
    "sed 's/FAULT/*v.get_unchecked(n + 1)/' a.rs > b.rs && rustc -O b.rs && ./b",
    "cargo new -q --vcs none c && sed 's/FAULT/*v.as_ptr().add(n + 1)/' a.rs > c/src/main.rs && cd c && cargo run -q --release",
]


def controls(work):
    """Returns the controls that pass unnoticed."""
    os.makedirs(work + '/controls', exist_ok=True)
    shutil.copy(check.CODE + '/rust-toolchain.toml', work + '/controls')
    open(work + '/controls/a.c', 'w').write(PLANTED_C)
    open(work + '/controls/a.rs', 'w').write(PLANTED_RUST)
    missed = []
    for number, command in enumerate(CONTROLS):
        log = f'{work}/controls/log{number}'
        subprocess.run(setting(log, log) + command, shell=True, cwd=work + '/controls', capture_output=True, check=False)
        if not any(REPORT.search(open(p).read()) for p in glob.glob(log + '.*')):
            missed.append(command)
    return missed


def setting(log, mark, flags=''):
    """The start of a command whose processes report into the files log.*"""
    address = f"{os.environ['ASAN_OPTIONS']}:detect_leaks=0:verify_asan_link_order=1:detect_stack_use_after_return=0:handle_abort=1:max_malloc_fill_size={1 << 28}:log_path={log}"
    undefined = f"{UNDEFINED}:{os.environ.get('UBSAN_OPTIONS', '')}:log_path={log}"
    return f'export ASAN_OPTIONS="{address}" UBSAN_OPTIONS="{undefined}" SHARED_MARK={mark} MORE_C="{flags}"; '


def prepare(work, fewer='-fno-sanitize=null,object-size,shift-base,alignment,nonnull-attribute'):
    """Puts the compilers into work/bin, and sets the environment of the runs. Fuzzing keeps the default."""
    os.makedirs(work + '/bin', exist_ok=True)
    for tool in ('cc', 'gcc', 'clang', 'c++', 'g++', 'clang++', 'rustc'):
        with open(f'{work}/bin/{tool}', 'w') as f:
            f.write((RUSTC if tool == 'rustc' else CC) % shutil.which(tool))
        os.chmod(f'{work}/bin/{tool}', 0o755)
    with open(work + '/bin/python3', 'w') as f:  # also for commands that set PYTHONPATH
        f.write(f'#!/bin/sh\nPYTHONPATH={work}/bin:$PYTHONPATH exec {shutil.which("python3")} "$@"\n')
    os.chmod(work + '/bin/python3', 0o755)
    open(work + '/bin/sitecustomize.py', 'w').write(SITE)
    open(work + '/bin/report.c', 'w').write(COPY)
    # The sanitizer refuses sizes that are no multiple of the alignment, which C17 allows.
    open(work + '/bin/memalign.h', 'w').write('#pragma redefine_extname aligned_alloc memalign\n')
    subprocess.check_call('gcc -fPIC -c report.c && gcc -shared report.o -o report.so', shell=True, cwd=work + '/bin')
    for other in glob.glob(os.path.dirname(check.NOTE) + '/[0-9]*'):
        if other != check.NOTE and not os.path.lexists(os.path.join(work, os.path.basename(other))):
            os.symlink(other, os.path.join(work, os.path.basename(other)))
    for name in ('LD_PRELOAD', 'RUSTC_WRAPPER', 'CARGO_BUILD_TARGET', 'CARGO_TARGET_DIR'):
        os.environ.pop(name, None)
    library = lambda n: subprocess.check_output(['gcc', f'-print-file-name={n}'], text=True).strip()
    home = os.environ.get('CARGO_HOME', os.path.expanduser('~/.cargo'))
    subprocess.run(['cargo', 'fetch', '-q', '--locked'], cwd=check.CODE + '/shared/blake3-proof', check=False)
    for name, value in dict(
        MATHLIB=check.NOTE + '/lean',
        ELAN_TOOLCHAIN=open(check.CODE + '/lean-toolchain').read().strip(),
        OPENBLAS_NUM_THREADS='1',
        OMP_WAIT_POLICY='passive',
        OPENSSL='openssl',
        BLAKE3=max(glob.glob(home + '/registry/src/*/blake3-1*/c'), default=''),
        OMP_STACKSIZE='256M',  # the sanitizer makes stack frames larger
        RUST_MIN_STACK=str(1 << 28),
    ).items():
        os.environ.setdefault(name, value)
    resource.setrlimit(resource.RLIMIT_STACK, (1 << 30, resource.getrlimit(resource.RLIMIT_STACK)[1]))
    os.environ.update(
        PATH=f"{work}/bin:{os.environ['PATH']}",
        PYTHONPATH=work + '/bin',
        FEWER=fewer,
        SANITIZER_LIBRARIES=f"{library('libasan.so')}:{work}/bin/report.so:{library('libubsan.so')}:{library('libstdc++.so')}",
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('folders', nargs='*')
    parser.add_argument('-j', type=int, default=int(os.environ.get('JOBS', os.cpu_count())))
    parser.add_argument('-s', type=int, default=300)
    parser.add_argument('--keep')
    parser.add_argument('--set')
    args = parser.parse_args()
    sets = dict(l.split()[::-1] for l in open(check.CODE + '/sanitize.txt'))
    named = [folder for folder in sets if sets[folder] == args.set]
    args.folders += named or [args.set] * bool(args.set)
    under = lambda name, folders: any((name + '/').startswith(w.rstrip('/') + '/') for w in folders)
    logs = os.path.dirname(re.search(r'log_path=([^:]+)', os.environ['ASAN_OPTIONS'])[1])
    with open(check.CODE + '/sanitize.tsv', newline='') as f:
        apart = list(csv.DictReader(f, delimiter='\t', quoting=csv.QUOTE_NONE))

    def listed(row, what):
        names = row['command'], f"{row['directory']}: {row['command']}"
        match = lambda a: fnmatch.fnmatch(row['folder'], a['folder']) and fnmatch.filter(names, a['command'])
        return [a['what'][len(what) :] for a in apart if a['what'].startswith(what) and match(a)]

    tables = {}
    for row in check.rows():
        if args.set and not named and under(row['folder'], sets):
            continue
        if not args.folders or under(row['folder'], args.folders):
            tables.setdefault(row['folder'], []).append(row)
    if not tables:
        sys.exit('no such folder or set')
    compiled = {name: sum(not only_python(r) for r in table) for name, table in tables.items()}
    for name, table in tables.items():
        out = set()
        for r in table:
            slow = r['kind'] != 'build' and r['seconds'] > args.s and not listed(r, 'take')
            if slow or r['kind'] == 'times' or listed(r, 'skip') or out & set(r['after']):
                out |= set(r['outputs'] or [r['command']])
        keep = [r for r in table if not out & set(r['outputs'] or [r['command']])]
        if out:  # a try row uses what the earlier rows have made, unless it builds for itself
            keep = [r for r in keep if r['kind'] != 'try' or listed(r, 'take') or BUILDS.search(r['command'])]
        slow_build = any(r['kind'] == 'build' and r['seconds'] > 5 * args.s for r in keep)
        if slow_build or all(r['kind'] == 'build' or only_python(r) for r in keep):
            keep = []
        needed = {o for r in keep for o in r['after']}
        keep = [r for r in keep if needed & set(r['outputs']) or not only_python(r)]
        tables[name] = [r for r in keep if not listed(r, 'saved')]

    work = os.path.abspath(args.keep or tempfile.mkdtemp())
    prepare(work, '')
    if missed := controls(work):
        sys.exit('not noticed: ' + '\n'.join(missed))
    print(f'ok controls: {len(CONTROLS)} planted faults reported')
    lock, counts, failed, current, run = threading.Lock(), {}, set(), threading.local(), check.run
    number = {id(r): i for i, r in enumerate(r for t in tables.values() for r in t)}

    def sanitized(row, folder, slots):
        log = f"{logs}/{row['folder'].replace('/', '+')}.{number[id(row)]}"
        start = setting(log, folder + '/.shared', ' '.join(listed(row, 'flags ')))
        result = run(dict(row, command=start + row['command'], seconds=5 * row['seconds']), folder, slots)
        texts = [open(p, errors='replace').read() for p in glob.glob(glob.escape(log) + '.*')]
        found = [m[0] for t in texts for m in [REPORT.search(t)] if m]
        row['processes'], row['report'] = len(texts), found and found[0][:120]
        current.row = row  # check.py reports in the thread that ran the row
        return result

    def report(name, what, verdict, seconds):
        row = current.row
        if row['report']:
            verdict = 'REPORT ' + row['report']
        elif verdict.startswith('DIFFERS') and listed(row, 'differs'):
            verdict = 'varies'
        with lock:
            key = verdict.split()[0].strip(',')
            counts[key] = counts.get(key, 0) + 1
            if key not in ('same', 'varies', 'runs'):
                failed.add(name)
            print(f"{name}\t{what}\t{seconds:.0f} s\t{row['processes']}\t{verdict}", flush=True)

    check.run = sanitized
    slots = threading.Semaphore(args.j)
    order = sorted((n for n in tables if tables[n]), key=lambda n: -sum(r['seconds'] for r in tables[n]))
    with ThreadPoolExecutor(args.j) as pool:
        list(pool.map(lambda n: check.check(n, tables[n], work, slots, args.keep, report), order))
    for name, table in sorted(tables.items()):
        taken = sum(not only_python(r) for r in table)
        seen = sum(r['processes'] > 0 for r in table)
        if compiled[name] and name not in failed:
            print(f'ok {name}: {taken} of {compiled[name]} rows, {seen} seen under the sanitizer')
    print('ok outputs: ' * (not failed) + ', '.join(f'{n} {k}' for k, n in sorted(counts.items())))
    if not args.keep:
        shutil.rmtree(work, ignore_errors=True)
    sys.exit(bool(failed))


if __name__ == '__main__':
    main()
