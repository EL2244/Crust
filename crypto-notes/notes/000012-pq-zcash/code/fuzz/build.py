#!/usr/bin/env python3
"""Builds the fuzz targets of the .toml files into $OUT, and their first inputs into $SEEDS.

    python3 ../../tools/check/dynamic.py fuzz NAME code -C code -- python3 fuzz/build.py [LIST | TARGET ...]

A target names a function that reads bytes from outside. In a copy of the code, the function gets a loop that repeats
its call on libFuzzer's inputs. The loop starts once one of the note's programs has made the call, so keys, circuits and
ledger state are those of that program.
"""

import os, shlex, shutil, subprocess, sys, time, tomllib
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(HERE))
import check, sanitize

C = 'if (fuzz_start("{name}", {bytes}, {length}, {fixed})) {{ unsigned char *data; __SIZE_TYPE__ size; while (fuzz_next(&data, &size)) {{ {call}; }} }}'
RUST = (
    '{{ unsafe extern "C" {{ fn fuzz_start(t: *const u8, p: *const u8, n: usize, f: i32) -> i32; '
    'fn fuzz_next(p: *mut *const u8, n: *mut usize) -> i32; }} let honest: &[u8] = &({bytes})[..]; '
    'if unsafe {{ fuzz_start("{name}\\0".as_ptr(), honest.as_ptr(), honest.len(), {fixed}) }} != 0 {{ '
    'std::panic::set_hook(Box::new(|e| {{ eprintln!("{{e}}"); std::process::abort() }})); let (mut fuzz_p, mut fuzz_n) = (honest.as_ptr(), 0); '
    'while unsafe {{ fuzz_next(&mut fuzz_p, &mut fuzz_n) }} != 0 {{ let data: &[u8] = unsafe {{ std::slice::from_raw_parts(fuzz_p, fuzz_n) }}; '
    'let _ = {call}; }} }} }}'
)
WORDS = (
    '%s.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<u8>>()',
    '{ let data: Vec<u64> = data.chunks_exact(8).map(|w| u64::from_le_bytes(w.try_into().unwrap())).collect(); let data = &data[..]; %s }',
)
# The script that stands for a target: runs the program until libFuzzer has finished in it, or the inputs are stored.
SCRIPT = '''#!/bin/bash
{environment}
FUZZ_WORK=$(mktemp -d) || exit
export FUZZ_TARGET={name} FUZZ_CALL={call} FUZZ_CORPUS="$1" FUZZ_ARGUMENTS="$*" FUZZ_WORK
ulimit -s 1048576
cd {folder} || exit
setsid bash -c {run} > "$FUZZ_WORK/output" 2>&1 < /dev/null &
cd "$FUZZ_WORK" || exit
while kill -0 $! && [ ! -e done ] && ! grep -qs peak_rss_mb log &&
  [ -z "$(find . -name reached -mmin +1)" ]; do sleep 1; done 2> /dev/null
{{ kill -9 -- -$!; wait; }} 2> /dev/null
[ -e reached ] || {{ cat log || grep -A 12 -E 'ERROR|runtime error' output || tail output; }} >&2
[ -e reached ] || {{ grep -q '^Done [0-9]* runs' log && grep -q 'with __asan_init' log &&
  ! grep -q 'runtime error' log && ! grep -A 12 'ERROR: .*Sanitizer' output >&2; }}
status=$?
rm -rf "$FUZZ_WORK"
exit $status
'''


def patch(top, name, t):
    path = os.path.join(top, t['file'])
    text = open(path).read()
    if text.count(t['function']) != 1:
        sys.exit(f"{name}: {t['file']} must hold the text of 'function' once")
    at = text.index('{', text.index(t['function']) + len(t['function'])) + 1
    form = RUST if path.endswith('.rs') else C
    if 'words' in t:  # the function reads 64-bit words
        t = dict(t, bytes=WORDS[0] % t['words'], call=WORDS[1] % t['call'])
    loop = form.format(
        name=name, bytes=t['bytes'], length=t.get('length'), fixed=int(t.get('fixed', 0)), call=t['call']
    )
    open(path, 'w').write(text[:at] + loop + text[at:])


def main():
    lists = {f[:-5]: tomllib.load(open(f'{HERE}/{f}', 'rb')) for f in os.listdir(HERE) if f.endswith('.toml')}
    wanted = {n for word in sys.argv[1:] for n in lists.get(word, [word])}
    targets = {n: t for table in lists.values() for n, t in table.items()}
    if unknown := wanted - set(targets):
        sys.exit('no such list or target: ' + ' '.join(sorted(unknown)))
    targets = {n: t for n, t in targets.items() if n in wanted or t.get('control') and n in lists['c'] or not wanted}
    out, seeds = os.environ['OUT'], os.environ['SEEDS']
    work = out + '/tree'
    top = work + '/note/code'
    shutil.copytree(
        check.CODE, top, ignore=shutil.ignore_patterns('outside', 'target', '__pycache__'), dirs_exist_ok=True
    )
    for entry in os.listdir(check.NOTE):
        if not os.path.lexists(f'{work}/note/{entry}'):
            os.symlink(f'{check.NOTE}/{entry}', f'{work}/note/{entry}')
    for name, t in targets.items():
        patch(top, name, t)

    library = subprocess.check_output(['clang', '-print-runtime-dir'], text=True).strip()
    subprocess.check_call(['clang', '-O2', '-g', '-fPIC', '-c', HERE + '/hook.c', '-o', work + '/hook.o'])
    link = [work + '/hook.o', library + '/libclang_rt.fuzzer_no_main-x86_64.a', '-lstdc++', '-lm', '-lpthread']
    link += ['-Wl,--wrap=__sanitizer_cov_trace_pc', '-Wl,-Bsymbolic']
    flags = os.environ['FUZZ_CC'].split(None, 2)[2].replace('fuzzer,', '')
    before = dict(os.environ)
    sanitize.prepare(work)
    os.environ.update(
        SANITIZE=f'{flags} -fsanitize-coverage=trace-pc,trace-cmp -include {HERE}/hook.h',
        LINK=' '.join(link),
        MORE_RUST='--cap-lints=allow -Cpasses=sancov-module -Cllvm-args=-sanitizer-coverage-level=4 '
        + ''.join(
            f'-Cllvm-args=-sanitizer-coverage-{w} ' for w in ('inline-8bit-counters', 'pc-table', 'trace-compares')
        )
        + ' '.join('-Clink-arg=' + w for w in link),
        CARGO_PROFILE_RELEASE_LTO='false',  # link-time optimization drops the coverage tables
        CARGO_PROFILE_RELEASE_CODEGEN_UNITS='16',
        UBSAN_OPTIONS=sanitize.UNDEFINED + ':halt_on_error=0:print_stacktrace=1',  # the script looks for reports
        SHARED_MARK=work + '/shared',
        ASAN_OPTIONS='detect_leaks=0:detect_stack_use_after_return=0:',
    )
    changed = {k: v for k, v in os.environ.items() if before.get(k) != v}
    environment = '\n'.join(f'export {k}={shlex.quote(v)}' for k, v in changed.items())
    environment += '\nunset ' + ' '.join(['FUZZ', *(set(before) - set(os.environ))])

    def build(step):
        start, done = time.time(), subprocess.run(
            step[1], shell=True, executable='bash', cwd=f'{top}/{step[0]}', capture_output=True, text=True
        )
        print(
            f'build {step[0]}: {step[1]}: {time.time() - start:.0f} s',
            done.returncode and done.stderr[-2000:] or '',
            flush=True,
        )
        return done.returncode == 0

    def folder(steps):
        return all(map(build, steps))

    def seed(name):
        t, script, start = targets[name], f'{out}/{name}', time.time()
        with open(script, 'w') as f:
            f.write(
                SCRIPT.format(
                    environment=environment,
                    name=name,
                    call=t.get('from', 1),
                    folder=shlex.quote(f"{top}/{t['folder']}"),
                    run=shlex.quote(t['run']),
                )
            )
        os.chmod(script, 0o755)
        os.makedirs(f'{seeds}/{name}', exist_ok=True)
        done = subprocess.run(
            ['bash', script], env=dict(os.environ, FUZZ_SEEDS=f'{seeds}/{name}'), capture_output=True, text=True
        )
        for entry in os.scandir(f'{seeds}/{name}'):  # long inputs slow the search down
            if entry.stat().st_size > t.get('most', 1 << 30):
                os.remove(entry)
        print(
            f"inputs {name}: {len(os.listdir(f'{seeds}/{name}'))}, {time.time() - start:.0f} s",
            done.stderr[-2000:],
            flush=True,
        )
        if done.returncode == 0 and t.get('control'):
            found = subprocess.run(
                ['bash', script, f'{seeds}/{name}', '-max_total_time=60', f'-artifact_prefix={work}/'],
                capture_output=True,
            )
            found = found.returncode != 0 and t['control'].encode() in found.stderr
            print(f"control {name}: {'found' if found else 'MISSED'}")
            os.remove(script), shutil.rmtree(f'{seeds}/{name}')
            return found
        return done.returncode == 0 and len(os.listdir(f'{seeds}/{name}')) > 0

    steps = {}
    for t in targets.values():
        steps.setdefault(t.get('with', t['folder']), {})[t['folder'], t['build']] = 1
    with ThreadPoolExecutor(int(os.environ.get('JOBS', os.cpu_count()))) as pool:
        passed = all(list(pool.map(folder, steps.values()))) & all(list(pool.map(seed, targets)))
    sys.exit(not passed)


if __name__ == '__main__':
    main()
