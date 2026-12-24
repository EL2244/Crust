#!/usr/bin/env python3
"""Runs the crate's tests under coverage. Fails if a region never runs, or a condition is never true or never false,
unless tools/cover-rust.txt lists it for this machine; and if a gap listed there without * has closed.
Needs rustup's llvm-tools, and a core with IFMA or SVE2. Conditions are counted by an unstable option."""
import glob, json, os, platform, re, shutil, subprocess, sys

run = lambda *a, **k: subprocess.run(a, check=True, stdout=subprocess.PIPE, text=True, **k).stdout
out = os.path.abspath('build/cover-rust')
shutil.rmtree(out + '/raw', ignore_errors=True)
tools = glob.glob(run('rustc', '--print', 'sysroot').strip() + '/lib/rustlib/*/bin/llvm-cov')[0][:-3]
env = dict(os.environ, RUSTC_BOOTSTRAP='1', RUSTFLAGS='-Cinstrument-coverage -Zcoverage-options=condition', LLVM_PROFILE_FILE=out + '/raw/%p.profraw')
test = ['cargo', 'test', '-q', '--release', '--target-dir', out, '--lib', '--test', 'vectors', '--test', 'public']
objects = re.findall(r'"executable":"([^"]+)"', run(*test, '--no-run', '--message-format=json', env=env))
run(*test, '--', '--test-threads=1', '--skip', 'steps', env=env)  # threads would fight over the counters
run(tools + 'profdata', 'merge', '-o', out + '/all', *glob.glob(out + '/raw/*'))
# One program at a time: of a function that several have, llvm-cov would keep the first, which may be an unused copy.
functions = [f for o in objects for f in json.loads(run(tools + 'cov', 'export', '-instr-profile', out + '/all', o))['data'][0]['functions']]

listed = [l.rstrip('\n').split(' ', 1) for l in open('tools/cover-rust.txt') if l.strip() and l[0] != '#']
allowed = {text for where, text in listed if where in ('all', platform.machine())}
whole = [text[:-2] for text in allowed if text.endswith(' *')]

# The methods of Curve count apart for each curve; the instances of other generic functions count together.
counts, ran = {}, {}
for f in functions:
    name = os.path.relpath(f['filenames'][0])
    if name.startswith('rust/src/') and not re.search('tests|checks|compares|steps', name) and not any(w in name + f['name'] for w in whole):
        curve = ''.join(set(re.findall(r'5CurveKj(30|42)_', f['name'])))
        first = (name, curve, *f['regions'][0][:2])
        ran[first] = ran.get(first, 0) + f['count']
        for r in f['regions']:
            if r[5] == 0 and r[7] == 0:
                counts.setdefault((first, 'never run', *r[:2]), []).append(r[4])
        for b in f['branches']:
            if b[6] == 0:
                counts.setdefault((first, 'never true', *b[:2]), []).append(b[4])
                counts.setdefault((first, 'never false', *b[:2]), []).append(b[5])
gaps = set()
for (first, kind, line, column), n in counts.items():
    if not ran[first] and not first[1] and ran.get((first[0], '30', *first[2:])):
        continue  # the generic text itself
    if not ran[first]:
        kind, line, column = 'never called', first[2], 1
    if sum(n) == 0:
        text = open(first[0], 'rb').read().split(b'\n')[line - 1]
        gaps.add('%s %s: %s' % (first[0][9:], kind, (text[column - 1:] if kind != 'never run' else text).decode().strip()))
new, closed = gaps - allowed, {a for a in allowed - gaps if a[-1] != '*'}
for g in sorted(new): print('not covered:', g)
for g in sorted(closed): print('covered now:', g)
sys.exit(bool(new or closed))
