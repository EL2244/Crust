#!/usr/bin/env python3
"""hunt.py binary|c build|calls|vectors|oracles|clean|odd: the tests that a mutant of the generated code has to fail (mutants.toml), for the set named by SET.
calls and oracles compare all events with those of ../ref, which are kept in ~/.cache/crypto-notes; odd repeats both with ODD (lib.c); vectors and clean run vectors.py and clean.sh.
The C runs under the sanitizers for addresses and undefined behaviour. A call that does not end counts as a failure."""
from rig import *
import pickle, resource
form, step = sys.argv[1:]; out = f'{HERE}/build/{SET}/{form}'
if form == 'c' and step not in ('build', 'clean') and 'LD_PRELOAD' not in os.environ:
    asan = sp.check_output(['gcc', '-print-file-name=libasan.so'], text=True).strip()
    os.execve(sys.executable, [sys.executable, *sys.argv], dict(os.environ, LD_PRELOAD=asan, ASAN_OPTIONS='detect_leaks=0', PYTHONMALLOC='malloc'))
key = hashlib.sha256(b''.join(open(f, 'rb').read() for f in [f'{HERE}/{x}.py' for x in ('impl', 'corpus', 'malformed', 'oracles', '../ref/mldsa')])).hexdigest()[:16]
kept = os.path.expanduser(f'~/.cache/crypto-notes/000007-{SET}-{step}-{key}'); os.makedirs(os.path.dirname(kept), exist_ok=True)
def answers(make, seconds):
    if not os.path.exists(kept): pickle.dump(make(), open(f'{kept}.{os.getpid()}', 'wb')); os.replace(f'{kept}.{os.getpid()}', kept)
    used = resource.getrusage(resource.RUSAGE_SELF); resource.setrlimit(resource.RLIMIT_CPU, (int(used.ru_utime + used.ru_stime) + seconds,) * 2)      # ends a loop that does not
    return pickle.load(open(kept, 'rb'))
if step == 'build': {'binary': rigged_binary, 'c': lambda d: rigged_c(d, '-O1', '-fsanitize=address,undefined', '-fno-sanitize-recover=all')}[form](out)
if step == 'build' and form == 'c':      # to tell whether a change alters the code that is shipped
    for n, f in enumerate(['-O2 -fstack-clash-protection', '-O2 -U__GNUC__']): run('gcc', '-w', '-ffreestanding', *f.split(), '-c', CODE + '/c/mldsa.c', '-o', f'{out}/{n}.o')
if step == 'odd':
    for k in 'calls', 'oracles': sp.run([sys.executable, sys.argv[0], form, k], check=True, env=dict(os.environ, ODD='1'))
if step == 'clean': run('bash', HERE + '/clean.sh', out, str(SET), form, 'listing.s')
if step == 'vectors': resource.setrlimit(resource.RLIMIT_CPU, (20, 20)); os.environ['ONLY'] = out + '/lib.so'; run(sys.executable, HERE + '/vectors.py', out)
if step == 'calls':
    from corpus import calls
    corpus = answers(lambda: [(c, Py().call(*c)) for c in calls(Py(), 12, 'hunt')], 5); I = Lib(out + '/lib.so'); sys.exit(any(I.call(*c) != a for c, a in corpus))
if step == 'oracles':
    from oracles import *
    Kept.kept[:] = answers(lambda: [*wrong(Py())] and Kept.kept, 30); sys.exit(any(wrong(Lib(out + '/lib.so', xof))))
