#!/usr/bin/env python3
"""changed.py FILE.lean [ARG ..]    runs the main of a file as native code, with the modules that tools/lean/mutate.py has changed

The C code of these modules lies under MUTANT_ROOT. The other objects are those of build.py --exe FILE.lean, which comes first.
The exit code is 1 if the program prints its results and fails, and 137, which is no verdict, if it stops in another way."""
import glob, os, subprocess, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import build

def link(file):
    root = os.environ['MUTANT_ROOT']
    changed = lambda m: os.path.exists(f'{root}/{m}.c') and f'{root}/{m}.c'
    files = [changed(g[2]) or f'{build.OBJ}/{key}.o' for key, g in build.plan([file])[0].items()]
    libraries = [f for x in build.STATIC for f in glob.glob('.lake/packages/%s/.lake/build/lib/lib*%s.a' % tuple(x[:-7].split('/')))]
    if subprocess.run(['leanc', '-O1', '-w', '-rdynamic', '-o', root + '/main', *files, *libraries]).returncode:
        sys.exit(137)
    return root + '/main'

if __name__ == '__main__':
    run = ['sh', '-c', 'ulimit -s 1000000; exec "$@" 2> /dev/null', '-', link(sys.argv[1]), *sys.argv[2:]]
    said = subprocess.run(run, stdout=subprocess.PIPE, text=True)
    sys.exit(said.returncode and (1 if said.returncode == 1 and said.stdout else 137))
