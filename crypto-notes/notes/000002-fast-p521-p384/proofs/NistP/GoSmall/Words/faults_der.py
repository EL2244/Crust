#!/usr/bin/env python3
"""faults_der.py PACKAGE (in the Lean package, after the build): der.go with one fault at a time; the proofs of DerRuns.lean have to fail on each, and to pass on the first text, which has none."""
import os, re, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
here = os.path.dirname(os.path.realpath(__file__))
faults = [('', ''), ('end != len(der) || ', ''), ('next == 0 || ', ''), ('last != end || ', ''), ('next-r > size', 'next-r >= size'), (' || last-s > size', ''), ('der[r:next]', 'der[r:last]'),
          ('from == to || ', ''), ('der[from] > 127 || to', 'der[from] > 128 || to'), ('der[from+1] < 128', 'der[from+1] < 127'), ('to-from > 1 && ', ''), ('-at < 2', '-at < 1'), (' || der[at] != tag', ''),
          ('from < len(der) && ', ''), (' && der[from] > 127 {', ' {'), ('} else if n > 127', '} else if n > 128'), ('n > len(der)-from', 'n > len(der)'), ('content(0x30', 'content(0x31'),
          ('if n > 127 {\n\t\tder[1]', 'if n > 128 {\n\t\tder[1]'), ('4+shortest', '3+shortest'), ('at, r), s)', 'at, s), r)'), ('min(n, len(x))', 'min(n-1, len(x))'), ('i == len(x) || ', ''), ('x[i] > 127', 'x[i] > 128')]
runs = open(here + '/DerRuns.lean').read()
def one(f):
    with tempfile.TemporaryDirectory(dir='.lake') as t:
        t = os.path.abspath(t)
        shutil.copytree(sys.argv[1], t + '/p', ignore=shutil.ignore_patterns('*_test.go', 'testdata'))
        s = open(t + '/p/der.go').read(); assert f[0] in s, f
        open(t + '/p/der.go', 'w').write(s.replace(*f, 1)); open(t + '/w', 'w').write('readDER\nwriteDER\n')
        d = subprocess.run(['go', 'run', 'dump/main.go', t + '/p', 'amd64', 'lean', 'go.txt', t + '/w'], cwd=here, capture_output=True, text=True, check=True).stdout
        n = len(re.findall('^def «', d, re.M))
        open(t + '/try.lean', 'w').write('import NistP.GoSmall.Check.IncludeWords\nimport NistP.GoSmall.Words.DerModel\nimport NistP.Edge.Tactic\nset_option maxHeartbeats 400000\n' + re.sub('^import .*\n', '', d, flags=re.M) +
            f'namespace NistP.GoSmall.Words.Der\nprogram_value lit := Amd64.package.program [] ((List.range {n}).map (⟨·, none, []⟩))\nend NistP.GoSmall.Words.Der\n' + re.sub('^import .*\n', '', runs, flags=re.M))
        r = subprocess.run(['lake', 'lean', t + '/try.lean'], capture_output=True, text=True)
        print('refused ' if r.returncode else 'accepted', repr(f[0]), repr(f[1]), flush=True)
        return bool(r.returncode) == bool(f[0])
sys.exit(not all(list(ThreadPoolExecutor(os.cpu_count() // 4 or 1).map(one, faults))))
