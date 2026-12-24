#!/usr/bin/env python3
"""Joins the output of several cores into one table on standard output.

  join.py forms 'CORE=FILE' ..       forms.tsv from the output of forms.py
  join.py mxcsr 'CORE=FILE' ..       forms-mxcsr.tsv from the output of DEFAULT_MXCSR=1 forms.py: multiplications and forms that differ
  join.py rows FILE ..               dmp.tsv from the output of dmp/run.sh
"""
import re
import sys

read = lambda name: [l.rstrip('\n').split('\t') for l in open(name)]
show = lambda *row: print(*row, sep='\t')
what, args = (sys.argv + [''])[1], [a.split('=') for a in sys.argv[2:]]
if what == 'rows':
    show(*read(args[0][-1])[0])
    for *names, name in args:
        for row in read(name)[1:]:
            show(*names, *row)
elif what in ('forms', 'mxcsr'):
    cores = {core: {r[0]: r for r in read(name)[1:]} for core, name in args}
    show('form' + ', under the default MXCSR' * (what == 'mxcsr') + ': largest difference of a class, cycles a burst of 16', *cores)
    for form in sorted({f for c in cores.values() for f in c}):
        if what == 'forms' or re.match('vpmul|vpmadd|vpdp', form) or any(c[form][5] == 'differs' for c in cores.values() if form in c):
            show(form, *(f'{c[form][2]} ± {c[form][3]}' if form in c else '' for c in cores.values()))
else:
    sys.exit(__doc__)
