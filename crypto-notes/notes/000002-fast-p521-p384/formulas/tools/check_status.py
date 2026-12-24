#!/usr/bin/env python3
"""check_status.py: the status lines against the tables of README.md that pair code with formulas, the code and the proofs (../FORMAT.md, "Status")."""
import glob, os, re, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SMALL, GO, PROOFS = ROOT + '/../code/small', ROOT + '/../go', ROOT + '/../proofs/NistP/'
read = lambda p: open(p, errors='ignore').read()
texts = lambda *ps: '\n'.join(read(p) for x in ps for p in glob.glob(x, recursive=True))
files = {os.path.basename(p)[:-8]: p for p in glob.glob(ROOT + '/catalogue/*/*.formula')}
ids = lambda t: set(re.findall(r'[a-z][a-z0-9]*(?:-[a-z0-9]+)+', t))
GO_NAME = r'(?m)^(?:func|var|const) (?:\([^)]*\) )?(\w+)'

cited = ids(texts(SMALL + '/c/*.[ch]', SMALL + '/gen/*.go', SMALL + '/rust/src/*.rs', GO + '/**/*.go'))
functions = {'small': set(re.findall(r'(?m)^\w[^;(=]*?\b(?:fastp_)?(\w+)\(', texts(SMALL + '/c/*.[ch]')) + re.findall(GO_NAME, texts(SMALL + '/gen/*.go'))),
             'go': set(re.findall(GO_NAME, texts(GO + '/**/*.go')))}
chains = {m[1]: ids(part) & set(files) for part in read(SMALL + '/gen/chains/chains.txt').split('\n\n') if (m := re.search(r'(?m)^chain (\w+)', part))}
heads = (open(p, errors='ignore').read(20000) for d in ('Small', 'SmallBase', 'GoSmall', 'Routines') for p in glob.glob(PROOFS + d + '/**/*.lean', recursive=True))
imported = {m for t in heads for m in re.findall(r'(?m)^import NistP\.Formulas\.\w+\.(\w+)', t)}

section = read(ROOT + '/README.md').split('## Formulas in the C, Rust and Go implementations')[1].split('\n## ')[0]
errs, listed, rows = [], {fid: {'small', 'go'} for fid in re.findall(r'(?m)^Verification .*?([\w-]+)\.formula\)', section)}, {}
for row in (r.split('|')[1:-1] for r in section.split('\n') if r.startswith('|') and '.formula)' in r):
    here, names = set(re.findall(r'([\w-]+)\.formula\)', row[-1])), [re.findall(r'`(\w+)`', cell) for cell in row[:2]]
    for fid in here:
        listed.setdefault(fid, set()).update([p for p, n in zip(('small', 'go'), names) if n] or ['small'])
    errs += ['README.md: %s is no function of %s' % (n, p) for p, ns in zip(('small', 'go'), names) if len(row) == 3 for n in ns if n not in functions[p]]
    for place in [row[0].strip()] if len(row) == 2 else re.findall(r'\[(\w+\.go)\]', row[1]) * (not any(names)):      # a method, or the files of a routine
        rows.setdefault(place, set()).update(here)
errs += ['README.md: no file %s' % p for p in rows if p.endswith('.go') and not os.path.exists(SMALL + '/gen/' + p)]
errs += ['README.md: %s has no row, or no chain' % m for m in set(chains) ^ {p for p in rows if p.isupper()}]
errs += ['README.md: the row of %s lacks %s' % (m, f) for m in chains for f in chains[m] - rows.get(m, set())]
errs += ['README.md: %s is no formula' % f for f in set(listed) - set(files)]

for fid, p in sorted(files.items()):
    status = re.search(r'(?m)^status\s+(.*)', read(p))[1]
    m, remark = re.match(r'in the code: ([^;]*)', status), status.partition(';')[2]
    said, named = set(m[1].split(', ')) if m else set(), {w for w in ids(remark) if re.search(r'\d', w) or w.count('-') > 1}
    forms = {fid} | ids(remark)
    places = re.findall(r'[A-Z_]{3,}', ' '.join(re.findall(r'methods? ([A-Z_, and]+)', remark))) + re.findall(r'(?<![\w/])\w+\.go\b', remark)
    e = ['%s is no formula' % w for w in named - set(files) if not w.startswith('x-')]
    e += ['README.md gives it ' + c for c in listed.get(fid, set()) - said]
    e += ['README.md does not give it %s, nor a formula in its remark' % c for c in said if not any(c in listed.get(w, ()) for w in forms)]
    e += ['it is not in the row of ' + w for w in places if not forms & rows.get(w, set())]
    e += ['its remark lacks the method ' + w for w in chains if fid in rows.get(w, ()) and not re.search(r'\b%s\b' % w, remark)]
    used = fid in cited or ''.join(w[:1].upper() + w[1:] for w in fid.split('-')) in imported
    if used and not any(w in listed for w in forms) and 'a rule' not in remark:
        e.append('the code names it, or the proofs about the code import it')
    errs += ['%s: %s' % (fid, x) for x in sorted(e)]
print('\n'.join(errs + ['%d differences in %d status lines' % (len(errs), len(files))]))
sys.exit(bool(errs))
