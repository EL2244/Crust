#!/usr/bin/env python3
"""quoted.py [write]: the sizes that the pages quote, against counts.out, the text files, claims.txt and the sources.
It names each place whose figure differs and ends with exit code 1. With write it puts the figures into the pages."""
import glob, os, re, sys
os.chdir(os.path.dirname(os.path.realpath(__file__)) + '/..')
read = lambda p: open(p, encoding='utf8', newline='').read()
lines = lambda *files: sum(read(f).count('\n') for f in files)
F = {}

# ---- lines under the statements: a row of counts.out gives lines by the first part of a module's name
rows = {t: {g: int(n) for g, n in re.findall(r'(\w+) (\d+)', l.split(';', 1)[1])} for t, l in re.findall(r'(?m)^# (.*)\n.*\nlines: (.*)$', read('statements/counts.out'))}
PARTS = dict(call='Processor', lang='Lang', game='Calls Moulin MoulinBinary Oracle', rest='Fips Kem Model',
             n07='Machine OnLists Keccak', n10='Base', n14='Standards Forms', n15='Isa')
def parts(row):
    unknown = set(row) - set(' '.join(PARTS.values()).split())
    if unknown: sys.exit('no part for ' + ', '.join(sorted(unknown)))
    p = {k: sum(row.get(g, 0) for g in v.split()) for k, v in PARTS.items()}
    return dict(p, own=p['call'] + p['lang'] + p['game'] + p['rest'])
main = rows['forgery on binaries, ML-DSA-65']
F.update(parts(main), own87=parts(rows['forgery on binaries, ML-DSA-87'])['own'], program=parts(rows['forgery on the program, ML-DSA-65'])['own'])
F['step'] = F['call'] + main.get('Machine', 0)
verifier = parts(rows['the verifier of the games, ML-DSA-65'])
F['verifier'] = verifier['own'] + verifier['n07'] + verifier['n10']
for k, t in dict(calls='single calls, beyond the first', function='function, beyond these', solvers='the solvers, beyond the first',
                 tests='the tests of the calling program, beyond the first', transformers='leakage transformers, beyond the first and single calls').items(): F[k] = sum(rows[t].values())
decoded = r'(?m)^-- Isa\.(?:A64\.(?:Decode|Forms\.\w+|Sem)|X86\.(?:Decode[\w.]*|Scalar|Vector)): (\d+) lines'  # decoders and meanings of instructions
F['sail'] = sum(map(int, re.findall(decoded, read('statements/quorum-65-secure.txt')))); F['unsailed'] = F['n15'] - F['sail']
closed = set(re.findall(r'(?m)^opaque, .*: (.*)$', read('statements/counts.out')))

# ---- theorems and modules of each folder, as build.py finds them
names = set()
for part in re.findall(r'(?ms)^part (?!bridge).*?(?=^part |\Z)', read('claims.txt')):
    name = part.split()[1]; said = [l.split() for l in part.replace('%', name).split('\n')]; key = re.sub(r'\W|models', '', name)
    listed = [w for w in said if w[:1] in (['claim'], ['witness'])]
    F['t_' + key] = sum(len(w) - 2 for w in listed); names.update(n for w in listed for n in w[2:])
    todo = [w[1] for w in listed] + [p.split('/lean/')[1].replace('/', '.') for w in said if w[:1] == ['modules'] for p in w[1:]]
    todo += [m for o in glob.glob(name + '/orders.txt') for m in re.findall(r'(?m)^compile (\S+)', read(o))]
    seen = set()
    while todo:
        m = todo.pop()
        if m in seen or m.split('.')[0] in ('Init', 'Std', 'Lean'): continue
        seen.add(m)
        f = next((f for f in (d + '/' + m.replace('.', '/') + '.lean' for d in said[0][3:]) if os.path.exists(f)), None) or sys.exit('no module ' + m)
        todo += re.findall(r'(?m)^(?:public |meta |private )*import (?:all )?([\w.]+)', read(f))
    F['m_' + key] = len(seen); F['s_' + key] = sum(m.startswith(('Sponge', 'StepsSponge')) for m in seen)
F['theorems'] = sum(n for k, n in F.items() if k[:2] == 't_'); F['names'] = round(len(names), -2)
F['million'] = '%.2f' % (lines(*(f for f in glob.glob('**/*.lean', recursive=True) if re.match('quorum|chained|models|shared', f))) / 1e6)

# ---- files that the pages name
caller = lambda folder, files: lines(*(folder + '/moulin/caller/' + f for f in files.split()))
F['caller'] = caller('quorum-65', 'moulin.c system.c system.h glue.c checks.c sheet.h'); F['chained'] = caller('chained-65', 'moulin.c system.c system.h glue.c checks.c sheet.h')
F['coordinator'] = lines(*glob.glob('quorum-65/moulin/caller/*.[ch]')) - F['caller']
one = lambda m: next(f for d in ('quorum-65', 'shared/quorum', 'shared/all') for f in glob.glob(d + '/lean/' + m + '.lean'))
for g in 'all', 'quorum', 'chained': F['shared_' + g] = len(glob.glob(f'shared/{g}/lean/**/*.lean', recursive=True))
F['gamefile'] = lines(one('Moulin/Game'))
F['adaptive'] = lines(*map(one, ['Adaptive/Corruption', 'Adaptive/Stmt', 'Model/AK/KemA', 'Adaptive/Cca']))
F['twofiles'] = lines(one('Processor/Call'), glob.glob('../../*07-verified-ml-dsa/lean/shared/Machine/Step.lean')[0])

PLACES = '''
../proofs/machine-code.md
  the call ({call} lines), the language ({lang}, of which
  game and bound ({game}), the steps of ML-KEM, the hard problems and the algebra under them ({rest}) | [{own} lines](
  under them {n14} of note
  , {n10} of note 0*10, {n07} of note 0*7 and {n15} of note 0*15 (section 9)
  | [{calls}](../machine/statements/quorum-65-calls.txt); {function} lines, without
  counted; [{tests}](../machine/statements/quorum-65-caller.txt)
  | {solvers}; {transformers} lines; not counted
  on a quorum, {caller} lines of C
  and the return, {step} lines with the step
  forgery lie {n15} lines of note
  instructions are {sail} of them
  the other {unsailed} lines
  it is [{verifier} lines](
../proofs/moulin-quorum.md
  Game.lean), {gamefile} lines)
../proofs/moulin-quorum-adaptive.md
  four files of {adaptive} lines
../ideas/methods/machine-code.md
  a call, {twofiles} lines together
  grows from {program} lines of this note for the program to [{own} for the binaries](
  among them {n15} lines of note
  add {solvers} and {transformers} lines
  runs [{caller} lines of C](
README.md
  comprises {million} million lines
  list {theorems} theorems under approximately {names} names
  sit [{own} lines of definitions](
  under them {n14} of note 0*14, {n10} of note 0*10, {n07} of note 0*7 and {n15} of note 0*15.
  sponge/README.md) | {m_quorum65} | {t_quorum65} |
  the same at ML-DSA-87 | {m_quorum87} | {t_quorum87} |
  static bounds | {m_chained65} | {t_chained65} |
  no theorem on shares | {m_chained44} | {t_chained44} |
  after a failure | {m_findings} | {t_findings} |
  after a resharing | {m_erasure} | {t_erasure} |
shared/README.md
  all four | {shared_all} |
  quorum-65, quorum-87 | {shared_quorum} |
  chained-65, chained-44 | {shared_chained} |
quorum-65/README.md
  out of the {t_quorum65} listed theorems
  prints out the {own} lines
  compiles the {m_quorum65} modules
  calling program, {caller} lines across
  for the coordinator, {coordinator} lines
quorum-65/THEOREMS.md
  The {t_quorum65} listed theorems
quorum-65/sponge/README.md
  modules, {s_quorum65} for ML-DSA-65 and {s_quorum87} for ML-DSA-87, are
quorum-87/README.md
  The {t_quorum87} listed theorems
  has {own87} lines
  compiling {m_quorum87} modules
chained-65/README.md
  among the {t_chained65} listed theorems
  builds {m_chained65} modules
  calling program has {chained} lines (
chained-65/THEOREMS.md
  : {t_chained65} in chained-65 and {t_chained44} in chained-44
  sheet.h) has {chained} lines
chained-44/README.md
  among the {t_chained44} listed
  # {m_chained44} modules
'''
bad = [] if closed == {'none'} else ['counts.out names closed definitions, which Table 3 of ../proofs/machine-code.md denies']
for page, places in re.findall(r'(?m)^(\S+)\n((?:  .*\n)+)', PLACES):
    text = read(page)
    for place in (p[2:] for p in places.splitlines()):
        words, keys = re.split(r'\{\w+\}', place), re.findall(r'\{(\w+)\}', place)
        found = list(re.finditer(r'(\S+?)'.join(re.escape(w).replace(r'0\*', '0*') for w in words), text))
        if len(found) != 1: bad.append(f'{page}: {len(found)} places for "{place}"'); continue
        for i, k in reversed(list(enumerate(keys, 1))):
            v = F[k] if isinstance(F[k], str) else f'{F[k]:,}'
            if found[0][i] == v: continue
            if sys.argv[1:] == ['write']: text = text[:found[0].start(i)] + v + text[found[0].end(i):]
            else: bad.append(f'{page}: {found[0][i]} for {v} in "{place}"')
    if text != read(page): open(page, 'w', encoding='utf8', newline='').write(text)
sys.exit('\n'.join(bad) or 0)
