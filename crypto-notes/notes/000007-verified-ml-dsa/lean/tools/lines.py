#!/usr/bin/env python3
"""lines.py [SET [GROUP]]   in lean/, after a build
Counts the lines of definitions in the trusted components of SOUNDNESS.md, or prints those of one group:
game (game, bounds, problems, processor models), complex (what complex amplitudes add), stated (all results, without what they only name)."""
import collections, glob, os, re, sys
sys.path.append(os.path.dirname(os.path.realpath(__file__)) + '/../../../../tools/lean')
import note

GAME = 'Signer.Secure Signer.SecureQ Signer.unfit Processor.Plays Processor.written Machine.x64 Machine.a64'
# What the claims name but do not trust, other than for its running time: reductions, transformers, program and binaries.
NAMED = '''Signer.reduceM Signer.reduceMQ Signer.reduceP Signer.Leaky.reduce Signer.Leaky.reduceQ Target.reduce Target.reduceQ Target.small Target.known
Processor.binShows OnBinary.binSponge OnBinary.idle Processor.binHashes OnBinary.binKeccak Signer.Real.reduceM Signer.Real.reduceLeaky Signer.Lazy.red
Signer.Lazy.machine Signer.Lazy.leaky Signer.Lazy.reader Target.direct Signer.Once.machine Signer.Once.leaky Target.Real.reduce Signer.Split.solvers
Signer.Split.solver'''
PROGRAM = ['OnProgram', 'Routines.Code', 'Lang.KeccakProg', 'OnBinary.Bin']
# T3 is the rest of what Challenge states, and T4 what it only names.
TRUSTED = [('T1', r'Fips\.|OnLists\.|Keccak\.'), ('T9', r'(Signer|Leaky)\.Spec$'), ('T2', r'Machine\.|Processor\.|Runs\.|OnBinary\.|Sponge\.Machine'), ('000015', r'Isa\.'), ('000014', r'Standards\.'), ('000010', r'Base\.'), ('T6', r'Lang\.(C[A-Z]|Heap|Link)'), ('T5', r'Lang\.'), ('T3', '')]

for part in note.parts('claims.txt', sys.argv[1:2] or ['44', '65', '87']):
    part.modules, part.claims = [], [c for c in part.claims if c[1] == 'Solution']
    facts = note.scan(part)
    known = facts.definitions  # (module, name): place and uses
    names = lambda text: {next(d for d in known if d[1] in ('MlDsa.' + n, n)) for n in text.split()}
    text = {m: open(part.source(m), encoding='utf-8').read().split('\n') for m in {d.place.module for d in known.values()}}
    def lines(start, stop=lambda d: False):
        seen, todo = set(), list(start)
        while todo:
            if (d := todo.pop()) not in seen and not stop(d): seen.add(d); todo += known[d].uses
        places = [known[d].place for d in seen if known[d].place.owner == d[1]]
        return {(p.module, i) for p in places for i in range(p.first, p.last + 1) if text[p.module][i - 1].strip()}
    named = names(NAMED)
    results = {d for c in facts.claims.values() if c.kind == 'claim' for d in c.uses}
    group = {'game': lines(names(GAME)), 'stated': lines(results, lambda d: d in named or note.under(d[0], PROGRAM))}
    group['complex'] = lines(names('Signer.SecureC')) - group['game']
    if sys.argv[2:]:
        print(*('%s: %s' % (m, text[m][i - 1][:400]) for m, i in sorted(group[sys.argv[2]])), sep='\n'); continue
    n = collections.Counter(next(t for t, r in TRUSTED if re.match(r, m)) for m, _ in group['stated'])
    n['T4'] = sum(not re.match(r'OnBinary\.(Bin\.|Src)', m) for m, _ in lines(results) - group['stated'])
    n['T6'] += sum(bool(x.strip()) for f in glob.glob('common/Lang/*') if re.search(r'/(PrintC|Gen)', f) for x in open(f, encoding='utf-8'))
    print('%s: game %d, complex %d,' % (part.name, len(group['game']), len(group['complex'])),
          ', '.join('%s %d' % x for x in sorted(n.items())))
    shared = collections.Counter(m for m, _ in group['game'] if m.startswith(('Isa.', 'Standards.', 'Base.')))
    print('%s: in game from other notes %d:' % (part.name, sum(shared.values())), ', '.join('%s %d' % x for x in sorted(shared.items())))
