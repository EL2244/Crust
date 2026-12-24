#!/usr/bin/env python3
"""claims.py [--check]: writes claims.txt from the files TOPS.txt, or compares it. Each folder, and each tie, is a part."""
import collections, glob, os, sys
os.chdir(os.path.dirname(os.path.abspath(__file__)) + '/..')
TIES = 'ties/.lake/build/lib/lean:../../../tools/aeneas/library/.lake/build/lib/lean ties .'
STANDARDS = ['Standards.' + d for d in 'Basic BinaryField Curve Domain Field Pseudocode Fips180 Fips186 Fips202 Fips203 Fips204 Rfc9861 Sec1 Sp800185 Sp800186 Sp80056a X690'.split()]
HEAVY = '''MoulinTracked.Proof.Lines*.Tight* MoulinTracked.Proof.Lines*.Kern* MoulinTracked.Proof.Lines*.Mix* MoulinTracked.Proof.Lines*.Sharp* MoulinTracked.Proof.Lines*.Fix*
MoulinTracked.Proof.Data*Check MoulinTracked.Proof.Norms.Chk* Moulin*.Proof.Moment.Run* Moulin.Proof.Renyi.HTab* Moulin.Proof.Renyi.Flat* Moulin.Proof.Nonce.*Chk*
Graupel.Proof.GLaw* Graupel.Proof.GNorm* Aggregate.Inner.Proof.Tables*.Size* Aggregate.Flat.Proof.Fill.Run* AllLive.Witness.Sharp* AllLive.Witness.Wider*
*Glaze*.Figures.Row* *Glaze*.Rate.Proof.Cert* *Glaze*.Rate.Proof.Plain* *Glaze*.Fixed.Base* *Glaze*.Fixed.Under* *Glaze*.Fixed.Tail* *Glaze*.Heavy.MassCheck*
*.Sampler.SCert* Nunatak.Band.Proof.Mean.Open* Nunatak.Band.Proof.Mean.Few* *Pingo.Scores.Proof.Fixed.Sharp* *Pingo.Squares*.Long*
Fips204.Witness.Run.* Common.Smoothing.Good.* Refine.Glaze.Proof.Tables.Check*'''  # long computations in the kernel
folders = lambda at: sorted(d.rstrip('/') for d in glob.glob(at + '[A-Z]*/'))
text = '# Written by check/claims.py from the files TOPS.txt.\nlibrary Aeneas AeneasMeta\n'
text += 'spec %s\nproofs Forms Theorems %s\nskip Standards Theorems\n' % (' '.join(STANDARDS), ' '.join(d + '.Lemmas' for d in STANDARDS))
text += ''.join('heavy %s\n' % line for line in HEAVY.split('\n'))
for folder in folders('') + folders('ties/Refine/') + ['ties/Rust']:
    tops = collections.defaultdict(set)
    for file in glob.glob(folder + '/**/TOPS.txt', recursive=True):
        for name, module, *_ in (l.split() for l in open(file, encoding='utf-8') if l.strip() and l[0] != '#'):
            tops[module].add(name)
    text += 'part %s %s\nsource ../../000014-standards/lean%s\nmodules %s\n' % (folder, TIES if '/' in folder else '.lake/build/lib/lean .',
        ' ../../000014-standards/theorems' * (folder == 'Channels'), folder)
    for module, names in sorted(tops.items()):
        text += '%s %s %s\n' % ('witness' if 'Witness' in module.split('.') else 'claim', module, ' '.join(sorted(names)))
if sys.argv[1:] == ['--check']: sys.exit(text != open('claims.txt', encoding='utf-8').read() and 'claims.txt differs from the files TOPS.txt')
open('claims.txt', 'w', encoding='utf-8').write(text)
