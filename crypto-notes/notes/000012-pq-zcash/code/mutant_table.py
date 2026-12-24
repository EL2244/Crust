#!/usr/bin/env python3
"""mutant_table.py: prints mutants.md from the saved outputs that mutants.tsv lists. It fails if the counts of a row do
not add up to its total, or if the alterations missed in a program or a circuit do not match the file of reasons.

In mutants.tsv, 'caught' and 'missed' are patterns. Each match counts once, or, after '#', as the number that it holds.
A line of a file of reasons has part of an alteration's name, then ×N if it stands for N of them, a tab and the reason.
"""

import collections, csv, os, re, sys

os.chdir(os.path.dirname(os.path.abspath(__file__)))
PARTS = {
    'programs': ('Programs', 'The source of a prototype is altered, and its ordinary tests run. Every alteration that they miss has a line in a file of reasons, which are argued from the source.'),
    'circuits': ('Circuit files', 'A circuit, or the file that describes it, is altered, and the program that checks it runs. Alterations missed have reasons as above.'),
    'models': ('Attacks on weakened rules', 'A rule of a small model, or of the lattice-node prototype, is switched off, and scripted or random attackers play. Every rule that none of them breaks has a reason as above. Many reasons name a second rule, and the two fall together in a stored run. Others argue that no guarantee needs the rule. Some wins cost no funds or privacy and only trip a check of the model, as the READMEs of the folders say.'),
}  # fmt: skip
CLASSES = 'equivalent unreachable redundant performance display elsewhere untested'.split()


def matches(pattern, text):
    found = list(re.finditer(pattern.lstrip('#'), text, re.M))
    return sum(int(m[1] or 1) for m in found) if pattern[0] == '#' else [m[0] for m in found]


rows, used, faults = collections.defaultdict(list), collections.defaultdict(collections.Counter), []
count = lambda x: x if type(x) is int else len(x)
wanted = lambda reasons: dict((l.split('\t')[0] + ' ×1').split(' ×')[:2] for l in open(reasons))
for r in csv.DictReader(open('mutants.tsv'), delimiter='\t', quoting=csv.QUOTE_NONE):
    outputs, reasons = r['output'].split(), r['reasons']
    text = ''.join(open(f).read() for f in outputs)
    caught, missed = (matches(r[k], text) for k in ('caught', 'missed'))
    if count(caught) + count(missed) != int(r['total']) or count(missed) and not reasons:
        faults.append(f"{outputs[0]}: {count(caught)} caught and {count(missed)} missed, of {r['total']}")
    if reasons.endswith('.txt'):
        if type(missed) is int:  # the folder's script reads the reasons itself
            faults += [f'{outputs[0]}: reasons are missing'] * bool(re.search('missed [1-9]', text))
        else:
            fits = {m: [k for k in wanted(reasons) if k in m] for m in missed}
            faults += [f'{outputs[0]}: {len(k)} reasons for {m}' for m, k in fits.items() if len(k) != 1]
            faults += [f'{reasons}: no class in {l}' for l in open(reasons) if l.split('\t')[1].split(':')[0] not in CLASSES]
            used[reasons].update(k for m in missed for k in fits[m])
    links = ', '.join(f'[{os.path.basename(f)}]({f})' for f in outputs)
    rows[r['part']].append((os.path.dirname(outputs[0]), r['altered'], count(caught), count(missed), links, reasons))
for reasons, n in used.items():
    faults += [f'{reasons}: {k} fits {n[k]}, not {w}' for k, w in wanted(reasons).items() if n[k] != int(w)]

print('# Mutants\n')
total = lambda part, i: sum(r[i] for r in rows[part])
share = lambda part: f'{total(part, 2):,} of {total(part, 2) + total(part, 3):,}'
print(
    'To see what our tests are worth, we alter programs, circuits and models in one place at a time and run the tests '
    f'again. They notice {share("programs")} alterations of prototypes and {share("circuits")} of circuits, and '
    f'attackers win against {share("models")} weakened rules.\n\n'
    'The tables list the runs that go through a list of alterations and give a verdict on each. They leave out the '
    'controls in which a forgery is built for one check and passes once that check is deleted, faults injected into '
    'running firmware, and most runs with a handful of variants. [`runs.tsv`](runs.tsv) has the command behind each '
    'output, and `python3 mutant_table.py` writes this page.'
)
for part, (title, intro) in PARTS.items():
    print(f'\n## {title}\n\n{intro}\n')
    print('| Folder | What is altered | Noticed | Missed | Outputs | On those missed |\n|-|-|-:|-:|-|-|')
    for folder, altered, caught, missed, links, reasons in rows[part]:
        why = f'[{os.path.basename(reasons)}]({reasons})' if missed else ''
        print(f'| `{folder}` | {altered} | {caught} | {missed} | {links} | {why} |')
if faults:
    sys.exit('\n'.join(faults))
