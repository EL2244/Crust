"""Removes one numbered check at a time from the device's firmware, and sends it the requests that break this check."""

import os, re, sys

SHELL_DIR = os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../shared/device-shell')
sys.path.insert(0, SHELL_DIR)
os.chdir(SHELL_DIR)
import shell
from cases import Maker

LABELS = [72, 77, 78, 81, 83, 84, 86, 87, 88, 91, 92, 93, 100, 103]


def without(source, label):
    """The source with every need(test, label) made true."""
    out, at = '', 0
    for m in re.finditer(r'\bneed\(', source):
        depth, end = 1, m.end()
        while depth:
            depth += {'(': 1, ')': -1}.get(source[end], 0)
            end += 1
        if source[m.end() : end].endswith(f', {label})'):
            out += source[at : m.end()] + '1 || '
            at = m.end()
    return out + source[at:]


maker = Maker(1)
seed, cases, files = maker.me.seed, maker.bad(), list(shell.SHELL)
whole = shell.build('build/deletions/whole.elf')
failed = False
for label in LABELS:
    for i, f in enumerate(files):
        if f.endswith('.c') and '/device-kit/' not in f:
            shell.SHELL[i] = os.path.abspath('build/deletions/' + os.path.basename(f))
            open(shell.SHELL[i], 'w').write(without(open(f).read(), label))
    cut = shell.build('build/deletions/cut.elf')
    mine = [(name, request) for name, code, request in cases if code == label]
    jobs = [(request, seed) for _, request in mine]
    refused = all(code == label and not reply for code, _, reply in shell.batch(whole, jobs))
    passed = [name for (name, _), (code, _, reply) in zip(mine, shell.batch(cut, jobs)) if code == 0 and reply]
    failed |= not (refused and passed)
    print(
        f'[{label}] refuses {len(mine) if refused else "too few"}; without it {len(passed)} answered:',
        '; '.join(passed) or 'none',
    )
sys.exit(failed)
