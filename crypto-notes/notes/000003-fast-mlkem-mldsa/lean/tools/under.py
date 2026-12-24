#!/usr/bin/env python3
"""under.py MODULE.. prints, from the note's folder, what these modules import: base and the inner folders of Proof as folders,
the rest as files, those of the notes with the standards and the processor model among them."""
import glob, os, re, sys
roots = ['lean', 'lean/tests', 'lean/base', *glob.glob('../*-standards/lean'), *glob.glob('../*-processor-model/lean')]
seen, found, todo = set(), set(), sys.argv[1:]
while todo:
    m = todo.pop().replace('.', '/')
    for root in roots if m not in seen else []:
        if os.path.exists(f'{root}/{m}.lean'):
            found.add(root if root == 'lean/base' else f'{root}/{"/".join(m.split("/")[:3])}' if re.match('Proof/.*/.*/', m) else f'{root}/{m}.lean')
            todo += re.findall(r'^import (\S+)', open(f'{root}/{m}.lean').read(), re.M)
    seen.add(m)
if lost := [m for m in sys.argv[1:] if not any(os.path.exists(f'{root}/{m.replace(".", "/")}.lean') for root in roots)]:
    sys.exit(f'under.py: no module {lost[0]}')
print(*sorted(found))
