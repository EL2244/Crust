#!/usr/bin/env python3
"""omit.py: the generators write more modules than are kept.  Removes those whose names match omitted.txt, and all that imports them or a module that is not there."""
import collections, glob, os, re
os.chdir(os.path.dirname(os.path.abspath(__file__)) + '/../..')
pattern = re.compile(open('NistP/Small/omitted.txt').read().strip())
files = {f[:-5].replace('/', '.'): f for f in glob.glob('NistP/Small/**/*.lean', recursive=True) if '/test/' not in f and f != 'NistP/Small/Controls.lean'}
above, todo = collections.defaultdict(list), [m for m in files if pattern.search(m)]
for m, f in files.items():
    for i in re.findall(r'(?m)^import (NistP\.Small\.\S+)', open(f).read()):
        above[i].append(m)
        if i not in files: todo.append(m)
gone = set()
while todo:
    if (m := todo.pop()) not in gone: gone.add(m); todo += above[m]; os.remove(files[m])
