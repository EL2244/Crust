#!/usr/bin/env python3
"""edit.py EDITS DIR [LATER] [--diff]: changes fetched sources under DIR as the file EDITS says.  It names their lines by number and holds only text of ours.
  file PATH BEFORE AFTER   the file and its SHA-256 before and after; what follows, in order, is the new file
  = A-B                    lines A to B as they are
  ~ N COL+LEN "TEXT" ..    line N, with the LEN characters from column COL (from 0) replaced by TEXT
  < N COL+LEN "TEXT" ..    the same for line N of that file under LATER, the sources of a later commit
  | TEXT                   a new line
Nothing is written unless all hashes agree.  --diff prints the changes instead of making them."""
import difflib, hashlib, json, os, re, sys
edits, root, later = ([a for a in sys.argv[1:] if a != '--diff'] + [None])[:3]
read = lambda d, path: open(os.path.join(d, path), encoding='utf-8', newline='').read()
sha = lambda text: hashlib.sha256(text.encode()).hexdigest()
files = []
for line in open(edits, encoding='utf-8', newline='').read().split('\n'):
    op, rest = line[:1], line[2:]
    if line.startswith('file '):
        path, before, after = line.split()[1:]
        text = read(root, path)
        if sha(text) != before: sys.exit(path + ': not the pinned source')
        old, new = text.split('\n'), []
        files.append((path, old, new, after))
    elif op == '=': a, b = map(int, rest.split('-')); new += old[a - 1:b]
    elif op == '|': new.append(rest)
    elif op in ('~', '<'):
        n, _, rest = rest.partition(' '); text = (old if op == '~' else read(later, path).split('\n'))[int(n) - 1]
        for col, size, by in reversed(re.findall(r'(\d+)\+(\d+) ("(?:[^"\\]|\\.)*")', rest)): text = text[:int(col)] + json.loads(by) + text[int(col) + int(size):]
        new.append(text)
    elif line and op != '#': sys.exit('not understood: ' + line)
for path, old, new, after in files:
    if sha('\n'.join(new)) != after: sys.exit(path + ': not the expected result')
for path, old, new, after in files:
    if '--diff' in sys.argv: print(*difflib.unified_diff(old, new, 'a/' + path, 'b/' + path, lineterm=''), sep='\n')
    else: open(os.path.join(root, path), 'w', encoding='utf-8', newline='').write('\n'.join(new))
