#!/usr/bin/env python3
"""bounds.py: the rows fuel of basis.txt and the rows of BOUNDS.md name each other; BOUNDS.md counts its rows correctly."""
import os, re, sys
os.chdir(os.path.dirname(os.path.abspath(__file__)) + '/..')
page = open('BOUNDS.md', encoding='utf-8').read()
places = re.findall(r'<a id="(s\d+)">', page)
rows = [l.partition(' -- ') for l in open('basis.txt', encoding='utf-8') if l.startswith('fuel ')]
named = [re.findall(r'BOUNDS\.md#(\w+)', why) for _, _, why in rows]
faults = ['basis.txt names no place for ' + row[0] for row, found in zip(rows, named) if not found]
faults += ['%s is not in both files' % p for p in sorted(set(places) ^ set(sum(named, [])))]
faults += ['BOUNDS.md has %d places' % len(places)] * (' %d places ' % len(places) not in page)
print(*faults, 'FAIL' if faults else 'PASS', sep='\n')
sys.exit(bool(faults))
