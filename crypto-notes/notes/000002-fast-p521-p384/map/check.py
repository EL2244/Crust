#!/usr/bin/env python3
"""Checks the concept map: check.py [concepts.json] [outline.json] [--ahead]

map:     required fields, unique ids, dangling edges, cycles in "needs" and "parent", one-way symmetric edges,
         ideas that lose without a reason, do not say where they run or run where their status denies, unknown works, moves and backends, paths that do not exist
figures: every figure, and every word that reports a test, a measurement or a comparison of speed, has a source (basis.py)
outline: every concept placed once; --ahead lists the ideas placed before an idea or a term that they need
"""
import json, os, sys
import basis
from marks import HERE as here, ROOT, anchors, runs
args = [a for a in sys.argv[1:] if a[:2] != '--']
papers = json.load(open(here + '/papers.json', encoding='utf-8'))
cs = json.load(open(args[0] if args else here + '/concepts.json', encoding='utf-8'))
C = {c['id']: c for c in cs}
bad, ahead = [], []
if len(C) != len(cs): bad.append('duplicate ids')
ENUM = dict(kind='move background obstacle technique formula lemma finding negative method open'.split(),
            status='used used-in-part not-in-the-code loses observation background open'.split(),
            level=[1, 2, 3, 4])
BACKENDS = 'all portable mulx avx2 ifma ifma128 fma words neon sve'.split()      # those that the viewer names
for c in cs:
    bad += [f"{c['id']}: backend {b!r}" for b in c.get('backends', []) if b not in BACKENDS]
    for k in ('id', 'name', 'idea', 'kind', 'level', 'status'):
        if not c.get(k): bad.append(f"{c.get('id')}: no {k}")
    for k, v in ENUM.items():
        if c.get(k) is not None and c[k] not in v: bad.append(f"{c['id']}: {k} = {c[k]!r}")
    if c.get('parent') and c['parent'] not in C: bad.append(f"{c['id']}: parent {c['parent']} is missing")
    if c.get('parent') in C and C[c['parent']]['level'] > c['level']: bad.append(f"{c['id']}: parent {c['parent']} lies deeper")
    for k, es in c.get('edges', {}).items():
        for e in es:
            if e['to'] not in C: bad.append(f"{c['id']}: {k} -> {e['to']} is missing")
            elif k in ('alternative_to', 'rhymes_with', 'trades_against') and c['id'] not in [x['to'] for x in C[e['to']]['edges'].get(k, [])]:
                bad.append(f"{c['id']}: {k} -> {e['to']} is one-way")
    if c['status'] in ('loses', 'not-in-the-code') and not (c.get('brief') and c.get('reason')):
        bad.append(f"{c['id']}: loses without brief and reason")
    if (c['status'] in ('not-in-the-code', 'loses') or c['status'][:4] == 'used' and c['kind'] in ('technique', 'formula')) and not runs(c):
        bad.append(f"{c['id']}: status_note does not open with where the idea runs")
    use = dict.fromkeys(('main calls', 'routine', 'further call'), 'used-in-part').get(runs(c), 'not-in-the-code')      # the status that the kind of code allows
    if runs(c) and c['status'] in ('used', 'used-in-part', 'not-in-the-code') and c['id'][:5] != 'meas.' and c['status'] != use and (c['status'], runs(c)) != ('used', 'main calls'):
        bad.append(f"{c['id']}: status {c['status']} for {runs(c)}")
    for w in c.get('worth', []):
        if w['how'] not in ('harness', 'dev', 'count'): bad.append(f"{c['id']}: how = {w['how']!r}")
        if w['how'] != 'count' and not w.get('file'): bad.append(f"{c['id']}: a timing without its file")
    bad += [f"{c['id']}: {b}" for b in basis.check(c, papers)]
    for k, es in c.get('edges', {}).items():
        for e in es:
            lack = set(basis.figures(e.get('why', '')))
            if lack: lack -= basis.backed(c, papers) | basis.backed(C.get(e['to']), papers)
            if lack: bad.append(f"{c['id']}: {k} -> {e['to']}: no source for {', '.join(sorted(lack))}")
    for m in c.get('moves', []):
        if C.get(m, {}).get('kind') != 'move': bad.append(f"{c['id']}: {m} is not a move")
    for p in c.get('prior', []):
        for k in filter(None, (p['work'], p.get('via'))):
            if k != 'folklore' and k not in papers: bad.append(f"{c['id']}: work {k} is not in papers.json")
    for k in ('formula', 'proof', 'code'):
        for x in c.get(k, []):
            if not os.path.exists(os.path.join(ROOT, x['path'])): bad.append(f"{c['id']}: {k} {x['path']} does not exist")
    f, _, a = c.get('told', 'map only').partition('#')
    f = os.path.join(ROOT, 'README.md' if f == 'README' else f'writeup/{f}.md')
    if c.get('told', 'map only') != 'map only' and not (os.path.exists(f) and (not a or a in anchors(f))): bad.append(f"{c['id']}: told at {c['told']}, which does not exist")
def cycles(succ, what):
    state = {}
    def go(v, path):
        state[v] = 1
        for w in succ(v):
            if w not in C: continue
            if state.get(w) == 1: bad.append(f"cycle in {what}: " + ' > '.join(path[path.index(w):] + [w]) if w in path else f"cycle in {what} at {w}")
            elif w not in state: go(w, path + [w])
        state[v] = 2
    for v in C:
        if v not in state: go(v, [v])
sys.setrecursionlimit(10000)
cycles(lambda v: [e['to'] for e in C[v]['edges'].get('needs', [])], 'needs')
cycles(lambda v: [C[v]['parent']] if C[v].get('parent') else [], 'parent')
o = args[1] if len(args) > 1 else here + '/outline.json'
if os.path.exists(o):
    order = []
    def walk(s):
        for _, i in s.get('seq', []): order.append((s['id'], i))
        for t in s.get('sections', []): walk(t)
    for s in json.load(open(o, encoding='utf-8'))['sections']: walk(s)
    told, terms = {}, set()
    defined = {t.lower() for c in cs for t in c.get('defines', [])}
    for sec, i in order:
        if i not in C: bad.append(f"outline {sec}: {i} is missing"); continue
        if i in told: bad.append(f"outline: {i} told twice ({told[i]}, {sec})")
        ahead += [f"{sec}: {i} needs {e['to']}" for e in C[i]['edges'].get('needs', []) if e['to'] not in told]
        told[i] = sec
        terms |= {t.lower() for t in C[i].get('defines', [])}
        ahead += [f"{sec}: {i} uses '{t}'" for t in C[i].get('uses', []) if t.lower() in defined - terms]
    for i in C:
        if i not in told: bad.append(f"outline: {i} is told nowhere")
print(len(cs), 'concepts,', sum(len(v) for c in cs for v in c.get('edges', {}).values()), 'edges,', len(bad), 'complaints;', len(ahead), 'needs point ahead (--ahead lists them)')
for b in bad: print(' ', b)
if '--ahead' in sys.argv: print(*ahead, sep='\n')
sys.exit(1 if bad else 0)
