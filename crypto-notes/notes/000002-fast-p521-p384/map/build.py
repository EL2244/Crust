#!/usr/bin/env python3
"""Rebuilds everything that is derived from the concept map.

in:   concepts.json, papers.json, told.json, viewer.tpl.html, the headings and links of ../README.md and ../writeup/*.md
out:  concepts.json (tidied: fields in order, symmetric edges mirrored, "told" taken from told.json),
      outline.json, viewer.html, ../writeup/C-dead-ends.md, ../writeup/G-prior-work.md
then: check.py.   "--from FILE" reads the concepts from another file.
"""
import json, os, re, subprocess, sys, unicodedata
import basis
from marks import HERE, ROOT, GENERATED, outline, pages, runs

FIELDS = ('id name kind level parent told moves idea obstacle explain detail curves backends ops status status_note '
          'brief reason worth basis formula proof code prior defines uses edges').split()
EDGES = 'needs builds_on enables answers killed_by alternative_to rhymes_with trades_against'.split()
SYMMETRIC = EDGES[5:]
LAYERS = dict(move='Recurring techniques', prob='Problem', dbl='Doubling', add='Addition', kp='Variable base', kg='Fixed base',
              exc='Exceptional cases', inv='Inversion and roots', ver='Verification', fe='Field arithmetic, scalar',
              vec='Field arithmetic, vector', uarch='Microarchitecture', sched='Instruction scheduling', meas='Measurement',
              ct='Constant time', assure='Proofs and tests', amd='AMD', arm='64-bit Arm', theory='Bounds and structure')
VERDICT = {'loses': 'inferior', 'not-in-the-code': 'left out'}


def load(name): return json.load(open(name, encoding='utf-8'))


def write(path, text):
    if os.path.exists(path) and open(path, encoding='utf-8').read() == text: return
    with open(path + '.%d~' % os.getpid(), 'w', encoding='utf-8') as f: f.write(text)
    os.replace(f.name, path)


concepts = load(sys.argv[2] if sys.argv[1:2] == ['--from'] else HERE + '/concepts.json')
papers = load(HERE + '/papers.json')
C = {c['id']: c for c in concepts}

# ---- outline, and the tidied map
chapters, material = outline()
order = []
for ch in chapters:
    for s in [ch] + ch['sections']:
        for how, i in s.get('seq', []):
            if how == 'tell' and i in C and i not in order: order.append(i); C[i]['told'] = s['id']
rest = [c['id'] for c in concepts if c['id'] not in order]
chapters.append(dict(id='map', title='Not covered in the chapters', sections=[], seq=[['tell', i] for i in rest if C[i].get('told') == 'map only']))
for c in concepts:
    for k in SYMMETRIC:
        for e in c['edges'].get(k, []):
            if e['to'] not in C: continue
            back = C[e['to']]['edges'].setdefault(k, [])
            b = next((x for x in back if x['to'] == c['id']), None)
            if b is None: back.append(dict(e, to=c['id']))
            elif e.get('why') and not b.get('why'): b['why'] = e['why']
for c in concepts: c['edges'] = {k: c['edges'][k] for k in EDGES if c['edges'].get(k)}
concepts = [{k: C[i][k] for k in FIELDS if C[i].get(k) not in (None, '', []) or k == 'edges'} for i in order + rest]
write(HERE + '/concepts.json', json.dumps(concepts, indent=1, ensure_ascii=False) + '\n')
write(HERE + '/outline.json', json.dumps(dict(sections=chapters, material=material), indent=1, ensure_ascii=False) + '\n')
data = dict(concepts=concepts, papers=papers, layers=list(LAYERS.items()), outline=chapters, material=material)
write(HERE + '/viewer.html', open(HERE + '/viewer.tpl.html', encoding='utf-8').read().replace(
    '/*DATA*/', json.dumps(data, ensure_ascii=False, separators=(',', ':')).replace('</', '<\\/')))


# ---- helpers for the generated pages
for c in concepts:
    for p in c.get('prior', []): papers.setdefault(p['work'], dict(authors=p['work'], title='?'))      # check.py complains
def chapter(c): return c.get('told', 'map only').split('#')[0]
def cell(s): return re.sub(r'\$([^$]+)\$', r'$`\1`$', s.replace('\n', ' ').replace('|', '\\|').replace('\\mathbb{F}', '𝔽'))      # MathML Core has no \mathbb
def link(c):
    f, _, a = c.get('told', 'map only').partition('#')
    if f == 'map only': return c['name']
    return '[%s](%s.md%s)' % (c['name'], '../README' if f == 'README' else f, '#' + a if a else '')
def by_chapter(keep):
    for ch in chapters:
        a = [c for c in concepts if keep(c) and chapter(c) == (ch['id'] if ch['id'] != 'map' else 'map only')]
        if a: yield ch['title'], a
def surnames(p):
    a = [x.strip() for x in p['authors'].split(',')]
    if p.get('eprint'): a = p.get('short', ', '.join(x.split()[-1] for x in a)).split(', ')
    return a
def short(k):
    """Authors and year, or the name of a project or document."""
    p = papers[k]
    if p.get('name'): return p['name']
    year = k[:4] if p.get('eprint') else (re.findall(r'\b(?:18|19|20)\d\d', p.get('where', '')) or [''])[0]
    if re.match('software|web page$', p.get('where', '')): return p['title'].split(':')[0]
    if re.match('manual|standard', p.get('where', '')) or not year: return p['authors'].split(',')[0] + ', ' + p['title']
    a = surnames(p)
    return ((a[0] + ' et al.' if len(a) > 3 else ', '.join(a)) + ' ' + year).strip()
def url(k): return 'https://eprint.iacr.org/' + k if papers[k].get('eprint') else papers[k].get('url')
def cite(k): return '[%s](%s)' % (short(k), url(k)) if url(k) else short(k)
def source(f):
    """a link from writeup/ to a file of the note, named by its folder unless it is a formula or a Lean file"""
    a = [x for x in f.partition('#')[0].split('/') if x not in ('', 'out', 'results', 'kernels')]
    return '[%s](%s)' % (a[-1] if a[-1].endswith(('.formula', '.lean')) else '/'.join(a[-2:]), os.path.relpath(f, 'writeup'))
HEAD = '<!-- Generated by map/build.py from map/concepts.json; do not edit. -->'

TERMS = ('A *round* is a batch of independent field multiplications. [Tangent coordinates](02-doubling.md#tangent-coordinates) add the numerator $L$ of the tangent slope to Jacobian coordinates, '
         'and the [slope plane](02-doubling.md#the-slope-plane) represents a point by slopes so that a doubling takes two rounds. '
         'A [tree](03-addition.md#levels-and-trees) adds points in pairs, in *levels* whose sums share one denominator, or *scale*. '
         'The [half-delta and period-three rules](07-inversion.md) are two forms of the divstep of Bernstein and Yang in the inversion: the first starts its counter at zero, and the second takes its signs from the step number modulo three. The steps run in inner batches on packed words, joined by short *hand-overs*. The [glossary](F-glossary.md) has the other terms.')

# ---- C: ideas that lose
lost = [c for c in concepts if c['status'] in VERDICT]
o = ['# C. Other approaches', HEAD, '',
     'This appendix lists %d techniques, by chapter, that are inferior or that no main call, routine or further call of our [C, Rust and Go implementations](../code/small/README.md) uses. '
     '*Inferior* means slower by operation count, by argument or in measurements, or impossible. *Left out* means correct, and not used for the reason given. '
     'The column *runs in* says [which code](01-problem.md#implementations) carries a technique out. '
     'Conditions and related ideas are in the [concept map](../map/README.md).' % len(lost), '',
     'ADX, AVX2, AVX-512F, IFMA-128 to IFMA-512, NEON and SVE2 name [multipliers and vector widths](01-problem.md#multipliers-and-backends) of test kernels and counts, and names in lower case, such as mulx and ifma, [backends](../code/small/MACHINE.md#backends). '
     'In verification a result is *inconclusive* when a fast path without tests cannot decide and a complete path takes over (for a batch, single checks). '
     'Batch verification is a [further call](../code/small/C.md#further-calls) of C and Rust, which an [example Schnorr scheme](../examples/schnorr/README.md) uses.', '', TERMS, '']
for title, a in by_chapter(lambda c: c['status'] in VERDICT):
    o += ['## ' + title, '', '| technique | status | runs in | reason |', '|---|---|---|---|']
    for c in a:
        see = [link(C[e['to']]) for e in c['edges'].get('killed_by', []) if e['to'] in C][:2]
        why = cell(c.get('reason') or c.get('status_note', '')) + (' See ' + ', '.join(see) + '.' if see else '')
        src = [source(f) for f in basis.files(c, c.get('brief', '') + '\n' + c.get('reason', ''))[:3]]
        if src: why += ' Sources: ' + ', '.join(src) + '.'
        o.append('| %s. %s | %s | %s | %s |' % (link(c), cell(c.get('brief') or c['idea']), VERDICT[c['status']], runs(c) or '', why))
    o.append('')
write(ROOT + '/writeup/C-dead-ends.md', '\n'.join(o))

# ---- G: prior work
CLOSE = {'same': 'the same idea', 'ours-is-variant': 'the basis of our variant', 'special-case': 'a special case'}
read = {p['work'] for c in concepts for p in c.get('prior', []) if not p.get('via')} | {p['via'] for c in concepts for p in c.get('prior', []) if p.get('via')}
through = {}
for c in concepts:
    for p in c.get('prior', []):
        if p.get('via') and p['work'] not in read: through.setdefault(p['work'], {})[p['via']] = 1
o = ['# G. Prior work', HEAD, '',
     'For each chapter, a table lists the ideas that are close to earlier work, followed by related and background works. '
     'The appendix ends with the [list of works](#works-cited). '
     'A work that we know only through another paper is cited with that paper. The name of an idea links to the section that explains it, if there is one.', '', TERMS, '']
used = {}
for title, a in by_chapter(lambda c: c.get('prior')):
    rows, far = [], {}
    for c in a:
        near = {}
        for p in c['prior']:
            if p['work'] == 'folklore': continue
            for k in filter(None, (p['work'], p.get('via'))): used.setdefault(k, []).append(title.split('.')[0] if '.' in title[:3] else 'map')
            if p['relation'] in CLOSE:
                note = [cell(p['note']).rstrip('.')] if p.get('note') else []
                if p.get('via'): note.append('seen in ' + cite(p['via']))
                near.setdefault(p['relation'], []).append(cite(p['work']) + (' (%s)' % '; '.join(note) if note else ''))
            else: far.setdefault(p['work'], []).append(dict(c, **p.get('at', {})))      # at: where the text discusses the work, if not with the idea
        rows += ['| %s | %s | %s |' % (link(c), CLOSE[r], '<br>'.join(w)) for r, w in near.items()]
    if rows or far: o += ['## ' + title, '']
    if rows: o += ['| idea | relation of earlier work | source |', '|---|---|---|'] + rows + ['']
    if far:
        o += ['<details><summary>Related work and background (%d)</summary>' % len(far), '']
        o += ['- %s: %s' % (cite(k), ', '.join(link(c) for c in far[k])) for k in sorted(far, key=lambda k: short(k).lower())]
        o += ['', '</details>', '']
urls = [p.get('url') for p in papers.values()]
alone = {p['url']: k for k, p in papers.items() if p.get('url') and urls.count(p['url']) == 1}      # an address that two works share names neither
for f in pages():      # works that the text links to
    text = open(f, encoding='utf-8').read() if os.path.basename(f)[:-3] not in GENERATED else ''
    for k in re.findall(r'eprint\.iacr\.org/(\d{4}/\d+)', text) + [k for u, k in alone.items() if '](%s)' % u in text]:
        if k in papers: used.setdefault(k, []).append(os.path.basename(f).split('-')[0].lstrip('0').replace('README.md', 'README'))
def entry(k):
    p = papers[k]; ch = ', '.join(sorted(set(used[k]), key=lambda x: x.zfill(2) if x.isdigit() else x))
    where = '[ePrint %s](https://eprint.iacr.org/%s)' % (k, k) if p.get('eprint') else p.get('where', '')[:1].upper() + p.get('where', '')[1:]
    if p.get('url'): where = '[%s](%s)' % (where, p['url'])
    title = cell(p['title']).rstrip('.')
    title = '*%s.*' % title if title[-1] == '$' else '*%s*' % title      # no formula at the very end of italics
    who = '' if p['authors'] == p['title'] else p['authors'].rstrip('.') + '. '
    seen = 'Cited through %s. ' % ', '.join(map(cite, through[k])) if k in through else ''
    return '- %s%s%s %s%s(%s)' % (who, title, '' if title[-2] in '?!.' else '.', where + '. ' if where else '', seen, ch)
key = lambda k: unicodedata.normalize('NFKD', ' '.join(surnames(papers[k])) + short(k)).lower()
o += ['## Works cited', '', 'In parentheses are the pages that link to each work and the chapters that treat an idea related to it, by number or letter; *map* stands for ideas recorded only in the [concept map](../map/README.md).', '', '### In the ePrint archive', '']
o += [entry(k) for k in sorted(used, key=key) if papers[k].get('eprint')]
o += ['', '### Other works', '']
o += [entry(k) for k in sorted(used, key=key) if not papers[k].get('eprint')]
write(ROOT + '/writeup/G-prior-work.md', '\n'.join(o) + '\n')

sys.exit(subprocess.run([sys.executable, HERE + '/check.py']).returncode)
