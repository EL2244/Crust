#!/usr/bin/env python3
"""Writes refs.tex (compact list, alphabetic labels) from refs.bib for the keys cited in the .tex files of this folder."""
import re, glob
def entries(s):
    i = 0
    while True:
        m = re.compile(r'@(\w+)\{\s*([^,\s]+)\s*,').search(s, i)
        if not m: return
        j, d = m.end(), 1
        while d:
            d += {'{': 1, '}': -1}.get(s[j], 0); j += 1
        yield m.group(2), fields(s[m.end():j-1]); i = j
def fields(b):
    out, i = {}, 0
    while True:
        m = re.compile(r'(\w+)\s*=\s*').search(b, i)
        if not m: return out
        j = m.end()
        if b[j] == '{':
            k, d = j + 1, 1
            while d:
                d += {'{': 1, '}': -1}.get(b[k], 0); k += 1
            out[m.group(1).lower()] = b[j+1:k-1]
        else:
            k = b.find(',', j); k = len(b) if k < 0 else k
            out[m.group(1).lower()] = b[j:k].strip().strip('"')
        i = k
def split(n):
    w, d, cur = [], 0, ''
    for ch in n:
        d += {'{': 1, '}': -1}.get(ch, 0)
        if ch == ' ' and d == 0:
            if cur: w.append(cur); cur = ''
        else: cur += ch
    return w + [cur] if cur else w
def initial(w):
    return '-'.join((re.match(r'\{\\.\s?\w\}|\{\\\w+\}|.', p).group(0) + '.') for p in w.split('-') if p)
def name(n):
    n = n.strip()
    if n.startswith('{') and n.endswith('}') and len(split(n)) == 1: return n
    if ',' in n:
        last, first = [x.strip() for x in n.split(',', 1)]; return ''.join(initial(x) for x in split(first)) + '~' + last
    else: w = split(n)
    k = len(w) - 1
    while k > 1 and w[k-1][0].islower(): k -= 1
    return '~'.join([''.join(initial(x) for x in w[:k])] + [' '.join(w[k:])]) if k else w[0]
bib = dict(entries(open('refs.bib', encoding='utf8').read()))
cited = set()
for f in [x for x in glob.glob('*.tex') if x != 'refs.tex']:
    for m in re.finditer(r'\\cite(?:\[(?:[^\]{}]|\{(?:[^{}]|\{[^{}]*\})*\})*\])?\{([^}]*)\}', open(f, encoding='utf8').read()):
        cited |= {k.strip() for k in m.group(1).split(',')}
for k in sorted(cited):
    if k not in bib: print('MISSING KEY', k)
cited = {k for k in cited if k in bib}
def plain(x): return re.sub(r'\\[a-zA-Z]+\s*|[\\{}\'"^~`.]', '', x)
def last(n):
    n = n.strip()
    if ',' in n: return plain(n.split(',', 1)[0]).split()
    w = split(n); k = len(w) - 1
    while k > 1 and w[k-1][0].islower(): k -= 1
    return [plain(x) for x in w[k:]]
def label(k):
    if bib[k].get('shorthand'): return bib[k]['shorthand']
    if k == 'FIPS204' or 'author' not in bib[k]: return k
    A = [last(x) for x in re.split(r'\s+and\s+', bib[k]['author'])]; y = bib[k].get('year', '')[-2:]
    ini = lambda a: ''.join(p[0] for w in a for p in w.split('-'))
    if len(A) == 1: return (A[0][0][:3] if len(A[0]) == 1 else ini(A[0])) + y
    return ''.join(ini(a) for a in A) + y if len(A) <= 4 else ''.join(ini(a) for a in A[:3]) + r'\textsuperscript{+}' + y
lab = {k: label(k) for k in cited}
for k in sorted(cited):
    same = sorted(j for j in cited if label(j) == label(k))
    if len(same) > 1: lab[k] = label(k) + 'abc'[same.index(k)]
L = [r'\begin{thebibliography}{MMM}\setlength{\itemsep}{1pt}\setlength{\parskip}{0pt}']
for k in sorted(cited, key=lambda j: lab[j].lower()):
    e = bib[k]; a = ['NIST'] if k == 'FIPS204' else [name(x) for x in re.split(r'\s+and\s+', e.get('author', '')) if x.strip()]
    if len(a) > 5: a = a[:3] + ['et al']
    txt = ' '.join(e.get(x, '') for x in ('note', 'url', 'howpublished'))
    m = re.search(r'(?:ePrint\D{0,20}|eprint\.iacr\.org/|Paper )(\d{4}/\d+)', txt)
    venue = e.get('booktitle') or e.get('journal') or ('' if m else e.get('howpublished') or e.get('publisher') or '')
    if e.get('journal') and e.get('volume'): venue += ' ' + e['volume'] + ('(%s)' % e['number'] if e.get('number') else '')
    y = e.get('year', '')
    if y and y not in venue and not (m and not venue and m.group(1).startswith(y)): venue = (venue + ', ' + y).strip(', ')
    venue = re.sub(r', (Part [IVX]+|LNCS \d+)', '', venue)
    if not venue and not m and e.get('url'): venue = r'\url{%s}' % e['url']
    note = e.get('note', '')
    if not note or re.fullmatch(r'ePrint \S+', note): note = 'ePrint ' + m.group(1) if m else ''
    parts = [', '.join(a), e['title'], venue, note]
    L.append(r'\bibitem[%s]{%s} ' % (lab[k], k) + ('. '.join(p.rstrip('.') for p in parts if p) + '.').replace('?.', '?'))
L.append(r'\end{thebibliography}')
open('refs.tex', 'w', encoding='utf8').write('\n'.join(L) + '\n')
print(len(cited), 'entries')
