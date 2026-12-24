#!/usr/bin/env python3
"""Holds every Markdown page of the note and the map against the files they name.

links.py            complaints: link targets, anchors, theorems, formula ids and paths that do not exist; figures on no page;
                    theorems cited whose axioms, in proofs/THEOREMS.md and its pages, are other than those listed in GOOD
links.py --claims   also lists the sentences of the text that use words such as "proved", with the standing of the Lean files it links
"""
import functools, glob, json, os, re, sys
from marks import HERE, ROOT, GENERATED, pages, lines, links, anchors

status = {}   # file -> {theorem: standing}
rows = ''.join(open(f, encoding='utf-8').read() for f in [ROOT + '/proofs/THEOREMS.md', *glob.glob(ROOT + '/proofs/theorems/*.md')])
for name, f, ax in re.findall(r'^\| \[?`([^`]+)`\]? ?\((?:\.\./)?([^)#]+)[^)]*\) \|.*\| ([^|]+) \|$', rows, re.M):
    status.setdefault('proofs/' + f, {})[name] = ax.strip('* ').lower()
files = [os.path.relpath(p, ROOT) for p in glob.glob(ROOT + '/**', recursive=True) if not re.search('/(build|target)/', p)]
named = {}
for p in files: named.setdefault(os.path.basename(p), []).append(p)
formulas = {os.path.basename(p)[:-8] for p in files if p.endswith('.formula')}
papers = json.load(open(HERE + '/papers.json', encoding='utf-8'))
GOOD = ('standard', 'compiler')
bad, unsettled, claims = [], {}, []


def guess(p):
    m = named.get(os.path.basename(p), [])
    return f' (moved to {m[0]}?)' if len(m) == 1 else ''


@functools.lru_cache(None)
def declared(path):
    return re.findall(r'^\s*(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable )*(?:theorem|lemma|def|abbrev|structure|inductive|instance|namespace|class) +([^\s:({\[]+)', open(path, encoding='utf-8').read(), re.M)


def theorem(where, path, name):
    """name must be declared in the file (or be generated there); complain about its standing"""
    last = name.split('.')[-1]
    listed = {k: v for k, v in status.get(path, {}).items() if k == name or k.endswith('.' + name)}
    listed = listed or {k: v for k, v in status.get(path, {}).items() if name in k.split('.')}
    if not listed and last not in [d.split('.')[-1] for d in declared(os.path.join(ROOT, path))]:
        other = [f for f in files if f.endswith('.lean') and last in [d.split('.')[-1] for d in declared(os.path.join(ROOT, f))]]
        bad.append(f'{where}: {name} is not declared in {path}' + (f' (but in {other[0]})' if other else ''))
    for k, v in listed.items():
        if not v.startswith(GOOD): unsettled.setdefault(f'{path}: {k} is listed as "{v}"', []).append(where)


def standing(path):
    """one word for a Lean file or directory"""
    s = [v for f, t in status.items() if f == path or f.startswith(path.rstrip('/').removesuffix('.lean') + '/') for v in t.values()]
    if not s: return 'no theorem listed'
    n = sum(not v.startswith(GOOD) for v in s)
    return f'{n} of {len(s)} with other axioms' if n else f'{len(s)} checked'


def target(where, p, names=''):
    if p.startswith('../') and not os.path.isdir(os.path.join(ROOT, re.match(r'(\.\./)+[^/]*', p)[0])): return      # another note or the shared tools, not beside this one
    if not os.path.exists(os.path.join(ROOT, p)): bad.append(f'{where}: {p} does not exist' + guess(p)); return
    if p.endswith('.lean'):
        ids = [n for n in re.split(r'[,;] *', names.replace('`', '').replace('\\_', '_')) if re.fullmatch(r"[\w.']+", n) and re.search(r'_|[a-z][A-Z]|\.', n) and n.removesuffix('.lean') != os.path.basename(p)[:-5]]
        for n in ids: theorem(where, p, n)
        if not ids and standing(p).endswith('axioms'): unsettled.setdefault(f'{p}: {standing(p)}', []).append(where)


def evidence(text, f):
    """standing of the Lean files that a piece of text links, directly or through a formula of the catalogue"""
    o = []
    for _, p, _ in links(text, f):
        if p.endswith('.formula'):
            name = ''.join(w[:1].upper() + w[1:] for w in os.path.basename(p)[:-8].split('-')) + '.lean'
            p = next((q for q in files if q.endswith('/' + name)), '')
        if p.startswith('proofs/NistP'): o.append(f'{p.removeprefix("proofs/NistP/")}: {standing(p)}')
    return o


text = pages()
for f in text + sorted({os.path.join(ROOT, p) for p in files if p.endswith('.md')} - set(text)):
    for n, l, code in lines(f):
        if code: continue
        where = f'{os.path.relpath(f, ROOT)}:{n}'
        for words, p, a in links(l, f):
            target(where, p, words)
            q = os.path.join(ROOT, p)
            if a and p.endswith('.md') and os.path.exists(q) and a not in anchors(q): bad.append(f'{where}: {p} has no heading #{a}')
        for k in re.findall(r'eprint\.iacr\.org/(\d{4}/\d+)', l):
            if k not in papers: bad.append(f'{where}: ePrint {k} is not in papers.json')
        for src in re.findall(r'<img src="([^"]+)"', l):
            if not os.path.exists(os.path.join(os.path.dirname(f), src)): bad.append(f'{where}: no image {src}')
        for w in re.findall(r'(?<!\$)`([^`\s]+)`(?!\$)', re.sub(r'\$`[^`]*`\$', '', l)):
            if re.match(r'(code|formulas|proofs|bench|figures|map|writeup|examples)/[\w./-]+$', w) and '/Family/' not in w:
                if not os.path.exists(os.path.join(os.path.dirname(f), w)): target(where, w)
            elif re.fullmatch(r'[a-z][a-z0-9]*(-[a-z0-9]+)*-\d+(m\d*|s|r\d)[a-z0-9-]*', w) and w not in formulas:
                bad.append(f'{where}: no formula {w}' + guess(f'formulas/catalogue/standard/{w}.formula'))
        plain = re.sub(r'<!--.*?-->', '', l)
        for s in [plain] if plain.startswith('|') else re.split(r'(?<=[.;:]) (?=[A-Z*\[])', plain):
            if re.search(r'\b(proved|proves|proven|verified|machine-checked)\b|\[Lean', s, re.I) and f in text and os.path.basename(f)[:-3] not in GENERATED:
                near = evidence(s, f); far = near or evidence(plain, f)
                claims.append(f'{where}: ' + re.sub(r'\]\([^)]*\)', ']', s).strip()[:220] + '\n      => ' + ('' if near or not far else 'elsewhere in the paragraph: ') + ('; '.join(far) or 'no link to Lean'))
shown = ''.join(open(os.path.join(ROOT, p), encoding='utf-8').read() for p in files if p.endswith('.md'))
bad += [p + ' is on no page' for p in files if re.fullmatch(r'figures/[^/]+\.png', p) and p not in shown]
for c in json.load(open(HERE + '/concepts.json', encoding='utf-8')):
    for k in ('formula', 'proof', 'code'):
        for x in c.get(k, []): target('map ' + c['id'], x['path'], x.get('names', ''))
print(sum(map(len, status.values())), 'theorems in THEOREMS.md,', sum(p.startswith('formulas/catalogue/') and p.endswith('.formula') for p in files), 'formulas,', len(claims), 'sentences that claim a proof,', len(bad), 'broken names,', len(unsettled), 'with other axioms')
for b in bad: print(' ', b)
for k in sorted(unsettled): print(' ', k, '<-', ', '.join(dict.fromkeys(unsettled[k])))
if '--claims' in sys.argv: print('\n'.join(['', 'claims:'] + claims))
sys.exit(bool(bad or unsettled))
