"""Reads the Markdown of the note: headings, anchors and links, and told.json, which places the ideas under the headings:
{id: section} in reading order; a section is FILE or FILE#anchor."""
import functools, glob, json, os, re

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
GENERATED = ('C-dead-ends', 'G-prior-work')


def runs(c):
    """Where an idea runs: the words that open its status_note."""
    m = re.match(r'(main calls|routines?|further calls?|other (methods?|layouts?)|experiments?|test kernels?|count only)\b', c.get('status_note', ''), re.I)
    return m and re.sub(r'(?<!main call)s$', '', m[0].lower())


def pages():
    """README first, then the chapters and appendices in reading order."""
    return [ROOT + '/README.md'] + sorted(glob.glob(ROOT + '/writeup/*.md')) + glob.glob(ROOT + '/SOUNDNESS.md')


def slug(heading):
    """The anchor that GitHub gives to a heading."""
    s = re.sub(r'<[^>]+>', '', heading.lower())
    return re.sub(r'[^\w -]', '', s).strip().replace(' ', '-')


def lines(path):
    """(number, line, inside a fenced block)"""
    code = False
    for n, l in enumerate(open(path, encoding='utf-8'), 1):
        fence = l.lstrip().startswith(('```', '~~~'))
        if fence: code = not code
        yield n, l.rstrip('\n'), code or fence


@functools.lru_cache(None)
def anchors(path):
    return {slug(m[1]) for _, l, code in lines(path) if not code for m in [re.match(r'#{1,6} (.*)', l)] if m}


def links(line, path):
    """(text, target relative to the root of the note, anchor) for each local link of a line"""
    math = []
    line = re.sub(r'\$`[^`]*`\$|\$[^$]*\$', lambda m: math.append(m[0]) or '\0%d\0' % (len(math) - 1), line)
    for text, url in re.findall(r'\[((?:[^\[\]]|\[[^\]]*\])*)\]\(([^)\s]+)\)', line):
        if re.match(r'[a-z]+:', url): continue
        p, _, a = url.partition('#')
        yield re.sub(r'\0(\d+)\0', lambda m: math[int(m[1])], text), os.path.relpath(os.path.join(os.path.dirname(path), p) if p else path, ROOT), a


def outline():
    """Chapters > sections > sequence of [tell, id]; for each told id the material linked from its section."""
    chapters, material, at = [], {}, {}
    for i, s in json.load(open(HERE + '/told.json', encoding='utf-8')).items(): at.setdefault(s, []).append(['tell', i])
    for f in pages():
        name = os.path.basename(f)[:-3]
        if name in GENERATED: continue
        ch = cur = up = dict(id=name, title=name, sections=[])
        if name in at: ch['seq'] = at.pop(name)
        for _, l, code in lines(f):
            if code: continue
            m = re.match(r'(#{1,4}) (.*)', l)
            if m and len(m[1]) == 1: ch['title'] = m[2].strip()
            elif m and len(m[1]) == 4 and name + '#' + slug(m[2]) not in at: cur = up      # part of the section above, unless an idea is told here
            elif m:
                cur = dict(id=name + '#' + slug(m[2]), title=m[2].strip()); ch['sections'].append(cur)
                if cur['id'] in at: cur['seq'] = at.pop(cur['id'])
                if len(m[1]) < 4: up = cur
            for text, p, _ in links(l, f):
                if p.startswith(('formulas/', 'proofs/', 'code/', 'go/', 'bench/', 'examples/', 'writeup/arguments/')):
                    for how, i in cur.get('seq', []):
                        if [text, p] not in material.setdefault(i, []): material[i].append([text, p])
        chapters.append(ch)
    assert not at, 'told.json names sections that do not exist: ' + ' '.join(at)
    return chapters, material
