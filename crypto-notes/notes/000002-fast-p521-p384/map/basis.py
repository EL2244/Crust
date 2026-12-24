"""The rule on figures: each figure of a record, and each word that reports a test, a measurement or a comparison of speed, has a source.

A source is an entry of "worth" (its figures are those of "value") or of "basis" (its figures are those of "of", words quoted from the record):
  file   a file of the note, or a list of files; FILE.md#heading is the section under that heading;  rows: in other files, words that select its lines, "a b" for lines with both, a list for several selections
  count  regular expressions whose numbers of matches in the file are further inputs
  calc   arithmetic, several expressions separated by ";", over numbers of the file or of the record; M and S stand for multiplications and squarings
  work   a key of papers.json, for a figure taken from the literature
Each figure of a source must be a number of its file, rounded or scaled, or a result of calc.
Each figure in the prose must be a figure of a source or the cost of a formula that the record names.
"""
import functools, math, os, re
from marks import ROOT, lines, slug

PROSE = 'idea obstacle explain detail status_note brief reason'.split()
WORDS = dict(zip('two three four five six seven eight nine ten eleven twelve thirteen fourteen fifteen sixteen seventeen eighteen nineteen twenty'.split(), range(2, 21)))
UNIT = (r'%|percent|cycles?|operations?|instructions?|micro-op\w*|multiply-adds?|multiplications?|squarings?|reductions?|additions?|doublings?|inversions?|products?|'
        r'rounds?|steps?|divsteps?|iterations?|columns?|passes|moves|slots?|[KMG]i?B|bytes|ms|µs|ns|seconds?|minutes?|hours?|GHz|MHz|lines|times|thousand|million|'
        r'cases|samples|inputs|places|signatures|theorems|tests|vectors|processes|runs')
PARAMETER = r'[- ](bits?|limbs?|words?|lanes?|registers?|way|entry|entries|points?|tables?|teeth|byte\b|fold|ports?)'
NAME = (r'\b(0\.03|0\.3|3)(( ?/ ?|,? and |, | or | to )(0\.03|0\.3|3))* ms\b|P-\d+|IFMA-?\d*|AVX-?\d+\w*|SSE\d|SVE\d|Zen \d( (and|or|to) \d)?|Neoverse [NV]\d|\b[NVM]\d\b|\bL[123]\b|x86-64|A64|AArch64|SHAKE\d+|SHA-?\d+|Keccak-\S+|[A-Za-z]+25519|[A-Za-z]+448|secp\w+|'
        r'\b\d{4}/\d+|\b(18|19|20)\d\d\b(?![,.]\d)|(chapters?|sections?|appendix|figure|table|theorem|lemma|algorithm|alg\.|page|p\.|pp\.|port|ports|round|step|level|case|rule|row|limb|lane|column|bit|word|radix|degree|weight|'
        r'version|gcc|clang|rustc|go|lean|python|fips|rfc|sp|sec|ieee|iso) \d[\d./–-]*((,| and| or| to) \d+\b(?! ?(' + UNIT + r')))*|\b(128|256|512)( (and|or|to) (128|256|512))? bits|\b\w*[A-Za-z_]\d\w*|\b\d+[a-ln-z]\w*|^\s*\d+\. ')
EVIDENCE = (r'\b(measured|measurements?|timed|timings|benchmarked|tried|tested|observed|simulat(ed|ions?)|experiments?|found by (search|trial)|'
            r'checked (numerically|on|in|by|against|for|with|exhaustively)|(was|were|is|are|been|cases) checked|(a|the|our) (search|solver|program) (finds|found|shows|gives)|numerically)\b')
SPEED = r'\b(faster|slower|cheaper|no gain|gains? nothing|nothing is gained|no faster|breaks? even|net (gain|loss\w*)|wins?|loses?|pays? off|is profitable)\b'
PROOF = r'\b(proved|proven|proves|machine-checked|formally verified)\b'
HEDGE = r'\b(would|may|might|could|can|cannot|expected|if|where|wherever|whether|when|unless|should|not been|not (measured|timed|tested|tried|proved)|no (lean )?proof|without proof)\b'
NUMBER = r'\d{1,3}(?:,\d{3})+(?:\.\d+)?|\d*\.\d+|\d+'
COST = r'(?:\d*[IR] ?\+ ?)?\d+M(?: ?\+ ?\d*S)?|\b\d+S\b'


def cost(s):
    m, q = re.search(r'(\d+)M', s), re.search(r'(\d*)S', s)
    return '%dM+%dS' % (int(m[1]) if m else 0, int(q[1] or 1) if q else 0)


def sentences(text):
    text = re.sub(r'```.*?```', '', text, flags=re.S)
    for line in text.split('\n'):
        yield from filter(str.strip, [line] if line.lstrip().startswith('|') else re.split(r'(?<=[.;?]) +(?=[A-Z$(*])', line))


def figures(s, every=False):
    """The figures of a sentence, as written: counts of multiplications, small probabilities, and numbers that are large, fractional or carry a unit."""
    out = []
    def formula(m):
        t = m[1].replace('{,}', ',').replace('\\,', '').replace('\\%', '%')
        out.extend(cost(x) for x in re.findall(COST, t))
        out.extend('2^-' + x for x in re.findall(r'2\^\{-(\d+)\}', t))
        return ' %s ' % t if re.fullmatch(r'[\d.,%]+', t) else ' _ '
    s = re.sub(r'`[^`]*`|\]\([^)]*\)', ' _ ', re.sub(r'\$+`?([^$]+?)`?\$+', formula, s))
    out += [cost(x) for x in re.findall(COST, s)] + ['2^-' + x for x in re.findall(r'2\^\(?[-−](\d+)', s)]
    out += ['2^-' + x for x in re.findall(r'(?:once|one) in (?:about )?2\^(\d+)', s)]
    s = re.sub(r'2\^\(?[-−]?\d+\)?', ' _ ', re.sub(COST, ' _ ', s))
    s = re.sub(NAME, ' _ ', s, flags=re.I)
    every = every or s.lstrip().startswith('|')
    for m in re.finditer(r'(?<![\w.])(%s|%s)\b' % (NUMBER, '|'.join(WORDS)), s, re.I):
        n, rest = m[1].lower(), s[m.end():]
        chain = r'((( ?[-–/±] ?|,? (to|or|and|against|versus|instead of|of the|of) |, )(%s|%s))*)' % (NUMBER, '|'.join(WORDS))
        tail = rest[re.match(chain, rest, re.I).end():]
        unit = re.match(r' ?(%s)(?![\w-])| \w+ (%s)(?![\w-])' % (UNIT, UNIT), tail, re.I)
        if re.match(PARAMETER, tail) and not unit or n in ('384', '521'): continue
        if n in WORDS:
            if unit: out.append(str(WORDS[n]))
        elif unit or every or '.' in n or float(n.replace(',', '')) >= 20: out.append(n.replace(',', ''))
    return [x for x in out if x not in ('0', '1')]


class Cost:
    """m multiplications and s squarings"""
    def __init__(a, m, s): a.m, a.s = m, s
    def __add__(a, b): return Cost(a.m + b.m, a.s + b.s)
    def __sub__(a, b): return Cost(a.m - b.m, a.s - b.s)
    def __mul__(a, k): return Cost(a.m * k, a.s * k)
    __rmul__ = __mul__


@functools.lru_cache(None)
def read(path): return open(os.path.join(ROOT, path), encoding='utf-8', errors='replace').read()


@functools.lru_cache(None)
def section(path, anchor):
    """the text from a heading to the next"""
    out, on = [], False
    for _, l, code in lines(os.path.join(ROOT, path)):
        m = not code and re.match(r'#{1,6} (.*)', l)
        if m: on = slug(m[1]) == anchor
        if on: out.append(l)
    return '\n'.join(out)


@functools.lru_cache(None)
def numbers(text):
    return {float(x) for x in re.findall(r'\d*\.\d+(?:e-?\d+)?|\d+', text)} | {float(x.replace(',', '')) for x in re.findall(r'\d{1,3}(?:,\d{3})+', text)}


def near(figure, x):
    """x, written to the digits of the figure, is the figure; trailing zeros of an integer are not digits"""
    digits = len(figure.partition('.')[2]) if '.' in figure else -(len(figure) - len(figure.rstrip('0'))) * (len(figure) > 2)
    return abs(abs(x) - float(figure)) <= .5000001 * 10 ** -digits


def source(c, e, words, papers):
    """complaints about one source, and the figures that it backs"""
    want, bad = figures(words, 'value' in e), []
    if e.get('work'):
        return ([] if e['work'] in papers else ['unknown work ' + e['work']]), want
    files = [e['file']] if isinstance(e.get('file'), str) else e.get('file', [])
    if not files and not e.get('calc'): return ['no file, calc or work'], []
    text, counted, selected = '', [], False
    for f in files:
        if not os.path.exists(os.path.join(ROOT, f.partition('#')[0])): return [f + ' does not exist'], []
        if os.path.isdir(os.path.join(ROOT, f)): continue
        if '#' in f:
            t = section(*f.split('#'))
            if not t: bad.append(f + ': no such heading')
            text += t + '\n'; continue
        t = read(f)
        counted += [len(re.findall(r, t, re.M)) for r in ([e['count']] if isinstance(e.get('count'), str) else e.get('count', []))]
        if e.get('rows'):
            rows = [e['rows']] if isinstance(e['rows'], str) else e['rows']
            t = '\n'.join(l for l in t.split('\n') if any(all(w in l for w in r.split()) for r in rows))
            selected |= bool(t)
            if t.count('\n') > 120: bad.append('rows select more than 120 lines of ' + f)
        elif want and not e.get('count') and not f.endswith('.formula') and t.count('\n') > 40: bad.append(f + ' without rows')
        text += t + '\n'
    if e.get('rows') and not selected: bad.append('no line matches rows')
    have, costs = numbers(text) | set(counted), {cost(x) for x in re.findall(COST, text)}
    results = []
    for x in filter(str.strip, e.get('calc', '').split(';')):
        if not re.search(r'[-+*/]|min|max|log|sqrt', x): bad.append('calc without an operation: ' + x)
        own = numbers(' '.join([c.get(k, '') for k in PROSE] + [w['what'] + ' ' + w['value'] for w in c.get('worth', [])] + [e.get('note', '')]).replace('{,}', ','))
        for n in numbers(x) - have - own:
            if n > 16 and n not in (32, 64, 100, 128, 256, 384, 512, 521, 1000, 1024): bad.append('%g in calc is in neither the file nor the record' % n)
        try: results.append(eval(x, {'__builtins__': {}}, dict(M=Cost(1, 0), S=Cost(0, 1), log2=math.log2, sqrt=math.sqrt, ceil=math.ceil, floor=math.floor, min=min, max=max, comb=math.comb)))
        except Exception as err: bad.append('calc %s: %s' % (x, err))
    if e.get('calc') and not files and not e.get('note'): bad.append('calc without a file needs a note on what is counted')
    for r in results:
        if isinstance(r, Cost): costs.add('%dM+%dS' % (r.m, r.s)); have |= {r.m + r.s}
    exact = [r for r in results if not isinstance(r, Cost)]
    for g in want:
        if 'M+' in g: ok = g in costs
        elif g[:2] == '2^': ok = float(g[3:]) in have or any(r > 0 and abs(-math.log2(r) - float(g[3:])) < 1 for r in exact)
        else:
            ok = any(near(g, r) or near(g, 100 * r) for r in exact) or any(near(g, x) or near(g, x / 1000) or near(g, x / 1024) for x in have) or \
                any(near(g, 100 * x) or near(g, 100 * (1 - x)) for x in have if 0 < x < 3 and x != int(x)) or \
                g.isdigit() and any(re.search(r'\b%s\b' % w, text, re.I) for w, v in WORDS.items() if v == int(g))
        if not ok: bad.append(g + ' is not in its source')
    return bad, want


def files(c, text):
    """the files behind the figures and the quoted words of a text from the record"""
    f, out = set(figures(text)), []
    for e in c.get('worth', []) + c.get('basis', []):
        if f & set(figures(e.get('value', e.get('of')), 'value' in e)) or e.get('of', '\0') in text:
            out += [e['file']] if isinstance(e.get('file'), str) else e.get('file', [])
    return list(dict.fromkeys(out))


def backed(c, papers):
    """the figures that the sources of a record back"""
    return check(c, papers, True) if c else set()


def check(c, papers, only_figures=False):
    """complaints about one record"""
    bad, backed, quoted = [], set(), []
    prose = [(k, c.get(k, '')) for k in PROSE]
    for x in c.get('formula', []):
        if not x['path'].endswith('.formula') or not os.path.exists(os.path.join(ROOT, x['path'])): continue
        head = '\n'.join(re.findall(r'^(?:cost|rounds|lanes) .*', read(x['path']), re.M))
        k = cost(head)
        backed |= {k, str(sum(map(int, re.findall(r'\d+', k))))} | set(re.findall(r'\d+', head))
    for w in c.get('worth', []):
        b, f = source(c, w, w['value'], papers)
        bad += ['worth "%s": %s' % (w['value'][:40], x) for x in b]; backed |= set(f)
    for e in c.get('basis', []):
        if not any(e['of'] in t for _, t in prose + [('', w['what']) for w in c.get('worth', [])]): bad.append('basis "%s": not quoted from the record' % e['of'][:40])
        b, f = source(c, e, e['of'], papers)
        bad += ['basis "%s": %s' % (e['of'][:40], x) for x in b]; backed |= set(f); quoted.append(e['of'])
    if only_figures: return backed
    for k, t in prose + [('worth', w['what']) for w in c.get('worth', [])]:
        for s in sentences(t):
            f = figures(s)
            lack = [g for g in dict.fromkeys(f) if g not in backed]
            if lack: bad.append('%s: no source for %s in "%s"' % (k, ', '.join(lack), s[:70]))
            if k == 'worth' or any(q in s or s.strip() in q for q in quoted): continue
            plain = re.sub(r'\$[^$]*\$|`[^`]*`', '', s)
            hedged = re.search(HEDGE, plain, re.I)
            m = re.search(EVIDENCE, plain, re.I)
            if m and not f and not re.search(r'\b(not|no|never|without)\b', plain, re.I): bad.append('%s: "%s" without a source in "%s"' % (k, m[0], s[:70]))
            m = re.search(SPEED, plain, re.I)
            if m and not f and not hedged and k != 'obstacle' and not c.get('worth'): bad.append('%s: "%s" without a source in "%s"' % (k, m[0], s[:70]))
            m = re.search(PROOF, plain, re.I)
            if m and not hedged and not (c.get('proof') or c.get('formula')): bad.append('%s: "%s" without a proof in "%s"' % (k, m[0], s[:70]))
    if c['status'] == 'loses' and not (c.get('worth') or c.get('basis') or c.get('proof')): bad.append('loses without a source')
    return bad
