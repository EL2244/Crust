#!/usr/bin/env python3
"""Lists the sentences that name a count of calls from which a bound is void, and tests them against the search
among challenges.

A bound that ends at SelfTargetMSIS or at forgery under an ML-DSA key is void once calls near the points that
"voids.py --points" prints. A sentence that names a later point passes if its paragraph, claim or comment names the
search ("named"), if its words are those for named terms or for zero advantages ("terms"), or if voids.txt lists it
with a reason ("listed"). The second way is closed to a sentence whose subject is a bound, and to the claims in
TOPS.txt whose names say forgery or secrecy, but for their clauses on relays and masks. A table of void points
names the search beside it. The scan reads words, so it can miss a sentence. It takes the points for one key and
at factor 1, and it does not count the work of a reduction.

    voids.py            the check
    voids.py --list     every such sentence, with the point of the search that it is compared with
    voids.py --points   the points
"""
import math, os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__))
NOTE = os.path.dirname(os.path.dirname(HERE))
TAU = {44: 39, 65: 49, 87: 60}
SKIP = ('map/', 'lean/run/', 'third_party/', 'results/')

VOID = re.compile(r"\bvoid|\btrivial|vacuous|meaningless|\bempty\b|no content|no bound|says? nothing|tells? nothing"
                  r"|gives? out|\blapses?\b|\bends? (it|the bounds?)\b|ha(s|ve) content"
                  r"|\b(reach\w*|pass\w*|exceed\w*|near\w*|above|over|under|below) (1|one)\b(?![.,]\d| [a-z]*(key|run|part|sign|set))", re.I)
POWER = re.compile(r"(?<![/\d])2\^(\d+(?:\.\d+)?)")
SEARCH = re.compile(r"search(es)? (among|over|on|of|through|in|for|with)\b(?:[^.;|]|\.\d){0,60}challenge(?!s? to a key)|challenge search|guesses of the challenge|plain guessing|generic price of a search|generic search alone|(keys pass 1|chance voids it) sooner|search for a key-only forgery", re.I)
AT = re.compile(r"(?:(?<=,)|\b)(calls|layers|from|at|near|nears|reach\w*|past|beyond|until|to|below|under|or|and|is|pass\w*|exceed\w*|above|of|on)"
                r"( (about|roughly|around|approximately|some|least|latest|most|the|[A-Za-z_]{1,3}( [a-z])? [=≥]|near))* $")
QUANTUM = re.compile(r"quantum|superpos|layers|depth|sequential", re.I)
PRODUCT = re.compile(r"times (their |its |the )?(depth|layers)|(depth|layers) times|product|\bD ?Q\b|\bd(_q)? ?[qn]\b|from D\b|calls times", re.I)
DEPTH = re.compile(r"(?:depth(?: of)?|\bD ?=|\bd(?:_q)? ?=) ?2\^(\d\d)\b|2\^(\d\d) layers", re.I)
OTHER = re.compile(r" ?(steps|gates|moves|runs|keys|blocks|bits|bytes|layers|signatures|batches|units|requests|samples|values|challenges"
                   r"|sessions|messages|attempts|times|core|work|strings|points|entries|matrices|seeds|· |\* |/|[+)] |such |(classical |quantum )?calls (of G|on streams)|trials|in work\b(?! or)|places|machines)", re.I)
TERMS = re.compile(r"\bterms?\b[^.;]{0,120}\b(alone|pass\w*|reach\w*|exceed\w*|sums?|near\w*|above|under|below|over|stay\w*)\b"
                   r"|advantages? (at|of|set to) (zero|0)|zero advantages|\bcontrols?\b|whatever the advantages|\b(loss|step|term|terms|masks)\b[^.;]{0,160}\bvoid|arithmetic alone|whatever the other terms|beside the (advantages|problems|assumptions)", re.I)
FORGERY = re.compile(r"unforgeable|secure|secret(?!\w*finder)|quantum\w*$|stock$|composes$|key_only_counted$")  # claims that name the search in any case
STREAMS = re.compile(r"relay|\bmasks? on")  # counts of calls on streams, and terms in a list of terms
WHOLE = re.compile(r"\b(bounds?|claims?|theorem|(?<!published )forms?)\b( on forgery)?(, [^,;]{0,80},)? (is|are|becomes?|says?)( also| then)? (void|empty|trivial|vacuous|nothing)", re.I)
ZERO = re.compile(r"advantages? (at|of|set to) (zero|0)|zero advantages|\bcontrols?\b|arithmetic alone|whatever the|\bso the bound", re.I)
LINK = re.compile(r"\]\([^)]*\)")
RAISED = str.maketrans('⁰¹²³⁴⁵⁶⁷⁸⁹', '0123456789')


def plain(text):
    text = LINK.sub(']', text).replace('$`', '').replace('`', '').replace('$', '')
    text = re.sub(r"2([⁰¹²³⁴⁵⁶⁷⁸⁹]+)", lambda m: '2^' + m.group(1).translate(RAISED), text)
    text = re.sub(r"2 ?\^ ?\{?(-?[\d.]*\d)\}?|2<sup>([−\d.]+)</sup>", lambda m: '2^' + (m.group(1) or m.group(2)), text)
    return re.sub(r"(/ ?|\\cdot ?)2\^(?=\d)", r"/2^", text)


def challenges(level):
    return math.log2(math.comb(256, TAU[level])) + TAU[level]


def point(level, kind):
    """log2 of the calls at which the search succeeds, for one key; a classical try takes two calls"""
    c = challenges(level)
    if kind == 'classical':
        return c + 1
    if kind == 'product':
        return c
    return c / 2 if kind == 'full' else c - kind


def level_of(path, text):
    for level, pat in ((87, r"ML-DSA-87|[a-z]87\b|Ml87|Mldsa87|[A-Za-z]-87\b"), (44, r"ML-DSA-44|Ml44|Mldsa44|[A-Za-z]-44\b")):
        if re.search(pat, path) or re.search(pat, text):
            return level
    return 65


def blocks(path):
    """(line number, text, the text in which the search may be named): a paragraph, a claim, a comment of a Lean file,
    or a row of figures with its table and the lines around it"""
    text = open(os.path.join(NOTE, path), encoding='utf-8').read()
    if path.endswith('.lean'):
        if not re.search(r'2 ?\^ ?[12]\d\d|2[¹²]', text):
            return
        for m in re.finditer(r"/-[-!]?\s(.*?)-/", text, re.S):
            yield text.count('\n', 0, m.start()) + 1, ' '.join(m.group(1).split()), m.group(1)
        return
    lines = text.split('\n')
    for i, line in enumerate(lines):
        around = line
        if line.startswith('|') and path.endswith('.md') and len(line) < 400:
            a = b = i
            while a > 0 and lines[a - 1].startswith('|'):
                a -= 1
            while b + 1 < len(lines) and lines[b + 1].startswith('|'):
                b += 1
            around = '\n'.join(lines[max(0, a - 4):b + 7])
        yield i + 1, line, around


def late_point(path, claim, s):
    """the latest count of calls near a word for void that lies past the point of the search"""
    found = None
    quantum = QUANTUM.search(s) or QUANTUM.search(claim) or QUANTUM.search(path)
    for m in VOID.finditer(s):
        near = s[max(0, m.start() - 90):m.end() + 170]
        level = level_of(path, near)
        depths = [int(a or b) for a, b in DEPTH.findall(near)]
        end = 0
        for p in POWER.finditer(near):
            before, after, end = near[end:p.start()], near[p.end():p.end() + 40], p.end()
            if OTHER.match(after) or re.search(r"(depth( of)?|(?<!from )\b[Dd](_q)? ?=|cap(s|ped)? (of|at)|up to|work|price of) ?$", before):
                continue
            if not AT.search(before) or p.group(1) == '128' and not (re.search(r"from( about)? $", before) or 'full depth' in after):
                continue  # no point, or the count of calls at which most figures are taken
            if PRODUCT.search(before) or re.match(r' in (work or )?(depth|calls) times', after):
                kind = 'product'
            elif not quantum or after.startswith(' classical') and not re.match(r' classical( calls)? or ', after):
                kind = 'classical'
            else:
                kind = max(depths) if depths else 'full'
            x = float(p.group(1))
            if kind == 'product' and x <= point(level, kind) + 0.5:
                return None  # the product of depth and calls is the limit, and it comes first
            if point(level, kind) + 0.5 < x < 300 and (not found or x > found[2]):
                found = level, kind, x, near
    return found


def files():
    for folder, _, names in sorted(os.walk(NOTE)):
        folder = os.path.relpath(folder, NOTE) + '/'
        if folder.startswith(SKIP) or '/.' in folder or '/target/' in folder or '/Proof/' in folder:
            continue
        for name in sorted(names):
            if name.endswith(('.md', '.lean')) and name != 'THEOREMS.md' or name == 'TOPS.txt':
                yield os.path.normpath(folder + name)


def tables(path):
    """tables with a column or a row of void points: the search is named in the lines around them"""
    lines = open(os.path.join(NOTE, path), encoding='utf-8').read().split('\n')
    for i, line in enumerate(lines):
        if line.startswith('|') and re.search(r"\|[^|]{0,60}\b(void from|passes 1 at)\b(?! a | \d)[^|]{0,40}\|", line):
            a = b = i
            while a > 0 and lines[a - 1].startswith('|'):
                a -= 1
            while b + 1 < len(lines) and lines[b + 1].startswith('|'):
                b += 1
            named = SEARCH.search(plain(' '.join(lines[max(0, a - 6):b + 14])))
            yield path, i + 1, '', 65, 'product', 0, 'table: ' + plain(line)[:120], 'named' if named else ''


def sentences():
    for path in files():
        if path.endswith('.md'):
            yield from tables(path)
        for n, text, around in blocks(path):
            if '2' not in text or not VOID.search(text):
                continue
            claim = text.split(' ', 1)[0] if path.endswith('TOPS.txt') else ''
            for s in re.split(r"(?<=[.;|])\s+", plain(text)):
                found = late_point(path, claim, s)
                if found:
                    state = state_of(claim, s, around)
                    yield (path, n, claim, *found, state)


def state_of(claim, s, around):
    if SEARCH.search(' '.join(plain(around).split())):
        return 'named'
    if WHOLE.search(s) and not ZERO.search(s):
        return ''
    return 'terms' if TERMS.search(s) and not (FORGERY.search(claim) and not STREAMS.search(s)) else ''


PLANTED = [("The bound on forgery, whose terms sum to little, is void from 2^170 quantum calls.", True),
           ("The quantum bound is void from about $`2^{170}`$ calls.", True),
           ("the bound says nothing once depth times calls reach 2 ^ 248", True),
           ("the collision term passes 1 at 2^256 calls", True),
           ("in 2^64 layers the bound is trivial from 2^190 queries", True),
           ("the quantum bound is void at 2^128 calls in full depth", True),
           ("it is empty from about 2^170 classical calls or calls in superposition in full depth", True),
           ("The quantum bound is void from 2^170 calls, and from 2^113 by a search among challenges.", False),
           ("in 2^64 layers the bound is trivial from 2^150 queries", False),
           ("at ML-DSA-87 the bound is empty from 2^250 calls", False)]


def main():
    if '--points' in sys.argv:
        for level in TAU:
            print('ML-DSA-%d: 2^%.1f challenges; classical 2^%.1f, depth 2^40 2^%.1f, depth 2^64 2^%.1f, full depth 2^%.1f'
                  % (level, challenges(level), *(point(level, k) for k in ('classical', 40, 64, 'full'))))
        return 0
    listed = {}
    for row in open(os.path.join(HERE, 'voids.txt'), encoding='utf-8'):
        if row.strip() and not row.startswith('#'):
            path, words, why = row.rstrip('\n').split('\t')
            listed[path, words] = 0
    bad = 0
    for s, late in PLANTED:  # controls
        found = late_point('x', '', plain(s))
        if bool(found and not state_of('X.unforgeable' if 'collision' in s else '', s, s)) != late:
            bad += 1
            print('CONTROL\t%s' % s)
    for path, n, claim, level, kind, p, near, named in sentences():
        keys = [k for k in listed if k[0] == path and (k[1] == claim or k[1] in near)]
        for k in keys:
            listed[k] += not named
        state = named or ('listed' if keys else 'LATE')
        bad += state == 'LATE'
        if state == 'LATE' or '--list' in sys.argv:
            print('%s\t%s:%d\t%s\t%d %s 2^%.0f < 2^%g\t%s' % (state, path, n, claim, level, kind, point(level, kind), p, near))
    for (path, words), used in listed.items():
        if not used:
            bad += 1
            print('UNUSED\t%s\t%s' % (path, words))
    print('voids: %d faults' % bad)
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
