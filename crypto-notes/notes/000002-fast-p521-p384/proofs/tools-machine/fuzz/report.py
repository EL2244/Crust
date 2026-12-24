#!/usr/bin/env python3
"""report.py FOUND.jsonl [N]: the texts that differ, by class (ways, first difference), with N examples of each; fails if there is one.
Set aside and counted are the differences from which nothing false could be proved (README.md gives the reasons)."""
import collections, json, re, sys
ASIDE = [      # name, what the text has, what the difference says
    ('another spelling', '', 'spelled'),
    ('a warning on a comment or the size of a nop', '', r".*(within block comment|using default for .nop')"),
    ('a warning on padding', r'\.(skip|zero|p2align)\b', r'.*(repeat count is|truncated to)'),
    ('padding of other bytes', '', 'padding of other bytes'),
    ('NOPs behind a label', '', 'NOPs behind a label'),
    ('NOPs behind a call', '', 'NOPs behind a call'),
    ('a displacement that the linker refuses', '', r'(?s)no comparison: .*relocation truncated to fit'),
    ('data without a label', '', r'block \d+ has no label'),
]
shape = lambda s: re.sub(r'_\d+', '', re.sub(r'0x[0-9a-f]+|\b[0-9a-f]{2}\b|\d+', '#', re.sub(r'%[xyz]mm\d+', lambda m: m[0][:2], s)))
by, aside = collections.defaultdict(list), collections.Counter()
for l in open(sys.argv[1]):
    x = json.loads(l)
    why = lambda d: next((k for k, (_, t, s) in enumerate(ASIDE) if re.search(t, x['text'] + '\n' + x['data'], re.M) and re.match(s, d)), None)
    ds = [(w, d) for w, l in x['ways'].items() for d in l if why(d) is None or d == 'timed out']
    if not ds: aside[ASIDE[max(why(d) for l in x['ways'].values() for d in l)][0]] += 1
    elif not x['meaning'] and 'timed out' not in dict(ds).values(): aside['no meaning in the model'] += 1
    else: by[' '.join(dict.fromkeys(w for w, _ in ds)), shape(ds[0][1]).split(',')[0][:40]].append((x, ds))
print('set aside:', ', '.join('%s %d' % e for e in sorted(aside.items())))
for k, v in sorted(by.items(), key=lambda e: -len(e[1])):
    print(len(v), k)
    for x, ds in sorted(v, key=lambda e: len(e[0]['text'] + e[0]['data']))[:int(sys.argv[2]) if sys.argv[2:] else 2]:
        print('     ', repr(x['text']), repr(x['data']) * ('1, 2, 3, 4' not in x['data']), '|', '; '.join('%s: %s' % (w, d[:100]) for w, d in list(dict(ds[::-1]).items())[:2]))
print('left:', sum(map(len, by.values())))
sys.exit(bool(by))
