#!/usr/bin/env python3
"""a64_classes.py FILE.S..: the kinds of instructions in AArch64 files, as a64.tsv names them."""
import collections, re, sys
def kind(line):
    mn, _, rest = line.partition(' ')
    if mn in ('FASTP_ADR', '.inst'): return line if rest[0] == '0' else mn
    ops = re.sub(r'\[[^\]]*\]!?(, *[#x]\S+)?$', 'M', rest) if re.match(r'ld|st|prfm', mn) else rest
    first = ops.split(',')[0].strip()
    if mn.startswith('b.'): return 'b.cond'
    if re.match(r'(ld|st)[1-4]$', mn): return mn + (' one' if '}[' in ops else ' many')
    if re.match(r'ld|st', mn): return mn + (' vector' if first[0] in 'bhsdq' else ' general') * (first[0] != '{') + (' index' if re.search(r'\[\w+, *[xw]', rest) else '')
    if mn in ('mrs', 'msr'): return mn
    if not re.search(r'\b[vbhsdq]\d', ops):
        return mn + (' immediate' if re.match(r'([^,]+, *){1,2}#?-?\d', ops) and mn not in ('tbz', 'tbnz') else ' extended' if re.search('[us]xt', ops) else '')
    mn = mn if mn in ('zip2', 'uzp2', 'trn2') else mn.rstrip('2')
    return mn + ' vector' + (' general' if re.search(r'\b[xw](\d|zr)', ops) else ' element' if '[' in ops else ' scalar' if first[0] != 'v' and mn[-1] != 'v' else
                             ' immediate' if re.match(r'[^,]+, *#', ops) else ' zero' if mn[:2] == 'cm' and ops.endswith('#0') else '')
if __name__ == '__main__':
    seen = collections.Counter(kind(l) for f in sys.argv[1:] for l in re.findall(r'^ +((?:[a-z]|\.inst|FASTP_ADR).*?) *(?://.*)?$', open(f).read(), re.M))
    for k in sorted(seen): print(k, seen[k], sep='\t')
