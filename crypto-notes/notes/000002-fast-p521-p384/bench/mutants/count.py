#!/usr/bin/env python3
"""count.py FILE..: totals of the lists of run.sh (plain or .xz) by CPU feature word, and the changes left by the form of the instruction, the first form that fits."""
import collections, lzma, os, re, sys
text = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../code/small/asm/machine_x86_64.S')).read()
behind_fence = set(re.findall(r'\tlfence\n(\w+):', text))
FORMS = [  # name, change, instruction
    ('a word of a table of constants', 'constant', ''),
    ('a fence that paces products, or the test before it', '', r'lfence|kortestb %k0,%k0|test +%r11d,%r11d|je .*<(' + '|'.join(behind_fence) + ')>'),
    ('an address computed by lea', '', 'lea '),
    ('an addition or subtraction with carry', 'dropped|last number', r'(adc|sbb|adcx|adox) '),
    ('a bit in the field that umulh and smulh do not use', 'bit 10', r'[us]mulh\tx'),
    ('now sets the flags', 'bit 29', r'(add|adc|sub|sbc|neg|ngc)\t[xw]'),
    ('no longer sets the flags', 'bit 29', r'(adds|adcs|subs|sbcs|negs|ngcs)\t'),
    ('signed for unsigned, or the reverse', 'bit 29', r'[su](mlal|mull|sra|shr|shl)2?\tv'),
    ('other changes of additions and subtractions with carry', '', r'(adc|sbc|ngc)s?\t'),
    ('a load or a store', '', r'(ld|st)u?[pr1-4]|v?(mov|p?broadcast)\w* .*\('),
    ('a register set to a fixed value', '', r'xor +(%\w+),\1|vp?xor\w* +(%\w+),\2,|mov +[$]|(mov|movi|dup)\t.*(#|[xw]zr)'),
    ('any other', '', '')]
bad = 0
for f in sys.argv[1:]:
    words, forms = {}, collections.Counter()
    for l in (lzma.open if f.endswith('.xz') else open)(f, 'rt'):
        head = re.match(r'== (.*): (\d+) tried, (\d+) left', l)
        if head:
            row = words[head[1]] = collections.Counter(tried=int(head[2]), left=int(head[3]))
            continue
        verdict, *rest = l.split(': ')
        row[verdict] += 1
        if verdict != 'not reached':
            forms[next(n for n, change, op in FORMS if re.match(change, rest[0]) and re.match(op, rest[2]))] += 1
    words['all'] = sum(words.values(), collections.Counter())
    print('#', os.path.basename(f), '\nword: tried, left, of these in other coordinates, instructions not reached')
    for w, r in words.items():
        print(f"{w}: {r['tried']}, {r['left']}, {r['scaled']}, {r['not reached']}")
        bad += r['left'] != r['survives'] + r['scaled']
    print('left, by form')
    for n, *_ in FORMS:
        if forms[n]:
            print(f'{n}: {forms[n]}')
sys.exit(bad)
