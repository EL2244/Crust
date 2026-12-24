# Compares the constraints of H in rows.py with those of the program in code/sets/pruned-epoch-nonspend, read from
# standard input:
#   ../../sets/pruned-epoch-nonspend/bin/child-reference-16384 4 12 "0,56,16,19;4,36,16,16;4,25,16,17:8,8" 4 r | python3
#   compare_rows.py
import sys
from rows import rows

AX = 240  # the program numbers half words from word 240
terms, lanes, node, adders = [], [], {}, []


def operand(x):
    """A set of (half word, rotation right), as in rows.py."""
    return set() if x < 0 else node[x] if x in node else {(2 * AX + x, 0)}


for line in sys.stdin:
    f = line.split()
    if f[0] in 'ABC':
        terms.append((f[0], int(f[1]) + 16 * int(f[2]), int(f[3]), int(f[4], 16), *map(int, f[5:])))
    elif f[0] == 'in':
        lanes.append(list(map(int, f[2:])))
    elif f[0] == 'node':
        i, x, y, r = map(int, f[1:])
        node[i] = {(h, (s + r) % 32) for h, s in operand(x) ^ operand(y)}
    elif f[0] == 'add':
        adders.append((int(f[1]) - 96, operand(int(f[2])), operand(int(f[3]))))
T, A, IN = rows(0, [1, 2, 3, 4], None)
print('terms', len(terms), 'equal', sorted(terms) == sorted(T))
print('adders', len(adders), 'equal', adders == sorted(A, key=lambda a: a[0]))
print('inputs of the Keccak calls equal', lanes[:15] == IN)
