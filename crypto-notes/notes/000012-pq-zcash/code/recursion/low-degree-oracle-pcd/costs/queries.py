# Mean numbers of oracle queries: the calls on the cube that node/queries counts, the grinding tries from
# round_errors.out, and the points along the curves.
import re
from math import log2

D = 2048
grinding = dict(re.findall(r'^(\w+ children, \w+)\n(?:.*\n){4}.*grinding queries (\d+)', open('round_errors.out').read(), re.M))
counts = open('../node/queries.out').read().split('four children')


def show(name, x):
    print('  %-34s %10d = 2^%.2f' % (name, x, log2(x)))


for children, text, groups, nodes, level1 in (('two', counts[0], 25, 28, 16), ('four', counts[1], 51, 58, 32)):
    print(children, 'children')
    curves = groups * (111 * D + 1) + (nodes - 1) * D + 1   # enough points to fix f along every curve
    show('points along the curves', curves)
    for form, n1, arity in (('mergeable', 162500, 5), ('final', 19 * 2 ** 16, 2)):
        prover = int(re.search(r'prover %s (\d+)' % form, text)[1])
        verifier = int(re.search(r'verifier %s (\d+)' % form, text)[1])
        rounds, draws, height = map(int, re.search(form + r': rounds (\d+), with challenges (\d+), .* (\d+)', text).groups())
        grind = int(grinding['%s children, %s' % (children, form)])
        tree3 = n1 * ((level1 - 2 + 7) // 8) + n1 // (arity - 1)   # the simulator hashes all of tree 3
        show(form + ': grinding', grind)
        show(form + ': prover', prover + grind + curves)
        show(form + ': simulator', grind + tree3 + verifier + 1)
        show(form + ': verifier', verifier + 1)
        print('  %s: rounds %d, with challenges %d, lambda %d' % (form, rounds, draws, rounds + height))
signatures = [int(x) for x in re.findall(r'signature (\d+)', counts[0])]
print('hash-based signature: mean of %d runs %d' % (len(signatures), sum(signatures) / len(signatures)))
