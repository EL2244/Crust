"""Round errors of the shapes in search.out, by Theorem 1 of the BLAKE3 wallet proof, in exact rationals."""
import os

here = os.path.dirname(os.path.abspath(__file__))
source = open(os.path.join(here, '../../../short-proofs/blake3-leaf-proof/shapes.py')).read()
exec(source[:source.index("\nS=")])  # the definitions of lg, table and G, without that script's own list

for line in list(open(os.path.join(here, 'search.out')))[1:]:
    k, shape = line.split()[0], line.split()[4]
    levels = (shape.count(',') - 6) // 4
    worst = lambda M: max(error for _, error in table(shape, [M] * levels)[0])
    rounds = table(shape, [min(G, key=worst)] * levels)[0]
    print(k, shape, 'least %.2f:' % lg(max(e for _, e in rounds)), ' '.join('%s %.1f' % (a, lg(e)) for a, e in rounds))
