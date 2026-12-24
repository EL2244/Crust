# certify.py shapes.txt [certified.h] : the bits of the sample, projection and position rounds of each shape, for uniform
# challenges and rounded upward in the error. A line is: name, shape, rows. The header lists the shapes that reach the target.
import os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../shared/flat-proof'))
from math import log2
from multiprocessing import Pool
from list_test_bound import Cert, U, Lo, two, bits


def certify(line):
    name, shape, rows = line.split()
    J, q, tx, d, samples, a, gq, _, log_kappa, gg = map(int, shape.split(',')[:10])
    n, H = tx % 32 << d, d + (tx % 32 - 1).bit_length()
    k, w = (4 * J << log_kappa) + 1, -(-int(rows) // 4)
    target = 125 + gg
    c = Cert(n, k, a, 32, 4, 1, w, target - gg, pack=1, iid=1)
    pin = U.add(*c.pin(samples))
    ok = c.s0 == 3 and pin <= two(Lo, -target) and (a - 1)**q << target <= 1 << gq + q * H
    text = '%s %s n %d k %d t0 %d target %d samples %.2f projection %.2f positions %.2f' % (
        name, ok, n, k, c.t0, target, bits(pin), gg + bits(c.proj), gq + q * (H - log2(a - 1)))
    return ok, (n, k, a, w, target - gg, samples, 1, gg - 3, q, tx, d, gq), text


if __name__ == '__main__':
    results = Pool().map(certify, open(sys.argv[1]).readlines())
    print(*[r[2] for r in results], sep='\n')
    if sys.argv[2:]:
        rows = ''.join(',\n{' + ','.join(map(str, r[1])) + '}' for r in results if r[0])
        open(sys.argv[2], 'w').write('static const int CERT[][12]={{}' + rows + '}; // written by certify.py\n')
