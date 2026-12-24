#!/usr/bin/env python3
"""Drops one check, hash input or weight at a time, in prover and verifier alike, and runs the tests."""
import os
import shutil
import subprocess
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

here = Path(__file__).resolve().parent
check = lambda name, condition: (name, 'check.h', condition, 'false')
weight = lambda name, code: (name, 'system.h', '4 + COPIES);\n', '4 + COPIES);\n%s;\n' % code)
round1 = lambda name, code: (name, 'system.h', 'PSI1_ELEMS);\n', 'PSI1_ELEMS);\n%s;\n' % code)
mutants = [
    ('(D) for message %d' % (i + 1), 'check.h', 'bad |= DIGESTS', 'bad |= i == %d ? 0 : DIGESTS' % i) for i in range(4)
] + [
    check('bound S_c', 'first + second + low + tops > SC2'),
    check('bound H', 'norm > (u128)H_BOUND * H_BOUND'),
    check('bound beta', 'z2 > BETA2'),
    check('bound eta', '(u64)std::abs(c) > ETA'),
    check('ct h_f of a bit block', 'x[0] != (i64)BLOCK[f].bound2'),
    check('ct h_f of a digit block', 'x[0] > (i64)BLOCK[f].bound2'),
    check('cap beta_h', 'z2 > BETA_TIGHT2'),
    check('cap on the first group', 'first > FIRST_CAP'),
    check('cap on the second group', 'second > SECOND_CAP'),
    check('cap on low digits', 'std::abs(c) > (int)LOW_CAP'),
    check('cap on top planes', '2 * tops > ST'),
    check('sign of ct h_f', 'x[0] < 0'),
    ('(P)', 'check.h', 'bad |= TEST', 'bad |= 0'),
    ('first check of (S)', 'check.h', 'bad |= SUM1', 'bad |= 0'),
    ('second check of (S), last point', 'check.h', 'a < 4; a++)\n    if (psi1', 'a < 3; a++)\n    if (psi1'),
    ('third check of (S)', 'check.h', 'bad |= SUM2', 'bad |= 0'),
    ('last check of (S)', 'check.h', 'bad |= SUM_LAST', 'bad |= 0'),
    ('(O), last row of A', 'check.h', 'r < RANK; r++)\n    if (az', 'r < RANK - 1; r++)\n    if (az'),
    ('(O), at the point', 'check.h', 'bad |= OPEN_POINT', 'bad |= 0'),
    ('(O), at theta', 'check.h', 'bad |= OPEN_THETA', 'bad |= 0'),
    check('cap on the height', 'top->tok.height > HEIGHT_CAP'),
    check('cap on the size', 'top->tok.size > SIZE_CAP'),
    ('omega_j of a cut is fixed', 'check.h', 'w == fixed_poly(w.c)', 'true'),
    ('an image is reduced', 'check.h', 'reduced(x.image.c, DEG)', 'true'),
    ('retry byte in the header', 'system.h', ', w.bytes(&retry, 1)', ''),
    ('image in the header', 'system.h', 'w.residues(x.image.c, DEG), ', ''),
    ('count of ones in the header', 'system.h', ', w.bytes(&x.ones, 4)', ''),
    ('coefficients in the header', 'system.h', 't.write(w);', 't.write(w, false);'),
    ('second token in the header', 'system.h', 't.write(w);', 'tok[0].write(w);'),
    ('state in y_i', 'system.h', 'w.bytes(tok.state, 32), ', ''),
] + [
    ('d_%d in y_%d' % (i, i), 'system.h', 'i * 8 * RANK2);', '(i - (i == %d)) * 8 * RANK2);' % i) for i in range(1, 5)
] + [
    weight('weight of p_1', 'preimage[0][0] = Poly{}'),
    weight('weight of p_4', 'preimage[3][1] = Poly{}'),
    weight('first weight of a row of a digest', 'digest[1][4][0] = K()'),
    weight('second weight of a row of a digest', 'digest[2][8][1] = K()'),
    weight('weight of (P)', 'test = K()'),
    weight('weight of the first check of (S)', 'sum1 = K()'),
    weight('weight of the third check of (S)', 'sum2 = K()'),
    weight('weight of clause (G)', 'last = K()'),
    weight('weight of (O), at the point', 'at_point = Poly{}'),
    weight('weight of (O), at theta', 'at_theta = Poly{}'),
    weight('weight of the symbol', 'symbol = Poly{}'),
    weight('weight of a copy of psi_1', 'copy[3] = K()'),
    weight('weight of a copy of h_f, digits', 'copy[4 + TOP] = K()'),
    weight('weight of a copy of h_f, bits', 'copy[4 + PAYLOAD] = K()'),
    round1('weight of a row of (O)', 'gamma_a[1][5] = Poly{}'),
    round1('omega_f of a digit block', 'omega_block[3] = Poly{}'),
    round1('omega_f of the top planes', 'omega_block[TOP] = Poly{}'),
    round1('omega_f of a bit block', 'omega_block[10] = Poly{}'),
    ('weight of the image', 'system.h', 'g.polys(6, &image_weight, 1);', 'image_weight = Poly{};'),
    ('weight of the count of ones', 'system.h', 'ones_tau = power * tau', 'ones_tau = K()'),
    ('one power of tau', 'system.h', 'tau[e] = power = power * tau', 'tau[e] = (power = power * tau) * (e != 9)'),
    ('distinct powers of tau', 'system.h', 'tau[e] = power = power * tau', 'tau[e] = power = tau'),
    ('own powers of tau for each slot', 'system.h', 'slot[I].child = children[I];',
     'slot[I].child = children[I], power = K(1);'),
    ('own weights for each slot', 'system.h', '7 + 2 * I', '7'),
    ('own fold challenge for each column', 'system.h', 'fold_challenge(j)', 'fold_challenge(0)'),
]


def run(mutant):
    name, file, old, new = mutant
    with tempfile.TemporaryDirectory() as folder:
        for f in [*here.glob('*.h'), here / 'tests.cpp']:
            shutil.copy(f, folder)
        text = (here / file).read_text()
        assert text.count(old) == 1, name
        Path(folder, file).write_text(text.replace(old, new))
        subprocess.run('g++ -std=c++17 -O3 -march=native -mprefer-vector-width=512 -DSYMBOLS=1 -I"$BLAKE3" '
                       'tests.cpp "%s"/bin/blake3*.o -o tests' % here, shell=True, cwd=folder, check=True)
        return subprocess.run(['timeout', '900', './tests'], cwd=folder, capture_output=True).returncode != 0


with ThreadPoolExecutor(min(10, os.cpu_count())) as pool:
    caught = list(pool.map(run, [('nothing', 'check.h', 'bad |= TEST', 'bad |= TEST')] + mutants))
print('Unchanged code:', 'tests fail' if caught[0] else 'tests pass')
if caught[0]:
    raise SystemExit(1)
for mutant, c in zip(mutants, caught[1:]):
    print('  %-40s %s' % (mutant[0], 'caught' if c else 'MISSED'))
print('%d of %d caught' % (sum(caught[1:]), len(mutants)))
