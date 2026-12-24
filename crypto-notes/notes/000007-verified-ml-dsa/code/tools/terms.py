#!/usr/bin/env python3
"""Numbers of the README and the paper that follow from the parameters by arithmetic. Constants of the theorems are read from the Lean files, and the core-SVP estimates are computed by the script of note 000012."""
import os, re, sys
from fractions import Fraction as F
from math import comb, log2, sqrt
NOTE = os.path.dirname(os.path.abspath(__file__)) + '/../..'; q = 8380417
sys.dont_write_bytecode = True; sys.path.insert(0, NOTE + '/../000012-pq-zcash/code/shared')
from lattice_size import core_svp, lwe_block, sis_block_linf
lean = lambda s, f, r: re.search(r, open(f'{NOTE}/lean/{s}/{f}.lean', encoding='utf8').read()).groups()
lg = lambda x: log2(F(x).numerator) - log2(F(x).denominator)
N, n, qH = 2**10, 2**64, 2**64      # keys, further calls and hash queries in the tables
blocks = lambda b: -(-b // 64)
for s, k, l, eta, tau, g1, g2, ct in ((44, 4, 4, 2, 39, 2**17, (q - 1) // 88, 32), (65, 6, 5, 4, 49, 2**19, (q - 1) // 32, 48), (87, 8, 7, 2, 60, 2**19, (q - 1) // 32, 64)):
    b = tau * eta; z, z1 = max(g1 - b, 2 * g2 + 1 + 2**12 * tau), max(2 * (g1 - b), 4 * g2 + 2); z2 = max(z1, z + g2)
    assert int(lean(s, 'Problems/Defs', r'x\.z n ≤ (\d+)')[0]) == z == int(lean(s, 'Target/Std', r'def zeta : Nat := (\d+)')[0]) and int(lean(s, 'Signer/Stmt', r'natAbs ≤ (\d+)')[0]) == z2
    print(f"{s}: zeta {z:,}, zeta' {z1:,}, zeta* {z2:,} ({100 * (z2 / z1 - 1):.0f}% above zeta'); tau 2^12 < gamma2: {tau * 2**12 < g2}")
    b1, b2 = (sis_block_linf(256 * k, 256 * (k + l), q, x) for x in (z1, z2))
    if z2 > z1:
        print(f"{s}: MSIS, block size {b1} at zeta' and {b2} at zeta*; difference in core-SVP bits {core_svp(b1 - b2):.1f}, quantum {core_svp(b1 - b2, True):.1f}")
    a = int(lean(s, 'Signer/Stmt', r'q \+ 2 \^ (\d+) \* \(k \+ n \+ 1\)')[0]); c = qH + 2**a * (N + n + 1)
    last = 2 * F(qH**2, 2**254); quantum = 2 * (F(c, 2**255) + F(c**2, 2**396) + F(c**3, 2**448)) + last
    print(f'{s}: log2, all queries {lg(c):.1f}; terms for one key, classical {lg(F(c, 2**255) + F(c**2, 2**510)):.1f}, quantum {lg(quantum):.1f}, its last term {lg(last):.1f}')
    terms = lambda x, y, keys: (lambda c: keys * (2 * (F(c, 2**255) + F(c**2, 2**396) + F(c**3, 2**448)) + 2 * F(y**2, 2**254)))(x + 2**a * (keys + n + 1))
    print(f'{s}: log2, hash queries from which the quantum terms are above 1 with none superposed: ' + ', '.join(f'{next(j for j in range(300) if terms(2**j, 0, keys) >= 1)} on {name}' for keys, name in ((N, '2^10 keys'), (1, 'one key'))) + f'; the collision term q^3 / 2^510 alone on 2^10 keys {(510 - lg(N)) / 3:.0f}')
    C = comb(256, tau) * 2**tau
    print(f'{s}: log2, challenges {lg(C):.1f}; guessing one with all queries {lg(F(c, C)):.1f}, all superposed {lg(F(c**2, C)):.1f} (0 at {lg(C) / 2:.1f} queries), 2^64 superposed {lg(F(qH**2, C)):.1f}; '
          f'its sum over the keys is 1 at {lg(F(C, N)):.1f} classical and, doubled, {lg(F(C, 2 * N)) / 2:.1f} superposed queries')
    phi = F(*map(int, lean(s, 'Params', r'factor : Rat := (\d+) / (\d+)')))
    print(f'{s}: log2, guessing in the shuffle form, with its factor: classical {lg(phi * (c + 1) / C):.1f}, quantum {lg(phi * (2 * c + 1)**2 / C):.1f}, with 2^65 superposed {lg(phi * ((2 * qH)**2 + 2 * c + 1) / C):.1f}')
    # The number of keys, at 2^64 calls and 2^64 hash queries, in steps of a tenth of a bit.
    keys = lambda f: next(j for j in range(2000) if (lambda x: f(x, qH + 2**a * (x + n + 1)))(int(2**(j / 10))) >= 1) / 10
    print(f'{s}: log2, keys from which the sum of the floors is above 1: classical {keys(lambda x, c: x * F(c, C))}, doubled with 2^64 superposed {keys(lambda x, c: 2 * x * F(c + qH**2, C))}, '
          f'doubled with all superposed {keys(lambda x, c: 2 * x * F(c**2, C))}, the last two in the shuffle form {keys(lambda x, c: 2 * x * phi * (2 * c + 1 + 4 * qH**2) / C)} and {keys(lambda x, c: 2 * x * phi * (2 * c + 1)**2 / C)}; '
          f'the sum of the terms: classical {keys(lambda x, c: x * (F(c, 2**255) + F(c**2, 2**510)))}, quantum {keys(lambda x, c: terms(qH, qH, x))}, birthday term {keys(lambda x, c: x * F(2 * c**2, 2**(8 * ct)))}')
    print(f'{s}: log2, birthday term 2 q^2 / 2^{8 * ct} of the direct form: equals q / 2^255 at {8 * ct - 256}, its sum over the keys is 1 at {(8 * ct - 1 - lg(N)) / 2}')
    pK, pS = (F(1, 2**int(lean(s, 'Params', x + r'Bits : Nat := (\d+)')[0])) for x in ('key', 'call')); c0 = 3 * 2**a
    print(f'{s}: log2, bound of answers for one key, one call and no hash query {lg(pK + c0 * pS + F(c0**2, 2**240)):.1f}')
    miss = lambda hashes, keys, calls: (lambda c: keys * (pK + c * pS + F(c**2, 2**240)))(hashes + 2**a * (keys + calls + 1))
    first = lambda f: next(j for j in range(200) if f(2**j) >= 1)
    for keys, name in ((N, '2^10 keys'), (1, 'one key')):
        print(f'{s}: log2, the bound of answers on {name} is above 1 from {first(lambda x: miss(0, keys, x))} calls, {first(lambda x: miss(x, keys, 0))} hash queries or {first(lambda x: miss(4 * x, keys, 0))} calls of the permutation')
    print(f'{s}: log2, the bound of answers is above 1 from {first(lambda x: miss(0, x, 0))} keys with no further call and no query')
    m = lwe_block(256 * l, 256 * k, q, sqrt(eta * (eta + 1) / 3)); cl, qu = round(core_svp(m)), round(core_svp(m, True))
    # The weak form rests on MLWE and on SelfTargetMSIS, here priced as SIS at zeta, and the strong form also on MSIS at zeta*.
    b0 = sis_block_linf(256 * k, 256 * (k + l + 1), q, z); weak, strong = ((core_svp(min(x), True) - 20) // 2 for x in ((m, b0), (m, b0, b2)))
    print(f'{s}: block sizes, MLWE {m}, SIS at zeta {b0}, MSIS at zeta* {b2}; log2, core-SVP for MSIS at zeta* {core_svp(b2):.1f}, quantum {core_svp(b2, True):.1f}')
    print(f'{s}: log2, core-SVP for MLWE {cl}, quantum {qu}; erased runs of all calls {lg(n * 2**26):.0f} at 2^26 units, {lg(n * 2**39):.0f} at 2^39')
    # A solver runs the adversary, so its time is at least the number of hash queries. rate: log2 of the sum over the keys and problems of 1 / estimate, doubled by
    # theta = 1 for quantum solvers; time + rate is the bound if an advantage is time / estimate.
    rate = lambda x, Q: lg(N) + Q + log2(sum(2**-core_svp(i, Q) for i in x)); forms = [(x, Q) for Q in (False, True) for x in ((m, b0), (m, b0, b2))]
    ends = next(j for j in range(300) if N * (F(2**j, 2**255) + F(4**j, 2**510)) >= 1)
    print(f'{s}: log2, classical weak, strong, quantum weak, strong: least estimate ' + ', '.join(f'{core_svp(min(x), Q):.1f}' for x, Q in forms)
          + '; time at which the sum of time / estimate on 2^10 keys is 1: ' + ', '.join(f'{-rate(x, Q):.1f}' for x, Q in forms) + f'; the classical terms pass 1 at {ends} hash queries')
    print(f'{s}: log2, that sum for the erased runs: ' + '; '.join(f'at 2^{t} ' + ', '.join(f'{t + rate(x, Q):.1f}' for x, Q in forms) for t in (90, 103)))
    print(f'{s}: log2, one polynomial of sampledQ: multiplications for an evaluation {lg(2 * c):.0f}, for the 2^64 queries {lg(2 * c * qH):.0f}, in all {lg(2 * c**2):.0f}; '
          f'bits of the coefficients, 2^19 each, {lg(2 * c * 2**19):.0f}; 2^20 q^2 does not exceed the least quantum estimate up to {weak:.0f} in the weak form and {strong:.0f} in the strong form')
    # All polynomials. A superposed query on up to 30 kB evaluates the three tables and levels 9 to 19 of the oracle. A call reads tables and hashes its message
    # twice, at level j. A product of elements of 2^i bits takes 2^i operations, or r^i in the tower with r products a level.
    j = (17 * (2**31 + 64) + 134 - 1).bit_length(); tables = 2**19 + 23 * 2**14 + 2**12; each = max(tables + 2**20, tables + F(2 * 2**j, 2**a)); low = core_svp(min(m, b0, b2), True)
    most = lambda f, est: max(i for i in range(200) if lg(f(2**i)) <= core_svp(est, True)); both = lambda f: f'{most(f, min(m, b0))}, strong {most(f, min(m, b0, b2))}'
    print(f'{s}: log2, all polynomials, messages of 2^31 bytes at 2^{j} bits an element: total at most {lg(2 * each):.1f} + 2 log2 q; 2^22 q^2 is within the estimate up to {both(lambda x: 2**22 * x**2)}')
    print(f'{s}: log2, largest table in the tower, within the estimate up to {both(lambda x: 2 * x**2 * 4**19)} at 4 products a level; total, and with messages of 2^31 bytes, '
          + ', '.join(f'{lg(2 * c**2 * r**19):.0f} and {lg(2 * c * (c * r**19 + 2 * n * r**j)):.0f} at {r}' for r in (4, 5)))
    if (room := low - lg(2 * c)) > lg(c * each):
        print(f'{s}: log2, bytes of hash inputs below the least estimate: {int(room - lg(68))} in all, {int(room - lg(68 * qH))} in each of 2^64 queries; at 4 products a level '
              f'{int(lg(F(2**int(room / 2), 17)))} in one query, {int(lg(F(2**int((room - 64) / 2), 17)))} in each of 2^64')
    mean = float(re.search(rf'^{s}: .*mean attempts ([\d.]+)', open(NOTE + '/code/tools/empty-keys.txt').read(), re.M)[1])
    print(f'{s}: log2, scans of the programmed points by 2^64 queries: at most {lg(qH * 1024 * n):.0f}, at the mean number of attempts {lg(qH * n) + log2(mean):.1f}')
    f = qH + int(lean(s, 'Params', r'permCalls : Nat := (\d+)')[0]) * (N + n + 1) + (64 * n + 64) // 136
    print(f'{s}: log2, term of the sponge {lg(F(f + 1, 2**254) + F((f + 1)**2, 2**509)):.1f}; generic bound for capacity 256 at this count {lg(F(f * (f + 1), 2**257)):.1f}')
    d = log2(12) + 1.5 * lg(qH + 2 * (f - qH))      # note 000012: 12 s^(3/2) / 2^(c/2), with a hash of j blocks charged 2j - 1
    print(f'{s}: log2, quantum bound of note 000012 with the calls of the entry points: capacity 256 {d - 128:.1f}, its square {2 * (d - 128):.1f}; capacity 512 {d - 256:.1f}')
    (cells,), (depth,), (rounds, steps) = (lean(s, 'Target/ShuffleLevel', r) for r in (r'cells : Nat := 2 \^ (\d+)', r'depth : Nat := 2 \^ (\d+)', r'Fin cells\) (\d+) (\d+)'))
    print(f'{s}: one oracle, factor {float(phi)}, slots / strings {comb(256, tau) * 2**(tau + int(cells) + int(depth)) / 2**(8 * ct):.3f}, '
          f'{int(rounds):,} rounds, at most {int(steps) + 1} shuffles')
    # Two evaluations of the shuffle for each call in superposition, one for H and one for the table of streams.
    count = lambda r: int(re.search(r + r'.*: (\d+) =', open(f'{NOTE}/lean/{s}/counts.txt').read())[1])
    once, twice, scan = count('round bits for a classical'), count('round bits for a quantum'), count('gates to scan'); bits = (C * 2**(int(cells) + int(depth))).bit_length()
    print(f'{s}: log2, shuffle form, rounds on numbers of {bits} bits and gates for the list without quantum RAM: ' + ', '.join(f'{lg(2 * x * twice):.1f} and {lg(2 * x * scan):.1f} for {name}'
          for x, name in ((qH, '2^64 superposed calls'), (c, 'all'))) + f'; rounds of classical evaluations {lg(2 * c * once):.1f}; quantum core-SVP for SIS at zeta {core_svp(b0, True):.1f}')
    print(f'{s}: log2, shuffle form, time at which the doubled sum of factor * time / estimate on 2^10 keys is 1: {core_svp(b0, True) - lg(2 * N * phi):.1f}; classical evaluations at two gates a bit {lg(2 * c * once * 2 * bits):.1f}')
    # The simulator of the sponge: 544 steps for each block of a path, at most 2^9 + B' / 136 blocks and at most j at call j.
    work = lambda B: (lambda L: 544 * (L * (L + 1) // 2 + L * (qH - L)))(min(2**9 + B // 136, qH))
    past = lambda est: next((str(j) for j in range(200) if lg(work(2**j)) > core_svp(est)), 'none')
    print(f"{s}: log2, simulator of the sponge for 2^64 calls: {lg(work(64)):.1f} for short messages, {lg(work(2**31)):.1f} at 2^31 bytes, {lg(work(2**199)):.1f} at most; "
          f"bytes from which it is above the classical estimate for MSIS {past(b2)}, for MLWE {past(m)}; from which the sum of time / estimate on 2^10 keys is above 1, strong, weak: "
          + ', '.join(next((str(j) for j in range(200) if lg(work(2**j)) + rate(x, Q) > 0), 'none') for x, Q in forms[1::-1]))
    # Note 000003 reads at most 272 bytes for c; A is recomputed from 1,008 bytes an entry.
    sign, key = 1024 * blocks(272), k * l * blocks(1008); more = sign * n + key * N
    print(f'{s}: addresses of note 000003, {sign:,} queries a signature and {key} a key; all queries grow by {100 * more / c:.2f}%')
print(f'log2, generic bound for capacity 256 after 2^64 calls, m (m + 1) / 2^257: {lg(F(qH * (qH + 1), 2**257)):.1f}')
d = log2(12) + 1.5 * lg(qH) - 128
print(f'log2, quantum bound of note 000012 for capacity 256 after 2^64 calls, 12 m^(3/2) / 2^128: {d:.1f}, its square {2 * d:.1f}')
# The measured work of the reductions, from the records of cost.sh and reduce.sh. The paper has to print these ranges.
span = lambda v, f: f'{f(min(v))} to {f(max(v))}'
runs = {p[0]: [(r.split()[0], [int(x) for x in r.split()[2:]]) for r in p[1:] if ' same ' in r] for p in (t.splitlines() for t in open(NOTE + '/lean/tools/cost.txt').read().split('ML-DSA-')[1:])}
calls = [x for name, rows in runs.items() if 'again' not in name for _, x in rows]; assert max(x[3] for x in calls) < 2**26
slower = [dict(rows)['sign'][9] / runs[name.replace('1 again', '2')][1][1][9] for name, rows in runs.items() if 'again' in name]
times = {}
for part in re.split(r'^# ', open(NOTE + '/lean/tools/reduce.txt').read(), flags=re.M)[1:]:
    for what, ms in re.findall(r'^  (sign|forgery|difference).* (\d+) ms$', part, re.M):
        times.setdefault(part.startswith('leaky') if what == 'sign' else 'after', []).append(int(ms))
seconds = lambda v: f'{min(v) // 1000} to {-(-max(v) // 1000)}\\,s'
measured = [f'{len(calls)} calls', span([x[5] / x[4] for x in calls], '{:.1f}'.format) + ' times as many events', span([(x[8] + x[9]) / x[7] for x in calls], '{:.1f}'.format) + ' times the time of the model',
            span(slower, round) + ' times slower', 'signing call takes ' + seconds(times[True]), seconds(times[False]) + ' with the erased run', 'forgery takes ' + seconds(times['after'])]
print('measured: ' + '; '.join(measured))
paper = open(NOTE + '/writeup/4-basis.tex').read(); assert all(x in paper for x in measured), 'writeup/4-basis.tex lacks one of these'
