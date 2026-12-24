# Builds the prover and runs it. usage: run.py test | run.py time [runs] [nu ...]
# test: hashes against the blake3 module and hashlib, then honest, false and altered proofs at small n with little
# grinding.
# time: the P1 sets at budget 2^32, from ../sizes.out (mode dp) and the polynomial test's sizes.out, on one core.
import ast, hashlib, math, os, statistics as st, subprocess, sys

if sys.argv[1:2] not in (['test'], ['time']):
    sys.exit('usage: run.py test | run.py time [runs] [nu ...]')
here = os.path.dirname(os.path.abspath(__file__))
os.chdir(here)
exe = os.environ.get('PROVER') or here + '/a.out'
if 'PROVER' not in os.environ:
    subprocess.check_call(['g++', '-O3', '-march=native', '-std=c++20', '-fopenmp', 'main.cpp', '-o', exe])
run = lambda *a, **k: subprocess.run([exe, *map(str, a)], capture_output=True, text=True, check=True, **k).stdout


def last(n, a, q):
    return max(0, math.ceil(100 * (128.5 - sum(math.log2(n / (a - i)) for i in range(q)))))


def sets():
    for l in open('../sizes.out'):
        m, B, lam, p = l.split(' ', 3)
        p = ast.literal_eval(p)
        if (m, B, lam) == ('dp', '32', '128') and p['D'] == p['D2']:
            t = p['t']
            while math.gcd(t, p['L']) > 1:
                t += 1
            yield 'pin', p, [p[x] for x in ('w', 'h', 'L', 'eta', 'D', 'k1', 'k2')] + [
                t,
                p['q'],
                last(2 ** p['h'], p['a'] - 1, p['q']),
            ]
    for l in open('../../ligero-polynomial-challenges/sizes.out'):
        B, _, lam, p = l.split(' ', 3)
        p = ast.literal_eval(p)
        if (B, lam) == ('32', '128') and p['L'] * p['D'] <= 128:
            yield 'poly', p, [p[x] for x in ('w', 'h', 'L', 'eta', 'D', 'k', 'e', 'q')] + [
                last(2 ** p['h'], p['a'], p['q'])
            ]


if sys.argv[1] == 'test':
    import blake3

    key = blake3.blake3(b'key', key=bytes(32)).digest()
    lines = run('hash').splitlines()
    bad = len(lines) != 16  # the key, twelve lengths of BLAKE3 and three of BLAKE2s
    for l in lines:
        w = l.split()
        if w[0] == 'blake3':
            h = blake3.blake3(bytes((i + 5) % 251 for i in range(int(w[1]))), key=key)
            bad += (w[2], w[3], w[4]) != (h.hexdigest(), '1', h.digest(2000)[1960:].hex())
        if w[0] == 'blake2s':
            bad += w[2] != hashlib.blake2s(bytes(i % 251 for i in range(int(w[1])))).hexdigest()
    print('hash mismatches', int(bad))
    if bad:
        sys.exit(1)
    for a in [
        'poly 15 12 24 2 5 50 16 5', 'poly 15 10 23 1 5 20 9 4', 'poly 17 13 30 3 4 56 16 5',
        'poly 16 12 28 1 4 12 7 3', 'poly 16 14 20 2 6 366 122 11', 'pin 15 12 25 2 5 10 5 61 5',
        'pin 15 11 22 3 5 5 7 35 6', 'pin 17 13 28 2 4 16 5 129 5', 'pin 16 12 24 2 5 5 2 31 3',
        'pin 16 14 23 2 5 45 21 200 8',
    ]:
        print(run('test', *a.split(), 600, 6), end='', flush=True)
else:
    runs = int(sys.argv[2]) if len(sys.argv) > 2 else 3
    nus = list(map(int, sys.argv[3:])) or [17, 20, 21, 22, 23, 24, 25, 26]
    for kind, p, a in sorted(sets(), key=lambda s: (s[1]['w'], s[0])):
        if p['w'] not in nus:
            continue
        R = []
        for s in range(runs):
            w = run('run', kind, *a, s, env=dict(os.environ, OMP_NUM_THREADS='1')).split()
            w = w[1 : w.index('time')] + w[w.index('time') + 1 :]
            R.append({w[i]: float(w[i + 1]) for i in range(0, len(w), 2)})
        assert all(r['accept'] == 1 and r['bits'] == r['formula'] for r in R)
        sib = sum(
            2.0**d * ((1 - 2.0**-d) ** p['q'] - (1 - 2.0 ** (1 - d)) ** p['q']) if d < 20 else p['q']
            for d in range(1, p['h'] + 1)
        )
        n = 2 ** p['h']
        leaf = int(R[0]['leaf_bytes'])
        calls = -(-leaf // 64) + (leaf - 1) // 1024 + 1
        bf = p['r'] * (math.ceil(math.log2(p['k'])) / 2 + 1)
        # the price of a butterfly of the cost model, and the tree's time over the model's, both at the measured time of
        # a call
        for r in R:
            c = r['ns_per_nonce'] / r['calls_per_nonce']
            r['ns_per_butterfly'] = round((r['tree'] * 1e9 / n - calls * c) / bf, 3)
            r['tree_over_model'] = round(
                r['tree'] * 1e9 / (n * c * (math.ceil((p['r'] * p['L'] + 72) / 512) + 1 + bf / 32)), 2
            )
            r['verify_ns_per_bit'] = round(r['verify'] * 1e9 / 2 ** p['w'], 1)
        print(
            kind,
            *a,
            '| blocks %d bytes %s mean_bytes %d tabled %d |'
            % (
                R[0]['blocks'],
                ','.join('%d' % r['bytes'] for r in R),
                math.ceil((R[0]['bits'] + 256 * (sib - R[0]['siblings'])) / 8),
                p['tot'],
            ),
            *(
                '%s %g' % (x, st.median(r[x] for r in R))
                for x in 'setup tree other ns_per_nonce calls_per_nonce grind_mean prove_mean verify verify_ns_per_bit prover_MB ns_per_butterfly tree_over_model'.split()
            ),
            flush=True,
        )
