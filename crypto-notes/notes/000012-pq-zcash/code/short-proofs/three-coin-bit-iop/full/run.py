# Builds the prover and verifier, and runs them on the eight parameter sets for 512 MB in ../bounds.out.
# usage: python3 run.py check|time
import os, re, struct, subprocess, sys
from ast import literal_eval
from blake3 import blake3

if sys.argv[1:] not in (['check'], ['time']):
    sys.exit('usage: python3 run.py check|time')
os.chdir(os.path.dirname(os.path.abspath(__file__)))
os.makedirs('bin', exist_ok=True)
for c in (6, 7):
    subprocess.run(
        f'g++ -O3 -march=native -std=c++20 -Wno-ignored-attributes -DC={c} main.cpp -o bin/coin{c}',
        shell=True,
        check=True,
    )


def sets():
    for L in open('../bounds.out'):
        m = re.match(r'\((\d+), (100|128)\) 512 32 KB ([\d.]+) .*? calls (\d+) MB \d+ (\{.*?\}) (\{.*\}) lg', L)
        if m:
            a, b = literal_eval(m[5]), literal_eval(m[6])
            yield int(m[1]), int(m[2]), float(m[3]), int(m[4]), a, b


def coin(mode, n, a, b):
    v = [n, a['a'], a['m'], a['k2'], a['eta'], a['g'], a['e'], a['P'], b['n1'], a['t1'], b['n2'], a['t2'], *b['b']]
    r = subprocess.run([f"bin/coin{a['f'] // 18}", mode, *map(str, v)], capture_output=True, text=True)
    return r.returncode, r.stdout


def chain(n):
    x = bytes(range(64))
    for _ in range(n):
        x = blake3(x).digest() + x[:32]
    return x[:32].hex()


S = list(sets())
assert len(S) == 8
bad = 0
if sys.argv[1] == 'time':
    print('one core of', re.search(r'model name\s*: (.*)', open('/proc/cpuinfo').read())[1], '- medians of five proofs')
for n, lam, kb, calls, a, b in S:
    print(f'== {n} hash calls, level {lam}', flush=True)
    if sys.argv[1] == 'time':
        rc, out = coin('time', n, a, b)
        bad += rc != 0
        print(out, end='', flush=True)
        continue
    rc, out = coin('run', n, a, b)
    bad += rc != 0
    data, key = bytes(i % 251 for i in range(50000)), struct.pack('<8I', *range(9, 17))
    k = [blake3(data[: int(x)], key=key).digest(128).hex() == y for x, y in re.findall(r'keyed (\d+) (\w+)', out)]
    st = re.search(r'statement (\w+)', out)[1] == chain(n)
    d = dict(zip(*[iter(out.split('\n')[0].split())] * 2))
    pr = all(
        int(d[x]) == b[y]
        for x, y in (('m1', 'm1'), ("m2'", 'm2p'), ('p*', 'ps'), ('nQ', 'nQ'), ('k*', 'ks'), ('D', 'D'))
    )
    print(re.sub(r'keyed.*\n', '', out), end='')
    print(
        f'matches the blake3 package: hashes {all(k) and len(k) == 7}, statement {st}; parameters match bounds.out: {pr}'
    )
    bad += not (all(k) and len(k) == 7 and st and pr)
    rc, out = coin('sizes', n, a, b)
    bad += rc != 0
    print(out, end='')
    print(f'bounds.out: mean body {kb * 1000:.0f}, mean hash calls {calls}')
    got = re.search(r'mean body (\d+).*mean hash calls (\d+)', out)
    bad += any(abs(int(g) / w - 1) > 0.001 for g, w in zip(got.groups(), (kb * 1000, calls)))
    rc, out = coin('test', n, a, b)
    bad += rc != 0
    print(out, end='', flush=True)
print('failures', bad)
sys.exit(bad != 0)
