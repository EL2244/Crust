# compare.py DIR: signs on the inputs of the reference vectors in DIR and compares bytes
# 'calls A B' in the output counts the hash calls to sign and verify that one vector; these are not means
import os, sys, json, subprocess, glob, blake3


def run(a):
    o = subprocess.run(['build/signer'] + a, capture_output=True, text=True, check=True).stdout
    return dict((l.split(' ', 1) + [''])[:2] for l in o.splitlines())


files = sorted(glob.glob(glob.escape(sys.argv[1]) + '/vec*.json'))
if not files:
    sys.exit('no vectors in ' + sys.argv[1])
for f in files:
    if 'outer' in f:
        continue
    J = json.load(open(f))
    J = J if isinstance(J, list) else [J]
    for v in J:
        fmt = v.get('fmt') or v['par'][0]
        if v['rel'] == 1 and 'seed' in v:
            o = run(
                [
                    's',
                    str({1: 0, 2: 1, 5: 2, 6: 3}[fmt]),
                    v['seed'],
                    v['net'],
                    str(v['index']),
                    v['bid'],
                    v['m'],
                    v['req'],
                    v['noise'],
                ]
            )
        elif v['rel'] == 1:
            o = run(
                [
                    'k',
                    str({1: 0, 2: 1, 5: 2, 6: 3}[fmt]),
                    v['net'],
                    v['zc'],
                    v['sec'],
                    v['bid'],
                    v['m'],
                    v['req'],
                    v['noise'],
                ]
            )
        elif v['rel'] == 3:
            os.environ['P4'] = v['pub'][128:]
            o = run(['p', str(fmt - 7), v['net'], v['zc'], v['sec'], v['mu'], v['bid'], v['m'], v['req'], v['noise']])
            del os.environ['P4']
        elif v['rel'] == 2:
            o = run(['p', str(fmt - 3), v['net'], v['zc'], v['sec'], v['mu'], v['bid'], v['m'], v['req'], v['noise']])
        print(
            os.path.basename(f),
            fmt,
            v.get('index'),
            {k: o[k] == v[k] for k in ['z', 'pk', 'pub', 'gid', 'sid', 'kc', 'leaf0', 'sig'] if k in o and k in v},
            o['verify'],
            v['noise'][:8],
            v['req'][:8],
            v['net'][:8],
        )
        if v['rel'] == 2:
            aes = lambda k, b: subprocess.run(
                ['openssl', 'enc', '-aes-256-ecb', '-nopad', '-K', k], input=b, capture_output=True
            ).stdout.hex()
            bl = lambda j: bytes([j & 1, 0, 0, 0, j >> 1 & 1, 0, 0, 0, j >> 2] + [0] * 7)
            print(
                ' openssl outs',
                o['outs'] == aes(v['sec'][:64], bl(0) + bl(1)) + aes(v['sec'][64:], b''.join(map(bl, range(5)))),
            )
k = bytes(range(32))
b = bytes(range(64, 128))
a = 14 * 2**54 + 9 * 2**48 + 200 * 2**40 + 17 * 2**32 + 7 * 2**24 + 12345
print('blake3 lib', run(['h', k.hex(), b.hex()])['H'] == blake3.blake3(b, key=k).digest(64, seek=64 * a).hex())
