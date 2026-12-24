"""kem.py N DRIVER...: the printed procedures of ML-KEM (drivers: build.sh) against the library cryptography on N keys and, if ACVP names the folder of
NIST's files ML-KEM-keyGen-FIPS203 and ML-KEM-encapDecap-FIPS203, on their vectors for the parameter set at hand."""
import json, os, random, sys
from cryptography.hazmat.primitives.asymmetric import mlkem
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); import impl
R = random.Random(1); failed = False
for d in map(impl.Driver, ([x] for x in sys.argv[2:])):
    def ask(name, *a): o = d.ask(' '.join(['proc', name, *map(impl.hx, a)]))[-1]; return (int(o[1], 16), *map(impl.un, o[2:])) if o[0] == 'out' else (None, None, None)
    k = 3 if ask('kem_ok', bytes(1184))[0] is not None else 4; ek_, ct_, name = 384 * k + 32, {3: 1088, 4: 1568}[k], 256 * k
    sk_, pk_ = getattr(mlkem, f'MLKEM{name}PrivateKey'), getattr(mlkem, f'MLKEM{name}PublicKey')
    gen = lambda s: ask('kem_gen', bytes(ek_), bytes(384 * k), s)[1:]
    enc = lambda ek, m: ask('kem_enc', bytes(ct_), bytes(32), ek, m)[1:]
    dec = lambda s, z, ek, c: ask('kem_dec', bytes(32), s, z, ek, c)[1]
    def takes(ek):
        try: pk_.from_public_bytes(ek); return 1
        except ValueError: return 0
    n = bad = 0
    def same(a, b):
        global n, bad
        n += 1; bad += a != b
    for _ in range(int(sys.argv[1])):
        seed, z = R.randbytes(32), R.randbytes(32); key = sk_.from_seed_bytes(seed + z); ek, s = gen(seed); same(ek, key.public_key().public_bytes_raw())
        c, x = enc(ek, R.randbytes(32)); same(x, key.decapsulate(c))
        x, c = key.public_key().encapsulate(); same(x, dec(s, z, ek, c))
        c = bytearray(c); c[R.randrange(ct_)] ^= 1 << R.randrange(8); same(key.decapsulate(bytes(c)), dec(s, z, ek, bytes(c)))
        v = int.from_bytes(ek, 'little'); i = 12 * R.randrange(256 * k); v = v & ~(4095 << i) | R.choice([3328, 3329, 4095, R.randrange(4096)]) << i
        e = v.to_bytes(ek_, 'little'); same(takes(e), ask('kem_ok', e)[0])
    print(f'{d.name}: ML-KEM-{name} against cryptography: {n} results, {bad} differ'); failed |= bad > 0
    if not os.environ.get('ACVP'): continue
    n = bad = 0; h = bytes.fromhex
    for f in ('keyGen', 'encapDecap'):
        for g in json.load(open(f"{os.environ['ACVP']}/ML-KEM-{f}-FIPS203/internalProjection.json"))['testGroups']:
            if g['parameterSet'] != f'ML-KEM-{name}': continue
            for t in g['tests']:
                t = {**g, **t}; what = t.get('function', 'keyGen')
                if what == 'keyGen': same(gen(h(t['d'])), (h(t['ek']), h(t['dk'])[:384 * k]))
                if what == 'encapsulation': same(enc(h(t['ek']), h(t['m'])), (h(t['c']), h(t['k'])))
                if what == 'decapsulation': dk = h(t['dk']); same(dec(dk[:384 * k], dk[-32:], dk[384 * k:][:ek_], h(t['c'])), h(t['k']))
                if what == 'encapsulationKeyCheck': same(len(h(t['ek'])) == ek_ and ask('kem_ok', h(t['ek']))[0] == 1, t['testPassed'])
    print(f'{d.name}: ML-KEM-{name} on ACVP vectors: {n} results, {bad} differ'); failed |= bad > 0 or n == 0
sys.exit(failed)
