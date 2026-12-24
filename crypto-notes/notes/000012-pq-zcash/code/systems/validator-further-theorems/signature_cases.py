"""signature_cases.py OUT : 800 cases for V's signature check, with OpenSSL's verdicts: 200 signatures under 40 keys, and three faulty copies of each."""
import chain, random, sys
from primitives import *
r = random.Random(1); flip = lambda b, i: b[:i] + bytes([b[i] ^ 1 << r.randrange(8)]) + b[i + 1:]
with open(sys.argv[1], 'w') as o:
    for _ in range(40):
        pk = buf(32); key = L.gen(SA, r.randbytes(48), 48, pk, 32); pk = pk.raw
        for _ in range(5):
            m = r.randbytes(r.choice((0, 1, 32, 64, 64, 55, 56, 200))); s = buf(SL); assert L.slh(SA, key, None, m, len(m), s, SL) == 1; s = s.raw
            part = r.choice(((0, 16), (16, 3712), (3712, SL)))      # randomizer, FORS, hypertree
            for k, x, y in ((pk, m, s), (pk, m, flip(s, r.randrange(*part))), (flip(pk, r.randrange(32)), m, s),
                            r.choice(((pk, m + b'\0', s), (pk, m, s[:-1]), (pk, m, s + b'\0'), (pk, flip(m, r.randrange(len(m))) if m else b'x', s)))):
                print(k.hex(), x.hex(), y.hex(), int(L.slh(SA, None, k, x, len(x), y, len(y)) == 1), file=o)
