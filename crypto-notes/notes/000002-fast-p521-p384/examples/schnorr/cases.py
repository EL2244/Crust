"""Prints the cases of test.c that are not in vectors.txt, with the answers of spec.py (0 for true, 1 for false).
  reduce CURVE x, x mod n          sum CURVE r, c, a, r + c a mod n
  claim CURVE s, c, A, R, answer   [s]G = R + [c]A between related points, which meet in the tables of the checks
  batch CURVE rnd, t, m, i, j, answer   the first m vectors without a context, with the s of numbers i and j exchanged"""
import random
from spec import P521, verify_batch, weight_bytes

vectors = [line.split() for line in open(__file__.replace("cases.py", "vectors.txt")) if line[0] != "#"]
c = P521
rnd, n, k = random.Random(c.bits), c.n, c.bits
top = 1045
edges = [0, 1, n - 1, n, n + 1, 2 * n - 1, 2 * n, 2**k - 1, 2**k, 2**k + 1, n * (n - 1), 2**top - 1, 2**(8 * c.size + 256) - 1]
edges += [rnd.randrange(2**(top - k)) * n + d for d in (0, 1, n - 1, 2**k - n - 1, 2**k - n) for _ in range(20)]
edges += [2**i - d for i in range(1, top, 7) for d in (0, 1)] + [rnd.randrange(2**top) for _ in range(200)]
for x in edges:
    if x < 2**top: print("reduce", c.name, x.to_bytes(144, "big").hex(), c.i2b(x % n).hex())
some = lambda: rnd.choice([0, 1, 2, n - 1, n - 2, 2**rnd.randrange(k - 1), n - 2**rnd.randrange(k - 1), rnd.randrange(n)])
for _ in range(400):
    r, e, a = some(), some(), some()
    r = rnd.choice([r, -e * a % n, (-e * a - 1) % n])
    print("sum", c.name, *(c.i2b(x).hex() for x in (r, e, a, (r + e * a) % n)))

columns = (k + 5) // 6  # of the comb in fastp_check_claim
small = [1, 2, 3, 5, 15, 16, 17, 31, 33, 255, 257]
logs = lambda: rnd.choice([rnd.choice(small), -rnd.choice(small), rnd.choice(small) << columns * rnd.randrange(1, 4),
                           rnd.choice(small) * pow(rnd.choice(small), -1, n), 1 << rnd.randrange(k), rnd.randrange(1, n)]) % n
point = lambda a: c.compress(c.mul(a, c.G))
for _ in range(120):
    a = logs()
    r = rnd.choice([logs(), a, -a, a * rnd.choice(small), a << columns, -a * rnd.choice(small) * pow(rnd.choice(small), -1, n)]) % n
    e = rnd.choice([0, 1, 2, n - 1, logs(), logs() * pow(logs(), -1, n), -r * pow(a, -1, n), rnd.randrange(n),
                    rnd.randrange(1 << k // 2), n // rnd.randrange(1, 1 << 40) + rnd.randrange(3)]) % n
    A, R = point(a), point(r)
    for s in sorted({(r + e * a) % n, rnd.choice([(e * a - r) % n, e * a % n, (r - e * a) % n, (r + e * a + 1) % n, 0, r])}):
        print("claim", c.name, c.i2b(s).hex(), c.i2b(e).hex(), A.hex(), R.hex(), int(s != (r + e * a) % n))
A, G = point(5), point(1)
for s, key, R in ((1, A, G), (n + 1, A, G), (1, b"\4" + A[1:], G), (1, A, b"\2" + c.i2b(c.p)), (1, A, bytes(c.size + 1))):
    print("claim", c.name, c.i2b(s).hex(), c.i2b(0).hex(), key.hex(), R.hex(), int((s, key, R) != (1, A, G)))

items = [[bytes.fromhex(x.strip("-")) for x in (v[4], v[3], v[5])] for v in vectors if v[0] == c.name and v[2] == "-"]
for m, i, j in ((8, 0, 0), (9, 0, 8), (9, 2, 5), (17, 3, 3), (33, 0, 32), (33, 7, 7)):
    seed, L, batch = rnd.randbytes(32), c.size + 1, [list(x) for x in items[:m]]
    batch[i][2], batch[j][2] = items[i][2][:L] + items[j][2][L:], items[j][2][:L] + items[i][2][L:]
    print("batch", c.name, seed.hex(), weight_bytes(c, seed, b"", batch).hex(), m, i, j, int(not verify_batch(c, seed, b"", batch)))
