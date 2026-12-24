"""record.py PROGRAM BUILD OUT: writes OUT/NAME.call for each call of one party in an honest life (keys, key generation,
a batch, a signature, a resharing). BUILD is the output of moulin/binary/Makefile and holds touched.so (pages of 4096 bytes).
A file has the public inputs of the call in the first life, and the secrets of the same call in all nine lives.
Of the two stores it holds the pages that the call touches."""
import ctypes as C, mmap, os, struct, sys, numpy as np
program, build, out = sys.argv[1:]
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)) + f"/../../../machine/{program}/moulin/tests")
import cproc, world
LIVES, PAGE = 9, 4096
T = C.CDLL(build + "/touched.so"); T.watch.argtypes = [C.c_int, C.c_void_p, C.c_size_t, C.c_void_p]
calls, real = {}, world.CProc._c


def paged(x):
    n = -(-x.size // PAGE) * PAGE
    y = np.frombuffer(mmap.mmap(-1, n or PAGE), np.uint8)[:n]
    y[:x.size] = x
    return y


def call(p, e, inp, msg, priv, coins):
    p.count = getattr(p, "count", -1) + 1
    if getattr(p, "who", (1, 0))[1] != 0 or e == "make" and ("make", life) in calls:
        return real(p, e, inp, msg, priv, coins)
    p.first = getattr(p, "first", e)
    if e in ("begin", "assist"):
        p.first, p.count = e.replace("begin", "sign"), 0
    name = e if e in ("make", "begin") else f"{p.first}{p.count}"
    old, new = p.store, [paged(x) for x in p.store]
    before, seen = [x.copy() for x in new], [np.zeros(x.size // PAGE + 1, np.uint8) for x in new]
    p.store = [x[:y.size] for x, y in zip(new, old)]
    for k in 0, 1: T.watch(k, new[k].ctypes.data, new[k].size, seen[k].ctypes.data)
    r = real(p, e, inp, msg, priv, coins)
    for k in 0, 1: T.watch(k, new[k].ctypes.data, new[k].size, None)
    c = dict(entry=p.B.name(e), sizes=[x.size for x in old], pages=[np.flatnonzero(x) for x in seen], inp=inp, msg=msg, time=p.last)
    take = lambda k, pages: before[k].reshape(-1, PAGE)[pages].tobytes()
    first = calls.get((name, 0), c) if life else c
    if first["sizes"] == c["sizes"]:
        c |= dict(pub=take(0, first["pages"][0]), secret=take(1, first["pages"][1]) + bytes(priv) + bytes(coins), lens=(len(priv), len(coins)))
        calls[name, life] = c
    return r


world.CProc._c = call
for life in range(LIVES):
    W = world.World(world.CBack(build, inplace=True), world.Coord(build + "/coord.so"), seed=b"life %d" % life)
    quorum, N = program.startswith("quorum"), 5
    W.committee(1, 3, 1, N); key = W.keygen(1)
    B = W.batch(1, key, list(range(N)), 2, 5) if quorum else W.batch(1, key, 32, list(range(N)), 2, 4)
    W.sign(B, b"\0\0m")
    if quorum: W.sign(B, b"\0\0n", U=B["W"], A=[1, 2, 3])
    W.committee(2, 3, 1, 4); W.reshare(1, 2, key, [0, 1, 2])

os.makedirs(out, exist_ok=True)
blob = lambda x: struct.pack("<Q", len(x)) + x + bytes(-len(x) % 8)
for name, c in [(n, c) for (n, life), c in calls.items() if life == 0]:
    secrets = [d["secret"] for (n, _), d in calls.items() if n == name and "secret" in d and len(d["secret"]) == len(c["secret"])]
    keep = len(secrets) == LIVES
    print(name, c["entry"], f"{c['time'] * 1e3:.1f} ms,", *map(len, c["pages"]), "pages", "" if keep else "left out")
    if keep:
        with open(f"{out}/{name}.call", "wb") as f:
            f.write(struct.pack("<32s5Q", c["entry"].encode(), *c["sizes"], *c["lens"], LIVES) + b"".join(blob(x.astype("<u8").tobytes()) for x in c["pages"])
                    + b"".join(map(blob, [c["pub"], bytes(c["inp"]), bytes(c["msg"]), *secrets])))
