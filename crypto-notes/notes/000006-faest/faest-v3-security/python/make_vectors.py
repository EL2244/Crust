"""Makes the tables and the test vectors that the Lean development reads, from fixed seeds.

    python3 make_vectors.py            fails unless the files in ../../lean have these bytes
    python3 make_vectors.py --write    writes them

The first implementation makes tables/*.json and Test/kats_first.json. The second makes
Test/kats_second.json, Test/kats_second_xk.json, which hashes x || k in place of k, and
Test/kats_wrap.json, in which the counter of the PRG wraps. The Rust code gets a copy of these two
vectors and of the 128-bit signatures in Test/kats_rejected.json.
"""

import hashlib
import itertools
import json
import sys
from multiprocessing import Pool

from check_vectors import LEAN, first, second

TABLES = [
    (128, 11, 7),
    (128, 17, 8),
    (192, 16, 12),
    (192, 16, 8),
    (192, 24, 8),
    (192, 25, 8),
    (256, 22, 6),
    (256, 33, 8),
]
FORMAT = (
    "all ints: bit i = coefficient/index i. M: tree moduli; Mt: M_tree; "
    "Wc: list of n_Delta COLUMNS of W_crt (lambda-bit each); "
    "Wt: lambda ROWS of W_tree (n_Delta-bit); Wg: lambda ROWS of W_gate (nmult-bit); "
    "F: nmult rows (lambda-bit); G: nmult rows (n_Delta-bit)"
)


def seeded(label, n):
    """Fixed pseudorandom bytes."""
    return hashlib.shake_256(b"faest-indep-kat/" + label.encode()).digest(n)


def coins(label):
    """A source of fixed coins for key generation."""
    count = itertools.count(1)
    return lambda n: seeded(f"{label}/key{next(count)}", n)


def vector(name, k, pk, msg, rho, sig):
    fields = dict(k=k, x=pk[0], y=pk[1], msg=msg, rho=rho, sig=sig)
    return dict(set=name, **{field: value.hex() for field, value in fields.items()})


def tables(shape):
    made = first.tables(*shape)
    fields = ("M", "Mt", "Wc", "Wt", "Wg", "F", "G")
    out = {f: hex(made[f]) if f == "Mt" else list(map(hex, made[f])) for f in fields}
    return out | {"doc": FORMAT}


def by_first(name):
    scheme = first.Faest(name)
    k, pk = scheme.keygen(coins(name + "/first"))
    msg, rho = b"abc" + name.encode(), seeded(name + "/first/rho", scheme.lb)
    return vector(name, k, pk, msg, rho, scheme.sign(msg, k, pk, rho))


def by_second(job):
    """Vector 0 of a set has the empty message and zero randomness."""
    name, index, hashed = job
    p = second.Params(name)
    k, pk = second.KeyGen(p, coins(f"{name}/{index}"))
    msg = seeded(name + "/msg", 33) if index else b""
    rho = seeded(name + "/rho", p.lam // 8) if index else bytes(p.lam // 8)
    return vector(name, k, pk, msg, rho, second.Sign(p, msg, k, pk, rho, hashed))


def wrapping(name):
    """The first word of the IV is 2^32 - 1. This rho was found by search."""
    p, k, rho = second.Params(name), bytes(16), (0xDB886FF9).to_bytes(16, "little")
    pk = k, second.OWF(p, k, k)
    mu = second.H2(p, 0, b"".join(pk), 256)
    assert second.H4(p, second.H3(p, k + mu + rho)[16:] + mu)[:4] == b"\xff" * 4
    return vector(name, k, pk, b"", rho, second.Sign(p, b"", k, pk, rho))


def files(pool):
    for shape, made in zip(TABLES, pool.imap(tables, TABLES)):
        yield "tables/t_%d_%d_%d.json" % shape, json.dumps(made)
    yield "Test/kats_first.json", json.dumps(pool.map(by_first, first.PARAMS, 1))
    jobs = [(name, index, "k") for name in second.TABLE32 for index in (0, 1)]
    yield "Test/kats_second.json", json.dumps(pool.map(by_second, jobs, 1), indent=1)
    jobs = [(name, 1, "xk") for name in ("128f", "256f", "EM-192f")]
    yield "Test/kats_second_xk.json", json.dumps(pool.map(by_second, jobs, 1))
    wraps = pool.map(wrapping, ("128f", "EM-128f"), 1)
    yield "Test/kats_wrap.json", json.dumps(wraps)
    rejected = json.loads((LEAN / "Test/kats_rejected.json").read_text())
    cases = [(0, v) for v in rejected if "128" in v["set"]] + [(1, v) for v in wraps]
    line = "faest {set} {0} {x}{y} {1} {sig}\n".format
    yield "../potluck/rust/vectors/lean_faest.txt", "".join(line(ok, v["msg"] or "-", **v) for ok, v in cases)


if __name__ == "__main__":
    if sys.argv[1:] not in ([], ["--write"]):
        sys.exit(__doc__)
    with Pool(4) as pool:
        for name, text in files(pool):
            if sys.argv[1:]:
                (LEAN / name).write_text(text)
                print("wrote", name, flush=True)
            else:
                assert (LEAN / name).read_text() == text, name
                print("PASS", name, flush=True)
