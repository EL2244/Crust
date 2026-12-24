"""Compares our tables and vectors with the FAEST team's reference code, faest-ref 3.0.3.

    python3 check_reference.py path/to/faest-ref      built as README.md says

The tables in ../../lean/tables must equal those of their generator. Both implementations must
reproduce and accept the signatures in their tests/faest_tvs.hpp, whose rho has 128 bits at every
level. Their library must sign the inputs of our vectors to the same bytes, accept the three
vectors that hash x || k, and reject the signatures that fail one check of the verifier.
"""

import ctypes
import hashlib
import json
import re
import sys
from multiprocessing import Pool
from pathlib import Path

from check_vectors import HERE, LEAN, first, second

REFERENCE = Path(sys.argv[1])
RUST_VECTORS = HERE.parents[1] / "potluck/rust/crates/faest/tests/vectors.txt"
TABLES = {
    "128s": "128_11_7",
    "128f": "128_17_8",
    "192s": "192_16_12",
    "192f": "192_24_8",
    "em_192s": "192_16_8",
    "em_192f": "192_25_8",
    "256s": "256_22_6",
    "256f": "256_33_8",
}
library = ctypes.CDLL(str(REFERENCE.resolve() / "build" / "libfaest.so"))
size = ctypes.c_size_t


def function(name, suffix):
    return getattr(library, f"faest_{name.lower().replace('-', '_')}_{suffix}")


def their_sign(name, k, x, msg, rho):
    out, length = ctypes.create_string_buffer(1 << 15), size(1 << 15)
    arguments = (x + k, msg, size(len(msg)), rho, size(len(rho)), out, ctypes.byref(length))
    assert function(name, "sign_with_randomness")(*arguments) == 0
    return out.raw[: length.value]


def their_verify(name, x, y, msg, sig):
    return function(name, "verify")(x + y, msg, size(len(msg)), sig, size(len(sig))) == 0


def check_tables(preset):
    text = (REFERENCE / "build" / f"tables_{preset}.h").read_text()
    words = lambda s: [int(w, 16) for w in re.findall(r"0x(\w+)", s)]
    join = lambda s: sum(w << 64 * i for i, w in enumerate(words(s)))
    body = lambda name: re.search(r"_%s\[.*? = \{(.*?)\};" % name, text, re.S)[1]
    rows = lambda name: [join(row) for row in re.findall(r"\{.*?\}", body(name))]
    stored = json.loads((LEAN / "tables" / f"t_{TABLES[preset]}.json").read_text())
    ours = {n: [int(x, 16) for x in stored[n]] for n in ("M", "Wc", "Wt", "Wg", "F", "G")}
    assert ours["M"] == words(body("TREE_MODULI"))
    assert int(stored["Mt"], 16) == join(body("M_TREE"))
    for name, theirs in (("Wt", "W_TREE"), ("Wg", "W_GATE"), ("F", "F"), ("G", "G")):
        assert ours[name] == rows(theirs), name
    # We store the columns of W_crt, and they store the rows.
    for i, row in enumerate(rows("W_CRT")):
        assert row == sum((c >> i & 1) << j for j, c in enumerate(ours["Wc"]))
    return f"PASS tables_{preset}.h"


def their_vectors():
    text = (REFERENCE / "tests" / "faest_tvs.hpp").read_text()

    def array(name, part):
        digits = re.search(r"> %s\{(.*?)\}" % name, part, re.S)[1]
        return bytes(int(b, 16) for b in re.findall(r"0x(\w+)", digits))

    msg, rho = array("message", text), array("random_seed", text)
    for name, part in re.findall(r"namespace faest_(\w*\d[sf]) \{(.*?)// namespace", text, re.S):
        sk, pk, sig = (array(n, part) for n in ("sk", "pk", "signature"))
        yield name.replace("em_", "EM-"), sk, pk, sig, msg, rho


def check_theirs(vector):
    name, sk, pk, sig, msg, rho = vector
    scheme, p = first.Faest(name), second.Params(name)
    x, k, y = sk[: -scheme.lb], sk[-scheme.lb :], pk[len(sk) - scheme.lb :]
    assert pk == x + scheme.owf(k, x) == x + second.OWF(p, k, x)
    assert scheme.sign(msg, k, (x, y), rho) == sig and scheme.verify(msg, (x, y), sig)
    assert second.Sign(p, msg, k, (x, y), rho) == sig and second.Verify(p, msg, (x, y), sig)
    return f"PASS faest_tvs.hpp {name}"


def check_ours():
    """The number of our vectors that their library reproduces, or for x || k accepts."""
    count = 0
    for file in ("kats_first.json", "kats_second.json", "kats_second_xk.json", "kats_wrap.json"):
        for vector in json.loads((LEAN / "Test" / file).read_text()):
            k, x, y, msg, rho, sig = (
                bytes.fromhex(vector[name]) for name in ("k", "x", "y", "msg", "rho", "sig")
            )
            assert their_verify(vector["set"], x, y, msg, sig)
            assert "xk" in file or their_sign(vector["set"], k, x, msg, rho) == sig
            count += 1
    for line in RUST_VECTORS.read_text().splitlines():
        if line.startswith("v3"):
            name, *fields = line.split()[1:]
            k, x, y, rho, digest, msg = (bytes.fromhex(f.strip("-")) for f in fields)
            sig = their_sign(name, k, x, msg, rho)
            assert hashlib.shake_128(sig).digest(32) == digest
            assert their_verify(name, x, y, msg, sig)
            count += 1
    return count


def check_rejected():
    """The number of signatures in kats_rejected.json, all of which their library rejects."""
    vectors = json.loads((LEAN / "Test" / "kats_rejected.json").read_text())
    for vector in vectors:
        x, y, msg, sig = (bytes.fromhex(vector[name]) for name in ("x", "y", "msg", "sig"))
        assert not their_verify(vector["set"], x, y, msg, sig)
    return len(vectors)


if __name__ == "__main__":
    vectors = list(their_vectors())
    assert len(vectors) == 12
    with Pool(4) as pool:
        for check, jobs in ((check_tables, TABLES), (check_theirs, vectors)):
            for line in pool.imap(check, jobs):
                print(line, flush=True)
    assert check_ours() == 53 and check_rejected() == 60
    print("All 8 table sets, 12 of their vectors and 48 of ours agree with the reference code.")
    print("It accepts 3 more, and rejects the 60 signatures that fail one check.")
    print("It also reproduces the 2 vectors in which the counter of the PRG wraps.")
