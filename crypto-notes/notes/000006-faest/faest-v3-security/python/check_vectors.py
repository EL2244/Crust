"""Checks both implementations against the tables and test vectors of the Lean development.

Each implementation must reproduce every public key and signature byte for byte, and accept
every signature. The three vectors that hash x || k in place of k are made only by the second
implementation, so for those the first one only computes the public key and verifies. Both
must reject the signatures that fail one check of the verifier.

Arguments choose an implementation (first or second) and parameter sets.
"""

import importlib.util
import json
import sys
from multiprocessing import Pool
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN = HERE.parents[1] / "lean"
sys.path[:0] = [str(HERE / "first"), str(HERE / "constraints")]

import rijndael


def load(directory):
    """Import faest.py from this directory."""
    spec = importlib.util.spec_from_file_location(directory, HERE / directory / "faest.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


first, second = load("first"), load("second")
chosen = set(sys.argv[1:])


def check_tables(path):
    made = first.tables(*map(int, path.stem.split("_")[1:]))
    stored = json.loads(path.read_text())
    assert made["Mt"] == int(stored["Mt"], 16)
    for name in ("M", "Wc", "Wt", "Wg", "F", "G"):
        assert made[name] == [int(x, 16) for x in stored[name]], name
    return f"PASS {path.name}"


def check_vector(job):
    file, vector = job
    k, x, y, msg, rho, sig = (
        bytes.fromhex(vector[name]) for name in ("k", "x", "y", "msg", "rho", "sig")
    )
    hashed = "xk" if file == "kats_second_xk.json" else "k"

    if "second" not in chosen:
        scheme = first.Faest(vector["set"])
        assert scheme.owf(k, x) == y
        assert hashed == "xk" or scheme.sign(msg, k, (x, y), rho) == sig
        assert scheme.verify(msg, (x, y), sig)

    if "first" not in chosen:
        p = second.Params(vector["set"])
        assert second.OWF(p, k, x) == y
        assert second.Sign(p, msg, k, (x, y), rho, hashed) == sig
        assert second.Verify(p, msg, (x, y), sig)
    return f"PASS {file} {vector['set']}"


def check_rejected(vector):
    x, y, msg, sig = (bytes.fromhex(vector[name]) for name in ("x", "y", "msg", "sig"))
    assert "second" in chosen or not first.Faest(vector["set"]).verify(msg, (x, y), sig)
    assert "first" in chosen or not second.Verify(second.Params(vector["set"]), msg, (x, y), sig)
    return f"PASS rejected {vector['set']}: {vector['fails']}"


def check_wide_blocks():
    """The second implementation's Rijndael-192 and -256 equal those of constraints/rijndael.py."""
    for name in ("EM-192f", "EM-256f"):
        p = second.Params(name)
        for key, block in ((bytes(p.lam // 8),) * 2, (bytes(range(p.lam // 8)), bytes(range(99, 99 + p.lam // 8)))):
            assert second.Encrypt(p, block, second.KeyExpansion(p, key)) == rijndael.enc(key, block)


if __name__ == "__main__":
    assert not {"first", "second"} <= chosen
    check_wide_blocks()
    tables = sorted((LEAN / "tables").glob("t_*.json"))
    vectors = [
        (file, vector)
        for file in ("kats_first.json", "kats_second.json", "kats_second_xk.json")
        for vector in json.loads((LEAN / "Test" / file).read_text())
    ]
    wrapping = [("kats_wrap.json", v) for v in json.loads((LEAN / "Test" / "kats_wrap.json").read_text())]
    rejected = json.loads((LEAN / "Test" / "kats_rejected.json").read_text())
    assert len(tables) == 8 and len(vectors) == 39 and len(wrapping) == 2 and len(rejected) == 60
    vectors += wrapping
    if sets := chosen - {"first", "second"}:
        tables, vectors = [], [v for v in vectors if v[1]["set"] in sets]
        rejected = [v for v in rejected if v["set"] in sets]
        assert sets == {v[1]["set"] for v in vectors}
    with Pool(4) as pool:
        for check, jobs in (
            (check_tables, tables),
            (check_vector, vectors),
            (check_rejected, rejected),
        ):
            for line in pool.imap(check, jobs):
                print(line, flush=True)
    print(f"{len(tables)} table sets and {len(vectors)} vectors agree, and {len(rejected)} signatures are rejected.")
