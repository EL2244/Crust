#!/usr/bin/env python3
"""Attempts for a signature from a block on lines, with no centred row and with one (proofs/block-sessions.md, sections 5, 7 and 9; specs/moulin-block.md).

Run: python3 block_attempts.py [--files FOLDER]   (about eight minutes on four cores)
Signatures are played by _centred_pick.py, on the parameter sets of block_signing_bound.py, with 100 attempts for each key. Nonces are normal at the variance of lines, but in the exact blocks.
Void attempts are counted. The centred row runs on nine matrices, each with its file on a reduced basis and fresh secrets. The example measure of code/glaze/centred makes these files
(1.bin to 9.bin, with the digests of its report runs/files.txt). --files plays them, in about six minutes, and stores the rows in _block_attempts_files.txt. The first file is that of the
specification's vectors, and its row is played again in each run."""
import sys
from importlib import import_module
from math import sqrt
from multiprocessing import Pool
from pathlib import Path

import numpy as np
from Cryptodome.Hash import cSHAKE256

import _centred_pick as C
from block_signing_bound import SETS

CENTRED, STORE = (("first", 2), ("first", 17), ("second", 67)), Path(__file__).with_name("_block_attempts_files.txt")
good = True


def check(name, ok):
    global good
    good &= bool(ok)
    print("ok  " if ok else "FAIL", name, flush=True)


def meets(n, p, signed, fail):
    """The counts of signatures, of failed hints and of failed responses lie within four deviations of the estimates."""
    return abs(signed / n - p) < 4 * sqrt(p * (1 - p) / n) and all(abs(fail[k] - fail[k + 2]) < 4 * sqrt(fail[k + 2] + 1) for k in (0, 1))


def row(pool, name, signers, keys, file=None, mode=""):
    r = C.cell(pool, SETS[name], signers, keys, file, mode)
    check(f"{name}, {signers} signers: p = {r['p']:.4f} (one deviation {r['error']:.4f}), {r['attempts']:.3f} attempts ({r['spread']:.3f}); {r['signed']:,} of {r['n']:,} signed, {r['signed'] / r['n']:.3f};"
          + " failed on hints %d for %.0f, on z %d for %.0f" % tuple(r["fail"][[0, 2, 1, 3]]), meets(r["n"], r["p"], r["signed"], r["fail"]) and r["refused"] == r["changed"] == 0)
    return r


def on_file(pool, i, path):
    """The number and digest of a file, and for each size p, its deviation, signatures of 4,000 attempts, failures, and root mean squares of row 0 and of the offset."""
    rho, left = bytes([i]) * 32, lambda x: bytes([(x.bit_length() + 7) // 8]) + x.to_bytes((x.bit_length() + 7) // 8, "big")
    digest = cSHAKE256.new(b"".join(left(8 * len(x)) + x for x in (rho, Path(path).read_bytes())), b"glaze/basis").read(8).hex()
    cells = [C.cell(pool, SETS[name], t, 40, (rho, path), first=100000 * i) for name, t in CENTRED]
    assert all(r["refused"] == r["changed"] == 0 for r in cells), "the stock verifier takes each signature and refuses each changed one"
    return f"{i} {digest} " + " ".join("%.4f %.4f %d %d %d %.1f %.1f %.1f %.0f %.0f" % (r["p"], r["error"], r["signed"], *r["fail"], r["row"], r["offset"]) for r in cells)


if __name__ == "__main__":
    if "--files" in sys.argv:
        with Pool() as pool:
            STORE.write_text("".join(on_file(pool, i, f"{sys.argv[-1]}/{i}.bin") + "\n" for i in range(1, 10)))
        sys.exit(0)
    print("1. Controls")
    same = [(C.R.one_key(("small", t, "", seed)), C.play((C.PLAIN, t, seed, None, ""))) for t, seed in ((2, 1), (17, 2))]
    check("on the plain nonce the plays return the signatures and the chances of rates.py", all(a["signed"] == b["signed"] and np.allclose(a["fits"], b["hints"], 0, 1e-12) for a, b in same))
    reference, file, w = import_module("glaze_centred"), C.File(C.REDUCED[1]), np.random.default_rng(3).integers(0, C.Q, (2, 256))
    parsed = reference.parse(C.REDUCED[1].read_bytes())
    want = [reference.centre(parsed, x.tolist()) for x in w]
    check("Centre returns the values of the program beside the specification", file.centre(np.array([x[0] for x in want])).tolist() == [x[3] for x in want])
    line = lambda name, rows: print(f"attempts, {name}: " + ", ".join(f"{t} {r['attempts']:.3f}" for t, r in rows.items()))
    with Pool() as pool:
        print("2. No centred row. Each check asks that the counts meet the estimates, and that the stock verifier takes each signature and refuses each with one bit changed")
        lines = {t: row(pool, name, t, keys) for name, t, keys in (("second", 2, 160), ("second", 7, 60), ("second", 13, 60), ("second", 17, 160), ("third", 67, 160))}
        third = {t: row(pool, "third", t, 40) for t in (2, 17)}
        exact = row(pool, "second", 17, 40, mode="exact")
        check(f"these were 40 exact blocks of 238 attempts: one deviation of the count {sqrt(.25 / exact['n']):.3f}, variance {exact['square'] / SETS['second']['var']:.4f} of the profile's",
              abs(exact["signed"] / exact["n"] - lines[17]["p"]) < 4 * sqrt(.25 / exact["n"]) and abs(exact["square"] / SETS["second"]["var"] - 1) < .002)
        wide = {t: row(pool, "35 directions", t, 60) for t in (2, 7, 13, 17)}
        print("3. The centred row on nine files, 36,000 attempts at each size")
        stored = STORE.read_text().splitlines()
        check("the first file returns its stored row", on_file(pool, 1, C.REDUCED[1]) == stored[0])
        table, centred = np.array([x.split()[2:] for x in stored], float).reshape(9, 3, 10), {}
        for k, (name, t) in enumerate(CENTRED):
            x, each = table[:, k], 1 / table[:, k, 0]
            p, signed, fail = x[:, 0].mean(), x[:, 2].sum(), x[:, 3:8].sum(0)
            centred[t] = dict(p=p, attempts=1 / p)
            check(f"{name}, {t} signers: p = {p:.4f}, {1 / p:.3f} attempts (one deviation of the mean over files {each.std(ddof=1) / 3:.3f}; files from {each.min():.3f} to {each.max():.3f}), {100 - 100 * lines[t]['p'] / p:.1f}% fewer;"
                  + f" {signed:,.0f} signed, {signed / 36000:.3f}; failed on hints {fail[0]:.0f} for {fail[2]:.0f}, on z {fail[1]:.0f} for {fail[3]:.0f}", meets(36000, p, signed, fail))
        check(f"control: with no offset the estimate for z at 67 signers would be {fail[4]:.0f}, and misses", not meets(36000, p, signed, fail[[0, 1, 2, 4]]))
        print("   root mean squares by file: row 0 at %.0f to %.0f from the centres, offset %.0f to %.0f" % (table[..., 8].min(), table[..., 8].max(), table[..., 9].min(), table[..., 9].max()))
        print("4. Plays on the pick at 17 signers, on the first file")
        play = lambda name, mode: C.cell(pool, SETS[name], 17, 8, C.REDUCED, mode)
        unit, zero, lost = play("second", "unit"), play("first", "zero"), play("first", "lost")
        check(f"u = 0, v_0 = 1, v_1 = 0: the plain pick in {unit['same']} of {unit['n']} attempts", unit["same"] == unit["n"])
        check(f"v_0 = 0: {zero['none']} of {zero['n']} attempts end at the refusal", zero["none"] == zero["n"])
        check(f"u left out of z: {lost['signed']} of {lost['released']} released responses sign", lost["signed"] == 0 < lost["released"])
        other, none = row(pool, "first", 17, 40, C.REDUCED, "other"), row(pool, "first", 17, 40)
        check("control: these two rows, the file under other matrices and the plain pick at the wider scales, lose the gain", max(other["p"], none["p"]) < lines[17]["p"] < centred[17]["p"])
    line("lines", lines), line("third set", third), line("centred", centred), line("35 directions", wide)
    sys.exit(0 if good else 1)
