#!/usr/bin/env python3
"""Makes a key, signs, and has OpenSSL (through the package cryptography) verify.

Usage: demo.py [SUITE T N ...]. With no argument it runs each form at one small size.
"""
import os
import sys
import time

from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric import mldsa

import keygen
from core import Abort
from honest import World
from suites import BOUND, FEWER, SUITES, WANTED, params, suite_of


def stock_verifies(level, pk, ctx, message, sig):
    try:
        {65: mldsa.MLDSA65PublicKey, 87: mldsa.MLDSA87PublicKey}[level].from_public_bytes(pk).verify(sig, message, context=ctx)
        return True
    except InvalidSignature:
        return False


def run(name, T, N, how="", options=0, K=0):
    began, suite = time.time(), suite_of(SUITES[name].byte + options)
    while True:
        world = World(os.urandom(32))
        try:
            seeds, data = world.make_key(params(suite, T, N, K))
            break
        except Abort as e:
            print(f"  key generation failed ({e}); trying again")
    chosen = list(seeds)[-T:]
    shares = {i: keygen.recover(seeds[i], world.description, data) for i in chosen}
    if how == "repair":
        shares[chosen[0]] = world.repair(seeds, world.confirm(seeds, data), chosen[0], [j for j in seeds if j != chosen[0]][:T])
    ctx, message, pk = b"demo", b"a message", keygen.check(data).pk
    start = len(world.log)
    if suite.form == "clear":
        sig = world.sign_clear(seeds, shares, ctx, message, int(how == "first"))
    else:
        sig = world.sign(shares, ctx, message, chosen[0] if how in ("two", "wanted") else 0)
    if suite.form == "stamped":
        ctx, sig = sig[:66] + ctx, sig[66:]
    good, bad = stock_verifies(suite.level, pk, ctx, message, sig), stock_verifies(suite.level, pk, ctx, message + b"!", sig)
    sent = max(sum(len(b) for step, b in world.log[start:] if step.endswith(f"/value/{i}") and not step.startswith("offer/")) for i in chosen)
    print(f"{suite.name} {T} of {N} {how}: verifies {good}, changed message verifies {bad}, busiest signer sent {sent} bytes after its first offer, {time.time() - began:.1f} s")
    return good and not bad


if __name__ == "__main__":
    a = sys.argv[1:]
    cases = [(a[i], int(a[i + 1]), int(a[i + 2])) for i in range(0, len(a), 3)] or [
        ("masked-65", 2, 3), ("masked-65", 3, 5), ("masked-65", 2, 3, "two"), ("flags-65", 3, 5), ("masked-87", 3, 5), ("flags-87", 5, 5),
        ("gaussian-65", 3, 5), ("gaussian-87", 4, 7), ("estimates-65", 5, 7), ("estimates-87", 4, 7), ("open-65", 2, 3),
        ("open-65", 2, 2, "two"), ("stamped-87", 2, 3), ("plain-87", 3, 5), ("masked-65", 3, 4, "bound", BOUND),
        ("flags-65", 2, 3, "two", BOUND), ("masked-65", 3, 4, "wanted", WANTED), ("masked-87", 3, 5, "fewer", FEWER, 12),
        ("clear-65", 2, 3), ("clear-87", 3, 5, "first"), ("shaped-65", 3, 5, "", BOUND), ("shaped-flags-87", 3, 4, "", BOUND),
        ("seeded-65", 3, 5, "repair"), ("seeded-87", 2, 3, "repair")]
    sys.exit(not all([run(*case) for case in cases]))
