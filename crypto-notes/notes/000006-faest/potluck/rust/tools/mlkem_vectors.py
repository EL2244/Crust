#!/usr/bin/env python3
"""Print ML-KEM-768 test vectors made by OpenSSL 3.5 or later.

Usage: mlkem_vectors.py OPENSSL COUNT > crates/tf-core/src/mlkem/vectors.txt
"""
import hashlib
import pathlib
import subprocess
import sys
import tempfile

openssl, count = sys.argv[1], int(sys.argv[2])
with tempfile.TemporaryDirectory() as name:
    folder = pathlib.Path(name)

    def run(arguments):
        return subprocess.check_output([openssl, *arguments.split()], cwd=folder)

    print("#", run("version").decode().strip())
    print("# rho sigma z m SHA3-256(ek) SHA3-256(c) K (K after flipping one bit of c)")
    for index in range(count):
        d, z, m = (hashlib.sha256(f"{label} {index}".encode()).digest() for label in "dzm")
        run(f"genpkey -algorithm ML-KEM-768 -pkeyopt hexseed:{(d + z).hex()} -out key")
        ek = run("pkey -in key -pubout -outform DER")[-1184:]
        run(f"pkeyutl -encap -inkey key -pkeyopt hexikme:{m.hex()} -out c -secret shared")
        c = (folder / "c").read_bytes()
        damaged = bytearray(c)
        damaged[-1 - 67 * index % len(c)] ^= 1 << index % 8
        (folder / "c").write_bytes(damaged)
        run("pkeyutl -decap -inkey key -in c -secret rejected")
        seeds = hashlib.sha3_512(d + bytes([3])).digest()
        hashes = [hashlib.sha3_256(value).digest() for value in (ek, c)]
        secrets = [(folder / file).read_bytes() for file in ("shared", "rejected")]
        print(*(field.hex() for field in [seeds[:32], seeds[32:], z, m, *hashes, *secrets]))
