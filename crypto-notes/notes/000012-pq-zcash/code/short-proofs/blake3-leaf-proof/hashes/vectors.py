#!/usr/bin/env python3
"""Compares the hash call under each cargo feature with a library, on 200 random inputs."""
import hashlib, os, random, struct, subprocess, sys
from blake3 import blake3
from Crypto.Hash import TurboSHAKE256

os.chdir(os.path.dirname(os.path.abspath(__file__)))
rnd = random.Random(1)
IV = bytes.fromhex("6a09e667bb67ae853c6ef372a54ff53a510e527f9b05688c1f83d9ab5be0cd19")
swap = lambda b: struct.pack(f"<{len(b) // 4}I", *struct.unpack(f">{len(b) // 4}I", b))


def case(name, size):
    """A tweak, the input bytes and the expected output bytes."""
    t = rnd.getrandbits(56)
    if name == "sha":   # one padded block of 55 bytes from the standard initial value
        m = rnd.randbytes(55)
        return 440 << 32, swap(IV + m + b"\x80"), swap(hashlib.sha256(m).digest())
    x = rnd.randbytes({"": 96, "b2s": 80, "b2b": 160}.get(name, 128))
    if name == "":
        return t, x, blake3(x[32:], key=x[:32]).digest(size, seek=64 * t)
    if name == "b2s":
        return t, x, hashlib.blake2s(x[16:], salt=x[:8], person=x[8:16], leaf_size=t >> 32, node_offset=t % 2**32).digest()
    if name == "b2b":
        return t, x, hashlib.blake2b(x[32:], digest_size=size, salt=x[:16], person=x[16:32], node_offset=t).digest()
    m = x + t.to_bytes(7, "little")
    return t, x, hashlib.shake_256(m).digest(size) if name == "k24" else TurboSHAKE256.new(data=m, domain=0x1F).read(size)


words = lambda b: " ".join(f"{w:x}" for w in struct.unpack(f"<{len(b) // 8}Q", b))
wrong = 0
for features in ("", "b2s", "b2b", "sha", "k24", "k12", "b2b,p2", "k24,p2", "k12,p2"):
    cases = [case(features.split(",")[0], 48 if "p2" in features else 32) for _ in range(200)]
    got = subprocess.run(["cargo", "run", "-q", "--target-dir", "target/vectors", "--bin", "call", "--features", features], check=True, text=True,
                         input="".join(f"{t:x} {words(x)}\n" for t, x, _ in cases), stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                         env=dict(os.environ, RUSTFLAGS="-C target-cpu=native")).stdout.split("\n")
    same = sum(g == words(y) for g, (_, _, y) in zip(got, cases))
    wrong += len(cases) - same
    print(f"{features or 'BLAKE3'}: {same} of {len(cases)} agree")
sys.exit(wrong > 0)
