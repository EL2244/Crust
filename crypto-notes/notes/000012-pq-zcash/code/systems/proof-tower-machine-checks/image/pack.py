#!/usr/bin/env python3
"""Packs the parts of a circuit file into one byte string, and takes it apart again.

pack.py sources OUT               writes section 10, the files of sources.txt, and prints the digest that the batch's format names
pack.py tag PARAMS                prints the tag block of the item hash, which ends the batch's format
pack.py pack FOLDER OUT           packs FOLDER; a missing part is an empty section
pack.py unpack IMAGE FOLDER       writes the sections as files
pack.py info IMAGE                prints sizes and digests
"""
import hashlib
import os
import struct
import sys

from hashes import blake3, pin

MAGIC = 0x6567616D692D7170  # "pq-image"
SECTIONS = ["seal.fmt", "top.fmt", "top.prog", "batch.fmt", "union.prog", "union.sched", "V.circ", "V.exp",
            "params.txt", "levels.bin", "files.bin", None, None, None, "lane.bin", "S.prog", "V.prog", "S.circ", "S.exp"]
SHAPE = ["cb", "t", "dd", "cf", "rho", "A", "gq", "id"]
HASH_PREFIX = 0x00687361682D7170  # "pq-hash"
ITEM_TAG = 27


def read_params(text):
    """Lines 'name value ..'; the lines V and S hold pairs name=value."""
    p = {}
    for line in text.splitlines():
        w = line.split("#")[0].split()
        if w:
            p.setdefault(w[0], w[1:])
    return p


def chain_id(p):
    net, (pid, lg_e, d_i, d_h, top) = int(p["net"][0]), map(int, p["ledger"])
    return blake3(struct.pack("<16Q", HASH_PREFIX, 2, 0, net, 0, 0, 0, 0, pid, lg_e, d_i, d_h, top, 0, 0, 0))


def tag_block(p):
    return struct.pack("<4Q", HASH_PREFIX, 0, ITEM_TAG, int(p["net"][0])) + chain_id(p)


def header(p, sec):
    h = [0] * 128
    tops = len(sec[1]) // 448
    h[0], h[3], h[7], h[10], h[15] = MAGIC, 19, 1, 1, 2
    h[8], h[9] = int(p["net"][0]), int(p["branch"][0])
    h[12], h[13] = len(sec[0]) // 240, tops
    h[11], h[14] = int(p["items"][0]), int(p["anchors"][0])
    for j, lane in enumerate("VS"):
        s = {k: int(v) for k, v in (x.split("=") for x in p[lane])}
        for i, name in enumerate(SHAPE):
            h[64 * j + 16 + i] = s[name]
        h[64 * j + 44], h[64 * j + 56] = 15, s.get("bound", 1)
        h[64 * j + 50], h[64 * j + 55] = s.get("margin", 0), s.get("chain", 0)
    for i, b in enumerate(sec):
        h[24 + i] = len(b)
    return struct.pack("<128Q", *h)


def pack(sec):
    body = b"".join(b + bytes(-len(b) % 64) for b in sec)
    return header(read_params(sec[8].decode()), sec) + body


def sections(m):
    o, out = 1024, []
    for n in struct.unpack_from("<19Q", m, 8 * 24):
        out.append(m[o:o + n])
        o += n + -n % 64
    return out


def entry(name, data):
    assert len(name) <= 24
    return name.encode().ljust(24, b"\0") + struct.pack("<Q", len(data)) + data


def slurp(path):
    with open(path, "rb") as f:
        return f.read()


def spill(path, data):
    with open(path, "wb") as f:
        f.write(data)


def read_folder(folder):
    paths = [n and os.path.join(folder, n) for n in SECTIONS]
    return [slurp(p) if p and os.path.exists(p) else b"" for p in paths]


def main(cmd, *a):
    if cmd == "sources":
        here = os.path.dirname(os.path.abspath(__file__))
        names = slurp(here + "/sources.txt").decode().split()
        inner = b"".join(entry(f"{i:02}.{os.path.basename(f)}", slurp(f"{here}/../../../{f}")) for i, f in enumerate(names))
        spill(a[0], entry("files", inner))
        print(blake3(inner).hex())
    elif cmd == "tag":
        print(tag_block(read_params(slurp(a[0]).decode())).hex())
    elif cmd == "pack":
        m = pack(read_folder(a[0]))
        spill(a[1], m)
        print(len(m), pin(m).hex())
    elif cmd == "unpack":
        os.makedirs(a[1], exist_ok=True)
        for n, b in zip(SECTIONS, sections(slurp(a[0]))):
            if n and b:
                spill(os.path.join(a[1], n), b)
    elif cmd == "info":
        m = slurp(a[0])
        for i, (n, b) in enumerate(zip(SECTIONS, sections(m))):
            if b:
                print(f"section {i:2} {n:12} {len(b):10} bytes  SHA-256 {hashlib.sha256(b).hexdigest()}")
        print(f"file {len(m)} bytes, circuit digest {pin(m).hex()}")


if __name__ == "__main__":
    main(*sys.argv[1:])
