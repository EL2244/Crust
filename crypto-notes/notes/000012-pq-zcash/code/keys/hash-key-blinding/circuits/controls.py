#!/usr/bin/env python3
"""controls.py DRIVER SPEND WORK : alters the authority side in one place, lets the advice adapt, and lists the parts of imageE that refuse it.
DRIVER is the built Three.lean. The images stop at the wallet's proofs."""
import os
import struct
import subprocess as sp
import sys
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import image
from image import WALLET, pack, run, tower

PARTS = "okP setR checkE exact wires formats link.c2 link.c4 link.idle1 link.idle2 row.agree row.layout row.idle1 row.idle2".split()
driver, spend, work = map(os.path.abspath, sys.argv[1:])


def side(d, label=None):
    run(HERE + "/bin/side_program", d + "/S.prog", label or run(driver, "label"), d + "/adv.L.prog", d + "/adv.R.prog", d + "/adv.R.prog")


def row(d, change=lambda w: None, skip=()):
    w = list(struct.unpack("<3524Q", pack.slurp(d + "/row")))
    old = struct.pack("<3524Q", *w)
    assert old in pack.slurp(d + "/files.bin")
    change(w)
    pack.spill(d + "/row", struct.pack("<3524Q", *w))
    pack.spill(d + "/files.bin", pack.slurp(d + "/files.bin").replace(old, pack.slurp(d + "/row")))
    run(driver, "terms", d + "/row", d + "/row.terms")
    run(HERE + "/bin/row_program", d + "/row.terms", d + "/adv.R.prog", d + "/adv.R.leaf", *skip)
    side(d)


def link(d, drop=None, skip=()):
    """drop: the number of a check of the relation that the circuit leaves out; skip: a check that the link's verifier leaves out"""
    if drop is not None:
        lines = open(d + "/circuits/L.txt").read().splitlines(True)
        del lines[[i for i, l in enumerate(lines) if l.startswith("zero")][drop]]
        open(d + "/L.txt", "w").writelines(lines)
        run(HERE + "/bin/compile", d + "/L.txt", d + "/L")
        os.replace(d + "/L.circ", d + "/S.circ"), os.replace(d + "/L.adv", d + "/adv.L")
    run(WALLET + "/bin/emit", d + "/S.circ", open(d + "/S.shape").read().strip(), d + "/adv.L.prog", d + "/S.exp", d + "/adv.L.leaf", *skip)
    side(d)


def wires(d, change):
    """change(k, lane) gives the new lane of each view that stands for public word k of the second key proof"""
    b = bytearray(pack.slurp(d + "/S.prog"))
    at = 32 + 24 * struct.unpack_from("<Q", b, 24)[0]
    count = lambda f: struct.unpack_from("<Q", f, 32 + 24 * struct.unpack_from("<Q", f, 24)[0])[0]
    R = pack.slurp(d + "/adv.R.prog")
    first, r = count(pack.slurp(d + "/adv.L.prog")) + count(R), 40 + 24 * struct.unpack_from("<Q", R, 24)[0]
    for i in range(count(R)):
        if R[r + 56 * i] == 2:
            o = at + 8 + 56 * (first + i) + 16
            struct.pack_into("<I", b, o, change(struct.unpack_from("<I", R, r + 56 * i + 8)[0], struct.unpack_from("<I", b, o)[0]))
    pack.spill(d + "/S.prog", b)


def put(i, v):
    return lambda w: w.__setitem__(i, v(w[i]))


own = lambda k: 50 * (379 + 175) + 8 + 2 * k   # the lane where the second key proof itself reads word k
CONTROLS = {
    "unchanged": lambda d: None,
    "key proof: one bit less of grinding": lambda d: row(d, put(5, lambda x: x - 1)),
    "key proof: another constant of the key's tag": lambda d: row(d, put(13, lambda x: x ^ 1)),
    "key proof: a row reads another word": lambda d: row(d, put(3000, lambda x: x ^ 1)),
    "key proof's verifier: no closing check": lambda d: row(d, skip=["34"]),
    "key proof's verifier: first grinding not checked": lambda d: row(d, skip=["0"]),
    "key proof's verifier: a column's message not checked": lambda d: row(d, skip=["35"]),
    "key proof's verifier: last check left out": lambda d: row(d, skip=["238"]),
    "link: first check of the relation left out": lambda d: link(d, 0),
    "link: last check of the relation left out": lambda d: link(d, -1),
    "link's verifier: no check of the filler bytes": lambda d: link(d, skip=["filler"]),
    "authority side: another prefix of the message": lambda d: side(d, "00" + run(driver, "label")[2:]),
    "authority side: second label not tied to the first": lambda d: wires(d, lambda k, l: own(k) if k >= 12 else l),
    "authority side: second key proof starts anywhere": lambda d: wires(d, lambda k, l: own(k) if 4 <= k < 8 else l),
}


def control(name):
    d = f"{work}/{list(CONTROLS).index(name)}"
    run("sh", "-c", f"rm -rf {d}; cp -r {work}/base {d}")
    CONTROLS[name](d)
    run(sys.executable, tower.HERE + "/pack.py", "pack", d, d + "/image")
    out = sp.run([driver, "test", "2", d + "/image", d, *PARTS], capture_output=True, text=True).stdout
    return f"{name}: " + (", ".join(p for p in PARTS if f"{p}: true" not in out) or "passes")


sp.run([sys.executable, HERE + "/image.py", HERE + "/three.txt", spend, work + "/base"], env=dict(os.environ, R="2", DRIVER=driver), check=True, capture_output=True)
with ThreadPoolExecutor(7) as pool:
    print("\n".join(pool.map(control, CONTROLS)))
