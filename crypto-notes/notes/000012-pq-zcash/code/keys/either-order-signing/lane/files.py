#!/usr/bin/env python3
"""files.py TOWER SLOT OUT : the circuit file of a tower whose batch slots hold the value verifier and the odd half SLOT.

TOWER is a folder of parts of the tower's main circuit file, and SLOT a program from slot_program with SLOT.lane beside it.
The block proof's program grows with the lane, so its commitment levels get new lengths, and as many columns as they then need.
For control tests, SKIP names a check that the lane's verifier leaves out, DEL one that the batch's verifier leaves out,
and CUT=1 leaves one constraint of the value verifier in the slot.
"""
import contextlib
import io
import os
import shutil
import struct
import subprocess as sp
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
CODE = os.path.normpath(HERE + "/../../..")
IMAGE, BATCH, TOP = CODE + "/systems/proof-tower-machine-checks/image", CODE + "/shared/wallet-proof/batch/bin", CODE + "/short-proofs/short-tower-block"
sys.path.insert(0, IMAGE)
import levels
import pack


def run(*cmd):
    r = sp.run(cmd, capture_output=True, text=True)
    if r.returncode:
        sys.exit(f"{cmd}: {r.stdout}{r.stderr}")
    return r.stdout.strip()


def resized(text, calls, hints):
    """The level lines for a program with that many units of calls and hints."""
    rows, out = [l.split() for l in text.splitlines() if l.startswith("level\t")], []
    for g in range(7):
        mine = [[int(x) for x in r[2:]] for r in rows if r[1] == f"top{g}"]
        segments = ((4 * calls + hints + (3 >> g) + 1) << g) + 1
        ln = mine[0][2] - 17
        assert segments <= 2 << ln
        last = -(-256 * segments >> sum(m[1] for m in mine[1:]))
        for l, m in enumerate(mine):
            k, nv, (R, n) = last << sum(x[1] for x in mine[l + 1:]), ln + 9 - sum(x[1] for x in mine[1:l + 1]), (m[1], m[3])
            agree = levels.pinned(R, nv, n, k, m[7] - 4, 4 if l == 0 else 2)[0]
            m[4], m[5] = k, next(t for t in range(8, 128) if levels.queries_ok(4, n, t, m[6], agree))
            out.append("\t".join(["level", f"top{g}"] + [str(x) for x in m]))
    return "\n".join([l for l in text.splitlines() if not l.startswith("level\t")] + out) + "\n"


def lists(b):
    o, out = 24, []
    for size in 24, 56, 4, 4, 8, 8, 16, 16, 48:
        n = size * struct.unpack_from("<Q", b, o)[0]
        out.append((size, b[o + 8:o + 8 + n]))
        o += 8 + n
    return out


def cut():
    u, v = pack.slurp("union.prog"), lists(pack.slurp("V.prog"))
    parts = [x[4 * (len(v[3][1]) // 4 - 1):] if i == 3 else x[len(v[8][1]):] if i == 8 else x for i, (_, x) in enumerate(lists(u))]
    pack.spill("union.prog", u[:24] + b"".join(struct.pack("<Q", len(x) // s) + x for (s, _), x in zip(v, parts)))


def main(tower, slot, out):
    tower, slot = os.path.abspath(tower), os.path.abspath(slot)
    os.makedirs(out, exist_ok=True)
    os.chdir(out)
    for f in ["V.circ", "V.exp", "V.prog", "V.shape", "files.bin", "tag.bin", "adv.V", "adv.V.leaf"]:
        if os.path.exists(f"{tower}/{f}"):
            shutil.copy(f"{tower}/{f}", ".")
    text = open(tower + "/params.txt").read()
    p = pack.read_params(text)
    open("reg.txt", "w").write(f"net {p['net'][0]}\nbranch {p['branch'][0]}\n")
    shutil.copy(slot, "S.prog")
    lane = pack.slurp(slot + ".lane")
    for f in "union.prog.lane", "lane.bin":
        pack.spill(f, lane[:8] + pack.slurp("V.prog")[:8] + lane[16:])
    print(run(BATCH + "/union", "join", "V.prog", "S.prog", "union.prog"))
    if "CUT" in os.environ:
        cut()
    calls, hints = struct.unpack("<2I", pack.slurp("union.prog")[:8])
    live = -(-calls // 64)
    tiles = max(-(-(calls + -(-hints // 12) + 1) // 64), live + 1)
    b = dict(w.split("=") for w in p["batch"])
    files = pack.slurp(tower + "/batch.fmt")[360:392].hex()
    print(f"tiles {live} of {tiles};", run(BATCH + "/format", "union.prog", b["g"], str(live), str(tiles), b["margin"], b["levels"], "batch.kf", files, "tag.bin"))
    shutil.copy("union.prog.cov", "union.sched")
    shutil.copy("batch.kf", "batch.fmt")
    open("reg.txt", "a").write("leaf " + pack.slurp("batch.fmt")[432:464].hex() + "\n")
    print(run(HERE + "/bin/compile-client" + ("-test" if {"SKIP", "DEL"} & set(os.environ) else "") + ("-many" if lane[:4] == b"wide" else ""), "batch.kf", "tag.bin", "top.prog", p["anchors"][0], "0", "20"))
    assert f"live={b['live']} tiles={b['tiles']}" in text
    text = text.replace(f"live={b['live']} tiles={b['tiles']}", f"live={live} tiles={tiles}")
    open("params.txt", "w").write(resized(text, *struct.unpack("<2I", pack.slurp("top.prog")[:8])))
    run(sys.executable, TOP + "/make_formats.py", "params.txt", "top.prog", "top.fmt", "live")
    checked = run(sys.executable, IMAGE + "/levels.py", ".")
    print("levels", checked.count(" ok"), "of", len(checked.splitlines()))
    print("image", run(sys.executable, IMAGE + "/pack.py", "pack", ".", "image"))


if __name__ == "__main__":
    main(*sys.argv[1:])
