#!/usr/bin/env python3
"""compile.py TEXT CIRCUITS OUT : derives the circuit file OUT/image from a parameter text and the two circuits.

CIRCUITS holds V.circ and S.circ, with their advice V.adv and S.adv. OUT also gets the parts, the advice files, reg.txt and the circuit digest.
The tools must be built (tools.sh). For control tests, SKIP_V and SKIP_S name a check that a wallet proof's program leaves out,
and DEL one that the block proof's program leaves out.
"""
import os
import shutil
import subprocess as sp
import sys

import pack

HERE = os.path.dirname(os.path.abspath(__file__))
CODE = os.path.normpath(HERE + "/../../..")
WALLET, TOP = CODE + "/shared/wallet-proof", CODE + "/short-proofs/short-tower-block"


def run(*cmd):
    r = sp.run(cmd, capture_output=True, text=True)
    if r.returncode:
        sys.exit(f"{cmd}: {r.stdout}{r.stderr}")
    return r.stdout.strip()


def pairs(words):
    return dict(w.split("=", 1) for w in words)


def main(text, circuits, out, after=lambda stage: None):
    """after is called between the stages, in the folder OUT; the control tests use it to alter a part."""
    text, circuits = os.path.abspath(text), os.path.abspath(circuits)
    os.makedirs(out, exist_ok=True)
    os.chdir(out)
    shutil.copy(text, "params.txt")
    p = pack.read_params(open(text).read())
    net, branch = p["net"][0], p["branch"][0]
    open("reg.txt", "w").write(f"net {net}\nbranch {branch}\n")
    for lane in "VS":
        shutil.copy(f"{circuits}/{lane}.circ", ".")
        if os.path.exists(f"{circuits}/{lane}.adv"):
            shutil.copy(f"{circuits}/{lane}.adv", "adv." + lane)
    after("circuits")
    for lane in "VS":
        s = pairs(p[lane])
        shape = ",".join([s[k] for k in pack.SHAPE] + ["15", net, branch, s.get("chain", "0"), "0", s.get("margin", "0")])
        open(lane + ".shape", "w").write(shape + "\n")
        skip = [os.environ["SKIP_" + lane]] if "SKIP_" + lane in os.environ else []
        print(lane, run(WALLET + "/bin/emit", lane + ".circ", shape, lane + ".prog", lane + ".exp", f"adv.{lane}.leaf", *skip))
    files = run(sys.executable, HERE + "/pack.py", "sources", "files.bin")
    pack.spill("tag.bin", pack.tag_block(p))
    after("wallet")
    b, t = pairs(p["batch"]), pairs(p["top"])
    run(WALLET + "/batch/bin/union", "join", "V.prog", "S.prog", "union.prog")
    after("union")
    print(run(WALLET + "/batch/bin/format", "union.prog", b["g"], b["live"], b["tiles"], b["margin"], b["levels"], "batch.kf", files, "tag.bin").splitlines()[0])
    after("batch")
    shutil.copy("union.prog.cov", "union.sched")
    shutil.copy("batch.kf", "batch.fmt")
    open("reg.txt", "a").write("leaf " + pack.slurp("batch.fmt")[432:464].hex() + "\n")
    client = TOP + "/bin/compile-client" + ("-hooks" if "DEL" in os.environ else "")
    print(run(client, "batch.kf", "tag.bin", "top.prog", p["anchors"][0], t["hints"], t["slots"]).splitlines()[0])
    run(sys.executable, TOP + "/make_formats.py", "params.txt", "top.prog", "top.fmt", t["list"])
    after("top")
    print(run(sys.executable, HERE + "/levels.py", "."))
    run(sys.executable, HERE + "/pack.py", "pack", ".", "image")
    after("image")
    *parts, whole = run(sys.executable, HERE + "/pack.py", "info", "image").splitlines()
    open("digest", "w").write(whole.split()[-1] + "\n")
    # The source files enter three sections and the circuit digest, which we leave out of the output.
    print("\n".join(l for l in parts if l.split()[2] not in ("files.bin", "batch.fmt", "top.prog")))
    print(f"top.prog {os.path.getsize('top.prog') / 1e6:.1f} MB, whole file {os.path.getsize('image') / 1e6:.1f} MB")


if __name__ == "__main__":
    main(*sys.argv[1:])
