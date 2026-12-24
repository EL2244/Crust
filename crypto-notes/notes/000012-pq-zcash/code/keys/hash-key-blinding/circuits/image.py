#!/usr/bin/env python3
"""image.py TEXT SPEND OUT : derives the circuit file OUT/image of a ledger with blinded keys. It has two levels if TEXT has no line "batch".

TEXT holds the parameters, and SPEND the spend proof's circuit V.circ with its advice V.adv. OUT also gets the parts and the advice.
DRIVER names the built Lean driver. R sets another number of key proofs, and the image then stops at the wallet's proofs. The tower's and the seal's scripts do all the steps but those of the authority side.
"""
import os
import shutil
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE + "/../../../systems/proof-tower-machine-checks/image")
import compile as tower
import pack
from compile import WALLET, pairs, run


def link(driver, keys, spend, out):
    """The link's circuit, in the place of the signature circuit."""
    os.makedirs(out, exist_ok=True)
    if "rows" in keys:
        pack.spill(out + "/L.circ", b""), pack.spill(out + "/L.adv", b"")
    else:
        run(driver, "link", keys["r"], out + "/L.txt")
        print(run(HERE + "/bin/compile", out + "/L.txt", out + "/L"))
    for a, b in (out + "/L.circ", "S.circ"), (out + "/L.adv", "S.adv"), (spend + "/V.circ", "V.circ"), (spend + "/V.adv", "V.adv"):
        shutil.copy(a, f"{out}/{b}")


def side(driver, keys, circuits):
    """The program of the authority side, and the row file."""
    shutil.copy(circuits + "/L.wit", ".")
    shutil.copy(f"{HERE}/../row/prog/{keys['row']}", "row")
    os.rename("adv.S", "adv.L")
    shape = open("S.shape").read().strip().split(",")
    shape[11:13] = keys.get("chain", shape[11]), keys.get("words", "0")
    open("S.shape", "w").write(",".join(shape) + "\n")
    print("link:", run(WALLET + "/bin/emit", "S.circ", ",".join(shape), "adv.L.prog", "S.exp", "adv.L.leaf"))
    run(driver, "terms", "row", "row.terms")
    print("key proof:", run(HERE + "/bin/row_program", "row.terms", "adv.R.prog", "adv.R.leaf"))
    print("authority side:", run(HERE + "/bin/side_program", "S.prog", run(driver, "label"), "adv.L.prog", *["adv.R.prog"] * int(keys["r"])))
    pack.spill("files.bin", pack.slurp("files.bin") + pack.entry("row", pack.slurp("row")))
    if "R" in os.environ:
        sys.exit(run(sys.executable, tower.HERE + "/pack.py", "pack", ".", "image") and 0)


def direct(driver, keys):
    """The same for the variant with no link."""
    rows = keys["rows"].split(",")
    for n, row in enumerate(rows):
        shutil.copy(f"{HERE}/../row/prog/{row}", f"row{n}")
        run(driver, "terms", f"row{n}", "row.terms")
        print("key proof:", run(HERE + "/bin/row_program", "row.terms", f"adv.R{n}.prog", f"adv.R{n}.leaf"))
        pack.spill("files.bin", pack.slurp("files.bin") + pack.entry(f"row{n}", pack.slurp(f"row{n}")))
    print("authority side:", run(HERE + "/bin/side_program", "S.prog", run(driver, "label"), run(driver, "start"), *[f"adv.R{n}.prog" for n in range(len(rows))]))


def seal(text, p, circuits, out, after):
    os.chdir(out)
    shutil.copy(text, "params.txt")
    for lane in "VS":
        s = pairs(p[lane])
        open(lane + ".shape", "w").write(",".join([s[k] for k in pack.SHAPE] + ["15", p["net"][0], p["branch"][0], "0", "4", s["margin"]]) + "\n")
        shutil.copy(f"{circuits}/{lane}.circ", ".")
        shutil.copy(f"{circuits}/{lane}.adv", "adv." + lane)
    print("V", run(WALLET + "/bin/emit", "V.circ", open("V.shape").read().strip(), "V.prog", "V.exp", "adv.V.leaf"))
    pack.spill("files.bin", b"")
    pack.spill("tag.bin", pack.tag_block(p))
    after()
    parts = [f"{x}.{k}={x}.{e}" for x in "VS" for k, e in (("circuit", "circ"), ("expanded", "exp"), ("shape", "shape")) if os.path.exists(f"{x}.{e}")]
    print(run(sys.executable, HERE + "/../../../recursion/masked-wallet-aggregation/circuit/build.py", "V.prog", "S.prog", "image", "text=params.txt", "source=files.bin", *parts))


if __name__ == "__main__":
    text, spend, out = map(os.path.abspath, sys.argv[1:])
    p = pack.read_params(open(text).read())
    driver, keys, circuits = os.path.abspath(os.environ["DRIVER"]), pairs(p["keys"]), out + "/circuits"
    keys["r"] = os.environ.get("R", keys["r"])
    link(driver, keys, spend, circuits)
    if "batch" in p:
        tower.main(text, circuits, out, lambda stage: stage == "wallet" and side(driver, keys, circuits))
    else:
        seal(text, p, circuits, out, lambda: direct(driver, keys) if "rows" in keys else side(driver, keys, circuits))
