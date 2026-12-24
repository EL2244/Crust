#!/usr/bin/env python3
"""mutants.py TEST CIRCUITS WORK [JOBS [NAME ..]] : alters the circuit file in one place, lets the compiler and the advice adapt,
and lists the parts of the test that refuse the result. It also says whether the block verifier in C loads the file. The comparison with the circuit digest is off.

TEST is the compiled Test.lean, and CIRCUITS holds the circuits of V and S. The parts okAll and omOk do not read the file, and are left out.
The part flag is not in the test, but the theorems on the block proof assume it too.
"""
import contextlib
import io
import os
import shutil
import struct
import subprocess as sp
import sys
from concurrent.futures import ProcessPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE + "/image")
import compile as compiler
import drop_check as drop
from hashes import blake3
from pack import slurp, spill

PARTS = ("hdLanes headTop okN okBack renOk checkL V.c2 V.c3 V.c4 V.c5 S.c2 S.c3 S.c4 S.c5 t2 u3 format0 format1 format2 format3 format4 format5 format6 "
         "disj checkS checkP checkAsk words flag").split()
TEXT = HERE + "/image/main.txt"
PRODUCTS, LINEAR, SUMS, SINGLE = [0, 1, 2], [3], [8, *range(16, 32)], 32


def patch(name, at, value, form="<I"):
    b = bytearray(slurp(name))
    struct.pack_into(form, b, at, value(struct.unpack_from(form, b, at)[0]))
    spill(name, b)


def matrices(name):
    b = slurp(name)
    w = struct.unpack(f"<{len(b) // 8}Q", b)
    o, out = 8, []
    for _ in range(64):
        rows, ends, first = w[o], w[o + 2:o + 2 + w[o]], o + 2 + w[o]
        out.append([list(w[first + 4 * (ends[r - 1] if r else 0):first + 4 * ends[r]]) for r in range(rows)])
        o = first + 4 * w[o + 1]
    return list(w[:8]), out


def write_matrices(name, head, mats):
    w = list(head)
    for m in mats:
        ends, n = [], 0
        for row in m:
            n += len(row) // 4
            ends.append(n)
        w += [len(m), n] + ends + [x for row in m for x in row]
    spill(name, struct.pack(f"<{len(w)}Q", *w))


def drop_row(name, kind, where):
    """Clears one constraint of a circuit; where is its place among those of its kind, as a fraction."""
    head, mats = matrices(name)
    r = int(where * (max(len(mats[s]) for s in kind) - 1))
    while not any(r < len(mats[s]) and mats[s][r] for s in kind):
        r += 1
    for s in kind:
        if r < len(mats[s]):
            mats[s][r] = []
    write_matrices(name, head, mats)


def keep_rows(name, keep):
    head, mats = matrices(name)
    write_matrices(name, head, [m if keep(s) else [] for s, m in enumerate(mats)])


def program_sections(b):
    o, out = 24, []
    for z in 24, 56, 4, 4, 8, 8, 16, 16, 48:
        out.append(o)
        o += 8 + z * struct.unpack_from("<Q", b, o)[0]
    return out


def drop_last(name, section, size):
    """Removes the last entry of a list in a program over Keccak."""
    b = slurp(name)
    o = program_sections(b)[section]
    n = struct.unpack_from("<Q", b, o)[0] - 1
    spill(name, b[:o] + struct.pack("<Q", n) + b[o + 8:o + 8 + size * n] + b[o + 8 + size * (n + 1):])


def batch_format(at, value):
    """Alters one number of the batch's format, and computes its digest again."""
    patch("batch.kf", at, value)
    k = bytearray(slurp("batch.kf"))
    k[432:464] = blake3(b"pq/proof/node/fmt-k".ljust(32, b"\0") + struct.pack("<2Q", 1, 1) + k[72:392] + k[:64] + blake3(slurp("union.prog")) + blake3(slurp("union.prog.cov")))
    spill("batch.kf", k)


def drop_opened_product():
    """Removes the last wire from the list that ends the schedule."""
    b = slurp("union.prog.cov")
    n = struct.unpack_from("<I", b, 12)[0] - 1
    spill("union.prog.cov", b[:12] + struct.pack("<I", n) + b[16:16 + 4 * n] + b[20 + 4 * n:])
    batch_format(0, lambda x: x)


def top_level(g, level, field, value):
    patch("top.fmt", 448 * g + 4 * (12 + 8 * level + field), value)


def drop_check(where, n):
    sp.run([sys.executable, HERE + "/image/drop_check.py", "top.prog", "top.prog", where, str(n)], check=True, capture_output=True)


def top_sections():
    h, sec = drop.split(slurp("top.prog"))
    return h, sec, lambda: spill("top.prog", struct.pack("<64I", *h) + b"".join(bytes(s) + bytes(-len(s) % 64) for s in sec))


def short_input():
    """The last input is read as 8 bytes, and no constraint clears the other 8."""
    h, sec, write = top_sections()
    op, i = struct.unpack(f"<{h[15]}I", sec[10]), 0
    while op[i]:
        if op[i] == 1:
            last = i
        i += drop.OP_WORDS[op[i]]
    struct.pack_into("<I", sec[10], 4 * (last + 2), 8)
    h[16] -= 8
    write()


def absent_view():
    h, sec, write = top_sections()
    struct.pack_into("<I", sec[2], len(sec[2]) - 4, h[7])
    write()


def text(old, new):
    return {"text": (old, new)}


def env(**e):
    return {"env": e}


def at(stage, f, *a):
    return {"stage": stage, "do": lambda: f(*a)}


single = lambda kind: [SINGLE + s for s in kind]
QUERIES, POINT_BITS, FOLD_BITS = 3, 4, 5
MUTANTS = {
    "nothing": {},
    # the parameter text
    "other network": text("net 1", "net 2"),
    "other branch": text("branch 1", "branch 2"),
    "table of 2^12 anchors": text("anchors 13", "anchors 12"),
    "S with the number of V": text("id=10", "id=8"),
    "V opens 24 columns": text("V cb=1 t=25", "V cb=1 t=24"),
    "S grinds 14 bits at the points": text("gq=15", "gq=14"),
    "V with fewer seeds": text("rho=177", "rho=161"),
    "lists matched by position": text("list=live", "list=position"),
    # the circuits
    "V without one linear constraint": at("circuits", drop_row, "V.circ", single(LINEAR), 0.02),
    "V without one product": at("circuits", drop_row, "V.circ", single(PRODUCTS), 0.01),
    "V without one repeated constraint": at("circuits", drop_row, "V.circ", LINEAR, 0.5),
    "V without one sum of products": at("circuits", drop_row, "V.circ", single(SUMS), 0.9),
    "S without one linear constraint": at("circuits", drop_row, "S.circ", single(LINEAR), 0.5),
    "S without one repeated product": at("circuits", drop_row, "S.circ", PRODUCTS, 0.5),
    "S without products": at("circuits", keep_rows, "S.circ", lambda s: s % SINGLE == 3),
    "S without constraints": at("circuits", keep_rows, "S.circ", lambda s: False),
    "V without constraints": at("circuits", keep_rows, "V.circ", lambda s: False),
    "V's expansion differs from its circuit": at("wallet", patch, "V.exp", 8 * 7, lambda x: x ^ 2, "<Q"),
    "V's layer tables differ": at("wallet", patch, "V.exp", -8 * 8000, lambda x: x ^ 1, "<Q"),
    "S's layer tables differ": at("wallet", patch, "S.exp", -8 * 8000, lambda x: x ^ 1, "<Q"),
    # the programs that verify wallet proofs
    "V's program skips grinding": env(SKIP_V="grinding"),
    "V's program skips the claim on h": env(SKIP_V="claim on h"),
    "V's program skips the columns": env(SKIP_V="columns"),
    "V's program skips the tie of g2 to h": env(SKIP_V="g2 against h"),
    "S's program skips the decomposition": env(SKIP_S="decomposition"),
    "S's program admits zeta in K": env(SKIP_S="zeta lies in K"),
    "S's program lacks a fixed lane": at("wallet", drop_last, "S.prog", 8, 48),
    # the batch
    "other tag for the item hash": at("wallet", patch, "tag.bin", 16, lambda x: 28),
    "the union lacks a zero test": at("union", drop_last, "union.prog", 3, 4),
    "the union lacks a fixed lane": at("union", drop_last, "union.prog", 8, 48),
    "the schedule omits a wire": at("batch", drop_opened_product),
    "the batch opens 200 columns": at("batch", batch_format, 4 * (26 + QUERIES), lambda x: 200),
    "the batch grinds less at level 2": at("batch", batch_format, 4 * (26 + 16 + POINT_BITS), lambda x: x - 2),
    # the block proof
    "format 0 opens two columns": at("top", top_level, 0, 0, QUERIES, lambda x: 2),
    "format 3 grinds less at the points": at("top", top_level, 3, 1, POINT_BITS, lambda x: x - 1),
    "format 4 opens fewer columns at its last level": at("top", top_level, 4, 3, QUERIES, lambda x: x - 2),
    "format 5 grinds less at the points": at("top", top_level, 5, 2, POINT_BITS, lambda x: x - 2),
    "format 6 grinds less at the folds": at("top", top_level, 6, 0, FOLD_BITS, lambda x: x - 4),
    "format 2 has margin 3": at("top", patch, "top.fmt", 448 * 2 + 16, lambda x: 3),
    "format 1 sends fewer samples": at("top", top_level, 1, 1, 6, lambda x: x - 1),
    "last check dropped from the constraints": at("top", drop_check, "rows", -1),
    "last check dropped from the op list": at("top", drop_check, "ops", -1),
    "last check dropped from both": at("top", drop_check, "both", -1),
    "a short input with free high bytes": at("top", short_input),
    "a form names an absent view": at("top", absent_view),
    "batch verifier without grinding": env(DEL="1"),
    "batch verifier without paths that meet": env(DEL="8"),
    "batch verifier without roots": env(DEL="9"),
    "batch verifier without the final opening": env(DEL="10"),
    "batch verifier without a Keccak layer's check": env(DEL="21"),
    "batch verifier without the lane claims": env(DEL="22"),
    "batch verifier without the closing values": env(DEL="23"),
    "no check of the item hash": env(DEL="40"),
    # the container
    "other source files than the batch names": at("top", patch, "files.bin", 100, lambda x: x ^ 1),
    "a header word that must be zero": at("image", patch, "image", 8 * 60, lambda x: 1),
    "a section that runs past the end": at("image", patch, "image", 8 * 42, lambda x: x + 64),
}


def one(name, test, circuits, work):
    m, folder = MUTANTS[name], os.path.join(work, "".join(c if c.isalnum() else "-" for c in name))
    os.makedirs(folder, exist_ok=True)
    params = open(TEXT).read()
    old, new = m.get("text", ("", ""))
    assert old in params
    open(folder + "/text", "w").write(params.replace(old, new, 1))
    before = dict(os.environ)
    os.environ.update(m.get("env", {}))
    try:
        with contextlib.redirect_stdout(io.StringIO()):
            compiler.main(folder + "/text", circuits, folder, lambda s: s == m.get("stage") and m["do"]())
    except SystemExit as e:
        return f"{name}: the compiler stops ({str(e).splitlines()[-1][-80:]})"
    finally:
        os.environ.clear()
        os.environ.update(before)
    r = sp.run(f"ulimit -s 4000000; {test} image . - {' '.join(PARTS)}", shell=True, executable="/bin/bash", cwd=folder, capture_output=True, text=True)
    lines = dict(l.split(": ") for l in r.stdout.splitlines() if ": " in l)
    refused = [p if p in lines else p + " (no verdict)" for p in ["raw"] + PARTS if lines.get(p) != "true"]
    loads = sp.run([compiler.TOP + "/bin/block-proof", "digest", "image"], cwd=folder, capture_output=True).returncode == 0
    shutil.rmtree(folder)
    return f"{name}: " + ("refused by " + " ".join(refused) if refused else "passes") + ("; the C verifier loads it" if loads else "; the C verifier does not load it")


def main(test, circuits, work, jobs="4", *names):
    test, circuits, work = map(os.path.abspath, (test, circuits, work))
    names = list(names or MUTANTS)
    with ProcessPoolExecutor(int(jobs)) as pool:
        for line in pool.map(one, names, *([x] * len(names) for x in (test, circuits, work))):
            print(line, flush=True)


if __name__ == "__main__":
    main(*sys.argv[1:])
