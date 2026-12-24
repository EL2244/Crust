#!/usr/bin/env python3
"""The centred row of Glaze: two programs in C against the vectors in section 9 of specs/glaze-centred.md.

Run: python3 check.py FILE   with that specification as FILE. It exits 0 if all lines agree and each planted fault shows.
It needs cc and pycryptodomex, and takes about 25 core-minutes, nearly all for the 4,096 trials of Rate on 28 rows.

centred.c forms the lines of Centre, SteerC and Rate, the seeds of the deal and the pick-view, and the verdicts that
../tests/centred.rs holds for a very wide row 0. key_check.c forms the lines of KeyCheck, and m0 and b of two rows.
printed.py and the crate's tests take the other lines.

Centre, SteerC, the trial of Rate and KeyCheck were written from the text of this specification and of Glaze's, and are
independent of the crates and of the reference in Python. Each program has its own arithmetic, and centred.c has its own
Keccak and NTT. The inputs follow section 9. This file draws the rests of KeyCheck and forms their digests, with the
cSHAKE256 of pycryptodomex. The programs handle public test values alone, and neither runs in constant time.
"""
import os
import re
import struct
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from Cryptodome.Hash import cSHAKE256

from lines import Section

HERE = Path(__file__).resolve().parent
REDUCED = HERE.parents[3] / "specs/reference/glaze-centred-reduced.bin"
PICKS = [(12, 3), (12, 15), (12, 629), (12, 2157), (24, 2779), (26, 2373)]
RESTS = [(20, 1, (12, 2)), (28, 1, (1, 1)), (12, 2520, (47000, 9500)), (12, 2520, "tie"), (20, 1, "spike"), (112, 1, (12, 2)),
         (101, 6, (85, 15)), (120, 2520, (6000, 4500)), (12, 2520, (47000, 12500)), (28, 100, (100, 150)), (20, 1, (12, 3))]
# A name, the text to change and its replacement.
CENTRED_FAULTS = [
    ("step 2 of Centre saturates", "g[j] = ((s + 8) & 15) - 8;", "g[j] = (((s > 32767 ? 32767 : s) + 8) & 15) - 8;"),
    ("step 3 of Centre saturates", "i64 a = sgn(s, 32);", "i64 a = s > INT32_MAX ? INT32_MAX : s < INT32_MIN ? INT32_MIN : s;"),
    ("c1 from two phases", "V[q][i] = (V[q][i] + T1[q][i]) % Q;\n                c1[q][i] = coarse(phase(V[q][i]) + 2048);",
     "c1[q][i] = coarse(phase(W[q][i]) + phase(mod_q(V[q][i] + T1[q][i] - W[q][i])) + 2048);"),
    ("the last offset at a tie", "if (best < 0 || sc < best) {", "if (best < 0 || sc <= best) {"),
    ("the last place at a tie", "llabs(lo[i]) > llabs(lo[bi])", "llabs(lo[i]) >= llabs(lo[bi])"),
    ("no rule on x[0][0]", "int first = (x[0] % 16 == 0);", "int first = 0;"),
    ("Decompose takes no 1 off in the top half-interval", "*lo = r0 - 1;", "*lo = r0;"),
    ("no test of the hints", "if (u != p.w1[256 * q + i]) bad = 1;", "(void)u;"),
    ("dev2 on row 0", "noise(&D, q ? r->dev2 : r->dev0, e);", "noise(&D, r->dev2, e);"),
]
KEY_CHECK_FAULTS = [
    ("var2 on polynomial l", "c->top0 = 12 * r->dev0 * r->dev0", "c->top0 = 12 * r->dev2 * r->dev2"),
    ("the cell of 11 bits on all rows", "cell = (Q - 1) >> r->bits", "cell = (Q - 1) >> 11"),
    ("quotients round down", "return a < 0 ? -(i128)quo : (i128)quo;", "return a < 0 ? -(i128)quo - 1 : (i128)quo;"),
    ("no K4 on the spread", "if (c->spread * r->root > 100 * r->room) return K4;", ""),
    ("no K3 on the spread", "if ((i128)c->spread * c->spread * V > (i128)(100 * R) * (100 * R)) return K3;", ""),
    ("no cut", "if (t >= 1) v = v > 364 ? 364 : v < -364 ? -364 : v;", ""),
    ("no floor", "u128 v = (u128)1 << 44;", "u128 v = 0;"),
    ("no slack", "- 4096 -", "-"),
    ("no 16^2 taken off var0", "- 256 * c->den0;", ";"),
    ("no 1 in the lift", "kap[0] += 1 -", "kap[0] += 0 -"),
    ("kappa rounds down", "i128 s = (i128)1 << 86;", "i128 s = 0;"),
    ("D for D^2", "u128 DD = (u128)D * D,", "u128 DD = (u128)D,"),
    ("the smoothing constant of 65 on 87", "smooth = 941;", "smooth = 1183;"),
    ("cosines of 47 bits", "C[i] = cos48((int64_t)i << 39);", "C[i] = cos48((int64_t)i << 39) & ~1LL;"),
]


def stream(label, *parts):
    size = lambda n: (lambda b: bytes([len(b)]) + b)(n.to_bytes(max(1, (n.bit_length() + 7) // 8), "big"))
    return cSHAKE256.new(b"".join(size(8 * len(p)) + p for p in parts), custom=label.encode())


def digest(values):
    return stream("glaze/test-digest", b"".join(struct.pack("<I", int(v) % 2**32) for v in values)).read(16).hex()


def rest(form, a):
    if a == "spike":
        return [[100, 100] + [0] * 254] + [[0] * 256] * 10
    if a == "tie":
        x = rest(form, (47000, 9500))
        for j, i, less in ((0, 37, 1), (1, 205, 3), (6, 234, 1500)):
            x[j][i] -= less
        return x
    (k, l), draw = {65: (6, 5), 87: (8, 7)}[form], stream("glaze/test-rest", bytes([form]))

    def below(n):
        while (v := int.from_bytes(draw.read(8), "little")) >= 2**64 - 2**64 % n:
            pass
        return v % n

    x = [[below(2 * a[j >= l] + 1) - a[j >= l] for _ in range(256)] for j in range(l + k)]
    return [[0 if form == 87 and j >= l and i % 3 == 2 else v for i, v in enumerate(p)] for j, p in enumerate(x)]


def build(folder, name, fault=None):
    """Compiles a program, with one text changed if a fault is named."""
    text, out = (HERE / f"{name}.c").read_text(), Path(tempfile.mkdtemp(dir=folder)) / name
    if fault:
        assert text.count(fault[1]) == 1, fault[0]
        text = text.replace(fault[1], fault[2])
    subprocess.run(["cc", "-O3", "-o", out, "-x", "c", "-"], input=text, text=True, check=True)
    return out


def centred(program, mode, row=(), *more):
    row = [row[0], row[2], row[1], *row[3:6]] if row else []
    done = subprocess.run([program, REDUCED, mode, *map(str, [*row, *more])], capture_output=True, text=True, check=True)
    return [line.split() for line in done.stdout.splitlines()]


def centred_lines(program, rows):
    """The short lines of centred.c, as labels and values."""
    out = []
    for head, *v in centred(program, "lines"):
        out.append({
            "stream": lambda: ("stream begins", v[1:]),
            "centre": lambda: (v[0], v[1:]),
            "equal": lambda: ("ones every f {1} g {2} y {3} {4}".format(*v), v[:4]),
            "steer": lambda: (f"{v[0]} {v[1]}", v[2:]),
            "other": lambda: (f"reduced {v[2]}", v[:2]),
            "view": lambda: ("pick-view", v),
        }.get(head, lambda: (head, v))())
    return out + [("row trial", [no, r, *centred(program, "pick", rows[no], r)[0]]) for no, r in PICKS]


def key_check(program, no, scale, x):
    """The verdict, G_0, room, the root of step 2, and target and all of kappa if the check reaches them."""
    words = struct.pack(f"<{256 * len(x)}i", *(v for p in x for v in p))
    verdict, *v = subprocess.run([program, str(no), str(scale)], input=words, capture_output=True, check=True).stdout.decode().split()
    kappa = [int(t) for t in v[131:]]
    return verdict, v[:3], v[3:131], kappa and kappa + [0] + [-t for t in kappa[:0:-1]]


def key_check_lines(program, rows):
    out = []
    for no, scale, a in RESTS:
        verdict, upper, target, kappa = key_check(program, no, scale, rest(rows[no][0], a))
        named, sizes = (a, ()) if isinstance(a, str) else ("", a)
        out.append((f"{named} {verdict}", [no, scale, *sizes, *upper, *([digest(target), *kappa[:4], digest(kappa)] if kappa else [])]))
    return out


def main():
    section = Section(Path(sys.argv[1]).read_text())
    rows, failed = section.rows(), section.failed
    with tempfile.TemporaryDirectory() as folder, ThreadPoolExecutor(min(4, os.cpu_count() or 1)) as pool:
        steer, check = build(folder, "centred"), build(folder, "key_check")
        for labels, values in centred_lines(steer, rows) + key_check_lines(check, rows):
            section.expect(labels, values)
        table = re.findall(r"^    \{(\d+), (\d+, \d+, \d+, \d+, \d+, \d+, \d+)\},$", (HERE / "key_check.c").read_text(), re.M)
        if {int(no): tuple(map(int, r.split(","))) for no, r in table} != rows or len(rows) != 50:
            failed.append("the rows of key_check.c are not those of Tables 1 and 2")
        for line in subprocess.run([check, "consts"], capture_output=True, text=True, check=True).stdout.splitlines():
            no, m0, _, b = line.split()[:4]
            if no in ("12", "26"):
                section.expect("", [no, m0, b])
        wide = centred(steer, "first", (*rows[17][:4], 10000, 170000))[0][0]
        if f"assert_eq!(trials, 0x{wide});" not in (HERE.parent / "tests/centred.rs").read_text():
            failed.append(f"tests/centred.rs does not hold the verdicts {wide} on the wide row")

        def shows(name, fault, form):
            program = build(folder, name, fault)
            missed = [labels for labels, values in form(program, rows) if not Section(section.text).holds(labels, values)]
            if name == "centred" and centred(program, "first", (*rows[17][:4], 10000, 170000))[0][0] != wide:
                missed.append("the wide row")
            return fault[0], program, missed

        faults = [("centred", f, centred_lines) for f in CENTRED_FAULTS] + [("key_check", f, key_check_lines) for f in KEY_CHECK_FAULTS]
        planted = {}
        for name, program, missed in pool.map(lambda job: shows(*job), faults):
            planted[name] = program
            print(f"control, {name}: {len(missed)} lines fail")
            if not missed:
                failed.append(f"no line shows the fault: {name}")
        # The controls that the section prints.
        begins = lambda name, no, scale, a: key_check(planted[name], no, scale, rest(rows[no][0], a))[3][:4]
        section.expect("control var2 kappa begins", [v for case in RESTS[:3] for v in begins("var2 on polynomial l", *case)])
        section.expect("control cell kappa begins", [112, *begins("the cell of 11 bits on all rows", *RESTS[5])])
        equal = [v for head, *v in centred(planted["step 2 of Centre saturates"], "lines") if head == "equal"][0]
        section.expect("ones every {4} saturates g {2} y {3}".format(*equal), equal[2:4])
        y = lambda program: {v[0]: v[-1] for head, *v in centred(program, "lines") if head == "centre"}
        true, saturated = y(steer), y(planted["step 3 of Centre saturates"])
        if [name for name in true if true[name] != saturated[name]] != ["stream", "least", "most", "leastM"]:
            failed.append("a saturating sum in step 3 changes y on other files")
        # The last block. The two rows with a digest run first, and a failure so far ends the run.
        counts = {}
        for numbers in ([12, 26], [no for no in range(1, 29) if no not in (12, 26)]):
            if failed:
                break
            for no, ((count, pd),) in zip(numbers, pool.map(lambda no: centred(steer, "rate", rows[no]), numbers)):
                counts[no] = count
                if no in (12, 26):
                    section.expect("pd row", [no, pd])
        else:
            for first in (1, 15):
                section.expect("counts rows", [first, first + 13, *(counts[no] for no in range(first, first + 14))])
            failed += [f"not formed: {value}" for value in section.unformed(1, last=True)]
    print("\n".join(failed) or "all lines agree")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
