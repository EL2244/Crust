"""The comb layouts of the C, Rust and Go implementations, read from their sources."""
import os, re
ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..")
read = lambda p: open(os.path.join(ROOT, p)).read()


def small():
    """(bits, backend, use, columns, tables, join, shift, words of an entry), as new_shape in c/curve.c chooses them"""
    text = re.search(r"shapes\[2\]\[2\]\[3\]\[2\] = \{(.*?)\};", read("code/small/c/curve.c"), re.S)[1]
    shapes = [(int(a), int(b)) for a, b in re.findall(r"\{(\d+), (\d+)\}", text)]
    text = re.search(r"best\[\]\[4\] = \{(.*?)\};", read("code/small/c/layouts.c"), re.S)[1]
    best = {(bits, name): row for *rows, name in re.findall(r"\{(.*?)\}, +\{(.*?)\}, +/\* (\w+)", text) for bits, row in zip((384, 521), rows)}
    fields = re.findall(r"\(Kind::([A-Z][a-z]*?2?)(384|521), (\d+), (\d+), \d+, \w+", read("code/small/rust/src/field.rs"))
    assert len(shapes) == 12 and len(best) == 16 and len(fields) == 15
    out = []
    for name, bits, unit, entry in fields:
        name, bits = {"P": "portable", "Narrow": "ifma128"}.get(name, name.lower()), int(bits)
        public, _, once = shapes[6 * (bits == 521) + 3 * (unit == "1"):][:3]       # with lanes, elements lie side by side
        c, m, join, shift = best[bits, name].split(", ")
        spare = public[0] * (-(-bits // public[0]) - 1) >= bits - 1
        out += [(bits, name, "secret", int(c), int(m), {"FROM_TOP": "top", "TWO_SUMS": "two sums"}[join], int(shift), int(entry)),
                (bits, name, "public", *public, "top or 2P" if spare else "2P", 0, int(entry)), (bits, name, "once", *once, "2P", 0, int(entry))]
    return out


def go():
    rows = re.findall(r'"P-(\d+)/(\w+)":\s+\{dimensions\{(\d+), (\d+)\}, dimensions\{(\d+), (\d+)\}\}', read("go/ecdsa.go"))
    assert len(rows) == 11 and "once := dimensions{(cv.bits + 5) / 6, 1}" in read("go/ecdsa.go")
    limbs = dict(ifma=[len(x.split(",")) for x in re.findall(r"at: \[\]int\{(.*?)\}", read("go/planes.go"))],
                 avx2=[int(x) for x in re.findall(r"planes: (\d+)", read("go/avx2_amd64.go"))], neon=[8, 9], sve2=[8, 9], go=[6, 9], words=[6])
    return [(int(b), f, use, int(c), int(t), "2P", 0, 2 * limbs[f][b == "521"]) for b, f, *d in rows
            for use, c, t in (("secret", *d[2:]), ("public", *d[:2]), ("once", (int(b) + 5) // 6, 1))]


def teeth(bits, columns, tables, shift=0):
    t = -(-bits // columns) + (shift > 0)
    return [(m + 1) * t // tables - m * t // tables for m in range(tables)]
