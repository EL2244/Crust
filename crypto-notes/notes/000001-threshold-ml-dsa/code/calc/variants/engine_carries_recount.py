"""Bytes of the printed designs on the ring engine, for Multiply without carries and with carries (proofs/engine-carries.md).
Run: python3 engine_carries_recount.py   (about a minute). Each count is the design's own, with round 3 taken from _carries_count.py. Each part runs in a process of its own.
Controls: without carries each count returns the printed figure within its rounding, two planted changes move the count with carries, and narrower moduli leave a carry no room.
Its parts stand in _carries_NAME.py, such as _carries_formsb.py and _carries_glaze.py, which it loads by name.
"""
import subprocess
import sys
from importlib import import_module
import _carries_count as K

PARTS = ("moulin", "forms", "formsb", "glaze", "lasting", "others")
good = True


def check(name, ok):
    global good
    good &= bool(ok)
    print("ok  " if ok else "FAIL", name)


def show(x):
    if x is None:
        return "-"
    return "%.1f MB" % (x / 1e6) if x >= 9.995e6 else "%.2f MB" % (x / 1e6) if x >= 0.9995e6 else "%.0f kB" % (x / 1e3) if x >= 99.95e3 else "%.1f kB" % (x / 1e3) if x >= 999.5 else "%.1f B" % x


def near(printed, x, room=0.005):
    """x differs from the printed figure by at most room times that figure, or by about half a unit of its last digit, where trailing zeros past the second digit and places after the point do not count as digits."""
    if printed is None or x is None:
        return True
    digits = len(("%.0f" % printed).rstrip("0"))
    return abs(x - printed) <= max(room * printed, 0.51 * 10 ** (len("%.0f" % printed) - max(digits, 2)))


def one(name):
    part, pair = import_module("_carries_" + name), lambda x: "; ".join(show(v) for v in x)
    rows, missed = getattr(part, "rows", list)(), []
    for design, setting, figure, printed, old, new, slots in rows:
        printed = (tuple(printed) + (None,))[:2] if printed else (None, None)
        where = "%g, %g, %.0f%%" % (slots[0], slots[1], 100 * slots[2] / (slots[1] * (slots[3] if len(slots) > 3 else K.N))) if slots and slots[0] else "-"
        change = "; ".join("%+.0f%%" % (100 * (b / a - 1)) if a and b else "-" for a, b in zip(old, new))
        print("  %s | %s | %s | %s | %s | %s | %s | %s" % (design, setting, figure, where, pair(printed), pair(old), pair(new), change))
        if not all(near(p, x) for p, x in zip(printed, old)):
            missed.append("%s, %s, %s" % (design, setting, figure))
    if rows:
        check("control: the count without carries returns the printed figure on the %d rows above that print one%s" % (sum(1 for r in rows if r[3]), "".join(", but not on " + m for m in missed)), not missed)
    checks = part.checks()
    alike = lambda text: "the count without carries gives" in text or "the count without carries returns the printed figure" in text
    own = [ok for text, ok in checks if ok and alike(text)]
    if own:
        check("control: %d closer tests of the same kind in this part" % len(own), True)
    for text, ok in checks:
        if not (ok and alike(text)):
            check(text, ok)


if len(sys.argv) > 1:
    one(sys.argv[1])
    sys.exit(0 if good else 1)
print("bits of a slot in round 3, without carries and with carries (hidden, opened):", ", ".join("T = %d: %d and %.2f, %.2f" % (t, 40 + (15 * t).bit_length(), K.word(t) / 11, 44 + K.word(t) / 11) for t in (2, 3, 7, 17, 25, 67, 128)))
print("design | setting | figure | ciphertexts, pairs, share of opened slots | printed | without carries | with carries | change")
for name in PARTS:
    run = subprocess.run([sys.executable, "-B", __file__, name], capture_output=True, text=True)
    print(run.stdout, end="")
    check("part %s ran" % name, run.returncode == 0)
M = import_module("_carries_moulin")
base = M.cell(17, 25, "small", K.new)["one"][0]
for plant, value in (("digit", 11), ("share", 0)):
    keep, K.PLANT[plant] = K.PLANT[plant], value
    x = M.cell(17, 25, "small", K.new)["one"][0]
    K.PLANT[plant] = keep
    check("plant, %s: a later signature of unaided Moulin at 17 of 25 moves by %+.1f%%" % ({"digit": "one more bit in each digit", "share": "no share at an opened slot"}[plant], 100 * (x / base - 1)), abs(x / base - 1) > 0.004)
check("plant: a count 2% off does not pass as the printed figure", not near(3.44e6, 3.51e6))
for t in (17, 128):
    each = 6 * 2**44 / M.C.P      # a uniform value reads words of six bytes, and keeps one with chance P / 2^44
    print("  the pad of round 3 in a batch of 32 at %d parties: %.0f MB of streams, for %.0f MB of hw; later openings %.0f MB" % (t, (t - 1) * 32 * M.SIGNS * each / 1e6, M.C.EXPECTED[32][1] * K.N * each / 1e6, (t - 1) * M.C.batch_openings(32) * each / 1e6))
print("ok" if good else "FAIL")
sys.exit(0 if good else 1)
