"""Values for the test of Shape and of the centre: the integer programs of code/calc/variants/_shared_fixed.py.

Run: python3 tests/shape_points.py > vectors/shape.txt   (needs numpy and mpmath; some seconds)
"""
import sys
from fractions import Fraction
from hashlib import shake_256
from math import lcm
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "calc" / "variants"))
from _shared_fixed import centre, obj, row, shape, whole


def words(label, count):
    data = shake_256(label).digest(16 * count)
    return [int.from_bytes(data[16 * i:16 * i + 16], "little", signed=True) for i in range(count)]


polys = lambda values, each: [obj(each(j >= 5, v) for v in values[256 * j:256 * j + 256]) for j in range(11)]
digest = lambda values: shake_256(b"".join(int(v).to_bytes(16, "little", signed=True) for v in values)).hexdigest(16)

print("# Written by tests/shape_points.py. T N active, the bounds of a uniform scaled rest in its two parts, then the")
print("# first 16 bytes of SHAKE256 of kappa, its inverse, phi and the centres.")
for t, n, a, dev, b, bounds in [(7, 10, 4, (117500, 20750), 845, (196608, 40550)), (17, 25, 17, (117500, 21750), 516, (11354112, 2322432)),
                                (5, 7, 3, (115000, 20250), 696, (92160, 19046)), (17, 25, 17, (117500, 21750), 516, (14192640, 3096576))]:
    var, scale = (Fraction(dev[0]**2 // a), Fraction(dev[1]**2 // a - 5592406)), lcm(*range(1, min(n - a + 1, a) + 1)) << 10
    rest = polys(words(f"rest{t}".encode(), 2816), lambda part, v: v % (2 * bounds[part] + 1) - bounds[part])
    key = shape(rest, scale, var, row(Fraction(b, 10**4))[0])
    if key is None:
        print(t, n, a, *bounds, "fails")
        continue
    g, n0 = obj(v >> 46 for v in words(b"g", 256)), polys(words(b"n0", 2816), lambda part, v: v >> (110 + 3 * part))
    centres = [v for p in centre(rest, scale, var, key, g, n0) for v in p]
    print(t, n, a, *bounds, digest(whole(key[0])), digest(key[1]), digest(key[2]), digest(centres))
