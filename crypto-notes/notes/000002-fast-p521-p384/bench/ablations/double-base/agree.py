#!/usr/bin/env python3
"""agree.py < LIST: checks the lines "sum BITS a b x y X Y" of test against arithmetic on Python's integers."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)) + "/../../../writeup/programs")
from curves import P384, P521
lines = [l.split() for l in sys.stdin if l.startswith("sum ")]
for _, bits, *numbers in lines:
    E, (a, b, x, y, X, Y) = {"384": P384, "521": P521}[bits], (int(v, 16) for v in numbers)
    assert E.add(E.mul(a, E.G), E.mul(b, (x, y))) == (X, Y), numbers
assert lines
print(len(lines), "sums agree")
