#!/usr/bin/env python3
"""Bit products per operation: the square of the limb width over the operations that one limb product takes."""
for form, bits, operations in (("floating point, one fused multiply-add", 24, 1), ("floating point, high and low part", 48, 4), ("floating point, high and low part", 52, 4),
                               ("floating point, rounding toward zero", 52, 5), ("32-bit integers, P-384", 28, 2), ("32-bit integers, P-521", 29, 2)):
    print(f"{form:42}{bits:3} bits {operations} operations {bits * bits / operations:6.1f}")
