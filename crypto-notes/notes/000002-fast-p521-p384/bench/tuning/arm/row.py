#!/usr/bin/env python3
"""row.py: cycles for one row of a product on AArch64: 6 mul and 6 umulh, whose results are not read, beside 13 links of two carry chains."""
from timer import build

links = [f"{'adcs' if k else 'adds'} x{2 + k}, x{2 + k}, x16" for k in range(6)] + ["adc x8, x8, xzr"] + [f"{'adcs' if k else 'adds'} x{3 + k}, x{3 + k}, x17" for k in range(6)]
products = [f"{op} x{9 + k % 6}, x16, x17" for k, op in enumerate(["mul", "umulh"] * 6)]
forms = {"products": products, "links": links, "both": [i for pair in zip(links, products + ["nop"]) for i in pair if i != "nop"]}
lib = build("".join(f".globl {n}\n.p2align 6\n{n}: mov x1, #200\n1:\n" + "\n".join(body * 8) + "\nsub x1, x1, #1\ncbnz x1, 1b\nret\n" for n, body in forms.items()))
for n, body in forms.items():
    print(f"row: {n},{len(body)},{lib.timed(getattr(lib, n), None, 40) / 1600:.2f}")
