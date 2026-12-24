#!/usr/bin/env python3
"""Checks the counts of ../prime-measured-costs/bytes.py against the serialized transactions of bytes.out."""
import re
from pathlib import Path
here = Path(__file__).resolve().parent
real, model = (here / 'bytes.out').read_text(), (here / '../prime-measured-costs/bytes.out').read_text()
pairs = [
    (r'no guest (\d+)', r'stamp (\d+)'),
    (r'body of 4 actions (\d+)', r'bare body (\d+)'),
    (r'stamp: \d+ bytes a payment, (\d+)', r'910: (\d+) (\d+) (\d+) (\d+)'),
    (r'stamp: (\d+) bytes', r'bundle: (\d+) (\d+) (\d+) (\d+)'),
    (r'unmerged (\d+)', r'single-payment stamps in 2 MB (\d+)'),
    (r', merged (\d+)', r'merged payments in 2 MB (\d+)'),
    (r'actions: block of (\d+)', r'4,095 actions (\d+)'),
    (r': body (\d+)', r'\d payment (\d+)'),
    (r'block \d+ \(([\d.]+) a second\), actions', r'payments a second ([\d.]+)'),
    (r'one bundle (\d+)', r'actions in 2 MB (\d+)'),
    (r'\w: record (\d+),', r'record (\d+)'),
    (r'in a block (\d+), or', r'records a block (\d+)'),
]
flat = lambda p, s: [x for m in re.findall(p, s) for x in ([m] if isinstance(m, str) else m)]
for a, b in pairs:
    assert flat(a, real) == flat(b, model) != [], (a, flat(a, real), flat(b, model))
print('bytes.py agrees with the serialized transactions on', sum(len(flat(a, real)) for a, _ in pairs), 'figures')
