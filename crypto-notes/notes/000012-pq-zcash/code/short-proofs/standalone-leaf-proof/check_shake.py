# Compares the first call of each statement in tests.out with hashlib's SHAKE.
import hashlib
import re

calls = re.findall(r'lane16 (\w+) lane20 (\w+) input (\w+) output (\w+)', open('tests.out').read())
assert calls
for i, (a, b, x, y) in enumerate(calls, 1):
    x, tag = bytes.fromhex(x), int(a, 16) | int(b, 16)
    h = hashlib.shake_256(x[:128]) if int(a, 16) else hashlib.shake_128(x)
    h.update(tag.to_bytes(8, 'little')[:3])
    if h.hexdigest(32) != y:
        raise SystemExit(f'FAIL set {i}: {h.name} differs from hashlib')
    print(f'ok   set {i}: {h.name} agrees with hashlib')
