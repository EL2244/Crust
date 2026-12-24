"""Writes c/dsa_tables.h. Run python3 gen/dsa_tables.py from the directory that contains gen/ and c/."""
Q, ROOT = 8380417, 1753


def shoup(w):
    """Returns the centred representative of w mod q, and the nearest integer to w 2^32 / q."""
    w = (w + Q // 2) % Q - Q // 2
    return w, (w * 2 ** 33 + Q) // (2 * Q)


roots = [shoup(pow(ROOT, int(f'{i:08b}'[::-1], 2), Q)) for i in range(256)]
roots[0] = shoup(2 ** 32 * pow(256, -1, Q))
with open('c/dsa_tables.h', 'w') as out:
    out.write('/* Written by gen/dsa_tables.py. Entry i > 0 is w = 1753^BitRev8(i) mod q with '
              'round(w 2^32 / q); entry 0 has\n * w = 2^32 / 256. */\n'
              'static const int32_t roots[256][2] = {\n')
    for i in range(0, 256, 4):
        out.write('    ' + ' '.join('{%d, %d},' % r for r in roots[i:i + 4]) + '\n')
    out.write('};\n')
