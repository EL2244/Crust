# Bytes of a payment, and payments per second in blocks of 2 MiB, for five wallets on the tower design's format.
from math import ceil
body = lambda n, memo: 60 + 32 * ceil(n / 4) + 64 * n + memo
rate = lambda later, first, s=.2: 2 ** 21 / 75 / ((1 - s) * later + s * first)
if __name__ == '__main__':
    print('%-34s%16s%16s%8s' % ('', 'later, 1 and 2', 'first, 1 and 2', 'per s'))
    for name, fold, a, m, b, n in (   # change folded; extra actions and memo of a later payment, and of a first one
            ('fee note', 0, 1, 64, 0, 1824), ('always long', 0, 0, 1824, 0, 1824), ('two-action', 0, 1, 64, 2, 1792), ('two-action, change folded', 1, 1, 64, 2, 1792),
            ('baseline', 0, 0, 64, 0, 1664), ('baseline, change folded', 1, 0, 64, 0, 1664)):
        x = [body(i + 2 - fold + a, m) for i in (1, 2)] + [body(i + 2 - fold + b, n) for i in (1, 2)]; print('%-34s%8d%8d%8d%8d%8.1f' % (name, *x, rate(x[1], x[3])))
    print('%-34s%8d%8d%8d%8d%8.1f' % ('scanning, one full group', *[body(4, 1920)] * 4, rate(body(4, 1920), body(4, 1920))))
    print('a quarter of later payments long: %.1f per second; four short payments save %.1f fees of a long one' % (rate(508, 2172, .4), 4 * (2172 - 508) / 2172))
    pad = lambda f: -(-(64 + 1734 * f) // 32) * 32
    print('an own mark adds', sorted({pad(f + 1) - pad(f) for f in range(9)}), 'bytes')
