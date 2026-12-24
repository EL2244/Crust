# test.py: reads the output of test.c and recomputes each line; BLAKE2B_CHAIN as in the build
import sys, oracles as o
d = bytes((i * 7 + (i >> 8)) & 255 for i in range((1 << 17) + 64)); P = b'pq-block-G-items'; le = lambda x: x.to_bytes(8, 'little')
def tries():
    hit = lambda t: o.g('q', d[:192] + le(t) + b''.join(le(i) for i in range(1, 8)), 1, True)[0] & 3 == 0
    return bytes(sum(hit(8 * t + l) << l for l in range(8)) for t in range(7, -1, -1))
F = {'g': lambda n: o.g('q', d[:n], 64 * 37), 'block5': lambda n: o.g('q', d[:n], 384)[320:], 'key': lambda n: o.g_key('ke', d[:n], 64),
     'long': lambda n: o.g_long(P, d[:n]), 'lane3': lambda n: o.g_long(P, d[3:3 + n]),
     'shorts': lambda n: b''.join(o.g_short(P, d[128 * i:128 * i + 128])[:48] for i in range(n)), 'try': lambda n: tries()}
lines = [l.split() for l in sys.stdin]; bad = [l[:2] for l in lines if F[l[0]](int(l[1])).hex() != l[2]]
print(len(lines), 'answers,', len(bad), 'differ', *bad); sys.exit(bool(bad) or not lines)
