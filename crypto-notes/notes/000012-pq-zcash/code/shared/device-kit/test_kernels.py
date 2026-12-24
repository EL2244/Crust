"""Calls single kernels on the emulator and compares all of memory, the result and the saved registers with their
definitions. ../assembly_test.py runs it."""

import itertools, struct
from kit import em
from core import Core, SP, LR

Q, RAM, SIZE, BACK = 8380417, 0x20000000, 1 << 15, 0x08000000
IV = [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A]
words = lambda v: struct.pack(f'<{len(v)}I', *(x % 2**32 for x in v))
signed = lambda b, n: [int.from_bytes(b[i : i + n], 'little', signed=True) for i in range(0, len(b), n)]
packed = lambda v, n: b''.join(x.to_bytes(n, 'little', signed=True) for x in v)


class Kernels:
    def __init__(self, source, random):
        elf = 'build/kernels.elf'
        em.sh(f'{em.CC} -c {source} -o {elf}.o && {em.LLD} -e 0 -Ttext={BACK + 64:x} {elf}.o -o {elf}')
        self.flash, self.random = em.image(elf)[1], random
        rows = em.subprocess.check_output(['llvm-nm', '--defined-only', elf], text=True).splitlines()
        self.entry = {r.split()[2]: int(r.split()[0], 16) for r in rows}

    def call(self, name, arguments, given, out, size):
        """Lays the bytes of given at their offsets in random memory and calls. Returns r0, the size bytes at out
        and r1, or None if the call changed anything else above its stack."""
        memory, top = bytearray(self.random.randbytes(SIZE)), SIZE - 64
        for at, data in {**given, top: words(arguments[4:])}.items():
            memory[at : at + len(data)] = data
        core, kept = Core(), [self.random.getrandbits(32) for _ in range(13)]
        core.map(BACK, 1 << 17, 'rx', self.flash)
        core.map(RAM, SIZE, 'rw', memory)
        core.c.fpu = 1
        core.r[:13], core.c.s[:] = kept, [self.random.getrandbits(32) for _ in range(32)]
        core.r[: len(arguments[:4])] = arguments[:4]
        core.r[SP], core.r[LR] = RAM + top, BACK + 1
        ended, after = core.run(self.entry[name], BACK, 10**6), core.read(RAM, SIZE)
        memory[out : out + size], memory[top - 256 : top] = after[out : out + size], after[top - 256 : top]
        if ended == 'reached' and after == memory and core.r[4:12] == kept[4:12] and core.r[SP] == RAM + top:
            return core.r[0], after[out : out + size], core.r[1]


def compress(cv, m, counter, length, flags):
    v, m, rotate = [*cv, *IV, counter % 2**32, counter >> 32, length, flags], list(m), lambda x, n: x >> n | x << 32 - n
    for _ in range(7):
        for i in range(8):
            a, b, c, d = (4 * k + (i + k * (i // 4)) % 4 for k in range(4))
            for word, first, second in (m[2 * i], 16, 12), (m[2 * i + 1], 8, 7):
                v[a] = (v[a] + v[b] + word) % 2**32
                v[d] = rotate(v[d] ^ v[a], first) % 2**32
                v[c] = (v[c] + v[d]) % 2**32
                v[b] = rotate(v[b] ^ v[c], second) % 2**32
        m = [m[p] for p in (2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8)]
    return [a ^ b for a, b in zip(v, v[8:] + list(cv))][:8] + [a ^ b for a, b in zip(v[8:], cv)]


def blake3(R):
    from blake3 import blake3

    whole = IV + [0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19]
    yield words(compress(whole, [7] + [0] * 15, 5 << 32, 4, 11)) == blake3(words([7])).digest(64, seek=5 << 38)
    for source in 'blake3.s', 'blake3_fpu.s':
        k = Kernels(source, R)
        for wide in 0, 1:
            for out in 0, 256, 512:  # apart, over the chaining value, over the message
                for flags in R.getrandbits(8), 255, 0:
                    cv, m = ([R.getrandbits(32) for _ in range(n)] for n in (8, 16))
                    low, high, length = R.getrandbits(32), R.getrandbits(32), (3 * flags) % 256
                    start, last = [RAM + out, RAM + 256, RAM + 512, low], length | flags << 8 | wide << 31
                    for name, rest, counter in ('b3_compress', [high, last], high << 32), ('b3_short', [last], 0):
                        got = k.call(name, start + rest, {256: words(cv), 512: words(m)}, out, 32 << wide)
                        yield got and got[1] == words(compress(cv, m, counter + low, length, flags)[: 8 << wide])


def mac(R):
    k = Kernels('mac_asm.s', R)
    for name, sum_bytes, v_bytes in ('mac_into24', 3, 4), ('mac_from24', 4, 3), ('mac_32', 4, 4):
        for place, count in (
            (0, 300),
            (0, 0),
            (3, 1),
            (4, 2),
            (7, 55),
            (200, 56),
            (253, 9),
            (254, 9),
            (255, 2),
            (256, 4),
        ):
            for rare in 0.0, 0.3, 1.0:
                edge = lambda: R.choice((Q, Q, 2**23 - 1, Q - 1, 0)) if R.random() < rare else R.randrange(Q)
                a = [edge() | R.getrandbits(1) << 23 for _ in range(count + 2)]
                bound = Q // 2 if v_bytes == 3 else 9 * Q
                old = [R.randrange(-Q // 2, Q // 2) for _ in range(256)]
                v = [R.choice((-bound, bound, R.randrange(-bound, bound))) for _ in range(256)]
                given = {0: packed(old, sum_bytes), 1100: packed(v, v_bytes), 2201: b''.join(words([x])[:3] for x in a)}
                got = k.call(name, [RAM, RAM + 1100, RAM + 2201, place | count << 16], given, 0, 256 * sum_bytes)
                taken = [x % 2**23 for x in a[:count] if x % 2**23 < Q][: 256 - place]
                taken = [0] * place + taken + [None] * (256 - place - len(taken))
                same = lambda i, new: (
                    new == old[i]
                    if i < place or taken[i] is None
                    else (
                        ((new - old[i]) * 2**32 - taken[i] * v[i]) % Q == 0
                        and abs(new - old[i] * (sum_bytes == 4)) < 0.52 * Q
                    )
                )
                yield got and got[0] == 256 - taken.count(None) and all(
                    same(i, new) for i, new in enumerate(signed(got[1], sum_bytes))
                )


def sparse(R):
    k = Kernels('sparse_asm.s', R)
    for n in 1, 2, 60:
        table, offsets = R.randbytes(800), [R.randrange(1, 513) for _ in range(n)]
        got = k.call('sparse_bytes', [RAM, RAM + 64, RAM + 1000, n], {64: table, 1000: packed(offsets, 2)}, 0, 32)
        yield got and got[1] == words([sum(signed(table[o + 4 * j :][:4], 4)[0] for o in offsets) for j in range(8)])
    for place in 0, 8, 120, 248:
        edges = [p % 256 for p in range(place - 9, place + 10)] + [0, 255]
        for positions in [[p] for p in edges] + [R.sample(range(256), 60)]:
            v, signs = [R.randrange(-4096, 4097) for _ in range(256)], [R.getrandbits(1) for _ in positions]
            given = {64: packed([-x for x in v[248:]] + v, 2)}
            given[1000] = packed([512 - 256 * s - p for p, s in zip(positions, signs)], 2)
            got = k.call('sparse_shorts', [RAM, RAM + 64, RAM + 1000, len(positions), place], given, 0, 32)
            term = lambda i, p, s: (1 - 2 * s) * v[(i - p) % 256] * (1 if i >= p else -1)
            yield got and got[1] == words([sum(map(term, [place + j] * 60, positions, signs)) for j in range(8)])


def lattice(R, source):
    """The kernels of the three signers under shifted keys, as far as the file has them."""
    k, P, at = Kernels(source, R), 8383489, 12288
    some = lambda n: [R.randrange(-(2**25), 2**25) for _ in range(n)]
    reduced = lambda got, x, q: all((g * 2**32 - y) % q == 0 and abs(g * 2**32 - y) <= q << 31 for g, y in zip(got, x))
    wide = 11 if 'moved' in k.entry else 7
    rows = ('row128', Q, 10, 5), ('row128_2', P, 10, 5), ('row256', Q, 5, 5), ('row256_2', P, 5, 5)
    for name, q, width, blocks in *rows, ('row_mul', Q, wide, wide), ('row_mul_add', Q, wide, wide):
        if name in k.entry:
            row, h, more = some(256 * width), some(256 * blocks + 256), some(256)
            slot = lambda n, j: h[256 * j + n] if width == blocks else h[256 * (j // 2) + (n & ~1) + j % 2]
            last = lambda n: name.endswith('add') * (h[2560 + n] if wide == 11 else more[n]) * h[256 * blocks + n]
            want = [sum(row[width * n + j] * slot(n, j) for j in range(width)) + last(n) for n in range(256)]
            given = {0: words(row), at: words(h), 26000: words(more)}
            got = k.call(name, [RAM, RAM + at, RAM + 26000], given, at + 1024 * blocks, 1024)
            yield got and reduced(signed(got[1], 4), want, q)
    for name, q in ('conj_mul', Q), ('conj_mul2', P):
        if name in k.entry:
            old, x, y = some(256), some(256), some(256)
            got = k.call(name, [RAM, RAM + 2048, RAM + 4096], {0: words(old), 2048: words(x), 4096: words(y)}, 0, 1024)
            want = [x[255 - n] * y[n] for n in range(256)]
            yield got and reduced([g - o for g, o in zip(signed(got[1], 4), old)], want, q)
    for bits in lambda n: R.getrandbits(n), lambda n: 2**n - 1, lambda n: R.getrandbits(n) >> R.randrange(n) | 1:
        a, b, exponent, v = bits(224), bits(224), R.randrange(-999, 999), [bits(32) for _ in range(16)]
        given = {0: a.to_bytes(28, 'little') + words([exponent]), 64: b.to_bytes(28, 'little'), 128: words(v)}
        if 'mantissas' in k.entry:
            got = k.call('mantissas', [RAM, RAM + 64], given, 0, 28)
            yield got and got[1] == (a * b >> 224).to_bytes(28, 'little')
        if 'product16' in k.entry:
            got = k.call('product16', [RAM, RAM + 128], given, 0, 32)
            for x in v:
                a, exponent = a * (x << 32 - x.bit_length()) >> 32, exponent + x.bit_length()
            yield got and got[1] == a.to_bytes(28, 'little') + words([exponent])
    for sign in (1, -1) * 4 * ('mantissas' in k.entry):  # low words at 1 and at all ones, where any error carries
        a = R.getrandbits(224) | 1
        b = sign * pow(a, -1, 2**224) % 2**224
        got = k.call('mantissas', [RAM, RAM + 64], {0: a.to_bytes(28, 'little'), 64: b.to_bytes(28, 'little')}, 0, 28)
        yield got and got[1] == (a * b >> 224).to_bytes(28, 'little')
    for n in (0, 4, 40) * ('moved' in k.entry):
        x, y = some(40), some(40)
        got = k.call('moved', [RAM + 156, RAM + 512, n], {0: words(x), 512: words(y)}, 0, 0)
        yield got and got[0] | got[2] << 32 == sum(x[39 - j] * y[j] for j in range(n)) % 2**64
    for counts in ((1, 1, 1, 1), (0, 3, 0, 2), (2, 0, 1, 0)) * ('small_mul' in k.entry):
        table, want, lists = R.randbytes(1024), [0] * 256, []
        for count in counts:
            places = [4 * R.randrange(192) for _ in range(count)]
            want = [(w + sum(table[p + i] for p in places)) % 256 for i, w in enumerate([-want[255]] + want[:255])]
            lists += [RAM + 1024 + p for p in places] + [0]
        got = k.call('small_mul', [RAM, RAM + 512], {0: bytes(256), 512: words(lists), 1024: table}, 0, 256)
        yield got and got[:2] == (RAM + 512 + 4 * len(lists), bytes(want))


def ladder(R, source):
    k, text = Kernels(source, R), open('kernels.h').read().split('flags) {')[1].split('}')[0]
    cv, m, tweak = ([R.getrandbits(32) for _ in range(n)] for n in (8, 16, 2))
    for name, n in ('b3_label', 4), ('b3_digest', 8):
        given = {64: words(cv), 128: words(m), 256: words(tweak)}
        got = k.call(name, [RAM, RAM + 64, RAM + 128, RAM + 256], given, 0, 4 * n)
        yield got and got[1] == words(compress(cv, m, tweak[0] | tweak[1] << 32, 64, 27)[:n])
    names = dict(cv=cv, m=m, len=33, flags=77, o=[0] * 39)
    for statement in (
        text.replace('u32 ', '').replace('u <<', ' <<').replace(',', ';').split(';')
    ):  # the C of stream_pre
        exec(statement.strip(), names)
        names.update({v: names[v] % 2**32 for v in names if v[0] == 'v'})
    got = k.call('b3_stream', [RAM, RAM + 64, m[8]], {64: words(names['o'])}, 0, 64)
    yield got and got[1] == words(compress(cv, m, 10 << 54, 33, 77))


def absorb(R, source):
    k = Kernels(source, R)
    for blocks, flags, length in (1, 255, 64), (2, 0, 0), (3, 11, 5):
        cv, m = ([R.getrandbits(32) for _ in range(n)] for n in (8, 48))
        shape = blocks << 16 | flags << 8 | length
        got = k.call('b3_absorb', [RAM, RAM + 64, RAM + 128, shape], {64: words(cv), 128: words(m)}, 0, 32)
        for i in range(blocks):
            cv = compress(cv, m[16 * i :][:16], 0, *((length, flags) if i == blocks - 1 else (64, 0)))[:8]
        yield got and got[1] == words(cv)


def matrix(R):
    """bfm of the AES signers: x += M y on 16 planes, through a table whose entries 0 are zero."""
    aes, tail = '../aes-signer/device/kernels', '../../signing/aes-signature-residue-tail/device/kernels_k'
    files = (aes + '24', 3, 3, 1), (aes + '32', 4, 4, 1), (tail + '16', 2, 1, 16), (tail + '8', 3, 1, 16)
    for source, n, plane, word in files:
        k = Kernels(source + '.s', R)
        for _ in range(3):
            x, y, rows = ([R.getrandbits(b) for _ in range(c)] for b, c in ((32, 64), (32, 64), (16, 16)))
            spread = [sum((r >> 4 * g & 15) << 8 * g + 4 for g in range(4)) for r in rows]
            given = {0: words(x), 256: bytes(1024), 2048: words(y), 2560: words(spread)}
            got = k.call('bfm', [RAM, RAM + 2048, RAM + 2560, RAM + 256], given, 0, 1280)
            for p, q, j in itertools.product(range(16), range(16), range(n)):
                x[plane * p + word * j] ^= (rows[p] >> q & 1) * y[plane * q + word * j]
            yield got and got[1][:256] == words(x)


def results(R):
    yield from matrix(R)
    yield from blake3(R)
    yield from mac(R)
    yield from sparse(R)
