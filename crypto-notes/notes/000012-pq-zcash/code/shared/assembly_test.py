#!/usr/bin/env python3
"""assembly_test.py [GROUP]: short tests of the stored assembly files, by results alone and not by cycles.

Each group builds the programs that use some files, runs a few inputs and compares the outputs with the references of
their folders, which are computed once into ./build. On the Cortex-M4 every call from C into assembly passes through a
shim that fills r4 to r11 and stops the run unless these and the stack pointer are preserved. ../../mutants.toml
changes the files and runs these tests.
"""

import os, pickle, random, re, struct, subprocess, sys

CODE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path[:0] = [CODE + '/shared/cortex-emulator', CODE + '/shared/device-kit']
import emulator as em

SHIM = '''.section .text.shim_NAME,"ax"
.global __wrap_NAME
.type __wrap_NAME,%function
.thumb_func
__wrap_NAME:
ldr r12,=saved
stm r12,{r4-r11,lr}
str sp,[r12,#36]
adr r12,2f
ldm r12,{r4-r12}
bl __real_NAME
adr r12,2f
.irp r,r4,r5,r6,r7,r8,r9,r10,r11
ldr r2,[r12],#4
cmp r2,\\r
bne 1f
.endr
ldr r12,=saved
ldr r2,[r12,#36]
cmp sp,r2
bne 1f
ldm r12,{r4-r11,pc}
1:udf 0
.ltorg
.align 2
2:.word 0x9e3779b9,0x7f4a7c15,0xf39cc060,0x5cedc834,0x1082276b,0xf3a27251,0xf86c6a11,0xd0c18e95,0x2767f0b1
'''
plain_build, plain_host, linker = em.build, em.host, em.LLD


def build(out, sources, *rest):
    text = ''.join(open(s).read() for s in sources if s.endswith('.s'))
    names = [
        n
        for n in re.findall(r'^\.global (\w+)', text, re.M)
        if re.search(rf'^\.thumb_func\n(\.align \d\n)?{n}:', text, re.M)
    ]
    os.makedirs(os.path.dirname(out), exist_ok=True)
    with open(out + '.shim.s', 'w') as f:
        f.write('.syntax unified\n.thumb\n.bss\n.align 2\nsaved:.space 40\n')
        f.write(''.join(SHIM.replace('NAME', n) for n in names))
    em.LLD = linker + ''.join(' --wrap=' + n for n in names)
    return plain_build(out, [*sources, out + '.shim.s'], *rest)


def host(source, out, flags=''):
    """The emulator, stopped after 30 seconds of processor time."""
    made = plain_host(source, out, flags)
    if not made.endswith('/emulator'):
        return made
    open(made + '.sh', 'w').write(f'#!/bin/sh\nulimit -t 30\nexec {made} "$@"\n')
    os.chmod(made + '.sh', 0o755)
    return made + '.sh'


em.build, em.host = build, host
import kit
from kit import request

single = lambda name, *source: getattr(__import__('test_kernels'), name)(R, *source)

R = random.Random(1)


def enter(folder, *more):
    os.chdir(f'{CODE}/{folder}')
    os.makedirs('build', exist_ok=True)
    sys.path[:0] = [os.getcwd(), *(f'{CODE}/{m}' for m in more)]


def once(name, make):
    path = f'build/{name}.pickle'
    if not os.path.exists(path):
        made = pickle.dumps(make())
        open(path, 'wb').write(made)
    return pickle.load(open(path, 'rb'))


def sent(image, given, want):
    run = em.run(image, given)
    return run['marks'][-1][0] == 99 and run['out'][: len(want)] == want


def script(command):
    """The verdicts that a program of the folder prints."""
    out = subprocess.check_output(command, shell=True, text=True)
    return [v == 'True' for v in re.findall(r'True|False', out)] or [True]


def kernels():
    enter('shared/device-kit')
    return single('results')


def sha2():
    enter('shared/slh-signer')
    import sets

    for name in 'SHA2-128f', 'SHA2-192f':
        seed, message = R.randbytes(32), R.randbytes(32)
        key, signature = once(name, lambda: sets.reference(name, seed, message))
        image = sets.image(name, 1)
        yield sent(image, request(0, seed), key)
        yield sent(image, request(1, seed, message, aux=key[len(key) // 2 :]), signature)


def mldsa():
    enter('shared/mldsa-signer')
    from mldsa import Set

    files = [f'{kit.KIT}/{f}' for f in ('shake.c', 'ntt_asm.s', 'mac_asm.s', 'sparse_asm.s')]
    for n, layout in (44, ''), (65, '-DMATRIX=2 -DKEEP_S=1'), (87, '-DKEEP_T=0'):
        seed, message, noise = R.randbytes(32), R.randbytes(32), R.randbytes(32)

        def signed():
            key, secret = Set(n).keygen(seed)
            return key, Set(n).sign(secret, message, b'', noise)[0]

        key, signature = once(f'signed{n}', signed)
        image = kit.bare(f'build/a{n}.elf', ['plain.c'] + files, f'-DSET={n} -DCHECK=2 {layout}')
        yield sent(image, request(1, seed, message, noise), key + signature)
        image = kit.link(f'build/b{n}.elf', ['verify_test.c'] + files, f'-DSET={n}')
        yield em.run(image, message + key + signature)['cnt'] == [0]
    yield from script('python3 ../device-kit/test_shake_ntt.py')


def trees():
    enter('shared/hash-tree-device')
    import trees

    for size in 128, 192:
        yield from single('absorb', f'kernels{size}.s')
        seed, message = R.randbytes(32), R.randbytes(32)
        key, signature = once(f'signed{size}', lambda: trees.reference(size, seed, message))
        image = trees.build(size, 2)
        yield sent(image, request(0, seed), key)
        yield sent(image, request(1, seed, message), signature)


def shifted():
    enter('shared/shifted-key-device')
    yield from single('lattice', 'kernels.s')
    import measure as m

    vectors = once('vectors', lambda: m.vectors(3))
    for scheme in 1, 2, 3:
        image = m.image(f'build/a{scheme}.elf', scheme, 1, 0, '-DREPORT')
        for v in (v for v in vectors if v[0] == scheme):
            yield m.one((image, v))[0]
            yield sent(image, request(3, v[2]), v[6])


def many():
    enter('keys/rerandomisable-lattice-signatures/device')
    yield from single('lattice', 'kernels.s')
    import measure as m

    vectors = once('vectors', lambda: m.vectors(3))
    image = m.image('build/a.elf', 1, '-DREPORT')
    for v in vectors:
        yield m.one((image, v))[0]
        yield sent(image, request(3, v[2]), v[8])
    flags = f'-Ibuild/b.d -I{m.SH}/shifted-key-device -DRUNS=1'
    image = kit.link('build/b.elf', ['test.c'] + m.sources('build/b.d')[1:], flags)
    number = lambda b: m.mp.mpf(int.from_bytes(b[:28], 'little')) * m.mp.power(2, struct.unpack('<i', b[28:])[0] - 224)
    for i, v in enumerate(vectors):  # single trials, with the products of weights
        words = [R.getrandbits(32) for _ in range(12000)]
        t = once(f'trial{i}', lambda: m.trial(*m.secret(v), words))
        n = 256 + 2 * len(t['kept'])
        words = words[:n] + t['used'] + words[n + 256 :]
        out = em.run(image, m.ask(v).ljust(512, b'\0') + struct.pack(f'<{len(words)}I', *words))['out']
        yield out[320:1344] == struct.pack('<256i', *t['k']) and out[1344:2880] == t['w1'].astype('uint8').tobytes()
        yield max(abs(number(out[:32]) / t['num'] - 1), abs(number(out[32:64]) / t['den'] - 1)) < 2.0**-174


def after():
    enter('keys/shift-after-sign-signature/device')
    yield from single('lattice', 'kernels.s')
    import run as m

    for n in 1, 2, 3:
        s = m.Set(n)
        v = m.requests(s, 1)[0]
        image = kit.link(f'build/a{n}.elf', ['test.c'] + m.sources('build/a.d', s)[1:], m.flags_of('build/a.d', 1))
        for _ in range(3):
            yield m.single(s, image, v, [R.getrandbits(32) for _ in range(7500)])[0]
        want = once(f'signed{n}', lambda: m.encode(s, [m.model((s, v, 0))[0]])[0])
        yield m.one((m.image(f'build/b{n}.elf', s, 1, '-DREPORT'), v, 0))[0] == want


def signers(folder, *cases):
    enter(folder, 'shared/aes-signer/device')
    from bench import Signer

    for case in cases:
        signer = Signer(*case)
        for fast in 0, 1:
            given, want = signer.vectors(fast, 1)[0]
            yield em.run(signer.image(fast, '-DVEC -DNOSW'), given)['out'][: len(want)] == want


def aes24():
    cases = ('signer.c', 'c'), ('signer_small_tables.c', 'c'), ('signer_rerun.c', 'c'), ('search_free.c', 'c', 'free')
    yield from signers('signing/aes-proof-signature-flat-design/device', *cases)
    yield from signers('signing/aes-proof-signature-blake3/device', ('signer.c', 'p'))


def aes32():
    yield from warden()
    cases = ('hidden_key.c', 'c', 'hidden'), ('hidden_key_streamed.c', 'c', 'hidden')
    yield from signers('signing/aes-proof-signature-flat-design/device', *cases)


def warden():
    enter('zero-knowledge/proof-warden')
    exec(open('m4_cycles.py').read().split('\nc = ')[0], {})  # its comparisons, which are assertions
    yield True


def tail():
    enter('signing/aes-signature-residue-tail/device')
    once('built', lambda: em.sh('(cd ../reference && bash build.sh) && bash build.sh'))
    names = {}
    exec(open('cycles.py').read().split('\nfor f in')[0], names)  # its definitions, without its run
    for form in '85 86 87 88 89 96'.split():
        kind, image = names['image'](form)
        given, want = map(
            bytes.fromhex, subprocess.check_output([f'build/vectors_{kind}', form, '1'], text=True).split()
        )
        yield em.run(image, given)['out'][: len(want)] == want


def lines():
    enter('signing/aes-line-signatures/device')
    import common as m

    for z in 0, 1:
        image = m.image(z)
        for given in [tuple(R.randbytes(32) for _ in range(3)) for _ in range(2)]:
            yield sent(image, m.req(z, *given), m.sign(z, [given])[0][1])


def ladder():
    enter('signing/ladder-hypertree-signatures/device')
    yield from single('ladder', 'kernels.s')
    for share in 0, 1:
        call = ['cargo', 'run', '-q', '--release', '--bin', 'vectors', str(share), '1']
        rows = once(f'vectors{share}', lambda: subprocess.check_output(call, cwd='../reference', text=True)).splitlines()
        vector, tries, calls, parameter = rows[0].split()
        (seed, path, key, token, cache), (message, want) = (map(bytes.fromhex, r.split()) for r in rows[1:])
        flags = f'-O2 -fno-unroll-loops -DSHARE={share} -DVECTOR={vector} -DTRIES={tries} -DCALLS={calls}'
        flags += share * (' -DPAR=' + ','.join(map(hex, struct.unpack('<8I', bytes.fromhex(parameter)))))
        image = kit.bare(f'build/a{share}.elf', ['ladder.c', 'kernels.s'], flags)
        yield sent(image, request(1, seed, message, bytes(range(32)), aux=b'\1\0\0\0' + path + key + token), want)
    yield sent(image, request(1, seed, bytes(32), bytes(range(32)), aux=bytes(4) + path + bytes(64)), cache)


def key():
    enter('systems/end-to-end-theorem/key-proof')
    import common as m

    given = m.inputs(R)
    yield sent(m.image(100), m.req(given), once('proof', lambda: m.host(100, [given])[0]))


def neon():
    enter('shared/neon')
    em.sh('clang --target=aarch64-linux-gnu -march=armv8-a+crypto -fuse-ld=lld -static -O2 test.c *.s -o build/test')
    return script('ulimit -t 30; qemu-aarch64 build/test')


GROUPS = kernels, sha2, mldsa, trees, shifted, many, after, aes24, aes32, warden, tail, lines, ladder, key, neon

if __name__ == '__main__':
    if len(sys.argv) == 1:
        sys.exit(max(subprocess.call([sys.executable, __file__, g.__name__]) for g in GROUPS))
    group, count = {g.__name__: g for g in GROUPS}[sys.argv.pop()], 0
    for count, equal in enumerate(group(), 1):
        if not equal:
            sys.exit(f'{group.__name__}: comparison {count} differs')
    print(f'{group.__name__}: {count} of {count} comparisons are equal')
