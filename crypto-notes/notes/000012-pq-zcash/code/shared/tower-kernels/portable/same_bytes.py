#!/usr/bin/env python3
# same_bytes.py: ports the flat design's wallet prover with port.py, builds it for GFNI, AVX-512BW and AVX2, and compares whole proofs byte by byte.
# The builds take -DTEST, under which the prover's randomness depends on neither the sources nor the compiler flags, and 4-bit grinding.
import ctypes as C, mmap, os, re, resource, subprocess as S, sys
H = os.path.dirname(os.path.abspath(__file__))
P = os.path.join(H, '../../../systems/flat-ledger-theorems/payment-proof')
D = os.path.join(H, 'build')
ARCH = {'gfni': None, 'avx512bw': '-march=x86-64-v4 -mpclmul -mprefer-vector-width=512', 'avx2': '-march=x86-64-v3 -mpclmul -DA2'}
# epochs covered, inputs, and the arguments of instance.py after the output name
CASES = [(64, 2, '1 64 1 1 1 0 21'), (64, 2, '2 40 0 1 0 41 0'), (64, 2, '3 0 1 0 0 0 0'), (128, 2, '5 128 1 1 1 0 40'),
         (256, 2, '6 256 1 1 1 0 40'), (64, 4, '1 64 1 1 1 1 1 0 21 5 63')]
KEYS = 3   # prover keys for each case


def lib(form, k, n):
    return '%s/build/libpay%d_%d.so' % (P if form == 'gfni' else D + '/' + form, k, n)


def buf(data):
    m = mmap.mmap(-1, len(data) + 4096)
    m[:len(data)] = data
    return m, C.c_void_p(C.addressof(C.c_char.from_buffer(m)))


def child(job, path, name):
    """prove: writes NAME.KEY.FORM for each key. check: prints the verdict on every proof of the case, and on one with a bit flipped."""
    L = C.CDLL(path)
    L.pay_init()
    s = (C.c_uint64 * 8)()
    L.pay_sizes(s)
    (_, stm), (_, wit) = k1, k2 = buf(open(name + '.stm', 'rb').read()), buf(open(name + '.wit', 'rb').read())
    if job != 'check':
        for key in range(KEYS):
            (a, stub), (b, body) = buf(bytes(512)), buf(bytes(s[2]))
            assert L.pay_prove(stm, wit, bytes([1, key]) + bytes(30), stub, body, 0) == 0
            open('%s.%d.%s' % (name, key, job), 'wb').write(a[:512] + b[:s[2]])
        return
    ok = bad = 0
    for key in range(KEYS):
        for form in ARCH:
            x = bytearray(open('%s.%d.%s' % (name, key, form), 'rb').read())
            for flip in 0, 1:
                x[512 + (7919 * (key + 1)) ** 2 % s[2]] ^= flip
                (a, stub), (b, body) = buf(bytes(x[:512])), buf(bytes(x[512:]))
                v = L.pay_check(stm, stub, body)
                ok, bad = ok + (not flip and v == 0), bad + (flip and v != 0)
    print(ok, bad)


def main():
    os.makedirs(D, exist_ok=True)
    os.chdir(D)
    S.run([sys.executable, H + '/port.py', P, P + '/portable'], check=True)
    jobs = []
    for k, n in sorted({c[:2] for c in CASES}):
        for form, arch in ARCH.items():
            env = dict(os.environ, **(dict(DIR=D + '/' + form, ARCH=arch) if arch else {}))
            jobs.append(S.Popen(['sh', P + '/build.sh', 'lib', str(k), '-DTEST -DGS=4,4,4,4,4,4 -DNIN=%d' % n, '_%d' % n], env=env))
        assert not any([j.wait() for j in jobs])
    run = lambda *a: S.run([sys.executable, H + '/same_bytes.py', *a], check=True, stdout=S.PIPE, text=True).stdout.split()
    for i, (k, n, arg) in enumerate(CASES):
        name = 'case%d' % i
        S.run([sys.executable, P + '/instance.py', str(k), name, *arg.split()], check=True)
        for form in ARCH:
            run(form, lib(form, k, n), name)
        x = [[open('%s.%d.%s' % (name, key, form), 'rb').read() for form in ARCH] for key in range(KEYS)]
        same = sum(r[0] == r[1] == r[2] for r in x)
        v = [run('check', lib(form, k, n), name) for form in ARCH]
        print('K %d, %d inputs, instance %s: body %d bytes; equal in all three forms for %d of %d keys; %d different proofs; accepted %s and refused after a flip %s of %d'
              % (k, n, arg, len(x[0][0]) - 512, same, KEYS, len({y for r in x for y in r}), ' '.join(a for a, b in v), ' '.join(b for a, b in v), 3 * KEYS), flush=True)
    dump = lambda form: S.run(['objdump', '-d', '--no-show-raw-insn', lib(form, 128, 2)], check=True, stdout=S.PIPE, text=True).stdout.splitlines()
    count = lambda form, pat: sum(bool(re.search(pat, l)) for l in dump(form))
    gf, z = 'gf2p8|vpermb|vperm[it]2b|vpshld', 'zmm|%k[0-7]|vptern|vprol|gf2p8'
    print('GFNI or VBMI instructions:', 'some' if count('gfni', gf) else 'none', 'in the GFNI form, and', count('avx512bw', gf), 'in the AVX-512BW form')
    print('AVX-512 instructions in the AVX2 form:', count('avx2', z))


if __name__ == '__main__':
    if len(sys.argv) > 1:
        child(*sys.argv[1:])
    else:
        resource.setrlimit(resource.RLIMIT_STACK, (1 << 28, resource.getrlimit(resource.RLIMIT_STACK)[1]))
        main()
