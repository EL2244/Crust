"""Builds the device signer for the emulator, and makes requests for it."""
import os, sys, random, subprocess as sp
from reference import *
from tables import HERE
sys.path.insert(0, HERE + '/../../../shared/device-kit')
import kit
em = kit.em
os.chdir(HERE)


def firmware(i, hash, kernels=255, flags='', name='', main='signer.c', more=128):
    build(i, hash)
    src = [main] + [kit.KIT + '/shake.c'] * (hash == 'shake')
    if kernels:
        import kernels as k
        src.append(k.write(build(i, hash), 'build/set%d_%s%s.s' % (i, hash, name), more))
    return kit.bare('build/set%d_%s%s.elf' % (i, hash, name), src, '-DB3_MAXD=3 -DMORE=%d -DKERNELS=%d -DTABLES=\'"build/set%d_%s.h"\' %s' % (more, kernels, i, hash, flags))


def host(i, hash):
    """The same code, compiled for this machine."""
    build(i, hash)
    out = 'build/host%d_%s' % (i, hash)
    em.sh('cc -O3 -march=native -w -fno-strict-aliasing -fwrapv -I%s -DB3_MAXD=3 -DTABLES=\'"build/set%d_%s.h"\' host.c %s -lm -o %s' % (kit.KIT, i, hash, (kit.KIT + '/shake.c') * (hash == 'shake'), out))
    return out


def case(S, n, fast=None):
    """Request number n: the arguments of the reference's sign, the emulator's input, and what Verify needs besides the signature."""
    R = random.Random(n)
    seed, fields, rnd, image = (R.randbytes(32) for _ in range(4))
    find = lambda rs: int(sp.run([fast, 'find'], input=seed + u32(n) + rs, capture_output=True).stdout)   # the compiled Rand saves time
    a, tau, tag = payment(S, R, seed, n, fast and find)
    return dict(a, seed=seed, fields=fields, rnd=rnd, tables=image), kit.request(1, seed, fields, rnd, image, S.request(**a)), (tau, tag, S.X('M', *a['derived'], fields))


def unseal(S, a, reply):
    mu = a['derived'][a['index']] + S.X('M', *a['derived'], a['fields'])
    return S.seal(a['id'], a['rs'], a['salt'], reply[:32], mu, reply[32:32 + S.b.siglen])
