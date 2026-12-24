#!/usr/bin/env python3
"""run.py [-j JOBS] [--lean] [FOLDER]: runs published vectors through our ML-KEM, ML-DSA and SLH-DSA programs, or with
--lean through the Lean definitions. The vectors are those of note 000003 and acvp_slh.txt, or the files of FOLDER."""

import collections, glob, os, struct, subprocess, sys
from hashlib import shake_256
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__))
CODE = HERE + '/../..'
args = sys.argv[1:]
jobs = int(args.pop(args.index('-j') + 1)) if '-j' in args else 8
folders = [os.path.abspath(a) for a in args if a[0] != '-'] or [CODE + '/../../000003-fast-mlkem-mldsa/vectors', HERE]
os.chdir(HERE)
sys.path[:0] = ['../device-kit', '../mldsa-signer', '../slh-signer']
sys.path.append(CODE + '/systems/recursive-design-exchanged-parts/slh-counts')

KEM = {'512': (2, 768), '768': (3, 1088), '1024': (4, 1568)}  # rank, bytes of a ciphertext
DSA = {'44': (1312, 2560, 2420), '65': (1952, 4032, 3309), '87': (2592, 4896, 4627)}  # pk, sk, signature
SLH = {'128s': 7856, '128f': 17088, '192s': 16224, '192f': 35664, '256s': 29792, '256f': 49856}
Case = collections.namedtuple('Case', 'source op set fields want lengths')
size = lambda field: len(field) // 2


def cases():
    """Each case has the fields of a request, the expected answer and whether all fields have the standard's lengths."""
    for path in sorted(sum((glob.glob(f + '/*_%s.txt' % x) for f in folders for x in ('kem', 'dsa', 'slh')), [])):
        source = os.path.basename(path).split('_')[0]
        for line in open(path):
            op, name, *f = line.split()
            make = lambda op, fields, want, *lengths: Case(
                source, op, name, fields, want, all(size(x) in n for x, n in lengths)
            )
            if op.endswith('keygen'):
                yield make(op, f[:1], f[1:])
                continue
            ok, f, short = f[0] == '1', f[1:], range(256)
            if op.startswith('kem'):
                k, c = KEM[name]
                ek, dk = [384 * k + 32], [768 * k + 96]
                if op == 'kem-encaps':
                    yield make(op, f[:2], f[2:] if ok else ['reject'], (f[0], ek), (f[1], [32]))
                elif op == 'kem-decaps':
                    yield make(op, f[:2], f[2:] if ok else ['reject'], (f[0], dk), (f[1], [c]))
                elif op == 'kem-decaps-seed':
                    yield make(op, [f[0], f[2]], f[3:] if ok else ['reject'], (f[0], [64]), (f[2], [c]))
                else:
                    yield make(op, f, [str(int(ok))], (f[0], ek if op == 'kem-check-ek' else dk))
                continue
            if op == 'dsa-sign':
                pk, sk, sig = DSA[name]
                kind, key, public, form, m, ctx, rnd, s = f
                lengths = (key, [32 if kind == 'seed' else sk]), (ctx, short), (rnd, [32])
                yield make(op + '-' + kind, [kind, key, form, m, ctx, rnd, public], [s] if ok else ['reject'], *lengths)
                op, f = 'dsa-verify', [public, form, m, ctx, s]
            elif op == 'slh-sign':
                yield make(op, f[:5], f[5:])
                op, f = 'slh-verify', [f[0][len(f[0]) // 2 :], *f[1:4], f[5]]
            if ok or line.split()[0] == op:  # a signature that is expected from a signer is also one to accept
                pk, sig = DSA[name][::2] if op == 'dsa-verify' else (int(name[-4:-1]) // 4, SLH[name[-4:]])
                if f[0] != '-':
                    yield make(op, f, [str(int(ok))], (f[0], [pk]), (f[3], short), (f[4], [sig]))


def in_form(case, forms):
    """The case in a form that the program takes: pure, inner (the message is M') or mu. None if there is none."""
    if not case.op.endswith(('sign', 'sign-seed', 'sign-sk', 'verify')):
        return case
    f, at = list(case.fields), 2 if case.op.startswith('dsa-sign') else 1
    form, m, ctx = f[at], f[at + 1].strip('-'), f[at + 2].strip('-')
    if form == 'pure' and form not in forms:
        if size(ctx) > 255:
            return None
        form, m, ctx = 'inner', '00%02x' % size(ctx) + ctx + m, ''
    if form == 'inner' and form not in forms and 'mu' in forms:
        if case.op == 'dsa-sign-sk':
            tr = bytes.fromhex(f[1][128:256])
        else:
            tr = shake_256(bytes.fromhex(f[0] if at == 1 else f[6].strip('-'))).digest(64)
        form, m = 'mu', shake_256(tr + bytes.fromhex(m)).hexdigest(64)
    f[at : at + 3] = form, m or '-', ctx or '-'
    return case._replace(fields=f) if form in forms else None


def agrees(case, answer):
    got = answer.split()
    if got == ['implicit']:  # the program reports an implicit rejection and returns no key
        got = [shake_256(bytes.fromhex(case.fields[0][64:] + case.fields[1])).hexdigest(32)]
    return 0 < len(got) and got == case.want[: len(got)] and (len(got) == len(case.want) or 'keygen' in case.op)


# Adapters. Each takes a list of cases and returns a list of answers.


def process(*command):
    def ask(batch):
        text = ''.join(
            ' '.join([c.op.replace('-sk', '').replace('sign-seed', 'sign'), c.set, *c.fields]) + '\n' for c in batch
        )
        out = subprocess.run(command, input=text, text=True, stdout=subprocess.PIPE, check=True).stdout
        return out.splitlines()

    return ask


def native(name, flags=''):
    os.makedirs('build', exist_ok=True)
    source = glob.glob(f'adapters/{name}.c*')[0]
    compiler = 'g++ -std=c++17' if source.endswith('pp') else 'gcc'
    subprocess.run(f'{compiler} -O2 -march=native -w {source} -o build/{name} {flags}', shell=True, check=True)
    return process(f'build/{name}')


def rust(name):
    env = dict(os.environ, RUSTFLAGS='-C target-cpu=native -A warnings')
    subprocess.run('cargo build -q --release --locked', shell=True, check=True, cwd='rust', env=env)
    return process(os.environ.get('CARGO_TARGET_DIR', 'rust/target') + '/release/standard-vectors', name)


def lean(name):
    folder = CODE + '/../lean'
    build = [sys.executable, folder + '/build.py', '--exe', 'shared/standard-vectors/Answers.lean']
    subprocess.run(build, stdin=subprocess.DEVNULL, check=True)
    program = folder + '/_build/bin/shared/standard-vectors/Answers'
    return process('sh', '-c', f'ulimit -s 1000000; exec {program} {name}')


def each(answer):
    def ask(batch):
        return [answer(c, *(bytes.fromhex(f) if len(f) > 5 else f.strip('-') or b'' for f in c.fields)) for c in batch]

    return ask


def unhex(f):
    return bytes.fromhex(f) if isinstance(f, str) else f


def device(source, kernels, flags, encode):
    """A Cortex-M4 image for each set. encode returns the input and the lengths of the fields of the answer."""
    import kit

    files = [f'adapters/{source}.c'] + [f'{kit.KIT}/{k}' for k in kernels.split()]
    images = {s: kit.link(f'build/{source}{s}{abs(hash(f)) % 10**6}.elf', files, f) for s, f in flags.items()}
    kit.em.host(kit.em.HERE + '/emulator.c', 'build/emulator')

    def answer(case, *f):
        request, lengths = encode(case, *f)
        run = kit.em.run(images[case.set], request)
        assert run['marks'][-1][0] == 99
        if case.op.endswith(('verify', 'check-ek')):
            return str(int(not any(run['cnt'])))
        if any(run['cnt']):
            return 'reject'
        return ' '.join(run['out'][sum(lengths[:i]) :][:n].hex() for i, n in enumerate(lengths))

    return each(answer)


def device_mlkem():
    def encode(case, key, m=bytes(32)):
        return (bytes(4) + key[:32], [1568]) if case.op == 'kem-keygen' else (b'\1\0\0\0' + m + key, [1568, 32])

    return device('device_mlkem', 'mlkem.c shake.c', {'1024': ''}, encode)


def device_mldsa(layout):
    def encode(case, *f):
        op = ['dsa-keygen', 'dsa-sign-seed', 'dsa-sign-sk', 'dsa-verify'].index(case.op)
        key, form, m, ctx, last = (f[0], 'mu', bytes(64), b'', b'') if op == 0 else f if op == 3 else f[1:6]
        m, ctx = unhex(m), unhex(ctx)
        head = struct.pack('<5I', op, form == 'mu', len(key), len(ctx), len(m))
        return head + key + ctx + m + last, [DSA[case.set][2 if op else 0]]

    flags = {s: f'-I../mldsa-signer -DSET={s} {layout}' for s in DSA}
    return device('device_mldsa', 'shake.c ntt_asm.s mac_asm.s sparse_asm.s', flags, encode)


def device_slh(names, plain):
    import sets

    def encode(case, key, form=None, m=b'', ctx=None, rnd=b''):
        n, m = int(case.set[-4:-1]) // 8, unhex(m)
        request = struct.pack('<I', len(m)) + key.ljust(4 * n, b'\0') + rnd + m
        return request, [SLH[case.set[-4:]] if form else 2 * n]

    flags = {s: sets.sources(s, plain)[1] + ' -I../slh-signer -O2 -DPASSES=' + '12'[s[-1] == 'f'] for s in names}
    kernels = [os.path.basename(k) for k in sets.sources(names[0], plain)[0][1:]]
    return device('device_slh', ' '.join(kernels), flags, encode)


def python_mldsa():
    import mldsa, numpy as np

    def answer(case, *f):
        s = mldsa.Set(int(case.set))
        if case.op == 'dsa-keygen':
            return s.keygen(f[0])[0].hex()
        key, form, m, ctx, last = f if case.op == 'dsa-verify' else f[1:6]
        m, ctx = unhex(m), unhex(ctx)
        if form == 'mu':
            s.mu = lambda tr, m, ctx: m
        if case.op == 'dsa-verify':
            return str(int(s.verify(key, m, ctx, unhex(last))))
        if case.op == 'dsa-sign-seed':
            return s.sign(s.keygen(key)[1], m, ctx, last)[0].hex()
        bits = s.eta // 2 + 2
        end = 128 + 32 * bits * (s.k + s.l)
        x, t0 = s.eta - mldsa.unpack(key[128:end], bits), 4096 - mldsa.unpack(key[end:], 13)
        return s.sign((s.matrix(key[:32]), key[32:64], key[64:128], x[: s.l], x[s.l :], t0), m, ctx, last)[0].hex()

    return each(answer)


def python_slh():
    import slh

    def answer(case, key, form=None, m=None, ctx=None, last=None):
        s = slh.S(*case.set.split('-'))
        if case.op == 'slh-keygen':
            return s.keygen(key[: s.n], key[s.n : 2 * s.n], key[2 * s.n :]).hex()
        if case.op == 'slh-verify':
            return str(int(s.verify(key, unhex(m), last)))
        return s.sign(key[: s.n], key[s.n : 2 * s.n], key[2 * s.n :], unhex(m), last).hex()

    return each(answer)


def python_mlkem():
    text, names = open(CODE + '/sets/cell-light-clients/staged_equivalence.py').read(), {}
    exec(text.split('\ng=8\n')[0], names)  # its definitions, without its run

    def answer(case, seed, c=None):
        key = names['Key'](seed)
        if c:
            return key.decaps(c).hex()
        rho = names['H'].sha3_512(seed[:32] + b'\4').digest()[:32]
        return (b''.join(names['enc'](t, 12) for t in key.t) + rho).hex()

    return each(answer)


# A program, the operations and sets that it offers, the forms of message that it takes, and its adapter.
# Options: 'lengths' if it tests the lengths of its inputs, 'signature length' or 'pure lengths' if only in part,
# 'key test' if it refuses an encapsulation key that is not reduced, 'long' if it signs only an M' of 32 bytes or more.
SHA2, SHAKE = ['SHA2-128f', 'SHA2-128s', 'SHA2-192f'], ['SHAKE-128f', 'SHAKE-128s']
ALL_SLH = [h + '-' + s for h in ('SHA2', 'SHAKE') for s in SLH]
SIGNER = 'dsa-keygen dsa-sign-seed'
PROGRAMS = [
    ('shared/device-kit/mlkem.c', 'kem-keygen kem-check-ek kem-encaps', ['1024'], '', 'key test', device_mlkem),
    ('shared/sealed-cells/kem', 'kem-keygen kem-check-ek kem-encaps kem-decaps kem-decaps-seed', ['1024'], '', 'key test', lambda: rust('sealed-cells')),
    ('systems/prime-device-spec/device', 'kem-check-ek kem-decaps-seed', list(KEM), '', '', lambda: rust('prime-device')),
    ('delivery/trial-decapsulation/mlkem_plain.c', 'kem-keygen kem-encaps kem-decaps-seed', ['1024'], '', 'lengths', lambda: native('trial_plain')),
    ('delivery/trial-decapsulation/mlkem_ct.c', 'kem-keygen', ['1024'], '', '', lambda: native('trial_keys')),
    ('wallets/seed-chain-payment-recovery/writer', 'kem-keygen kem-encaps kem-decaps-seed', ['1024'], '', '', lambda: native('writer')),
    ('wallets/fee-note-channel/prototype/device.c', 'kem-keygen kem-encaps', ['1024'], '', 'key test', lambda: native('fee_device')),
    ('sets/cell-light-clients/trial.c', 'kem-keygen kem-decaps-seed', ['1024'], '', '', lambda: native('light_client', '-lcrypto')),
    ('sets/cell-light-clients/staged_equivalence.py', 'kem-keygen kem-decaps-seed', ['1024'], '', '', python_mlkem),
    ('shared/mldsa-signer/mldsa.h, small', SIGNER + ' dsa-verify', list(DSA), 'pure mu', '', lambda: device_mldsa('')),
    ('shared/mldsa-signer/mldsa.h, least', SIGNER, list(DSA), 'pure mu', '', lambda: device_mldsa('-DKEEP_T=0')),
    ('shared/mldsa-signer/mldsa.h, fast', SIGNER + ' dsa-sign-sk dsa-verify', list(DSA), 'pure mu', '', lambda: device_mldsa('-DMATRIX=2 -DKEEP_S=1')),
    ('shared/mldsa-signer/mldsa.py', SIGNER + ' dsa-sign-sk dsa-verify', list(DSA), 'pure mu', 'signature length', python_mldsa),
    ('shared/signature-rows/mldsa', 'dsa-keygen dsa-verify', ['65', '87'], 'pure mu', 'signature length', lambda: rust('signature-rows')),
    ('systems/lattice-node-design/node', SIGNER + ' dsa-sign-sk dsa-verify', ['87'], 'mu', '', lambda: native('lattice_node', '-lcrypto -lgmpxx -lgmp')),
    ('shared/slh-signer, SHA2', 'slh-keygen slh-sign', SHA2, 'inner', 'long', lambda: device_slh(SHA2, False)),
    ('shared/slh-signer, SHA2 in C', 'slh-keygen slh-sign', SHA2, 'inner', 'long', lambda: device_slh(SHA2, True)),
    ('shared/slh-signer, SHAKE', 'slh-keygen slh-sign', SHAKE, 'inner', 'long', lambda: device_slh(SHAKE, False)),
    ('systems/logged-design/chain/validator', 'slh-verify', ['SHA2-128f'], 'pure', 'lengths', lambda: native('validator')),
    ('systems/recursive-design-exchanged-parts/slh-counts', 'slh-keygen slh-sign slh-verify', ALL_SLH, 'inner', 'lengths', python_slh),
    ('systems/recursive-design-exchanged-parts/slh-recursion', 'slh-keygen', ['SHA2-128f'], '', '', lambda: rust('slh-recursion')),
]  # fmt: skip
DEFINITIONS = [
    ('signing/hidden-stock-signatures', 'dsa-verify', ['65', '87'], 'pure mu', 'lengths', lambda: lean('mldsa')),
    ('systems/recursive-design-exchanged-parts/slh-dsa', 'slh-verify', ['SHA2-128f'], 'pure inner', 'pure lengths', lambda: lean('circuit')),
    ('systems/flat-ledger-theorems', 'slh-verify', ['SHA2-128f', 'SHAKE-128f'], 'inner', '', lambda: lean('flat')),
    ('systems/lean-validator-trust', 'slh-verify', ['SHA2-128f'], 'pure', 'lengths', lambda: lean('validator')),
    ('shared/recursive-ledger', 'slh-keygen slh-sign slh-verify', ['SHA2-128f'], 'pure', 'lengths', lambda: lean('lane')),
]  # fmt: skip


def fits(case, options):
    """Whether the interface of the program can be given the case."""
    if not case.lengths:
        if 'pure lengths' in options:
            return case.fields[1] == 'pure'
        signature = case.op == 'dsa-verify' and size(case.fields[0]) == DSA[case.set][0] and size(case.fields[3]) < 256
        return 'lengths' in options or 'signature length' in options and signature
    if case.want == ['reject']:  # a key that an input check refuses
        return case.op == 'kem-encaps' and 'key test' in options
    return not ('long' in options and case.op == 'slh-sign' and size(case.fields[2]) < 32)


def altered(case):
    """A control: the case with an input changed, so that the expected answer no longer fits."""
    at = {'kem-encaps': 1, 'kem-decaps': 1, 'kem-decaps-seed': 1, 'slh-sign': 2}.get(case.op, 0)
    at = 3 if case.op.startswith('dsa-sign') else 4 if case.op.endswith('verify') else at
    f = list(case.fields)
    f[at] = 'ffff' + f[0][4:] if case.op == 'kem-check-ek' else '%x' % (int(f[at][0], 16) ^ 1) + f[at][1:]
    return case._replace(fields=f)


def ask(batch):
    return adapter(batch)


if __name__ == '__main__':
    everything, failed, controls = list(cases()), 0, []
    print('%-54s %-16s %s' % ('program', 'operation', 'cases that agree, of those run (and not run)'))
    for name, ops, sets, forms, options, make in DEFINITIONS if '--lean' in args else PROGRAMS:
        offered = [c for c in everything if c.op in ops.split() and c.set in sets]
        formed = [in_form(c, forms.split()) for c in offered]
        run = [c for c in formed if c and fits(c, options)]
        adapter = make()
        with Pool(jobs) as pool:
            parts = pool.map(ask, [run[i :: 4 * jobs] for i in range(4 * jobs)], 1)
            valid = lambda c: c.want not in (['0'], ['reject']) and '-' not in c.fields[:3]
            wrong = [altered(c) for c in {c.op: c for c in reversed(run) if valid(c)}.values()]
            if len(wrong) < len(ops.split()):
                sys.exit(f'{name}: no valid case for some operation')
            controls += [agrees(c, a) for c, (a,) in zip(wrong, pool.map(ask, [[c] for c in wrong]))]
        good = collections.Counter()
        for i, part in enumerate(parts):
            for case, answer in zip(run[i :: 4 * jobs], part, strict=True):
                if agrees(case, answer):
                    good[case.op, case.source] += 1
                else:
                    failed += 1
                    print('DIFFERS', name, case.source, case.op, case.set, *(f[:16] for f in case.fields), answer[:16])
        for op in ops.split():
            count = lambda among, source: sum(c.op == op and c.source == source for c in among)
            cell = lambda s: f'{s} {good[op, s]} of {count(run, s)}' + f' ({count(offered, s) - count(run, s)})' * (
                count(offered, s) > count(run, s)
            )
            print(
                '%-54s %-16s %s'
                % (name, op, ', '.join(cell(s) for s in sorted({c.source for c in offered if c.op == op}))),
                flush=True,
            )
    print('all agree' if not failed else f'{failed} differ')
    print(f'controls, with an input changed: {sum(controls)} of {len(controls)} agree')
    sys.exit(failed > 0 or any(controls))
