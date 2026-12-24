"""devices.py approve|fee|mldsa build|run, in the device's folder: builds device_NAME.c, or runs it on test requests and
compares its answers with those of the firmware under the emulator or of the reference."""

import json, os, random, subprocess, sys

FUZZ = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, '.')
device_name, step = sys.argv[1:3]
sys.argv[1:] = []
os.makedirs('build/host', exist_ok=True)


def link_device(program, *words):
    subprocess.check_call(
        ['clang', '-O1', '-w', '-fno-strict-aliasing', *words, f'{FUZZ}/device_{device_name}.c', '-o', program]
    )


def answers(program, inputs):
    names = [f'{os.environ.get("FUZZ_WORK", "build/host")}/{i}' for i in range(len(inputs))]
    for path, data in zip(names, inputs):
        open(path, 'wb').write(data)
    return subprocess.check_output([program, *names], text=True).split('\n')[:-1]


if device_name == 'approve' and step == 'build':
    os.environ.update(REAL='a', BR='0:M:64', CK='576')
    exec(open('blocks.py').read().split("if 'blocks'")[0])
    from emulated import *

    open('build/host/keccak_lanes.h', 'w')
    link_device(
        'build/host/device',
        '-DKAT=12',
        '-DLN_=0',
        '-DKATV=',
        '-ffunction-sections',
        '-fdata-sections',
        '-Wl,--gc-sections',
        '-Idevice',
        '-Ibuild/host',
        '-I' + IMG,
    )
    notes, device = fund(64)[0], Emu(D_[0].seed)
    roster, members, tau = found('f', 2, [device] + [Emu(G('m', i)) for i in range(2)])
    W.mine([join([H[2].pay(W.F, [(members[0].addr([roster, 0], 1, tau[0]), 10**6, b'')], fr(9))[0]])])
    W.mine(n=BACK)
    host, to = Host(device, 4), [(D_[1].addr(0, i), 5, b'rent') for i in range(7)]
    plans = [
        host.plan(W.F, to[:1], fr(0), ins=notes[:2]),
        host.plan(W.F, to, fr(1), ins=notes[2:6]),
        host.plan(W.F, to[:1], fr(2), ins=notes[6:7], tout=[(D_[1].tkey(0), 9)], n=4),
    ]
    quorum, place = Host(0, roster, members), members.index(device)
    requests = [host.req(p, 0) for p in plans] + [
        quorum.req(quorum.plan(W.F, [], fr(3), sg=(place, (place + 1) % 3), n=6), 0)
    ]
    for change in (
        dict(pid=Z32[:31]),
        dict(R=3),
        dict(cap=9),
        dict(kd=Z),
        dict(file=5),
        dict(t=2),
        dict(tp=b'\0\0\1' + bytes(52)),
    ):
        requests += [enc(dict(dec(r)[0], **change)) for r in requests[:4]]
    expected = ['%x %s' % (e, '' if e else s.encode().hex()) for r in requests for _, s, e, _ in [m4(device.seed, r)]]
    json.dump([[(device.seed + BID).hex()] + [r.hex() for r in requests], expected], open('build/host/cases', 'w'))
elif device_name == 'fee' and step == 'build':
    subprocess.check_call([sys.executable, 'device.py', '2'])
    link_device('build/host/device', '-I.')
    cases = [c for c in json.load(open('cases.json')) if c[1] == json.load(open('cases.json'))[1][1]]
    json.dump([[c[1] + c[2] for c in cases], [c[3] or 'refused' for c in cases]], open('build/host/cases', 'w'))
elif step == 'build':
    from mldsa import Set

    for n in 44, 65, 87:
        link_device(f'build/host/device{n}', f'-DSET={n}', '-I.', '-I../device-kit', '../device-kit/shake.c')
        s, r = Set(n), random.Random(n)
        pk, sk = s.keygen(r.randbytes(32))
        good = [m + pk + s.sign(sk, m, b'', bytes(32))[0] for m in map(r.randbytes, [32] * 4)]
        cases = [g.hex() for g in good] + [(bytes(32) + good[0][32:]).hex()]
        json.dump([cases, ['0'] * 4 + ['3']], open(f'build/host/cases{n}', 'w'))
else:
    for n in [''] if device_name != 'mldsa' else [os.environ['SET']]:
        inputs, expected = json.load(open('build/host/cases' + n))
        assert answers('build/host/device' + n, [bytes.fromhex(x) for x in inputs]) == expected
        print(len(expected), 'inputs, with the expected answers')
