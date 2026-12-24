"""wallet_shell.py build|run, in shared/device-shell: builds wallet_shell.c, or runs it on the requests of cases.py and
compares its refusal codes with the expected ones."""

import os, subprocess, sys

sys.path.insert(0, '.')
from shell import *
from cases import *

if sys.argv[1] == 'build':
    sources = 'request.c hash.c account.c bundle.c requests.c lane.c screen.c signer_toy.c lane_toy.c'.split()
    sources += [KIT + '/mlkem.c', KIT + '/shake.c', '../../fuzz/wallet_shell.c']
    flags = ['clang', '-O1', '-w', '-fno-builtin', '-I.', '-I' + KIT, '-DCHAIN_WORDS=' + cw(w.CHAINID)]
    os.makedirs('build/host', exist_ok=True)
    renamed = [f'-D{f}=device_{f}' for f in ('memcpy', 'memset', 'port_send', 'port_sent')]
    subprocess.check_call([*flags, *renamed, '-c', KIT + '/device.c', '-o', 'build/host/device.o'])
    subprocess.check_call([*flags, *sources, 'build/host/device.o', '-o', 'build/host/wallet-shell'])
else:
    maker = Maker(1)
    account = maker.me.single(0)
    cases = [(0, default_payment(account).request())] + [(code, request) for _, code, request in maker.bad()]
    names = [f'build/host/{i}' for i in range(len(cases) + 1)]
    for name, data in zip(names, [maker.me.seed] + [request for _, request in cases]):
        open(name, 'wb').write(data)
    codes = subprocess.check_output(['build/host/wallet-shell', *names]).split()
    assert [int(c) for c in codes] == [code for code, _ in cases]
    print(len(cases), 'requests, with the expected codes')
