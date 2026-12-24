# The signer inside the wallet firmware, on default payments: python3 device_wallet.py [payments]
import os, sys, random, statistics as st

os.chdir(os.path.dirname(os.path.abspath(__file__)))
sys.path[:0] = ['../../shared/hash-tree-device', '../../shared/device-shell']
import trees, shell
from shell import w
from multiprocessing import Pool

count = int(sys.argv[1]) if sys.argv[1:] else 128
R = random.Random(7)
S = trees.Set(192, w.CHAINID)
H = trees.HERE
ledger = trees.ledger(192, w.CHAINID)
for passes in (2, 3):
    flags = '-I%s -DSET=192 -DPASSES=%d -O2 -fno-unroll-loops -mllvm -ifcvt-limit=0 %s' % (H, passes, ledger)
    e, m = (
        shell.build(
            'build/wallet%d%s.elf' % (passes, x),
            [H + '/tree.c', H + '/kernels192.s'],
            flags + ' -D' * bool(x) + x,
            lane=shell.LANE_IN_WORK,
        )
        for x in ('', 'MEASURE')
    )
    D = [shell.Device(e, R.randbytes(32)) for _ in range(8)]
    J = [(d, *d.payment(n)) for d in D for n in range(count // 8)]
    with Pool(int(os.environ.get('PROCS', 4))) as P:
        r = P.starmap(shell.run, [(e, q, d.seed) for d, q, msg in J])
    signing = lambda d: w.H(31, w.H(208, w.L(87, d.seed), 0, 0), 5, 1)  # the signing seed of account 0
    ok = sum(
        y['code'] == 0
        and S.verify(d.key, msg, y['reply'])
        and (d.key, y['reply']) == trees.reference(192, signing(d), msg, w.CHAINID)
        for y, (d, q, msg) in zip(r, J)
    )
    c = [x['at'][99] / 1e6 for x in r]
    mean = trees.expected(S, [(signing(d), msg, y['reply'], z) for y, z, (d, q, msg) in zip(r, c, J)])
    d, q, msg = J[0]
    os.environ['WS'] = '1'
    slow = shell.run(e, q, d.seed)['waits']
    del os.environ['WS']
    x = shell.run(m, q, d.seed)
    a = r[0]['at']
    # fmt: off
    print(
        '%d passes: replies that equal the reference and verify under the enrolled key %d of %d, %d bytes; million cycles mean %.1f over all messages (fitted; %.1f in these runs), deviation %.1f, least %.1f, most %.1f; at 64 MHz with 12%% margin %.1f s; slow flash times %.2f or %.2f, so %.0f million'
        % (
            passes, ok, len(J), len(r[0]['reply']), mean, st.mean(c), st.stdev(c), min(c), max(c), mean * 1.12 / 64,
            *slow, mean * slow[1],
        )
    )
    # fmt: on
    print(
        '  one run: self-tests %.1f, opening the account with its key %.1f, checks and screen %.1f million; flash %d bytes; static RAM %d, stack %d in the checks and %d while signing'
        % (a[70] / 1e6, (a[73] - a[70]) / 1e6, (a[74] - a[73]) / 1e6, r[0]['flash'], x['ram'], x['cnt'][0], x['cnt'][2])
    )
