# The device's firmware: what the shell costs around the hash signer and the proving device, and the signers side by
# side.
# The mean cycles of each signer come from the saved output of its own folder; the rest is measured here.
import os, re, sys, random

os.chdir(os.path.dirname(os.path.abspath(__file__)))
C = os.path.abspath('../..')
sys.path[:0] = [C + '/shared/device-shell', C + '/shared/hash-tree-device']
import shell, trees
from shell import w
from cases import Maker

os.environ['WS'] = '1'
seed = bytes(range(32))
M = lambda x: x / 1e6
sec = lambda x: x * 1.12 / 64
T = trees.HERE


def read(path, pattern):
    return [float(x) for x in re.search(pattern, open(C + '/' + path).read(), re.M).groups()]


def tree(extra=''):
    return shell.build(
        'build/tree%d.elf' % bool(extra),
        [T + '/tree.c', T + '/kernels192.s'],
        '-I%s -DSET=192 -DPASSES=2 -O2 -fno-unroll-loops %s %s' % (T, trees.ledger(192, w.CHAINID), extra),
        lane=shell.LANE_IN_WORK,
        ram=20000 if extra else 16384,
    )


e, m = tree(), tree('-DMEASURE')
y = shell.symbols(m)
static = y['_bss_end'] - y['_ram']
d = shell.Device(e, seed)
a = d.acct
a.t = 1
a.own, a.terms = w.Terms(1, 1, 0, 0, [d.lane_key]), None
k = Maker(0)
q, _ = d.payment()
r, x = shell.run(e, q, seed), shell.run(m, q, seed)
t = r['at']
print(
    'Default payment under the hash signer: request %d bytes, read %d bytes, screen %d bytes'
    % (len(q), x['cnt'][1], len(r['screen']))
)
print(
    '  million cycles before the signer starts %.1f: self-tests %.1f, key and card %.1f, checks %.1f, screen and wipe %.2f'
    % (M(t[74]), M(t[70]), M(t[73] - t[70]), M(t[71] - t[73]), M(t[74] - t[71]))
)
print(
    '  of the checks, one encapsulation %.2f'
    % M(
        shell.run(e, k.plan(a, ins=1, pay=2, own=0, lane=False, groups=0).close().request(), seed, 1)['at'][71]
        - shell.run(e, k.plan(a, ins=1, pay=1, own=0, lane=False, groups=2).close().request(), seed, 1)['at'][71]
    ),
    'with the hashes of its payee',
)
s = lambda: w.Section(900, 50, [k.w()], [[0, 500, 1, k.w()], [0, 390, 2, a.own.address(a.vr, 2)]], ks=[0])
P = lambda **o: k.plan(a, **dict(dict(own=0, lane=False, groups=0), **o)).close().request()
rows = [
    ('default payment', q),
    ('94 inputs', P(ins=94, pay=1)),
    ('14 payees', P(ins=1, pay=14)),
    ('payment with a signed section', P(ins=2, pay=1, section=s(), vbal=0)),
    ('transparent signature', w.ask(1, a.card, s().wire())),
    ('shielded address', w.ask(2, a.card, w.n(w.idx(k.w()), 16))),
    ('mint address', w.ask(3, a.card, w.n(2**96 + 5, 16))),
    ('transparent address', w.ask(4, a.card, b'\0', w.n(5, 16))),
    ('viewing key', w.ask(5, a.card)),
    ('pair', w.ask(6, b'\1' + bytes(31), b'\0')),
    ('enroll a single account', w.ask_single(1)),
]
lb = b'\1' + bytes(31)
less = [1, 9, 0, 0, 16]
me = shell.run(e, w.ask(6, lb, b'\5', *map(w.n, less)), seed)['reply']
ms = sorted([(me[:32], me[32:64], me[64:])] + [(k.w(), k.w(), k.w()) for _ in range(15)], key=lambda p: w.I(p[0]))
z = w.Terms(1, 9, 0, 0, [p[2] for p in ms])
ro = (
    lambda parts: lb
    + z.lz
    + w.n(9, 8)
    + b'\x10'
    + b''.join(p[0] + p[1] for p in ms)
    + bytes([len(parts)])
    + b''.join(parts)
)
part = shell.run(e, w.ask(7, ro([])), seed)['reply']
rows += [('part, 16 members', w.ask(7, ro([]))), ('enroll 9 of 16', w.ask(9, ro([part] * 16), w.opt(z)))]
peak = 0
print('\n%-32s %7s %7s %7s %7s %7s %7s' % ('Hash signer', 'request', 'read', 'reply', 'Mcycles', 'slow', 'RAM'))
for name, q in rows:
    r, x = shell.run(e, q, seed), shell.run(m, q, seed)
    assert r['code'] == 0, name
    ram = static + max(x['cnt'][0], x['cnt'][2])
    peak = max(peak, ram)
    print(
        '%-32s %7d %7d %7d %7.1f %7.1f %7d'
        % (name, len(q), x['cnt'][1], len(r['reply']), M(r['at'][99]), M(r['at'][99]) * r['waits'][1], ram),
        flush=True,
    )
print(
    'RAM at its peak %d bytes; serving a host that holds nothing %.0f million cycles'
    % (peak, M(shell.restore(e, seed)))
)
H = 'signing/recursive-hash-signer/device_wallet.out'
N = r'([\d.]+)'
tr = lambda p: read(
    H,
    r'^%d passes: .*?, (\d+) bytes; million cycles mean %s .*? so %s million[^\n]*\n.*?flash (\d+) bytes; static RAM (\d+), stack \d+ in the checks and (\d+)'
    % (p, N, N),
)
kp = lambda n: read(
    'keys/hash-key-blinding/device/run.out',
    r'^Whole firmware[\s\S]*?^%s +%s +\S+ +\S+ \| +\S+ +%s \| +%s +%s' % (n, N, N, N, N),
)
ml = lambda n: read(
    'signing/stock-mldsa-proof/device/run.out',
    r'^form X ML-DSA-87 %s .*?reply (\d+) \| +%s .*?x%s \| flash (\d+), RAM while signing (\d+)' % (n, N, N),
)
R = []
BOARD = x["ram"] - static
for p in (2, 3):
    b, c, f, fl, st, k_ = tr(p)
    R.append(('our tree, %d passes' % p, b, c, f, st - BOARD + k_, fl))
for n, l in (
    ('blake, self-checking', 'proving device, self-checking'),
    ('blake', 'proving device'),
    ('blake, no image or signer test', 'proving device, no image or signer test'),
):
    c, f, ram, fl = kp(n)
    R.append((l, 11568, c, f, ram * 1e3, fl * 1e3))
b, c, f, fl, ram = read(
    'shared/slh-signer/wallet_run.out',
    r'^SHA2-128f equal True, reply (\d+) \| %s.*?x%s \| flash (\d+), RAM while signing (\d+)' % (N, N),
)
R.append(('SLH-DSA-SHA2-128f', b, c, c * f, ram, fl))
for n in ('verify, repeat the attempt', "the hash signer's checks", 'all checks'):
    b, c, f, fl, ram = ml(n)
    R.append(('ML-DSA-87, ' + n, b, c, c * f, ram, fl))
for n in ('81', '82'):
    b, c, f, fl, ram = read(
        'signing/aes-proof-signature-blake3/device/whole.out',
        r'^%s wallet, known answer \| bytes (\d+) .*?mean %s .*?slow flash x%s .*?flash (\d+) RAM in use (\d+)'
        % (n, N, N),
    )
    R.append(('AES signature, ' + {'81': 'short', '82': 'fast'}[n], b, c, c * f, ram, fl))
print(
    '\n%-44s %6s %8s %6s %8s %6s %7s %7s'
    % ('Whole firmware, default payment', 'reply', 'Mcycles', 'slow', 'seconds', 'slow', 'RAM kB', 'flash kB')
)
for n, b, c, f, ram, fl in R:
    print('%-44s %6d %8.1f %6.0f %8.1f %6.1f %7.1f %7.1f' % (n, b, c, f, sec(c), sec(f), ram / 1e3, fl / 1e3))
print(
    'Seconds are at 64 MHz with a margin of 12%. Slow flash has three wait states for each 8-byte line. RAM is that in use while signing.'
)
