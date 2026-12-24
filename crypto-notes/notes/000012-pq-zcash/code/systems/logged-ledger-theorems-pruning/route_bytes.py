# route_bytes.py: bytes that transparent parts add to a payment, read off the chain's own encodings (ideal proofs, or
# REAL=lan), and the byte figures of the lane, of buried payments and of going alone.
import os, sys

HERE_ = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(1, HERE_ + '/../logged-design/chain')
sys.path.insert(1, HERE_ + '/../../shared/logged-design')
os.environ.update(BR='0:M:64')
from parties import *
import block_bytes as model

chain = Twin()
a, b = Device(b'a' * 32), Device(b'b' * 32)
host = Host(a, 4)
chain.mine(mint=[host.addr(G('handle', i), 12) + (10**7,) for i in range(40)], to=a.tkey(4))
chain.mine(to=a.tkey(4))
chain.mine(n=MD + BACK)
notes, coins = host.notes(chain.F), host.coins(chain.F)
pay = lambda i, **k: host.pay(chain.F, [(b.addr(0, 1), 1000, b'')], G('fresh', i), **k)[0]
plain = pay(0, ins=notes[:2])
kinds = {
    'withdrawal': pay(1, ins=notes[2:4], tout=[(b.tkey(0), 9)]),
    'deposit, ring route': pay(2, ins=[], tin=coins[:1], rt=1),
    'deposit, signed': pay(3, ins=[], tin=coins[1:2]),
}
second, first = (
    model.S[k]['f'] + f(910, model.S[k]) / 910
    for f, k in ((lambda n, s: model.merged(n, s, 'all'), 'N'), (model.direct, 'Q'))
)
print('a shielded payment in a block of 910, without memos: second stage %.0f, first stage %.0f' % (second, first))
for k, r in kinds.items():
    assert len({pb(r.f.l), pb(plain.f.l)}) == 1
    more = len(r.f.pack) - len(plain.f.pack)
    print('%s: adds %d, in all %.0f and %.0f' % (k, more, second + more, first + more))
    # FIPS 205, Table 2: bytes of key and signature. The chain's own are 32 and 17,088 (128f), each shown once
    if k.endswith('signed'):
        for name, key, sig in (('128s', 32, 7856), ('192s', 48, 16224), ('192f', 48, 35664)):
            adds = more - 32 - SL + key + sig
            print('the same with SLH-DSA-%s: adds %d, in all %.0f and %.0f' % (name, adds, second + adds, first + adds))

# The lane: 64 groups with their approval proofs (group bodies at capacities 64, 128, 256 and 512, from
# ../logged-design/chain/payment/test_*.out)
bodies = lambda s: [
    int(l.split()[2])
    for l in open(HERE_ + '/../logged-design/chain/payment/test_%s.out' % s)
    if l.startswith('wire bytes')
]
# the wire form without rk, which the group's body holds (chain/approval/test.out)
APPROVAL = 30298
for i, K in ((1, 128), (2, 256), (3, 512)):
    MB = tuple(64 * (bodies(s)[i] + APPROVAL) / 1e6 for s in 'MQ')
    print('lane of 64 groups at K = %d, MB: second stage %.1f, first stage %.1f' % (K, *MB))

# Burying: merge the victim with a fresh payment, cut the fresh one, repeat; the log's growth for each merge proof
victim, logs = join([plain]), []
for i in range(16):
    other = pay(10 + i, ins=notes[4 + 2 * i : 6 + 2 * i])
    victim = merge(chain.F, join([victim, other])).check(chain.F).cut(lambda f: f.wid != plain.f.wid)
    logs.append(len(victim.log()))
steps = [y - x for x, y in zip(logs, logs[1:])]
print(
    'buried payment: log bytes for each merge proof with one cut slot %d to %d, for 16 of them %d'
    % (min(steps), max(steps), logs[-1])
)
# Eight roots of 64 bytes and a byte of depth follow the merge proof's own bytes
print(
    'a merge proof on its own roots: %.0f bytes, and 51 for each cut slot, so %.0f to %.0f with one to three'
    % (model.N4 + 513, model.N4 + 564, model.N4 + 666)
)

# Going alone: the cover of a lone payment, from the fit to measured block proofs
print(
    'going alone adds, kB: second stage %.1f, first stage %.1f'
    % (model.merged(1, model.S['N'], 'all') / 1e3, model.direct(1, model.S['Q']) / 1e3)
)
