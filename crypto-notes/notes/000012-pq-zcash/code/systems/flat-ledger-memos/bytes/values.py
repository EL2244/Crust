# values.py: malformed forms, each with the check that stops it and without
from funds import *

Z = Acct(bytes(32))
pay = lambda v: dict(st=Z.addr(1), z=0, i=0, v=v, tx=bytes(TX))
q = dict(n=3, out=[pay(0), None], w=2, cap=2, lm=99, vbal=-2, id=1, r=bytes(12), th=bytes(32), post=b'')
q['in'] = [None] * 3


def values(vo):
    SG = set()
    f, w = device(Z, q, SG, {})
    w['vo'] = vo
    f['cm'] = [None] + [h('cm', w['ow'][j], f['a'], j, vo[j]) for j in (1, 2)]
    SG.add((Z.vk, txid(f)))
    g = prove(Ch(), f, w, 0, 1, SG, bytes(8))
    return g and post(Ch(), [g]) and 'mined: 1000 from a deposit of 2'


def replay():  # the id again as the 9 bytes that h writes for it: one txid and one signature, but a new id
    SG = set()
    f, w = device(Z, q, SG, {})
    c = post(Ch(), [prove(Ch(), f, w, 0, 1, SG, bytes(8))])
    g = prove(c, dict(f, id=le(1, 9)), w, 1, 1, SG, b'1' * 8)
    return g and post(c, [g]) and 'mined: one deposit twice'


for trace, m, run in (
    ('negative output', 'norange', lambda: values([0, 1000, -1000])),
    ('no output', 'nocount', lambda: values([0, 1000, 0, -1000])),
    ('id as bytes', 'notype', replay),
):
    for off in ([], [m]):
        MU.clear()
        MU.update(off)
        print(trace, off, run() or 'refused')
