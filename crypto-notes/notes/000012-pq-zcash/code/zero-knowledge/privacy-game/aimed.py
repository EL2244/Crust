"""Aimed plays for the planted faults that plants.out and slack.out report as not found.  usage: aimed.py recursive|logged
A play runs on the intact design and with the fault. Some run twice more, under a second change that removes what stands in
for the part that the fault drops."""

import re, sys
import driver
from moves import H, O, IN, SL, A_, B_


class Both(str):
    """Faults joined by +, equal to each of them."""

    __eq__ = lambda s, o: o in s.split('+')
    __ne__ = lambda s, o: o not in s.split('+')
    __hash__ = str.__hash__


A, B, g0, g1 = map(IN, (A_, B_, ('g', 0), ('g', 1)))
Z = SL(H(0), 0)
pay = lambda r, x, y, v=0, f=0, i=0, k=0: ('pay', (0, x, v, f, r, i, k), (0, y, v, f, r, i, k))
gift = lambda n, o, v, to=0: [('own', (), H(0), v, ()), ('block', (n,)), ('give', to, O(o))]
spend_gift = gift(2, 0, 2) + [pay(5, (A,), (g0,))]
two_gifts = gift(2, 0, 4) + gift(3, 1, 4) + [pay(6, (B,), (g0,), f=2, k=1), pay(6, (g0,), (g1,), f=2, k=1)]
# fault: (play, second fault); -Pn in its place deletes the game's clause of equal n
PLAYS = {
    'recursive': dict(
        mk_no_nk=(spend_gift, 'mk_no_ak'),
        mk_no_ak=(spend_gift, 'mk_no_nk'),
        mk_no_rcm=(gift(2, 0, 2) + [pay(5, (B,), (g0,)), ('block', (3,))] + gift(4, 1, 1), 'mk_no_psi'),
        theta_0=(spend_gift, 'cell_acts'),
        gamma_0=(gift(2, 0, 2) + [pay(5, (A,), (A,)), pay(5, (B,), (g0,))], 'cell_rk'),
        tau_0=([pay(4, (A,), (SL(H(0), 1),), -1, 0, 58, 3)], 's_0'),
        void_seed_0=([pay(13, (A, Z), (A, Z, Z), k=2)], '-Pn'),
    ),
    'logged': dict(
        mk_no_c=(two_gifts, 'mk_no_rcm'),
        mk_no_rcm=(two_gifts, 'mk_no_c'),
        take_any_addr=([('addr', 0, 1)] + gift(2, 0, 4, 3), ''),
        addr_static=([('addr', 0, 1)], ''),
    ),
}[sys.argv[1]]


def play(mod, cfg, plant, moves):
    off, plant = ['Pn'] * ('-Pn' in plant), plant.replace('-Pn', '').strip('+')
    g, r = driver.start({**cfg, 'off': off, 'mod': mod, 'p': {**cfg['p'], 'plant': plant and Both(plant)}})
    for m in moves:
        r = g.do(m) if g.w0.allowed(m) else 'refused'
        if r != 'same':
            break
    return r


for name in ('plants.out', 'slack.out'):
    for mod, cfg, x in re.findall(r'(%s\S*) (\{.*\}) plants (\w+) +none found' % sys.argv[1], open(name).read()):
        cfg = eval(cfg)
        where = mod.split(':')[0] + ''.join(' ' + k for k in ('W', 'flat') if k in cfg['p'])
        if x not in PLAYS:
            print('LIVE', where, x + ': no play')
            continue
        moves, second = PLAYS[x]
        r = [play(mod, cfg, p, moves) for p in ['', x] + [second, x + '+' + second] * bool(second)]
        assert r[0] != 'won'
        print('killed' if r[1] == 'won' else 'LIVE', where, x + ': intact', r[0] + ', planted', r[1], end='')
        print('; under %s %s, and planted %s' % (second, *r[2:]) if second else '')
