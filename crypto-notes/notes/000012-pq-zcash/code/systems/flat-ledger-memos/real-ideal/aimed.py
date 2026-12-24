# aimed.py: scripted attacks on the changes that run.out shows without a mismatch. Each runs on the intact model and with the
# change. Some run twice more, under further changes that remove what stands in for the rule.
import re
from pairs import *


def quiet(g):  # only answers and scans are compared
    def f(*a):
        try:
            return g(*a)
        except Mis:
            pass

    return f


Eq.add, Eq.sat = quiet(Eq.add), quiet(Eq.sat)


def posted(s):  # a post lists Z's channel; on a fork without the opening, Z pays a thin output on it
    t, c = s.tip, s.zch(0, 1)
    x = Lz(c, 'f', c['lb'], 5, s.T)
    s.mine([s.zf(x, 5, x)])
    s.kp = s.note(0, 5)
    r = s.rel(s.pl(0, [], [], 4, dep=4), t)
    y = Lz(c, 't', tuple(tag(k, 1) for k in c['K']), 3, s.T)
    s.mine([r], t)
    s.mine([s.zf(y, 3, y)])


def unborn(s):  # a lent spend is mined on a fork before its input, which follows in the next epoch
    t, c = s.tip, s.zch(0, 1)
    x = Lz(c, 'f', c['lb'], 5, s.T)
    z = s.zf(x, 5, x)
    s.mine([z])
    sp = s.job(s.pl(0, [s.note(0, 5)], [], 5, op=True), s.tip, s.h[s.tip], 1, 0)
    s.mine([], t)
    s.mine([s.make(sp, s.tip, s.h[s.tip], 1)])
    while s.h[s.tip] < E:
        s.mine([])
    s.mine([s.make(z[3], s.tip, s.h[s.tip], 1)])


def again(s):  # a lent spend is mined twice, in two epochs
    s.mine([s.rel(s.pl(0, [], [], 6, dep=6, rcm=(1, 0), chg='bl nk'))])
    sp = s.job(s.pl(0, [s.note(0, 5)], [], 5, op=True), s.tip, s.h[s.tip], 1, 0)
    s.mine([s.make(sp, s.tip, s.h[s.tip], 1)])
    while s.h[s.tip] <= E:
        s.mine([])
    s.mine([s.make(sp, s.tip, s.h[s.tip], 1)])


def copied(s):  # Z copies a told thin output into a deposit of its own
    opened(s, 0)
    h = s.pl(0, [s.note(0, 7)], [(Q(1), 0, 1, 3)], 4, rcm=(0, 1))
    r = s.rel(h)
    s.mine([r])
    s.mine([s.zf(s.told(h), 3, s.pa(r[0], 1))])


def moved(s):  # a twin of a lent deposit moves a thin output to the other position
    opened(s, 0)
    sp = s.job(s.pl(0, [], [(Q(1), 0, 1, 3)], 2, op=True, dep=5, n=4), s.tip, s.h[s.tip], 1, 0)
    o, v, p = sp['ow'], sp['vo'], sp['pa']
    sp = dict(sp, vk=s.zvk, uw=s.zuw, sk=s.zsk, ow=o[:1] + o[:0:-1], vo=v[::-1], pa=p[::-1])
    s.mine([s.make(sp, s.tip, s.h[s.tip], 1)])


def relabeled(s):  # a twin of a lent deposit moves a fat output to the address's other label
    s.do('Show', 2, 1)
    st = sw(s.known()[2 * J + 1])
    sp = s.job(s.pl(0, [], [(Q(1), 0, 0, 3)], 2, op=True, dep=5), s.tip, s.h[s.tip], 1, 0)
    sp = dict(sp, vk=s.zvk, uw=s.zuw, sk=s.zsk)
    f = s.make(sp, s.tip, s.h[s.tip], 1)[0]
    p = tuple(x[:1] + (y[4],) + x[2:5] + (pub.ckb(pub.sa(y), g['a'], 1, y[4]),) for x, y, g in zip(sp['pa'][0], st, f))
    s.mine([s.make(dict(sp, pa=[p]), s.tip, s.h[s.tip], 1)])


def planted(s):  # a borrower copies the change's part 0 into a deposit of its own
    s.start(((0, 6),))
    m = s.rel(s.pl(0, [s.note(0, 5)], [], 5, rcm=(1, 0), chg='bl nk'))
    s.mine([m])
    sp = s.job(s.pl(0, [s.note(0, 4)], [], 4, op=True), s.tip, s.h[s.tip], 1, 0)
    i = sp['ins'][0]
    o = L2(ow, i['rcm'], L2(pk, L2(ak, i['bl'], L2(kd, sp['vk'], sp['uw'])), i['nk']))
    s.mine([s.zf(s.z(), 0, s.junk(), o, (m[0][0]['p0'], m[0][1]['p0']), 5)])


class Aimed(W):
    kp = None

    def do(s, mv, *a, **k):
        if mv == 'Plan':
            a = a[:3] + (lambda w, g=a[3]: dict(g(w), kp=s.kp),) + a[4:]
        return W.do(s, mv, *a, **k)


def play(f, marks, kind, words):
    for x in (real.MUT, pub.PM, func.CUT, env.UNS):
        x.clear()
    for x in dict(mut=(real.MUT, pub.PM), cut=(func.CUT,), uns=(env.UNS,))[kind]:
        x |= set(words) | {'1'} if kind == 'uns' else set(words)
    s = Aimed(marks)
    try:
        f(s)
        s.eq.sat()
    except Mis:
        return 'halts' if env.UNS and s.anyhalt() else 'differs'
    except AssertionError:  # a block was withdrawn
        return 'halts'
    return 'same'


PLAYS = {
    'rc.noa': (copied, {}, 'pad.noa ck.noa'),
    'rc.noj': (moved, {}, 'pad.noj ck.noj'),
    'nodg': (relabeled, {(2, 1): 'sa'}, 'nolam'),
    'padconst': (planted, {(0, 1): 'bl nk'}, 'chkconst'),
    'nokpopen': (posted, {(0, 1): 'sa'}, ''),
    'leaf': (unborn, {(0, 1): 'sa bl nk'}, ''),
    'rplan': (again, {}, 'rcm rspend'),
}
text = open('run.out').read().split('to the first mismatch')[1]
for line in text.splitlines():
    if line.endswith('mismatch 0'):
        kind, x = re.findall(r"'(mut|cut|uns)': '(?:1,)?([\w.]+)'", line)[0]
        if x not in PLAYS:
            print('LIVE', x + ': no attack')
            continue
        f, marks, second = PLAYS[x]
        r = [play(f, marks, kind, w) for w in [[], [x]] + [second.split(), [x] + second.split()] * bool(second)]
        assert r[0] != 'differs'
        print('killed' if r[1] == 'differs' else 'LIVE', x + ':', 'intact', r[0] + ', changed', r[1], end='')
        print('; under %s %s, and changed %s' % (second, *r[2:]) if second else '')
