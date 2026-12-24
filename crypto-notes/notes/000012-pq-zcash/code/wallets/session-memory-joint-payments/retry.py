# The log and the retry rule, on chains with blocks and forks. P is the honest host; its peer Q, the miners and the
# choice of notes are hostile.
# A rule is a set of weakenings, and () is the rule of the page.
from model import *

rn = random.Random(7)


class Chain:  # blocks: (hash, versions, new notes)
    def __init__(s, b):
        s.b = b
        s.tip = len(b) - 1

    def root(s, h):
        return H('root', [l for _, ts, ns in s.b[: h + 1] for l in ns + [c for t in ts for x in t['c'] for c in x[1]]])

    def state(s):
        return dict(
            g=0,
            tree={l: i for i, b in enumerate(s.b) for l in b[2]},
            nf={f for _, ts, _ in s.b for t in ts for c in t['c'] for f in c[0]},
            txs=[],
        )

    def add(s, ts):  # one block, with those of ts that are valid
        ch = s.state()
        ok = [t for t in ts if t['h'] <= s.tip and t['root'] == s.root(t['h']) and mine(t, ch, s.tip + 1)]
        return Chain(s.b + [(rn.randbytes(8), ok, [])])

    # cut back, or extend with empty blocks
    def to(s, h):
        return Chain(s.b[: h + 1] + [(rn.randbytes(8), [], []) for _ in range(h - s.tip)])

    def where(s, test):
        return next((i for i, b in enumerate(s.b) for t in b[1] if test(t)), None)

    def mined(s, sh):
        return s.where(lambda t: t['sh'] == sh)

    def spent(s, f):
        return s.where(lambda t: any(f in c[0] for c in t['c']))


newest = lambda C: (C.tip - 10) // 8 * 8
holds = lambda C, lay: lay['h0'] <= C.tip and C.b[lay['h0']][0] == lay['bh0']


class Host:
    def __init__(s, rule):
        s.rule = rule
        s.A = acct(rn)
        s.Q = acct(rn)
        s.log = []

    def overlap(s, a, b):
        if 'layout' in s.rule and a['lay'] != b['lay']:
            return False
        return a['req'] == b['req'] if 'equal' in s.rule else bool(a['req'] & b['req'])

    def tests(s, b, C):
        h0 = b['lay']['h0']
        need('anychain' in s.rule or holds(C, b['lay']), 'block h0')
        at = newest(C) if 'newest' in s.rule else h0
        for a in s.log:
            if a is b or not s.overlap(a, b):
                continue
            m = C.mined(a['sh'])
            need(m is None or m <= h0, 'test 1')
            if a['name'] in b['waived']:
                continue
            need(m is None, 'test 3')
            ends = [a['lay']['D']] + [x for x in map(C.spent, a['nfs']) if x is not None]
            need(min(ends) <= at or a['nfs'] & b['nfs'], 'test 4')

    def hello(s, req, ins, C, older=0, D=112, waive=()):
        h0 = newest(C) - 8 * older
        k = len(req)
        lay = dict(layout(0, [(0, 0), (1, k)], 'open', [-1, 1], h0 + D, h0), bh0=C.b[h0][0])
        outs = [
            o
            for i, ad in enumerate(sorted(req))
            for o in (('own', (sum(n['v'] for n in ins) - 100 * k - 1) * (i == 0), 0, None), ('pay', 100, ad, None))
        ]
        b = dict(req=req, lay=lay, nfs={nf(s.A['nk'], s.A['pol'], n) for n in ins}, waived={a['name'] for a in waive})
        s.tests(b, C)
        plan = dict(ins=ins, outs=outs, cap=0, pub=0, quo=[0], waived=sorted(b['waived']))
        S, hl = hello(s.A, s.A['dk'], plan, lay, 1, rn.randbytes(32), (), C.tip)
        return dict(b, S=S, hello=hl, name=hl[0])

    def draft(s, b):  # the peer joins with a new hello, and funds its cell from the transparent pool
        cap = 2 * b['lay']['m'] * B
        plan = dict(ins=[], outs=[('own', cap, 0, None), ('own', 0, 0, None)], cap=cap, pub=1 - cap, quo=[0])
        SQ, hq = hello(s.Q, rn.randbytes(32), plan, b['lay'], 0, rn.randbytes(32))
        rho = [hq, b['hello']]
        Ss = [SQ, b['S']]
        Ds = [draft(x, rho) for x in Ss]
        return dict(b, Ss=Ss, rho=rho, Ds=Ds, sh=shof(Ds))

    def write(s, a, C):
        s.log.append(a)

    def check(s, a, C):
        try:
            if 'hello' not in s.rule:
                s.tests(a, C)
        except No:
            s.log = [x for x in s.log if x is not a]
            raise  # nothing was signed, so the entry goes

    def sign(s, a):
        a['apr'] = [press(x, a['rho'], a['Ds'], rn) for x in a['Ss']]
        return a

    def approve(s, b, C):
        a = s.draft(b)
        s.write(a, C)
        s.check(a, C)
        return s.sign(a)

    def release(s, a, C, older=0):
        h = newest(C) - 8 * older
        need(holds(C, a['lay']), 'block h0')
        ch = C.state()
        t = finish(
            [release(x, a['apr'][p], a['rho'], a['Ds'], {}, h, b'', ch, C.tip) for p, x in enumerate(a['Ss'])],
            a['Ds'],
            h,
        )
        return dict(t, root=C.root(h), sh=a['sh'], req=a['req'])


def twice(C):
    r = [t['req'] for b in C.b for t in b[1]]
    return any(x & y for i, x in enumerate(r) for y in r[:i])


def start(rule, k=3):  # a host, its notes, a chain of height 100 and three payees
    P = Host(rule)
    ch = chain(0)
    ns = [coin(rn, ch, P.A, 1000) for _ in range(k)]
    return P, ns, Chain([(b'', [], list(ch['tree']))]).to(100), [frozenset([addr(acct(rn), i)]) for i in range(3)]


# each scene returns whether two overlapping requests are mined on one chain
def stale_session(rule):  # two hellos before any approval
    P, n, C, r = start(rule)
    s = [P.hello(r[0], [n[0]], C, 1), P.hello(r[0], [n[1]], C)]
    return twice(C.add([P.release(P.approve(b, C), C) for b in s]))


def new_layout(rule):
    P, n, C, r = start(rule)
    return twice(C.add([P.release(P.approve(P.hello(r[0], [n[i]], C, D=112 + 8 * i), C), C) for i in (0, 1)]))


def added_payee(rule):
    P, n, C, r = start(rule)
    return twice(C.add([P.release(P.approve(P.hello(q, [n[i]], C), C), C) for i, q in enumerate((r[0], r[0] | r[1]))]))


# the first approval's input is spent between the two allowed anchors, and a fork undoes the spend
def spend_above_h0(rule):
    P, n, C, r = start(rule)
    a = P.approve(P.hello(r[0], [n[0]], C), C)
    o = P.approve(P.hello(r[1], [n[0]], C), C)
    E = C.to(105).add([P.release(o, C)]).to(122)
    b = P.approve(P.hello(r[0], [n[1]], E, 1), E)
    G = E.to(105).to(122)
    return twice(G.add([P.release(a, G), P.release(b, G)]))


# the tests before Approve run on a fork without block h0, on which the first approval's input is spent
def tested_on_a_fork(rule):
    P, n, C, r = start(rule)
    v = P.release(P.approve(P.hello(r[1], [n[0]], C), C), C)
    E = C.to(122)
    b = P.hello(r[0], [n[1]], E)
    a = P.approve(P.hello(r[0], [n[0]], E), E)
    b = P.approve(b, C.add([v]).to(122))
    return twice(E.add([P.release(a, E), P.release(b, E)]))


def tests_before_writes(rule):  # two calls at once
    P, n, C, r = start(rule)
    s = [P.draft(P.hello(r[0], [x], C)) for x in n[:2]]
    for step in ((P.check, P.write) if 'order' in rule else (P.write, P.check)):
        for a in s:
            step(a, C)
    return twice(C.add([P.release(P.sign(a), C) for a in s]))


def lost_log(rule):
    P, n, C, r = start(rule)
    a = P.approve(P.hello(r[0], [n[0]], C), C)
    P.log.clear()
    return twice(C.add([P.release(a, C), P.release(P.approve(P.hello(r[0], [n[1]], C), C), C)]))


def waived(rule):
    P, n, C, r = start(rule)
    a = P.approve(P.hello(r[0], [n[0]], C), C)
    return twice(C.add([P.release(a, C), P.release(P.approve(P.hello(r[0], [n[1]], C, waive=[a]), C), C)]))


def allowed(kind):  # retries that the rule lets through
    P, n, C, r = start(())
    P.approve(P.hello(r[0], [n[0]], C), C)
    if kind == 'sharing an input':
        ins = n[:2]
    elif kind == 'after the deadline':
        C = C.to(215)
        ins = [n[1]]
    else:
        C = C.add([P.release(P.approve(P.hello(r[1], [n[0]], C), C), C)]).to(122)
        ins = [n[1]]
    b = P.approve(P.hello(r[0], ins, C), C)
    return C.add([P.release(b, C)]).mined(b['sh']) is not None


for f, w in (
    (stale_session, 'hello'),
    (new_layout, 'layout'),
    (added_payee, 'equal'),
    (spend_above_h0, 'newest'),
    (tested_on_a_fork, 'anychain'),
    (tests_before_writes, 'order'),
    (lost_log, None),
    (waived, None),
):
    go = lambda rule: sum(not fails(lambda: f(rule)) for _ in range(20))
    print(
        f.__name__,
        'pays twice: full rule',
        go(()),
        '/20' + (f'; weakened ({w}) {go((w,))} /20' if w else ' (beyond the rule)'),
    )
for k in ('sharing an input', 'after the deadline', 'after another spend of the input'):
    print('retry', k, 'is mined:', allowed(k))


# random hellos, approvals, releases, blocks and forks; the host is shown any recent chain at any step
def walk(rule, steps=60):
    P, n, C, r = start(rule, 4)
    cs = [C]
    ss = []
    ap = []
    vs = []
    reqs = r[:2] + [r[0] | r[1]]
    most = 0
    for _ in range(steps):
        C = rn.choice(cs[-4:])
        x = rn.random()
        try:
            if x < 0.3:
                ss.append(
                    P.hello(
                        rn.choice(reqs), rn.sample(n, rn.randint(1, 2)), C, rn.randint(0, 1), rn.choice((64, 72, 112))
                    )
                )
            elif x < 0.55 and ss:
                ap.append(P.approve(rn.choice(ss[-4:]), C))
            elif x < 0.75 and ap:
                vs.append(P.release(rn.choice(ap), C, rn.randint(0, 1)))
            else:
                E = C.to(max(90, C.tip + rn.choice((0, 0, 0, 3, 8, 30, -12, -25)))).add(
                    rn.sample(vs, rn.randint(0, len(vs)))
                )
                cs.append(E)
                most = max(most, sum(len(b[1]) for b in E.b))
                if twice(E):
                    return True, most
        except No:
            pass
    return False, most


for rule in ((), ('hello',), ('layout',), ('equal',)):
    w = [walk(rule) for _ in range(200 if rule else 1000)]
    print(
        'walks',
        rule,
        'pay twice in',
        sum(x for x, _ in w),
        'of',
        len(w),
        '; with a mined payment',
        sum(m > 0 for _, m in w),
    )
