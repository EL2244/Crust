#!/usr/bin/env python3
"""How deep a tree aggregate may be, under the step premise of security/recursion-tree.md.
Run: python3 recursion-depth.py

It evaluates the bound of the descent,
    sqrt(Adv_J) <= sqrt(sum_(k<J) eps(g_k) + Adv_0(g_J)) + sum_(k<J) alpha(g_k),
with eps = eps_K + (sqrt(eps_F) + alpha)^2 and Adv_0 = (sqrt(eps_K) + alpha)^2. eps_K and eps_F are the bounds for an
ideal hash at round errors 2^-218 and 2^-251, and alpha is the term for advice. Depth J holds for U honest keys if
    U Adv_J <= max(2^-50, U 2^-67) / 2 + line / 8
at every size of the attacker up to the top of each line of key search on AES-128.
All variables hold base-2 logarithms, and all counts of gates are estimates. The first player, the prices of calls and the
honest counts are those of recursion-salt.py, which recursion-calls.py sets beside their counts for two layers.
The value filing lies above the counts of recursion-filing-tree.py, which also tests ext and add at the decoders' sizes.
recursion-depth-plain.py forms the cells of Tables T1 to T3 again, in plain doubles and on a finer grid."""
import numpy as np
from math import log2 as lg, e, pi

NONE = -1e4
CAP = 32
LINES = ((None, 143.0, 0.0), (40.0, 157.0, 40.0), (64.0, 157.0, 64.0), (96.0, 157.0, 73.0))   # cap on depth, cost, depth used
BASE = dict(
    kappa=218.0, fold=251.0, digest=448.0, chain=507.0, salt=443.0,
    rounds=911, positions=lg(41243424), pointers=160,  # counts of one transcript (rounds and pointers are plain numbers)
    blocks=13.0, starts=6.0,                           # calls in the longest chain; starting states per salt
    call=16.2, qcall=17.0, layer=lg(63),               # a call of the inner hash: gates, quantum gates, depth
    ocall=17.2,                                        # a classical call of the outer hash
    scall=17.2, sqcall=18.0, slayer=lg(126),           # a call of the salt hash
    run=lg(5), deep=lg(12),                            # the first player's gates and depth over the attacker's
    filing=20.3, fixed=109.3, ext=102.0, add=103.0,    # gates: one entry of a log, honest work, outer extractor, one step
    honest=85.0, drawn=54.0, text=10.0,                # honest calls of each hash, drawn salts, bits of text per gate
    slack=1.0, slack_q=None, slack_d=None,             # bits by which calls are granted under their price
    chi=0.0, chi_q=0.0, chi_d=None, chi_s=0.0,         # growth of gates, quantum gates, depth and calls for salts
    text_grows=True, advice='known', sketch=False, step=0.5, floor=(50.0, 67.0),
    short=False)                                       # supposes a bound on chaining values that grows with the longest chain


def ladd(*x):
    out = x[0]
    for v in x[1:]:
        out = np.logaddexp2(out, v)
    return out


def classical(kappa, qc, p):
    return ladd(qc - kappa, lg(p['pointers'] + 1) + 2 * qc - p['digest'] - 1, qc - p['digest'])


def quantum(kappa, q, d, qc, p):
    """The bound of Appendix B of proofs/aggregate.md for the inner proof. It holds for all a, b > 0."""
    e0, nb = -p['digest'] / 2, p['positions']
    lam2 = lg(p['pointers'] * 2.0**nb + 3) + 2 * e0
    nu1 = lg(2.0**nb + p['rounds'] + 1)
    both = ladd(q, qc)

    def amp(k):
        xi = ladd(2 * ladd(-k / 2 + 0 * q, (lg(p['rounds']) + both - p['chain']) / 2), lam2 + ladd(q - 1, qc))
        return ladd((1 + d + q + xi) / 2, q + ladd(lam2 / 2, lg(pi) + e0 + nb / 2))
    a1, a0, t = amp(kappa), amp(-NONE), e0 + nb / 2 + (qc + q) / 2
    lam = qc - kappa
    y2 = lg(p['pointers'] + 1) + ladd(1 + nu1, 2.0) + qc + ladd(q, qc - 1) + 2 * e0
    m = np.maximum.reduce([a1, a0, t, lam / 2, y2 / 2])
    A1, A0, T, L, Y = 2**(a1 - m), 2**(a0 - m), 2**(t - m), 2**(lam - 2 * m), 2**(y2 - 2 * m)

    def f(u, v):
        a, b = 2**u, 2**v
        ph = 1 + a + b
        return (ph + b) * A1 + a * A0 + ph * T + np.sqrt(ph * (1 + b) * L / a + ph * ph * Y / b)
    u, v = np.zeros_like(A1), np.full_like(A1, -6.0)
    best = f(u, v)
    for w in (16, 8, 4, 2, 1, 0.5, 0.25, 0.125, 0.0625):
        for _ in range(3):
            for du, dv in ((w, 0), (-w, 0), (0, w), (0, -w), (w, w), (-w, -w)):
                c = f(u + du, v + dv)
                k = c < best
                u, v, best = np.where(k, u + du, u), np.where(k, v + dv, v), np.where(k, c, best)
    return ladd(2 * (m + np.log2(best)), both - p['digest'])


_memo = {}
def sizes(p):
    """For each line and each step down: the gates, the counts of calls and both ideal bounds."""
    names = [k for k in BASE if k not in ('salt', 'scall', 'sqcall', 'slayer', 'chi_s', 'text_grows', 'advice', 'sketch', 'short', 'blocks', 'starts', 'text', 'drawn', 'floor')]
    key = tuple(p[k] for k in names)
    if key in _memo:
        return _memo[key]
    s = p['slack']
    sq = s if p['slack_q'] is None else p['slack_q']
    sd = s if p['slack_d'] is None else p['slack_d']
    cd = p['chi_q'] if p['chi_d'] is None else p['chi_d']
    out = []
    for cap, cost, used in LINES:
        top = cost - used
        z = np.append(np.arange(0.0, top, p['step']), top)
        g = ladd(p['run'] + z, p['fixed'], p['ext'], p['filing'] + ladd(z - p['ocall'], p['honest']), p['add'])
        rows = []
        for k in range(CAP + 2):
            qc = ladd(g - max(p['call'] - s, 0.0), p['honest'])
            if cap is None:
                q = d = np.full_like(z, NONE)
                ek, ef = classical(p['kappa'], qc, p), classical(p['fold'], qc, p)
            else:
                q = np.maximum(p['run'] + z + k * p['chi_q'] - max(p['qcall'] - sq, 0.0), 0.0)
                d = np.maximum(np.minimum(p['deep'] + cap, p['run'] + z) + k * cd - max(p['layer'] - sd, 0.0), 0.0)
                d = np.minimum(d, q)
                ek, ef = quantum(p['kappa'], q, d, qc, p), quantum(p['fold'], q, d, qc, p)
            rows.append((g, qc, q, d, ek, ef))
            g = ladd(g + p['chi'], p['add'])
        out.append((cap, cost, used, z, rows))
    if len(_memo) > 40:
        _memo.clear()
    _memo[key] = out
    return out


def game(J, line, kind, p):
    """The bound on the tree game at depth J, for one kind of salt."""
    cap, cost, used, z, rows = line
    sc = ladd(z - p['scall'], p['honest'])
    sq = np.full_like(z, NONE)
    if cap is not None:
        q = z - p['sqcall']
        sq = np.where(q >= 0, np.maximum(np.minimum(np.minimum(cap, z) - p['slayer'], q), 0.0) + q, NONE)
    errs, roots = np.full_like(z, NONE), np.full_like(z, NONE)
    for k, (g, qc, q, d, ek, ef) in enumerate(rows[:J + 1]):
        own = ladd(p['text'] + z, 30.0)                # the attacker's text and a short program
        m = p['text'] + g if p['text_grows'] and k > 0 else own
        n = k * p['chi_s']
        steer = p['drawn'] + n + 0 * z if kind == 'drawn' else 2 * ladd((sc + n) / 2, 1 + sq / 2 + n)
        search = 2 * ladd(qc / 2, 1 + (d + q) / 2)
        if p['sketch'] and cap is not None:            # quantum bounds that start from m Q old entries (leading terms)
            old = m + ladd(q, qc)
            chains = ladd((1 + d + q + lg(p['rounds']) + old - p['chain']) / 2, (1 + qc + old - p['chain']) / 2)
            if p['short']:
                chains = (m + p['blocks'] + search - p['chain']) / 2
            alpha = 0.5 + ladd((old + steer - p['salt']) / 2, chains)
            ek, ef = 1 + ek, 1 + ef
        elif p['advice'] == 'known' or cap is not None:   # the reach of known generic attacks
            alpha = ladd((m + steer - p['salt']) / 2, (m + p['blocks'] + search - p['chain']) / 2)
        else:                                          # the proved classical bounds, which add to probabilities
            alpha = np.full_like(z, NONE)
            extra = ladd(1 + m + (p['blocks'] if p['short'] else qc) + qc - p['chain'], m + steer - p['salt'])
            if p['advice'] == 'permutation':
                extra = ladd(extra, lg(2 * e) + m + steer + qc + p['starts'] - p['chain'])
            ek, ef = lg(2 * e) + ladd(ek, extra), lg(2 * e) + ladd(ef, extra)
        one = lambda x: 2 * ladd(x / 2, alpha)
        if k < J:
            errs, roots = ladd(errs, ek, one(ef)), ladd(roots, alpha)
        else:
            errs = ladd(errs, one(ek))
    return 2 * ladd(errs / 2, roots)


def room(J, U, kind, p):
    """The least gap in bits from U Adv_J up to its share, and where it is least."""
    floor, best = max(-p['floor'][0], U - p['floor'][1]) - 1, (1e9, '')
    for line in sizes(p):
        cap, cost, used, z, _ = line
        share = z + used - cost - 3
        adv = ladd(game(J, line, 'drawn', p), game(J, line, 'hashed', p)) if kind == 'both' else game(J, line, kind, p)
        gap = ladd(share, floor) - U - adv
        i = int(np.argmin(gap))
        if gap[i] < best[0]:
            best = (float(gap[i]), 'floor' if share[i] < floor else 'classical line' if cap is None else 'line at depth 2^%d' % cap)
    return best


def deepest(U, kind, p):
    J = -1
    while J < CAP and room(J + 1, U, kind, p)[0] >= 0:
        J += 1
    return J


def edge(ok, lo, hi, unit):
    """The greatest multiple of unit in [lo, hi] that passes a monotone test, or None."""
    if not ok(lo):
        return None
    a, b = round(lo / unit), round(hi / unit) + 1
    while b - a > 1:
        c = (a + b) // 2
        a, b = (c, b) if ok(c * unit) else (a, c)
    return a * unit


def P(**k):
    return dict(BASE, **k)


def paid(s, **k):
    """Each granted call is paid and filed."""
    b = BASE
    return P(slack=s, chi=lg(1 + 2**s * (1 + 2**(b['filing'] - b['call']))), chi_q=lg(1 + 2**s),
             chi_d=lg(1 + 2**min(s, b['layer'])), **k)


US = (10, 14, 20, 24, 28)
bad = 0


def control(text, ok):
    global bad
    bad += not ok
    print('control: %s: %s' % (text, 'pass' if ok else 'FAIL'), flush=True)


def depths(p, kind='both', us=US):
    return [deepest(u, kind, p) for u in us]


def show(name, p, kind='both'):
    print('  %-78s %s' % (name, ' '.join('%3s' % ('-' if d < 0 else d) for d in depths(p, kind))), flush=True)


if __name__ == '__main__':
    # The cell that the text checks by hand: 2^(5.22 J - 108.8) stays under 2^-51 up to J = 11.
    hand = max(J for J in range(CAP + 1) if 5.22 * J - 108.8 <= -51)
    control('the depth by hand at slack 1 and 2^14 keys returns (%d)' % hand, deepest(14, 'both', paid(1.0)) == hand)
    control('planted fault: with no growth of gates that test fails', deepest(14, 'both', dict(paid(1.0), chi=0.0)) != hand)
    control('a round error of 2^-150 fails at depth 0', deepest(14, 'drawn', paid(1.0, kappa=150.0)) < 0)
    control('a hashed salt of 256 bits fails at depth 0', deepest(14, 'hashed', paid(1.0, salt=256.0)) < 0)
    u = float(quantum(218.0, np.array([82.0]), np.array([33.0]), np.array([0.0]), BASE)[0]) - (1 + 33 + 82 - 218)
    control('with no classical call the quantum bound is 2 d Q kappa (gap %.2f)' % u, 0 <= u < 0.05)
    wide = P(salt=5e3, digest=5e3, chain=5e3, fold=5e3, add=NONE)
    u = float((game(32, sizes(wide)[0], 'drawn', wide) - game(0, sizes(wide)[0], 'drawn', wide))[-1])
    control('with no growth and no advice 33 games cost log2(33) bits (%.3f)' % u, abs(u - lg(33)) < 1e-6)
    trial, rnd = lg(52508), 218.40                     # the cheapest trial of recursion-trial.py; a slot round
    beats = lambda s: trial + rnd < BASE['call'] - s + BASE['kappa']
    print('a trial of 2^%.2f gates on a round of 2^-%.2f beats the granted error below a slack of %.2f bit; on a round of 2^-218, below %.2f'
          % (trial, rnd, BASE['call'] + BASE['kappa'] - trial - rnd, BASE['call'] - trial))
    control('that trial refutes slack 0 and does not refute slack 0.7', beats(0.0) and not beats(0.7))
    print('a round by 22 lookups of 100 bits in and 75 out, at a gate per bit, saves %.2f bit on 6,400 gates; at one step each a call takes 2^%.1f steps'
          % (lg(6400 / (22 * 175)), lg(12 * 22 + 16)))   # with the last pi and chi, as in recursion-trial.py

    g0 = 2**BASE['run'] + 2**(BASE['filing'] - BASE['ocall'])
    print('\nfirst size: %.1f times the attacker, plus 2^%.1f' % (g0, ladd(BASE['fixed'], BASE['ext'], BASE['filing'] + BASE['honest'], BASE['add'])))

    print('\nTable T1. Paid reading, salt of 443 bits, both kinds of salt. Depth at keys 2^%s; room at depth 7; what binds next' % list(US))
    for s in (0.7, 1.0, 2.0, 2.5, 3.0, 4.0):
        p = paid(s)
        d = depths(p)
        print('  slack %.1f, chi %6.1f = 2^%.2f, chi_q %5.2f: %s; room %s; binds %s' % (
            s, 2**p['chi'], p['chi'], 2**p['chi_q'], ' '.join('%2d' % x for x in d),
            ' '.join('%5.1f' % room(7, u, 'both', p)[0] for u in US),
            ', '.join(room(x + 1, u, 'both', p)[1] for x, u in zip(d, US))), flush=True)
    print('  greatest slack at depth 7:', [round(edge(lambda s: room(7, u, 'both', paid(s))[0] >= 0, 0.0, 6.0, 0.1), 1) for u in US])
    print('  drawn salts alone, slack 0.7 and 1:', depths(paid(0.7), 'drawn'), depths(paid(1.0), 'drawn'))

    one, gate = paid(1.0), 17.0
    print('\nTable T2. Other readings, salt of 443 bits, both kinds of salt')
    show('no growth, slack 1', P())
    show('no growth, a call for each gate', P(slack=gate))
    show('calls paid, filing free (chi = chi_q = 5), slack 2', P(slack=2.0, chi=lg(5), chi_q=lg(5)))
    for x in (0.0, 1.0):
        show('calls free, filing paid, slack %d' % x, P(slack=x, chi=lg(1 + 2**(x + 4.1))))
        show('calls and filing paid, slack %d' % x, paid(x))
    show('all counts double, slack 1', P(chi=1.0, chi_q=1.0, chi_s=1.0))
    show('all counts double, a call for each gate', P(slack=gate, chi=1.0, chi_q=1.0, chi_s=1.0))
    show('growth as paid at slack 1, errors at slack 9', dict(one, slack=9.0))
    show('growth as paid at slack 1, a call for each gate', dict(one, slack=gate))
    show('all counts grow by 37, slack 1', P(chi=one['chi'], chi_q=one['chi'], chi_s=one['chi']))
    show('a call costs one gate, and an entry 2^9 gates', P(slack=gate, chi=lg(2 + 2**9), chi_q=1.0))
    show('a call costs one gate, and an entry 2^20.3 gates', P(slack=gate, chi=lg(2 + 2**20.3), chi_q=1.0))
    for x in (23.0, 26.0):
        show('calls and filing paid, slack 1, an entry 2^%d gates' % x, dict(one, filing=x, chi=lg(1 + 2 * (1 + 2**(x - BASE['call'])))))
    show('calls and filing paid, slack 1, the floor at max(2^-57, U 2^-80)', dict(one, floor=(57.0, 80.0)))
    show('calls and filing paid, slack 1, the floor at max(2^-67, U 2^-94)', dict(one, floor=(67.0, 94.0)))
    show('calls and filing paid, slack 1, answers uncomputed (chi_q = 5)', dict(one, chi_q=lg(5), chi_d=lg(5)))

    print('\nTable T3. Advice, in the paid reading at slack 1')
    for grows in (True, False):
        t = 'text grows' if grows else 'text stays'
        show('%s; known attacks; 443 bits' % t, paid(1.0, text_grows=grows))
        show('%s; known attacks; 443 bits, a call of the salt hash for one gate' % t, paid(1.0, text_grows=grows, scall=0.0, sqcall=0.0, slayer=0.0))
        show('%s; known attacks; 320 bits, drawn' % t, paid(1.0, text_grows=grows, salt=320.0), 'drawn')
        show('%s; known attacks; 320 bits, hashed' % t, paid(1.0, text_grows=grows, salt=320.0), 'hashed')
        show('%s; proved for a function; 443 bits' % t, paid(1.0, text_grows=grows, advice='function'))
        show('%s; proved for a permutation; 443 bits' % t, paid(1.0, text_grows=grows, advice='permutation'))
        show('%s; proved for a permutation; 443 bits; slack 0.7' % t, paid(0.7, text_grows=grows, advice='permutation'))
        for name, q in (('slack 1', one), ('slack 0.7', paid(0.7)), ('a call for each gate', dict(one, slack=gate)),
                        ('counts double, a call for each gate', P(slack=gate, chi=1.0, chi_q=1.0, chi_s=1.0))):
            show('%s; with the sketched quantum terms; %s' % (t, name), dict(q, text_grows=grows, advice='permutation', sketch=True))
        show('%s; with the sketched quantum terms; slack 1; 379 bits' % t, dict(one, text_grows=grows, advice='permutation', sketch=True, salt=379.0))
        show('%s; with the sketched quantum terms; a call of either hash for each gate' % t,
             dict(one, slack=gate, text_grows=grows, advice='permutation', sketch=True, scall=0.0, sqcall=0.0, slayer=0.0))
        for adv in ('function', 'permutation'):
            show('%s; proved for a %s; 443 bits; a call for each gate' % (t, adv), dict(one, slack=gate, text_grows=grows, advice=adv))
            show('%s; proved for a %s; counts double, a call for each gate' % (t, adv),
                 P(slack=gate, chi=1.0, chi_q=1.0, chi_s=1.0, advice=adv, text_grows=grows))
            show('%s; the same, and a call of the salt hash for one gate' % t,
                 P(slack=gate, chi=1.0, chi_q=1.0, chi_s=1.0, advice=adv, text_grows=grows, scall=0.0, sqcall=0.0, slayer=0.0))
        show('%s; the same, with 2^17 starting states per salt' % t,
             P(slack=gate, chi=1.0, chi_q=1.0, chi_s=1.0, advice='permutation', text_grows=grows, scall=0.0, sqcall=0.0, slayer=0.0, starts=17.0))
        least = lambda u, **k: 600 - edge(lambda x: room(7, u, 'hashed', paid(1.0, text_grows=grows, salt=600.0 - x, **k))[0] >= 0, 0, 400, 1)
        print('  %s: least hashed salt at depth 7 %s; with a call of the salt hash for one gate %s' % (
            t, [least(u) for u in US], [least(u, scall=0.0, sqcall=0.0, slayer=0.0) for u in US]), flush=True)

    print('\nIf the terms on chaining values grew with chains of 2^13 calls, as the known attacks do, and all other terms stayed; slack 1, 443 bits')
    for grows in (True, False):
        for name, k in (('function', dict(advice='function')), ('permutation', dict(advice='permutation')),
                        ('permutation and sketched quantum terms', dict(advice='permutation', sketch=True))):
            for kind in ('drawn', 'hashed', 'both'):
                show('short chains; text %s; %s; %s' % ('grows' if grows else 'stays', name, 'both kinds' if kind == 'both' else kind),
                     dict(one, text_grows=grows, short=True, **k), kind)
    far = dict(one, advice='permutation', short=True)
    control('the starting states hold hashed salts there: with none the depth rises',
            deepest(14, 'hashed', dict(far, starts=NONE)) > deepest(14, 'hashed', far))
    control('the quantum term on salts does too: with no starting states, only a longer salt lifts the depth',
            deepest(14, 'hashed', dict(far, sketch=True, starts=NONE, salt=600.0)) > deepest(14, 'hashed', dict(far, sketch=True, starts=NONE))
            == deepest(14, 'hashed', dict(far, sketch=True)))

    print('\nGreatest log2 chi at depth 7 and 32, slack 1, 443 bits')
    f = lambda x: '-' if x is None else '%.1f' % x
    for J in (7, 32):
        print('  depth %2d, gates alone (chi_q = 3 at depth 7, 1 at depth 32): %s; all counts: %s' % (J,
              [f(edge(lambda c: room(J, u, 'both', P(chi=c, chi_q=lg(3) if J == 7 else 0.0))[0] >= 0, 0.0, 12.0, 0.1)) for u in US],
              [f(edge(lambda c: room(J, u, 'both', P(chi=c, chi_q=c, chi_s=c))[0] >= 0, 0.0, 12.0, 0.1)) for u in US]), flush=True)
    for grows in (True, False):
        print('  depth 7, gates alone, proved for a permutation, text %s: %s' % ('grows' if grows else 'stays',
              [f(edge(lambda c: room(7, u, 'both', P(chi=c, chi_q=lg(3), advice='permutation', text_grows=grows))[0] >= 0, 0.0, 12.0, 0.1)) for u in US]), flush=True)
        print('  the same with the errors of the inner premise (a call for each gate, sketched quantum terms): %s' % (
              [f(edge(lambda c: room(7, u, 'both', P(slack=gate, chi=c, chi_q=lg(3), advice='permutation', sketch=True, text_grows=grows))[0] >= 0, 0.0, 12.0, 0.1)) for u in US]), flush=True)
        print('  the same, and a call of the salt hash for one gate: %s' % (
              [f(edge(lambda c: room(7, u, 'both', P(slack=gate, chi=c, chi_q=lg(3), advice='permutation', sketch=True, text_grows=grows, scall=0.0, sqcall=0.0, slayer=0.0))[0] >= 0, 0.0, 12.0, 0.1)) for u in US]), flush=True)
    print('room at depth 7, slack 0.7, proved and sketched terms, text stays:',
          ' '.join('%.1f' % room(7, u, 'both', paid(0.7, text_grows=False, advice='permutation', sketch=True))[0] for u in US))

    rate = 1 / 6048
    games = lg(1 / (rate * (1 - rate)**6047))
    print('\nplanting at a random set of addresses: 2^%.1f games, %.2f bits to the forgers; depth at 2^28 keys, paid, slack 1: %d' % (
        games, games + lg(rate), max(J for J in range(CAP + 1) if room(J, 28, 'both', one)[0] + 28 - games >= 0)))

    # The steps and parameters of specs/moraine-tree.md: Keccak layers, ring switch, rows, batching, opening.
    lf, front, rows = 8, 15, 19
    rounds = 1 + 12 + (4 + lf) + 1 + 5 * (9 + front + 1) + (6 + lf) + 1 + (rows + 2) + 1 + (6 + 2) + (5 + 1) + 9
    places, cap = 2 * (2**(14 + 7) + 2**(9 + 10)), 2**(5 + 2)
    print('\nmiddle proof: at most %d rounds, 2^%.1f tree positions, %d digests in a cap' % (rounds, lg(places), cap))
    within = lambda r, n, c: r <= BASE['rounds'] and lg(n) <= BASE['positions'] and c <= BASE['pointers']
    control('these lie within the counts of the quantum bound, and a cap twice as wide does not', within(rounds, places, cap) and not within(rounds, places, 2 * cap))
    inner, proof, digest, sig = 756801, 8 * 23635, 8 * 2928, 3309
    middle = lambda n, t: 2 + t * (n // 8 + 8 * (2 + 3960)) + 8 * 184 + proof
    size = inner
    for _ in range(7):
        size = size * digest / sig + proof
    print('bytes: inner %d, middle %d (two digests, 16,384 keys: %d), its proof %d; rate of the digest 1/%.1f' % (inner, middle(1024, 1), middle(16384, 2), proof, digest / sig))
    print('a digest of the child at each level, depth 7: %.1f MB at rate 1, %.0f GB at our rate' % ((inner + 7 * proof) / 1e6, size / 1e9))
    print('\n' + ('all controls pass' if not bad else '%d controls FAIL' % bad))
    raise SystemExit(1 if bad else 0)
