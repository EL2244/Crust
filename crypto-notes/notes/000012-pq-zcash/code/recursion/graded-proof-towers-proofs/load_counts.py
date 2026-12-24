# Section 6: counts of the hash calls and gates that it takes to make, test and decode each proof, from the sizes of the
# protocols.
# Prints log2 of each count beside the load that the nested bound charges (../graded-proof-towers/ladder.py), for the
# graded tower, and the same counts at the short tower's sizes.
import os, sys
from math import ceil, log2

sys.dont_write_bytecode = True
import levels as LV
from gates import *

sys.path.insert(0, os.path.join(LV.HERE, '../graded-proof-towers'))

# Assumption (program sizes): caps on the circuit files.
# views, multiples and products in the programs that verify V and S: graded, short
TERMS = {True: (360000, 290000), False: (300000, 250000)}
SLOT_FACTORS = 20000  # factors that the five stages of a batch or seal open
GLUE_TERMS = 2**19  # terms of the glue in one wallet circuit
# terms in the forms of a top's program, and those with a coefficient other than 1
TOP_TERMS, TOP_COEFS = 2**23, 2**19
# pairs (form, kind), (word, view) and (place in a call, view); the atoms read at most 2^26 bits
TOP_FORMS, TOP_ATOMS, TOP_VIEWS = 2**20, 2**20, 2**11
K_TERMS = 2**8  # bits in a form over GF(2^64) of the history proof
G0 = dict(B=2**15.85, K=2**17.22)
LOOKUP = 2**14.5  # one look-up of a walk after the last reading (Lemma 5 of the short tower)
PAYMENTS, BATCHES, PROOFS, ANCHORS = 13443, 96, 27, 2**13


def ground(L, inner, e=1):
    """Mean calls of the nonce searches: the inner rounds, then samples, folds and points of each level. At e = 1/2, Grover iterations."""
    return inner + sum((x['R'] + (x['samples'] > 0)) * 2 ** (e * x['gf']) + 2 ** (e * x['gq']) for x in L)


def top_inner(g, e=1):
    return (209 + 22 * g + 82) * 2 ** (5 * e) + (24 + g) * 2 ** (6 * e) + 2 ** ((15 + g) * e) + 2 ** (12 * e)


def trees(L, first, word=88):
    return tree_calls(L[0]['n'], first) + sum(tree_calls(x['n'], ceil(16 * 2 ** x['R'] / word)) for x in L[1:])


def opened(L, first, word=88):
    """Calls to check the opened columns and their paths; paths share the nodes above depth log2 t."""
    return sum(
        x['t'] * ((first if i == 0 else ceil(16 * 2 ** x['R'] / word)) + lg_up(x['n']) - int(log2(x['t'])) + 2)
        for i, x in enumerate(L)
    )


def list_calls(payments):
    return 2 * ceil(64 * payments / 96) + 2 * ceil((32 * ANCHORS + 2 * payments) / 96)


def levels_above(P, L):
    return sum(
        later_level(P, x['R'], x['n'], x['k'], L[i]['t'], x['samples'] + x.get('seeds', 0)) for i, x in enumerate(L[1:])
    )


def slot_arithmetic(P, terms):
    return (2 * terms + 9 * SLOT_FACTORS) * (P.F + 256)


def decode(P, L, first, salted=0, word=88):
    g = decode_level(P, L[0]['n'], L[0]['k'], L[0]['A'], L[0]['e'], 32 + (L[0]['R'] == 8), 7, first=True, salted=salted)
    g += L[0]['n'] * (L[0]['R'] == 8) * 2 * P.F
    g += sum(
        decode_level(P, x['n'], x['k'], x['A'], x['e'], 2 ** x['R'], x['R'])
        + x.get('seeds', 0) * 2 ** x['R'] * x['n'] * P.F
        for x in L[1:]
    )
    return g + trees(L, first, word) * LOOKUP


def top(P, g, graded):
    L, calls = LV.tops(graded)[g], (16 if graded else 14) * 2 ** (10 + g)
    n, k, N = L[0]['n'], L[0]['k'], 2 ** (11 + g)
    make_calls = trees(L, 7) + ground(L, top_inner(g)) + list_calls(768 << g) + 2**11
    # table, pads, salts
    gates = encode(P, 128, 32, 32, n, k) + encode(P, 1, 128, 32, n, k) + n * 165 * P.F
    # masks and wires, by background code
    gates += (n * 80 + 128 * k * 4) / 64 * G0['B'] + calls * G0['B']
    gates += 28 * 128 * k * P.butterfly(128, 32)  # samples
    # four layers, and their pull-backs
    gates += 4 * eq_on_bits(P, calls * 2**12) + 4 * calls * 4096 * 128
    # product trees and the lookup
    gates += (6 * N * 17 + 8 * ANCHORS) * P.F
    # forms, and the cubic rounds
    gates += 2**g * ((TOP_TERMS + 2**26) * 128 + (TOP_COEFS + 15 * 2**20) * P.F)
    # pull back to the entries; 15 sum rounds
    gates += 2**g * 2**26 * 128 + (TOP_TERMS + 5 * 2**26) * P.F
    gates += end_batching(P, 128 * 32 * k, 6, k) + levels_above(P, L)
    test_calls = opened(L, 7) + 2**11
    test = (3 * 2**20 + TOP_FORMS + TOP_COEFS + TOP_ATOMS + 128 * TOP_VIEWS + 2**18 + N + 2 * ANCHORS) * (
        P.Fx + 128
    ) + TOP_TERMS * 128
    test += sum(x['t'] * (2 ** x['R'] + 165 + 64) for x in L) * (P.Fx + 128)
    return dict(calls=make_calls, gates=gates, test_calls=test_calls, test=test, decode=decode(P, L, 7, salted=33))


def batch(P, graded):
    L, live, X = LV.batch(graded), 1024 * 64 * (23 if graded else 21), 4 * graded
    inner = 2**X * (24 * (2**12 + 2**7 + 2**13 + 2**9) + 432 * 2**6 + 138 * 2**5 + 2**10)
    k = L[0]['k']
    gates = encode(P, 128, 32, 32, L[0]['n'], k) + live * G0['K'] + 1024 * slot_arithmetic(P, sum(TERMS[graded]))
    gates += live * 3648 * 128 + keccak_packed(P, live) + end_batching(P, 128 * 32 * k, 2, k) + levels_above(P, L)
    steps = (24 * (255 + 7 + 381 + 54 + 25) + 2**10) / 4 + 704 + 1024 + sum(x['t'] for x in L) / 4 + 7 * 3 * 16
    test = (2 * sum(TERMS[graded]) + 24 * 8 * 1600 + 2**16 + sum(x['t'] * (2 ** x['R'] + 64) for x in L)) * (P.Fx + 128)
    return dict(
        calls=trees(L, 8, 64) + ground(L, inner) + steps,
        gates=gates,
        test_calls=opened(L, 8, 64) + steps,
        test=test,
        decode=decode(P, L, 8, word=64),
        columns=sum(x['n'] for x in L),
    )


def seal(P, slots):
    L, live = LV.seals()[slots], slots * 64 * 23
    # the lookup of an anchor adds to the program
    n, k, terms = L[0]['n'], L[0]['k'], sum(TERMS[True]) + 2 * ANCHORS + 2**10
    # the masks, and the digest of the witness
    masks = (128 * 4 * 4096 + 16 * k) / 64 + slots * 28734 * 8 / 88
    commit = encode(P, 128, 32, 32, n, k) + encode(P, 1, 128, 32, n, k) + 28 * 128 * k * P.butterfly(128, 32)
    gates = commit + live * G0['K'] + slots * slot_arithmetic(P, terms) + live * 3200 * 128 + keccak_plain(P, live, 24)
    gates += end_batching(P, 128 * 32 * k, 2, k) + levels_above(P, L)
    test = (4 * terms + 24 * 8 * 1600 + 2**17 + 9 * slots + sum(x['t'] * (2 ** x['R'] + 64) for x in L)) * (P.Fx + 128)
    return dict(
        calls=trees(L, 6) + ground(L, 1015 * 2**5) + masks + list_calls(slots) + 2**11,
        gates=gates,
        test_calls=opened(L, 6) + 2**11,
        test=test,
        decode=decode(P, L, 6),
        simulate=64 * k * P.F + 2 * terms * P.F + levels_above(P, L),
    )


def wallet(P, shape, graded):
    w, k, n, t, A, r, blocks, words, gq, verify = shape
    X, B = 4 * graded, 2 * (k - 32)
    grind = 2**X * (2 * 2**5 + 30 * 2**6 + 15 * 2**7 + 27 * 2**8 + 2**13) + 2**gq
    calls = tree_calls(n, blocks, 4) + grind + (n * 640 + w * 32 * 16 + 24 * k * 16) / 1024 + verify
    fb, kb = P.butterfly(128, 16), P.butterfly(64, 16)
    gates = encode(P, w + 4, 16, 16, n, k) + n * words * 5 * P.F + B * G0['B']
    gates += 4 * eq_on_bits(P, B * 4096) + 4 * B * 5120 * 128 + (B * 44 * 6 + 2 * GLUE_TERMS) * P.F
    gates += w * k * fb + 2 * w * 2048 * 5 * kb + w * (r + 1 + 128) * P.F + 2**17 * P.F
    # one pass over the program; ops and hints
    test = TERMS[graded][LV.WALLET[graded].index(shape)] * (P.Fx + 256) + 2**24
    dec = decode_level(P, n, k, A, r, words, 0, points=16)
    # unsalt; evaluate the multipliers
    dec += n * (words * 5 * P.F + w * (lg_up(r + 1) / 2 + 1) * kb) + tree_calls(n, blocks, 4) * LOOKUP
    return dict(calls=calls, gates=gates, test_calls=verify, test=test, decode=dec)


def history(P, graded):
    lines, L, grind = LV.HISTORY[graded]
    fixed = sum(tree_calls(t << d, b, 8) for _, _, t, d, b, _, _ in L)
    gates = eq_on_bits(P, lines * 2**13, 192) + lines * 128 * (18 * K_TERMS * 64 + 24 * P.E)
    gates += keccak_plain(P, 15 * lines, 12, 192) + lines * (15 * G0['K'] / 2 + 4 * G0['B'] + 416 * 64 * 192)
    gates += encode(P, 64, 64, 32, L[0][2] << L[0][3], L[0][1]) + end_batching(P, 128 * 32 * L[0][1], 1, L[0][1], 192)
    gates += sum(
        later_level(P, 4, t << d, k, L[i][2], 1, 192, rows) for i, (rows, k, t, d, _, _, _) in enumerate(L[1:])
    )
    dec = sum(
        decode_level(P, t << d, k, a, 0, rows if i else 22, 4 if i else 7, w=192, first=not i)
        for i, (rows, k, t, d, _, a, _) in enumerate(L)
    )
    return dict(calls=fixed + grind + 2797, gates=gates, decode=dec + fixed * LOOKUP)


def worst_block(cost, least):
    """The largest sum of costs over at most 27 proofs whose formats' least lists fit in one block."""
    best = {0: 0}
    for _ in range(PROOFS):
        new = dict(best)
        for used, c in best.items():
            for x, y in zip(cost, least):
                if used + y <= PAYMENTS and new.get(used + y, -1) < c + x:
                    new[used + y] = c + x
        top_c, best = -1, {}
        for u in sorted(new):
            if new[u] > top_c:
                best[u] = top_c = new[u]
    return max(best.values())


def counts(P, graded):
    T, B, H = [top(P, g, graded) for g in range(7)], batch(P, graded), history(P, graded)
    S = {n: seal(P, n) for n in LV.seals()}
    W = [wallet(P, x, graded) for x in LV.WALLET[graded]]
    lt, ls = [1] + [r + 1 for r in [512] + [768 << j for j in range(1, 6)]], [1] + [n + 1 for n in list(S)[:-1]]
    block = lambda key: (worst_block([x[key] for x in T], lt), worst_block([x[key] for x in S.values()], ls))
    anchors, digest = list_calls(0), 2**21 / 64 * G0['B']
    one = T[:6] + list(S.values())
    return (
        {
            'top500': (T[0]['calls'], T[0]['gates']),
            'top6000': (T[3]['calls'], T[3]['gates']),
            # per payment, in closes of 500 or 6,000
            'batch': (B['calls'] / 500, B['gates'] / 500),
            'seal': (
                max(S[512]['calls'] / 500, S[6144]['calls'] / 6000),
                max(S[512]['gates'] / 500, S[6144]['gates'] / 6000),
            ),
            'redo': (10 * 2 ** (7 + 4 * graded + 8), None),
            'tickets': (2**18 * 17 + 9 * 2**19 + 3 * 2**19, None),
            'wallet': (max(x['calls'] for x in W), max(x['gates'] for x in W)),
            'history': (4 * H['calls'], H['gates']),
            'test_top': (
                max(x['test_calls'] for x in one) + list_calls(PAYMENTS),
                max(x['test'] for x in one) + digest,
            ),
            'test_header': (
                max(block('test_calls')) + PROOFS * (anchors + 4) + list_calls(PAYMENTS) - anchors,
                max(block('test')) + digest,
            ),
            'test_batch': (B['test_calls'], B['test']),
            'test_payment': (sum(x['test_calls'] for x in W), sum(x['test'] for x in W)),
            'dec_batch': (None, B['decode']),
            'dec_tops': (None, block('decode')[0]),
            'dec_seals': (None, block('decode')[1]),
            'dec_one': (None, max(x['decode'] for x in one)),
            'dec_wallet': (None, max(x['decode'] for x in W)),
            'dec_history': (None, H['decode']),
        },
        T,
        B,
        S,
        W,
        H,
    )


if __name__ == '__main__':
    from loads import CHARGE, NAMES

    P = Prices()
    f = lambda x: '' if x is None else '%.2f' % (ceil(100 * log2(x)) / 100)
    print(
        'gates of a product: GF(2^128) %d (polynomial basis %d), by GF(2^32) %d, by GF(2^16) %d; GF(2^32) %d; GF(2^192) %d'
        % (P.F, P.Fx, P.product(128, 32), P.product(128, 16), P.product(32, 32), P.E)
    )
    C, T, B, S, W, H = counts(P, True)
    print('graded tower, log2: calls counted, charged | gates counted, charged')
    for key, name in NAMES.items():
        over = [x is not None and abs(ceil(10 * (log2(x) + 0.3)) / 10 - y) > 1e-9 for x, y in zip(C[key], CHARGE[key])]
        print(
            '  %-52s %6s %6s | %6s %6s%s'
            % (
                name,
                f(C[key][0]),
                CHARGE[key][0] or '',
                f(C[key][1]),
                CHARGE[key][1] or '',
                '  not the count plus 0.3, rounded up' * any(over),
            )
        )
    print(
        'Grover iterations for all the searches of a top, log2:',
        *(f(ground(LV.tops(True)[g], top_inner(g, 0.5), 0.5)) for g in range(7)),
    )
    print('columns of a batch: 2^%s' % f(B['columns']))
    print('a whole batch: calls %s, gates %s' % (f(B['calls']), f(B['gates'])))
    for graded in (True, False):
        C, T, B, S, W, H = counts(P, graded)
        print('graded' if graded else 'short', 'tower, log2 of calls and gates to make; to test; gates to decode')
        rows = [('top %d' % g, x) for g, x in enumerate(T)] + [('batch', B), ('V', W[0]), ('S', W[1]), ('history', H)]
        if graded:
            rows += [('seal %d' % n, S[n]) for n in (16, 128, 512, 1024, 6144, 8192)]
        for name, x in rows:
            print(
                '  %-10s %s %s; %s %s; %s'
                % (name, *(f(x.get(y)) for y in ('calls', 'gates', 'test_calls', 'test', 'decode')))
            )
    print(
        'simulating a seal, gates a slot:',
        *('%d slots %s' % (n, f(S[n]['simulate'] / n)) for n in (512, 1024, 6144, 8192)),
    )
