#!/usr/bin/env python3
"""Sizes, bits and estimated times of merging with a lattice digest.

Part 1 prices ranked merging (lattice-digest-link.md), and part 2 fixed-size merging (local-merge-verifier.md).
Sizes and bits are computed. A time is a sum of operation counts times the rates in kernels/kernels_times.out,
and the time of the base proof at the same shape in base/base_times.out.
With the argument "shapes", print only the shapes that base/ is to time.
"""

import json
import os
import sys
from math import ceil, log2, sqrt

sys.dont_write_bytecode = True
here = os.path.dirname(os.path.abspath(__file__))
sys.path += [os.path.join(here, '..', d) for d in ('capped-fixed-size-merging', 'nameless-fixed-size-merging')]
import params
import rules
from link import Link
from shapes import BLOCK_WORDS, POOL, search, up

given = json.load(open(os.path.join(here, 'inputs.json')))
lines = lambda name: [x.split() for x in open(os.path.join(here, name)) if not x.startswith('#')]
rate = {x[0]: float(x[1]) * 1e-9 for x in lines('kernels/kernels_times.out')}
base = {x[0]: (float(x[4]), float(x[7])) for x in lines('base/base_times.out')}
shapes_used, only_shapes = [POOL.code()], len(sys.argv) > 1
say = (lambda *x: None) if only_shapes else print
FIXED = 128  # blocks of the zone and of the additive masks
ENTRIES = given['glue entries per block']


def base_times(shape):
    if shape.code() not in shapes_used:
        shapes_used.append(shape.code())
    return base.get(shape.code(), (0, 0)) if only_shapes else base[shape.code()]


def wallet_blocks(kind):
    """A parent verifies the proof and hashes the rest of the object."""
    w = given['wallet objects'][kind]
    return w['calls to verify the proof'] + up(w['bytes'] - w['bytes of proof'], 64) + given['calls for a lift']


def bits_of(link, target, grind=0):
    size, rounds = link.shape.rounds(target)
    rounds.update(link.rounds(size, grind))
    assert min(rounds.values()) >= target
    say('  list %d; bits: %s' % (size, ', '.join('%s %.1f' % x for x in rounds.items())))


def link_time(L, cells_rate, stored, below):
    """The parts that both schemes share: sum rounds on U, X4, X5, and passes over M_F.
    (The sample circuit of base/ has little glue, so two passes over a full circuit are added.)
    stored is the number of entries of one circuit in M_F, and below the number of circuits under this one."""
    bits = 16 * L.cells - L.idle_bits + L.tree_leaves()
    return {
        'X3 on the cells': L.cells * (cells_rate + rate['column_sums'] * up(L.limbs, 8)),
        'X4': bits * rate['forest'],
        'X5': bits * 4 * rate['bit_pass'] + 2 * L.shape.blocks * 256 * rate['sum_F'],
        'glue and fold over F': (2 * ENTRIES * L.shape.blocks + (L.slots + 1) * below * stored) * rate['sparse_F'],
    }


# ---- Part 1: ranks

f, KAPPA, COLUMN, GROUP, BLINDERS, DG = 256, 8, 60, 3, 100, 336


def digest(slot_bytes, slots, claims):
    """Bytes of D, cells of Op, key coefficients and products of key by column, for slots of this size."""
    elements = 15 * up(slot_bytes, 15 * 2 * f)
    T, rows, maps = up(elements, COLUMN), elements * 16 // 15, up(claims, f)
    groups = up(T, GROUP)
    D = 2 * f * (rows + maps + 2 * KAPPA * groups)
    own = f * (T * (BLINDERS + 4 * KAPPA) + 4 * (rows + maps) + 4 * KAPPA * groups + maps)
    first, second = (KAPPA + 64) * (slots * COLUMN + BLINDERS) * f, (KAPPA + 64 * GROUP + maps) * (
        2 * KAPPA * GROUP + maps
    ) * f
    return dict(
        D=D, T=T, own=own, slots=slots * elements * f, keys=first + second, products=T * first + groups * second
    )


def ranks(depth, a=14, K=4):
    proof, blocks = 150000, 20000
    for _ in range(20):
        shape, rows, child = search(blocks, 132, True), [], None
        largest = given['wallet objects']['value']['bytes']
        for r in range(1, depth + 1):
            claims = 4 * 4 ** (r - 1)
            d = digest(largest + given['bytes of a lift'], K, claims)
            wires = K * child.wires() * 8 if child else 0
            cells = d['slots'] + d['own'] + wires + 4 * 448 * (K + 1)
            L = Link(shape, up(cells, 32 * f) * 32 * f + d['T'] * 16 * f, a, K, 36, 0, DG, r == 1)
            kids = K * (rows[-1]['as child']) if child else 2 * (wallet_blocks('value') + wallet_blocks('spend'))
            need = FIXED + kids + up(d['own'] // 4 + L.mask_words(), BLOCK_WORDS) + claims * given['calls per claim']
            rows.append(
                dict(
                    d,
                    link=L,
                    need=need,
                    claims=claims,
                    object=proof + d['D'] + 32 * (claims + 1),
                    **{'as child': L.child_blocks(d['D'] // 8) + up(32 * claims, 64) + given['calls for a lift']},
                )
            )
            child, largest = L, rows[-1]['object']
        top = max(rows, key=lambda x: x['link'].words())['link']
        new = 8 * (shape.words() + top.words() + DG), max(x['need'] for x in rows)
        if new[0] == proof and new[1] <= shape.blocks < new[1] + 1100:
            return shape, proof, rows
        proof, blocks = new
    raise RuntimeError


def report_ranks(depth):
    shape, proof, rows = ranks(depth)
    prove, verify = base_times(shape)
    top = rows[-1]['link']
    say('Depth %d. Shape: %s' % (depth, shape))
    say(
        '  proof %.1f kB, of which the base proof %.1f, the link %.1f and h %.1f; calls %d + %d; n = %d, %d columns, m_F = %d'
        % (
            proof / 1e3,
            shape.words() / 125,
            top.words() / 125,
            DG / 125,
            shape.calls(),
            top.calls(),
            top.n,
            top.columns,
            top.m_F,
        )
    )
    say(
        '  %d wires, %d helper words, %d additive masks of %d'
        % (top.wires(), top.helper_words(), top.additive_masks(), 64 * BLOCK_WORDS // 3)
    )
    bits_of(top, 132)
    say('  rank  payments  object kB  blocks used  as a child  cells  prove s  check children s  Check ms  keys MB')
    keys, total, last_check = 0, 0, given['seconds to check a wallet object']
    for r, x in enumerate(rows, 1):
        L, below = x['link'], keys
        dg = 7 * x['D'] // 2  # coefficients of A_d that this rank's D needs
        stored = ENTRIES * shape.blocks / L.slots + L.cells / 4
        keys += x['keys']
        t = link_time(L, rate['sum_E'], stored, r - 1)
        t['base proof'] = prove
        t['Com and Dg'] = (x['products'] + dg * 5) / 4 * rate['pointwise_256'] + (L.cells + x['keys'] + dg) / 4 * rate[
            'transform_256'
        ]
        t['keys'] = (
            (below + dg * (r > 1)) * rate['keys_E_4'] * 5 / 4
            + (x['keys'] + dg) * (rate['keys_E_1'] + rate['keys_E_4'] / 2)
            + 2 * f * (L.cells / x['T'] + x['D'] / 8) * rate['keys_E_1']
        )
        t['grinding'] = (len(L.prime_part()) * 2**9 + 33 * 2**8) * rate['hash16']
        check = (
            verify * (1 + L.calls() / shape.calls())
            + (keys + 2 * dg) * rate['keys_E_1']
            + r * stored * rate['sparse_F']
            + dg / 4 * (rate['pointwise_256'] + rate['transform_256'])
            + 2 * 16 * (1 << L.a) * rate['product_F']
        )
        payments = 2 * 4 ** (r - 1)
        total += (sum(t.values()) + 4 * last_check) / payments
        # fmt: off
        say('  %4d %9d %10.0f %12d %11d %6.2fM %8.2f %17.2f %9.0f %8.0f' % (
            r, payments, x['object'] / 1e3, x['need'], x['as child'], L.cells / 1e6, sum(t.values()), 4 * last_check,
            1e3 * check, 8 * (keys + dg) / 1e6,
        ))
        # fmt: on
        last_check = check
    say('  at the top rank, in s: ' + ', '.join('%s %.2f' % y for y in t.items()))
    say('  all merges, per payment: %.2f s' % total)
    hashed = 4 * (shape.calls() + top.calls() + rows[-2]['D'] // 64)
    say(
        '  a parent that hashed D would need %d blocks for its children, against %d'
        % (hashed, 4 * rows[-2]['as child'])
    )
    n0, T = shape.points(0), rows[-1]['T']
    draws = (
        64 * n0
        + 24 * shape.dim(0)
        + 8 * (FIXED * BLOCK_WORDS + top.mask_words())
        + T * f * (2 * BLINDERS + 64 * 46 // 8)
    )
    say(
        '  n_0 = %d, T = %d: proofs hide to 2^%.1f sqrt Q, objects to 2^%.1f sqrt Q; %.0f MB of random draws, %.0f of them salts'
        % (n0, T, log2(sqrt(2 * n0)) - 128, log2(2 * sqrt(n0 + 2 * T + 2)) - 128, draws / 1e6, 64 * n0 / 1e6)
    )
    say(
        '  T7 stops with probability below 2^%.1f'
        % log2((3 * top.m_E // 2 + top.k) * 2.0**-126 + 2 * len(top.messages()) * 2.0**-192)
    )


# ---- Part 2: fixed size

LEAF_A = 16
RESULTS = 60  # partial results that the reference units have room for


def layout(L, d, shape, first=34):
    """The payload: for each stream its bytes, state per unit, checks per unit, and units.
    first is the state of a piece of the statement."""
    unit, Q = 32 * d['p'], 8 * L.element
    last = sum(w for w, _ in shape.tail() if w > 6) + 189 + 192
    over_F = L.forest() + L.handover()[0] + [m for m in shape.front() + shape.tail() if m[0] <= 18]
    rounds_Q, sums = (8 * sum(w for w, _ in x) for x in (L.prime_part(), L.sums()))
    rest = 8 * (shape.words() + L.words() - shape.opening_words() - last) - rounds_Q - sums
    streams = [
        ('statement', d['statement_bytes'], 0, first, 1),
        ('rounds modulo Q', rounds_Q, 0, 34 + 4 * Q + 96, 3),
        ('integer sums', sums, 0, 34 + 72, 2),
        ('rounds over F', rest, 24 * len(over_F), 34 + 96, 3),
        ('long messages', 8 * last, 0, 34 + 192, 1),
        ('openings', 8 * shape.opening_words(), 0, 58, 1),
    ]
    rows = [
        (name, size, copies, state, checks, up(size + copies, unit - state))
        for name, size, copies, state, checks in streams
    ]
    # (Lay): the fingerprint's header and lanes take the top planes of some units. The rest of the statement,
    # and then the integer sums and the long messages, go below them in pieces of about half a unit.
    fp = d['fp']
    lanes = fp['rows'] - 1 - fp['extra'] - params.WINDOW * fp['limbs']
    top = params.NJ // 256 + up(lanes * params.DEG, 256) + (fp['extra'] > 0)
    rows[0] = rows[0][:5] + (max(rows[0][5], top),)
    left = pieces = max(top * (unit - first) - d['statement_bytes'], 0) // (unit // 2)
    for i in 2, 4:
        name, size, copies, state, checks, _ = rows[i]
        below = min(left, up(size, unit // 2 - state))
        rows[i] = (
            name,
            size,
            copies,
            state,
            checks,
            below + up(max(size - below * (unit // 2 - state), 0), unit - state),
        )
        left -= below
    pieces -= left
    L.challenges = len(over_F) + L.m_F + 3 * L.limbs, len(L.prime_part()) + 28
    references = 24 * L.challenges[0] + Q * L.challenges[1] + 32 * RESULTS
    ref_units = up(references, unit - 2)
    units = sum(x[5] for x in rows) - pieces + ref_units + up(given['bytes of a lift'], unit - 34)
    used = sum(x[1] + x[2] + x[3] * x[5] for x in rows) + references + 2 * ref_units + given['bytes of a lift']
    checks = sum(x[4] * x[5] for x in rows) + given['checks on reference units'] + 1
    return rows, references, ref_units, used, units, checks


def fixed(d, a=15):
    """The links of level 1, of the adapter and of the levels above it. The last two share their dimensions."""
    k, move, N = d['key_elems'], d['move'], d['N']
    keys = ((d['D'] - 1) * k['level'] + k['leaf'] + k['mask'] + k['sig'] + k['sel']) * N + k['J'] * d['NJ']
    m_E, words = max((keys - 1).bit_length() + 4, 36), d['statement_bytes'] // 8
    leaf = leaf_link(d, m_E, words)
    # the payloads lie in the hash calls already
    lattice = move['cells'] - 2 * d['t'] * N * up(d['p'], 16)
    idle = 16 * move['cells'] - sum(n * b for _, n, b in move['values'])
    cells = lambda child: move['cells'] + 2 * child.wires() * 4 * child.element
    blocks = 20000
    for _ in range(20):
        shape = search(blocks, 147, True)
        adapter = Link(
            shape, cells(leaf), a, 2, m_E, d['Q'], words, False, 2 * ((1 << leaf.a) + leaf.columns + 400), idle
        )
        need = (
            FIXED
            + 2 * (max(adapter.child_blocks(0), leaf.child_blocks(0)) + given['calls for a lift'])
            + up(lattice // 4 + words + adapter.mask_words(), BLOCK_WORDS)
            + (0 if d['lists'] else params.ITEMS * given['calls per claim'])
        )
        if need <= shape.blocks < need + 1100:
            return leaf, adapter, Link(shape, cells(adapter), a, 2, m_E, d['Q'], words, False, 0, idle)
        blocks = need
    raise RuntimeError


def leaf_link(d, m_E, words):
    """Level 1 verifies 16 pairs of wallet proofs, and digests them under its own key. Its proof must fit the payload."""
    own = [v for v in d['move']['values'] if 'rounding of E' in v[0] or v[0] == 'mask']
    lattice = sum(n * up(b, 16) for _, n, b in own) + d['fp']['digits'] * d['NJ'] * 2 + 6 * d['fingerprint_bytes']
    slots = params.SLOTS * d['slot'] * d['N']
    need = (
        FIXED + params.SLOTS * (wallet_blocks('value') + wallet_blocks('spend')) + up(lattice // 4 + words, BLOCK_WORDS)
    )
    for weight in 1, 2, 4:
        leaf = Link(
            search(need, 147, True, weight),
            lattice + slots * up(d['p'], 16),
            LEAF_A,
            params.SLOTS,
            m_E,
            d['Q'],
            words,
            True,
            0,
            slots * (-d['p'] % 16),
        )
        if layout(leaf, d, leaf.shape)[4] <= d['t'] * d['N'] // 256:
            return leaf
    raise RuntimeError('the proof of level 1 does not fit')


def fixed_times(d, shape, L, own, shared, products_Q, inputs, digests, below, circuits):
    """own, shared and below count coefficients of keys: this level's, those of all levels, and those of lower levels.
    The shared keys are kept in transformed form for ring products. An entry of J has two limbs in place of five."""
    N, NJ, wide, J = d['N'], d['NJ'], (up(d['Q'], 52) / 5) ** 2, d['key_elems']['J']
    prove, verify = base_times(shape)
    stored = ENTRIES * shape.blocks / L.slots + L.cells / 4
    whole = lambda n: rate['residues_%d' % n] + rate['transform_%d' % n]
    fingerprint = J * NJ * rate['pointwise_4096'] * 3 / 8
    shared += J * NJ * 2 / 5
    t = link_time(L, rate['sum_Q'] * wide, stored, circuits)
    t['base proof'] = prove
    t['ring products'] = (
        sum(n * up(d['Q'] + min(b, 135) + 22, 50) / 8 for _, n, b in products_Q) * N * rate['pointwise_16384']
        + (own + inputs * N) * whole(N)
        + digests * fingerprint
    )
    t['keys'] = wide * (
        (below + shared * 5 / 3) * (circuits > 0) * rate['keys_Q_3']
        + (own + shared) * (rate['keys_Q_1'] + rate['keys_Q_3'] * 2 / 3)
    )
    t['grinding'] = 2 ** (3 + L.a) * rate['hash16']
    check = (
        verify * (1 + L.calls() / shape.calls())
        + wide * (below + own + 2 * shared) * rate['keys_Q_1']
        + (circuits + 1) * stored * rate['sparse_F']
        + fingerprint
        + 2 * 32 * (1 << L.a) * rate['product_F']
    )
    return t, check


def report_fixed(name, d, loss):
    leaf, adapter, L = fixed(d)
    k, N, shape, s = d['key_elems'], d['N'], L.shape, leaf.shape
    inputs = 5 * d['rows'] + (k['sel'] // (d['selector'][0] + 1) if d['names'] else 0)
    at = lambda l, L=L: fixed_times(
        d,
        shape,
        L,
        k['level'] * N,
        (k['mask'] + k['sig'] + k['sel']) * N,
        d['move']['products_Q'],
        inputs,
        3,
        ((l - 2) * k['level'] + k['leaf']) * N,
        2,
    )
    proof = 8 * (shape.words() + adapter.words())
    say('%s: p, q, Q of %d, %d, %d bits. Shape: %s' % (name, d['p'], d['q'], d['Q'], shape))
    say(
        '  proof %.1f kB (link %.1f), object %.2f MB, keys %.1f GB; %d blocks per child, %.1fM cells, a = %d, n = %d, %d columns, m_E = %d, m_F = %d'
        % (
            proof / 1e3,
            adapter.words() / 125,
            (proof + d['digest_bytes'] + 128 + (0 if d['lists'] else d['list_bytes'])) / 1e6,
            d['key_bytes'] / 1e9,
            adapter.child_blocks(0),
            L.cells / 1e6,
            L.a,
            adapter.n,
            adapter.columns,
            L.m_E,
            adapter.m_F,
        )
    )
    bits_of(adapter, 147, 3 + L.a)
    for l in 2, 8, d['D']:
        t, check = at(l, adapter if l == 2 else L)
        say(
            '  level %d: move %.1f s (%s); Check %.2f s'
            % (l, sum(t.values()), ', '.join('%s %.2f' % y for y in t.items()), check)
        )
    seconds = sum(
        fixed_times(
            d,
            s,
            leaf,
            k['leaf'] * N,
            k['mask'] * N,
            [('', k['leaf'], d['p']), ('', k['mask'], d['mask'][1])],
            params.SLOTS * d['slot'] + d['rows'],
            1,
            0,
            0,
        )[0].values()
    )
    say(
        '  level 1, on %d payments with a = %d: %s; proof %.1f kB, %.0f s, %d units'
        % (params.SLOTS, leaf.a, s, (s.words() + leaf.words()) / 125, seconds, layout(leaf, d, s)[4])
    )
    bits_of(leaf, 147, 3 + leaf.a)
    rows, references, ref_units, used, units, checks = layout(adapter, d, shape)
    say(
        '  payload: units of %d bytes, %d in use of %d; %d checks, and %d for level 1'
        % (32 * d['p'], units, d['t'] * N // 256, checks, layout(leaf, d, s)[5])
    )
    for x in rows:
        say(
            '    %-16s %6.1f kB, copies %.1f kB, state %3d bytes, %d checks per piece, %d pieces, advice %.1f kB'
            % (x[0], x[1] / 1e3, x[2] / 1e3, *x[3:], (x[2] + x[3] * x[5]) / 1e3)
        )
    advice = used - proof - d['statement_bytes']
    say(
        '    reference units %6.1f kB in %d units; advice %.1f kB in all, %.1f%% of proof and statement'
        % (references / 1e3, ref_units, advice / 1e3, 100 * advice / (proof + d['statement_bytes']))
    )
    say(
        '    challenges in the reference units: %d in F and %d modulo Q, beside %d partial results'
        % (*adapter.challenges, RESULTS)
    )
    # the partial sum over the fingerprint adds 24 bytes to the state of each piece of the statement
    unit, wide = 32 * d['p'], layout(leaf, d, s, 58)
    tail = wide[0][5][1] % (unit - 58)
    shared = tail + 58 + given['bytes of a lift'] + 34 <= unit
    say(
        '    with the sum over the fingerprint: %d units, and %d for level 1, whose openings end in %d bytes%s'
        % (
            layout(adapter, d, shape, 58)[4],
            wide[4],
            tail,
            ' (%d units if these share the unit of the path)' % (wide[4] - 1) if shared else '',
        )
    )
    say(
        '  hiding: '
        + '; '.join(
            '%s n_0 = %d, 2^%.2f sqrt T, %.1f MB of salts' % (x, n0, log2(sqrt(2 * n0)) - 128, 64 * n0 / 1e6)
            for x, n0 in (('merge', shape.points(0)), ('level 1', s.points(0)))
        )
    )
    say(
        '  shared keys in transformed form: %.1f GB'
        % (((k['mask'] + k['sig'] + k['sel']) * N * 64 + k['J'] * d['NJ'] * 24) / 1e9)
    )
    t, check = at(8)
    each = (
        seconds + 2 * params.SLOTS * given['seconds to check a wallet object'] + sum(t.values()) + 2 * check
    ) / params.SLOTS
    say('  a balanced tree below level 8, per payment: %.1f s' % each)
    say(
        '  loss on CS %.1f bits, bits left %.1f; rounds of %d bits would keep 128'
        % (loss, params.bits_left(loss, 147), ceil(128 + round(loss, 1)))
    )


for depth in 4, 5:
    report_ranks(depth)
names = params.design()
report_fixed('Names, D = 72', names, params.losses(names, 16)[0])
for row in rules.ROWS:
    report_fixed('%s, D = %d' % row[:2], rules.design(*row), rules.losses(*row)[0])
if only_shapes:
    print('\n'.join(shapes_used))
