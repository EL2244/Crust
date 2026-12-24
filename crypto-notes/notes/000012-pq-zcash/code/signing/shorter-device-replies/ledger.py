# ledger.py: what the 22 kB proof does to the logged ledger's merge proofs and to the figures of its Theorem A.
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)) + '/../../systems/logged-ledger-theorems-stages/bits')
import merging_bound as mb

calls = lambda size: -(-(size + 8) // 136)   # TurboSHAKE256, with 8 bytes of number, tag and padding
OLD, NEW = 351, 306                          # calls of Check (sizes.out)
PAIR = {128: 1553, 256: 1764, 512: 2227}     # calls of Check for a group with its 30 kB proof (notes/systems/logged-ledger-theorems-soundness.md, S2 in logged-ledger-theorems-soundness)
TIES, PACKS = 16 * 32, 1600 // 128           # entries that gates 228 and 229 read; field elements in a slack row


def slots():
    slack = -(-TIES // PACKS)
    print('slack rows per slot: %d for %d ties' % (slack, TIES))
    for K, c in PAIR.items():
        need = c - OLD + NEW + 64
        print('K = %d: a slot needs %d - %d + %d + 64 = %d calls; least size j with room: %d (30 kB proof: %d)'
              % (K, c, OLD, NEW, need, max(31, -(-need // 64)), max(31, -(-c // 64))))
    # An opened column of a merge proof holds one 16-bit symbol for each polynomial.
    for name, n, pack, opened in (('four slots', 4, 32, 32), ('one slot', 1, 16, 23)):
        for j in (31, 35, 36):
            rows = 64 * (4 * j + 2)
            a, b = (2 * -(-n * r // pack) for r in (rows, rows + slack))
            print('%s, j = %d: a column grows from %d to %d bytes, from %d to %d calls; the proof by %d bytes'
                  % (name, j, a, b, calls(a), calls(b), opened * (b - a)))
        # The fourth message holds P_2 for each slot, of degree 5(4j + 2), and with four slots P'_2, of degree 5j + 1.
        a, b = (2 * -(-n * r // pack) for r in (64 * (4 * 35 + 2), 64 * (4 * 36 + 2) + slack))
        fourth = lambda j: n * (5 * (4 * j + 2) + 1) + (n > 1) * (5 * j + 2)
        more = fourth(36) - fourth(35)
        print('%s, j = 35 to 36 with slack rows: a column grows by %d bytes and %d calls, the fourth message by %d '
              'elements; the proof by %d bytes'
              % (name, b - a, calls(b) - calls(a), more, opened * (b - a) + 16 * more))


def figures():
    make = mb.mk
    def mk(short=0, **k):
        P = make(**k)
        if short:
            P['L'][1].update(t=29, e=[134.5, 127, 125.9])   # columns opened and round errors (sizes.out)
        return P
    mb.mk = mk
    level = {'capped': dict(Wb=60, om=60), 'full': {}}
    rows = (('first stage, theft', dict(nonode=1)), ('first stage, privacy', dict(nonode=1, xb=1)),
            ('second stage', {}), ('second stage, privacy', dict(xb=1)))
    print('bits at 1/2; at 2^-20')
    mb.run([('%s%s, %s, %d kB' % (c, ', bridged' * (f > 1), s, (30, 22)[x]), {**level[c], **k, 'ct': f, 'short': x})
            for f in (1, 4) for c in level for s, k in rows for x in (0, 1)])


if __name__ == '__main__':
    slots()
    figures()
