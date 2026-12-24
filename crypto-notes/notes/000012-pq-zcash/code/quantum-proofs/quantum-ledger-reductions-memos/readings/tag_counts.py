#!/usr/bin/env python3
# Section S18: the calls of h that set W's parties make, part by part, counted from the formats.
# Each line gives log2 of the count and, in brackets, of the allowance that calls_by_tag.py charges.
import os, sys
from math import ceil, log2 as lg

sys.dont_write_bytecode = True
here = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [
    os.path.join(here, '../../../shared/ledger-readings'),
    os.path.join(here, '../../quantum-ledger-reductions-set/honest-work'),
]
import flat_bound, honest_work

W, K = flat_bound.SETS['W134'], 1022
columns, opened, links = W['l'], W['t'], W['lb']
rows = honest_work.rows(K)
# passes allowed for a transaction: of the relation, of Check and Tie, of Approve
RELATION, CHECK, APPROVE = 2, 8, 2
blocks = lambda size: size // 136 + 1
# bytes: ML-KEM-768's key and ciphertext, an entry's DEM part, a commitment
EK, CT, DEM, CM = 1184, 1088, 80, 60

# ML-KEM-768 encapsulation: H(ek), G, nine polynomials of at most 840 bytes of SHAKE128 (the cap of FIPS 203, Appendix
# B), seven calls of PRF
ENCAPSULATE = blocks(EK) + 1 + 9 * 840 // 168 + 7


def approve(n):
    "One call of Approve on n inputs, without the signer: calls by class, and blocks"
    # vk, kd; ak, nk, pk, ow of an input; en, ch, ow of an output; the chain of D; B
    wide = 2 + 4 * n + 3 * n + 2 * n + 1
    calls = dict(cm=2 * n, wide=wide, names=2)
    long_inputs = (n - 1) * (blocks(EK) - 1) + blocks(DEM) - 1 + blocks(128 + (n - 1) * (CM + CT + DEM) + 7 + 32) - 1
    # also the pad of the change, and two calls for each DEM
    calls['blocks'] = calls['cm'] + wide + 2 + 1 + long_inputs + (n - 1) * (ENCAPSULATE + 2)
    return calls


signer = honest_work.SIGNER['sign']
# SLH-DSA-SHAKE-128f, the blocks that are not harmless: all five for each WOTS+ key and for the FORS key, since the
# last lane of a full first block is data, and the two hashes of the message
long_blocks = (22 * 8 + 1) * 5 + 2


def transaction(n=2):
    a = approve(n)
    reads = n * K
    # the relation without signature and absence proofs, and clause 6 (Section S7)
    core = 235 + 6
    trees = 39 * n + n  # the validator's note tree and epoch tree
    check = flat_bound.size(W, rows)[1]  # blocks of one Check
    c = dict(
        cm=RELATION * 2 * n + APPROVE * a['cm'] + 1,
        wide=2 * columns + CHECK * opened * links + RELATION * (core + 30 * reads) + APPROVE * a['wide'] + trees,
        key=RELATION,
        names=RELATION * reads + CHECK * (2 * n + 1) + APPROVE * a['names'] + 1,
    )
    tries = sum(2**b for b in W['b'])
    verify = 12000  # the signature check inside the relation
    c['other blocks'] = (
        (CHECK + 1) * check
        + RELATION * (core + 31 * reads + verify)
        + APPROVE * a['blocks']
        + 2 * signer
        + honest_work.SIGNER['gen']
        + trees
    )
    c['blocks'] = tries + (rows + 2) * columns + c['other blocks']
    return c, tries


def show(label, count, allowed):
    assert count <= allowed
    print(' %-58s %5.1f (%.1f)' % (label, lg(count), ceil(10 * lg(allowed) - 1e-9) / 10))


if __name__ == '__main__':
    c, tries = transaction()
    a = approve(16)
    print(
        'A transaction with two inputs, K = %d: %d columns of %d blocks, %d opened, chains of %d'
        % (K, columns, rows + 1, opened, links)
    )
    show('cm', c['cm'], 2**7)
    show('calls compared on 64 bytes, columns and nodes', c['wide'], 2**18.2)
    show('st with number 1', c['key'], 8)
    show('nm, tx', c['names'], 2**13)
    show('all blocks, with %d tries of grinding' % tries, c['blocks'], tries + 46 * columns + 2**19)
    show(
        "name queries of block proofs, 8 or more to a proof",
        honest_work.worst_share(lambda s: honest_work.block_queries('W', s, K), 8),
        2**22.5,
    )
    print('An approval with 16 inputs')
    show('cm', a['cm'], 32)
    show('calls compared on 64 bytes', a['wide'], 2**8)
    show('nm, tx', a['names'], 2)
    show('all blocks, without the signer', a['blocks'], 2**10.5)
    show('all blocks, with one pass of SLH-DSA-SHAKE-128f', a['blocks'] + signer, 2**16.9)
    show("the same, less the signer's one-block calls", a['blocks'] + long_blocks, 2**11.2)
