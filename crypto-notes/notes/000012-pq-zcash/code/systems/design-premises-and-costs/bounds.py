#!/usr/bin/env python3
"""The security figures of the comparison of five designs.

Each bound is read from the output of the script that evaluates it, on the page
that proves or sketches it.
"""
import os
import re

HERE = os.path.dirname(os.path.abspath(__file__))
CODE = os.path.join(HERE, '..', '..')

FLAT = 'systems/flat-parameter-set/'
STAGES = 'systems/logged-ledger-theorems-stages/'


def line(path, start):
    """The line of a saved output that begins with the given words."""
    with open(os.path.join(CODE, path)) as f:
        return next(x for x in f if x.startswith(start))[len(start):]


def numbers(text):
    return [float(x) for x in re.findall(r'-?\d+\.\d+', text)]


def classical():
    table = STAGES + 'bits/table.out'
    at = lambda row: numbers(line(table, 'ideal, capped: ' + row))[0]
    print('Classical work, log2, at which the bound reaches 1/2 (ideal oracles, collisions at 2^240)')
    print('design                supply  theft, fixed victims  theft, any of 2^30 accounts')
    print('flat, set A           %.2f' % at('flat design, set A, supply'))
    print('logged, first stage   %.2f  %.2f  %.2f' % (at('first stage, supply, Lemma S9.2'), at('first stage, theft'), at('first stage, late victim')))
    print('logged, second stage  %.2f  %.2f  %.2f' % (at('second stage, supply and theft'), at('second stage, supply and theft'), at('second stage, late victim')))
    # The term M U / 2^119 with M = T identifiers tried and U = 2^30 keys reaches 1/2 at T = 2^(119 - 30 - 1).
    print('logged, theft, identifiers tried without limit: at most %d' % (119 - 30 - 1))


def quantum():
    """Each row has four values, for four bounds on an ideal hash. We take the least."""
    worst = lambda path, start: min(numbers(line(path, start).split('|')[0]))
    digits = STAGES + 'quantum_digits.out'
    print('Quantum queries, log2, at which the sketched bound reaches 1/2')
    print('flat, set A, supply          %.2f' % worst(FLAT + 'quantum_cells.out', 'A cm 61 KL caps RYMD | 2^-1:'))
    print('logged, first stage, supply  %.2f' % worst(digits, 'supply, 2^44 approvals of 2^18 steps:'))
    print('logged, first stage, theft   %.2f' % worst(digits, 'theft, 2^44 approvals, untimed:'))


def block_proof():
    rows = 'short-proofs/flat-block-proof/levels.out'
    print("Bits of the weakest round of the flat design's block proof, set A with SLH-DSA-128f")
    for slots in (16, 80, 912):
        print('%d slots  %.2f' % (slots, numbers(line(rows, '133 61337 %d ' % slots))[2]))


if __name__ == '__main__':
    classical()
    print()
    quantum()
    print()
    block_proof()
