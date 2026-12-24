#!/usr/bin/env python3
# one_row.py : size, coding time and weakest round of the one-row block proof for the wallet proofs that the page prices,
# with the standard signer. Rounds and bytes are counted by ../../flat-block-proof; the front is the fitted one of levels.py there.
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '../../flat-block-proof'))
import levels, rounds
FRONT_CUT = {72411: 0, 66629: 0, 58034: 436, 54398: 436}   # bytes that the random-modulus test takes off the front
def entries():
    for line in open(os.path.join(HERE, 'one_row_entries.txt')):
        a = line.split()
        if a[0] != '#':
            bits, lanes, slots = map(int, a[:3])
            yield bits, lanes, slots, [tuple(map(int, x.split(','))) for x in a[4].split('|')]
    for bits, lanes, slots, seconds, _, shape, _ in levels.shapes():   # set W
        if (bits, lanes) == (134, 72411) and slots in (16, 80, 912) and seconds == levels.bud(slots): yield bits, lanes, slots, shape
def sizes():
    out = {}
    for bits, lanes, slots, shape in entries():
        opening, seconds, least, _ = levels.count(bits, slots // 16 * (-(-lanes >> 10)) << 9, shape)
        assert least >= bits and seconds <= levels.bud(slots) + .005
        out[lanes, slots] = (opening + 13021 + 485 * (rounds.cl(slots) - 4) - FRONT_CUT[lanes], seconds, least)
    return out
if __name__ == '__main__':
    for (lanes, slots), (size, seconds, least) in sorted(sizes().items()):
        print('lanes %d slots %d: %d bytes, %.2f s, weakest round %.2f bits' % (lanes, slots, size, seconds, least))
