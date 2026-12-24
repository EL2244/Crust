#!/usr/bin/env python3
"""A salt that is hashed after the row does not end the stored pairs of rows.

Command: python3 attacks-moraine-salt-last.py        (under a minute)
It runs the forger of recursion-open-late-inner.py, whose head gives the limits of the model, on a toy hash that reads
two blocks in turn and keeps 32 bits between them. The three pairs of rows are stored first, and each run then draws a
new salt. One block is the row or the pair of children, and the other is the salt. Rows hold no position here, as in
the inner trees. The state is as wide as the digest, so the run shows the principle and no price."""
import hashlib
import random
import runpy
from pathlib import Path

model = runpy.run_path(str(Path(__file__).with_name('recursion-open-late-inner.py')))


def step(state, block):
    return hashlib.blake2b(state + block, digest_size=4).digest()


class Blocks(model['Hash']):
    def __init__(self, salt, salt_first):
        super().__init__(salt)
        self.salt_first = salt_first

    def _h(self, dom, b):
        body = dom + len(b).to_bytes(4, 'little') + b
        first, second = (self.salt, body) if self.salt_first else (body, self.salt)
        return int.from_bytes(step(step(bytes(4), first), second), 'little')


class State(model['Hash']):
    """The state after the row, on which the search runs if the salt comes last."""
    def _h(self, dom, b):
        return step(bytes(4), dom + len(b).to_bytes(4, 'little') + b)


rnd = random.Random(9)
for salt_first, want in ((False, 'accept'), (True, 'merkle')):
    old = Blocks(b'a salt of the day of the search', True) if salt_first else State()
    pairs = {words: model['collide'](old, words, rnd) for words in (128, 119, 14)}
    runs = [model['forge'](Blocks(rnd.randbytes(40), salt_first), pairs, rnd)[0] for _ in range(4)]
    print('control, the salt before the row:' if salt_first else 'the salt after the row:', runs)
    assert runs == [want] * 4
print('the same pairs under the salt of the search:', again := model['forge'](old, pairs, rnd)[0])
assert again == 'accept'
