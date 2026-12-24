# Hash calls of the verifiers and bytes of a signature for the three parameter sets of Section H, and the signer's hash calls (Section J).
from math import ceil
def count(name, rounds, state, arity, label):   # state: bytes of the cipher's state; label: words of a label
    words = 2 * rounds * state // 8 + 12 + 3    # witness, pad and masks, salt
    leaf = 1 + ceil((words - 12) / (12 - label))
    height = {4: 4, 3: 5}[arity]
    key, one, three = ceil(rounds * state / 64), ceil((4 + 15 * label) / 8), 7
    v = key + 15 * (leaf + height) + one + 1 + three
    fold = 1 + ceil(2 * 2 * (rounds - 1) / 8)
    size = 15 * 8 * (words + height * (arity - 1) * label) + 8 * (4 + 8 + 2) + 15 + 8
    print(name, '| calls of V', v, "V'", v + fold, '| bytes', size)
count('our set', 10, 16, 4, 3)
count('ternary trees, 256-bit labels', 10, 16, 3, 4)
count('Rijndael-256', 14, 32, 4, 3)
trees, strings, g2, g3, gen = 15 * (6 * 256 + 85), 16 * 14, 2**6, 2**12, 1 + 1 / .535 + 3 + 1
print('one pass: trees', trees, 'randomness', strings, 'grinding', g2 + g3)
five = 2 * (gen + strings + trees + 7) + gen + 14 + 2 * (15 * 14 + g2 + 6) + 2 * g3 + 15 * (14 + 16 * 6 + 5 + 5) + 150
print('five phases, mean %.0f' % five)
