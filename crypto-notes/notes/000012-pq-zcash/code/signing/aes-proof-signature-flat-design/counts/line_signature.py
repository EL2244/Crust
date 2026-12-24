# Bytes, hash calls in a circuit, cycles and RAM of the AES line signature, with its own cipher and with Rijndael-256.
# The cycles come from a model, which gives 71 million for the set that takes 72 million on the emulator.
from math import ceil


def count(name, witness_bytes, boxes, folds, key_calls, tries):
    words = ceil(witness_bytes / 8) + 15                      # words in a leaf
    leaf_calls = 1 + ceil((words - 12) / 9) if words <= 111 else 12 + ceil((words - 111) / 8)   # 12 words, then 11 links of 9, then 8 each
    leaves, nodes, height, label = 256, 85, 4, 3              # 15 trees with four children a node and labels of three words
    verify = key_calls + 15 * (leaf_calls + height) + ceil((4 + 15 * label) / 8) + 1 + 7
    in_step = verify + 1 + ceil(4 * (folds - 1) / 8) + 2      # the host's folding rounds, and two calls that tie the signature to the step
    size = 15 * (8 * words + 288) + 135
    leaf = leaf_calls * 1041 + 9.4 * words + 80
    cycles = (2 * 15 * (leaves * leaf + nodes * 1200) + 2 * 2.48e6 * boxes / 160 + 2 * 3.3e6 + 255 * leaf + 1.5e6
              + 3 * tries * .081e6 * boxes / 200)
    print('%s: %d bytes, %d calls in a step, %.0f M cycles, %.1f kB of RAM' % (name, size, in_step, cycles / 1e6, (size + 64 * words + 4300) / 1000))


count('AES-128', 320, 160, 10, 3, 1.9)
count('Rijndael-256', 896, 448, 14, 7, 5.8)
