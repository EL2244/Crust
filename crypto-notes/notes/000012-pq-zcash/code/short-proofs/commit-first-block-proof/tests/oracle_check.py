# oracle_check.py: checks the tagged oracle calls of Section 5 against BLAKE3 written out from its specification.
#
# Usage:  bin/oracle_vectors | python3 tests/oracle_check.py
#
# Each input line reads "LABEL X0 ... X20 : Y0 Y1 ...", with every word in hex.
#   X0..X19  the twenty 64-bit words of a call;
#   X20      its packed tag, i | kind << 32 | j << 40 | lane << 52, as TAG packs it in layout.h;
#   Y...     the expected output words; only as many as the call returns are compared.
# A line labelled "find" is a proof-of-work search instead. There Y0 is the number of bits to grind,
# Y1 the nonce that should be found, and Y2... the words squeezed by the step at that nonce.
#
# Prints "calls N wrong W compressions C". Exits with status 0 unless the self-test on BLAKE3's published digest
# of the empty input fails, a call lacks the prefix 4, or a line is malformed.
import sys
import collections

IV = [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19]
MESSAGE_PERMUTATION = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]
MASK32 = 2**32 - 1

# Flags of a compression, as the BLAKE3 specification numbers them.
CHUNK_START = 1
CHUNK_END = 2
ROOT = 8
KEYED_HASH = 16

# The state words that each application of the mixing function G reads: four columns, then four diagonals.
COLUMNS_AND_DIAGONALS = [(0, 4, 8, 12), (1, 5, 9, 13), (2, 6, 10, 14), (3, 7, 11, 15),
                         (0, 5, 10, 15), (1, 6, 11, 12), (2, 7, 8, 13), (3, 4, 9, 14)]

# Kinds of tagged call (Section 5, "Tagged calls"). Any other kind is hashed as a pair of compressions.
KIND_STEP = 1
KIND_NODE = 3
KIND_SHORT_COLUMN_END = 13
KINDS_SQUEEZE = (4, 14)

EMPTY_INPUT_DIGEST = 'af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262'


def compress(chaining_value, block_words, counter, block_length, flags):
    """One BLAKE3 compression with its extended output: sixteen 32-bit words."""
    state = chaining_value + IV[:4] + [counter & MASK32, counter >> 32, block_length, flags]
    message = list(block_words)

    def mix(a, b, c, d, first_word, second_word):
        for word, rotation_1, rotation_2 in (first_word, 16, 12), (second_word, 8, 7):
            state[a] = (state[a] + state[b] + word) & MASK32
            mixed = state[d] ^ state[a]
            state[d] = ((mixed >> rotation_1) | (mixed << (32 - rotation_1))) & MASK32
            state[c] = (state[c] + state[d]) & MASK32
            mixed = state[b] ^ state[c]
            state[b] = ((mixed >> rotation_2) | (mixed << (32 - rotation_2))) & MASK32

    for _ in range(7):
        for position, indices in enumerate(COLUMNS_AND_DIAGONALS):
            mix(*indices, message[2 * position], message[2 * position + 1])
        message = [message[i] for i in MESSAGE_PERMUTATION]
    return [state[i] ^ state[i + 8] for i in range(8)] + [state[i + 8] ^ chaining_value[i] for i in range(8)]


# Self-test: the empty input is one zero-length block, hashed as a single root chunk.
empty_output = compress(IV, [0] * 16, 0, 0, CHUNK_START | CHUNK_END | ROOT)[:8]
assert b''.join(word.to_bytes(4, 'little') for word in empty_output).hex() == EMPTY_INPUT_DIGEST


def to_32bit_halves(words):
    """Splits 64-bit words into 32-bit words, low half first."""
    return [(word >> shift) & MASK32 for word in words for shift in (0, 32)]


# Every compression made through the oracle, by tag.
compressions_per_tag = collections.Counter()


def tagged_compression(key, block, tag):
    """G(cv, blk; t) of the page: keyed BLAKE3 of one 64-byte block, output block t, as eight 64-bit words."""
    # A call of the proof must carry the prefix 4 in the top ten bits of its counter.
    assert tag >> 54 == 4
    compressions_per_tag[tag] += 1
    output = compress(key, to_32bit_halves(block), tag, 64, CHUNK_START | CHUNK_END | ROOT | KEYED_HASH)
    return [output[2 * i] | (output[2 * i + 1] << 32) for i in range(8)]


def make_squeeze_fill():
    """The fixed block of unequal words that squeezes hash: word i is IV[i mod 8] rotated left by i bits."""
    rotated = [((IV[i % 8] << i) | (IV[i % 8] >> (32 - i))) & MASK32 for i in range(16)]
    return [rotated[2 * i] | (rotated[2 * i + 1] << 32) for i in range(8)]


SQUEEZE_FILL = make_squeeze_fill()


def oracle(words):
    """Computes the call that a line describes, from its twenty words and its packed tag in words[20]."""
    packed_tag = words[20]
    index = packed_tag & MASK32
    kind = (packed_tag >> 32) & 15
    place = (packed_tag >> 40) & 4095
    lane = (packed_tag >> 52) & 15

    def tag(i, u):
        # The counter t = i + 2^32 j + 2^44 kind + 2^48 lane + 2^52 u + 2^54 * 4.
        return i | (place << 32) | (kind << 44) | (lane << 48) | (u << 52) | (4 << 54)

    # A tree node hashes the left and right digests under the IV, and returns a 256-bit digest.
    if kind == KIND_NODE:
        return tagged_compression(IV, words[:8], tag(index, 0))[:4]
    # The short last call of a column is a single compression, keyed by the chain value in words 0..3.
    if kind == KIND_SHORT_COLUMN_END:
        return tagged_compression(to_32bit_halves(words[:4]), words[4:12], tag(index, 0))[:4]
    # A squeeze hashes the fill under the state in words 0..3, at u = 0, 1, 2.
    if kind in KINDS_SQUEEZE:
        squeezed = []
        for u in range(3):
            squeezed += tagged_compression(to_32bit_halves(words[:4]), SQUEEZE_FILL, tag(index, u))
        return squeezed

    # Any other call hashes its twenty words in two compressions; o0..3 of the first keys the second.
    # In a step, the index field of the first compression is 0, and that of the second holds the nonce.
    first_index = index if kind != KIND_STEP else 0
    first = tagged_compression(to_32bit_halves(words[:4]), words[4:12], tag(first_index, 0))
    output = tagged_compression(to_32bit_halves(first[:4]), words[12:20], tag(index, 1))
    if kind != KIND_STEP:
        return output[:4]

    # A step returns the new state o0..3 and the challenge o4, o5, then 14 words squeezed from the new state
    # at u = 2 and 3, and last o6, whose low bits are ground. So the ground word has index 20.
    new_state = to_32bit_halves(output[:4])
    squeezed = tagged_compression(new_state, SQUEEZE_FILL, tag(0, 2))
    squeezed += tagged_compression(new_state, SQUEEZE_FILL, tag(0, 3))
    return output[:6] + squeezed[:14] + [output[6]]


def main():
    lines_per_key = collections.Counter()
    wrong_per_key = collections.Counter()
    for line in sys.stdin:
        head, expected_text = line.split(':')
        head = head.split()
        words = [int(z, 16) for z in head[1:]]
        expected = [int(z, 16) for z in expected_text.split()]
        key = head[0], (words[20] >> 32) & 15
        lines_per_key[key] += 1

        if head[0] == 'find':
            # Proof of work: count the nonce up from the given value until the ground word's low bits are zero.
            # That must be the expected nonce, and the step's squeezed words there must match.
            ground_mask = (1 << expected[0]) - 1
            while oracle(words)[20] & ground_mask:
                words[20] += 1
            wrong_per_key[key] += (words[20] & MASK32) != expected[1] or oracle(words)[6:20] != expected[2:]
            continue

        result = oracle(words)
        wrong_per_key[key] += result != expected[:len(result)]

    print('calls', sum(lines_per_key.values()), 'wrong', sum(wrong_per_key.values()),
          'compressions', sum(compressions_per_tag.values()))


main()
