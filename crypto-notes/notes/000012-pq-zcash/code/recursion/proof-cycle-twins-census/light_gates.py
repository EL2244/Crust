# The gates of a light twin, counted from the hash format of self-verifying-proof-format (Sections 2, 5, 6 and Appendix A)
# and of recursive-inner-proofs (Section 4). A pair is one point of the oracle: a keyed message with one output block.
# Shapes: Z hiding, S closing, W and D wide.
up = lambda a, b: -(-a // b)

def blocks(words):               # compressions of one keyed hash: message blocks, and parent calls above the chunks
    b = up(words, 8); return b + up(b, 16) - 1

# leaf words of level 0; levels (log of rows folded, height, opened columns, grinding bits); pairs of seeds;
# rounds as (how many, words sent, challenges): 'test l', 'seeds', or the output blocks beyond the first that give 32 bytes
SHAPE = {
 'Z': (64, [(6, 13, 48, 21), (5, 13, 16, 16)], 102,
       [(1, 66, 0), (1, 189, 0), (20, 6, 0), (1, 6, 0), (1, 18, 0), (8, 6, 0), (1, 3, 0), (1, 192, 1), (7, 6, 0),
        (1, 4, 'seeds'), (1, 598, 'test 0'), (22, 6, 0), (1, 93, 0), (1, 544, 'test 1')]),
 'S': (53, [(6, 14, 36, 21), (4, 14, 14, 20)], 113,
       [(1, 4, 0), (1, 189, 0), (19, 6, 0), (1, 18, 0), (8, 6, 0), (1, 192, 1), (6, 6, 0),
        (1, 4, 'seeds'), (1, 609, 'test 0'), (20, 6, 0), (1, 93, 0), (1, 544, 'test 1')]),
 'W': (107, [(7, 11, 237, 16), (4, 10, 91, 14), (4, 9, 32, 14)], 98,
       [(1, 4, 3), (22, 6, 0), (1, 21, 0), (1, 2295, 0), (21, 9, 0), (1, 21, 0), (8, 6, 0), (1, 192, 1), (7, 6, 0),
        (1, 4, 0), (1, 4, 'test 0'), (4, 6, 0), (1, 4, 'seeds'), (1, 1058, 'test 1'), (21, 6, 0), (1, 90, 0), (1, 1056, 'test 2')]),
 'D': (107, [(7, 12, 63, 17), (5, 11, 21, 16)], 99,
       [(1, 4, 3), (19, 6, 0), (1, 21, 0), (1, 2295, 0), (18, 9, 0), (1, 21, 0), (8, 6, 0), (1, 192, 1), (7, 6, 0),
        (1, 4, 'seeds'), (1, 739, 'test 0'), (22, 6, 0), (1, 60, 0), (1, 736, 'test 1')])}

STEPS = {10}                     # words in a step of a proof or a fold, its state included; a round of a fold has 10
class Count:                     # cells of the oracle, pairs, bytes of gate words, blocks of a circuit
    def __init__(s): s.cells = s.pairs = s.bytes = s.blocks = 0
    def call(s, words, n=1, out=32): s.cells += n; s.pairs += n; s.bytes += n * (32 + 8 * words + out); s.blocks += n * blocks(words)
    def more(s, n, out): s.pairs += n; s.bytes += n * out; s.blocks += n      # further output blocks of the last call
    def message(s, words):
        for i in range(0, words, 124): STEPS.add(4 + min(124, words - i)); s.call(4 + min(124, words - i))
    def add(s, o, n=1):
        for k in vars(s): setattr(s, k, getattr(s, k) + n * getattr(o, k))
    def row(s): return s.pairs, s.bytes, s.blocks

header = lambda iota: 10 + 3 * ({5: 54, 3: 42}[iota] + 1)      # id, rank, key, root, and the accumulator's point and value
def proof(shape):                # the verifier that circuits run, without the header
    leaf, levels, seeds, rounds = SHAPE[shape]; c = Count()
    c.call(5, out=64); c.bytes -= 32; c.message(8)             # derive_key has a constant key and gives two keys; step 1
    for n, words, ch in rounds:
        for _ in range(n): c.message(words)
        if ch == 'seeds': c.more(up(2 * seeds - 4, 8), 64)
        elif isinstance(ch, str): _, d, t, g = levels[int(ch[5:])]; c.more(up(up(g + t * d, 64) + 3 - 4, 8), 64)
        else: c.more(ch, 32)
    for l, (k, d, t, _) in enumerate(levels):
        c.call(leaf if l == 0 else 3 * 2**k + 1, t); c.call(8, t * (d - 1)); c.call(8 * t)
    return c
HISTORY = {'H': (2797, 399 + 5), 'Sv': (2264, 372 + 4)}        # calls; those read to 64 bytes (rounds and squeezes)
def history(f):
    n, wide = HISTORY[f]; c = Count(); c.cells = c.pairs = c.blocks = n; c.bytes = n * (32 + 64 + 8 + 32) + 32 * wide; return c

# circuit: shape, id bits, children's shape, their id bits and number, history format
CIRCUIT = {'hs': ('Z', 3, None, 0, 0, 'H'), 'up': ('Z', 3, 'Z', 3, 2, None), 'hv': ('Z', 3, None, 0, 0, 'Sv'), 'bd': ('Z', 3, 'Z', 3, 1, None),
           'pay': ('Z', 5, None, 0, 0, 'H'), 'mg': ('Z', 5, 'Z', 5, 2, None), 'mv': ('Z', 5, 'Z', 5, 1, None), 'null': ('Z', 5, None, 0, 0, None),
           'sgx': ('Z', 5, 'Z', 5, 1, None), 'val': ('Z', 5, 'Z', 3, 1, None), 'rl': ('Z', 5, 'Z', 5, 1, None), 'wr': ('W', 5, 'Z', 5, 64, None),
           'wc': ('W', 5, 'W', 5, 8, None), 'dn': ('D', 5, 'W', 5, 1, None), 'imp': ('Z', 5, 'D', 5, 1, None), 'seal': ('S', 5, 'Z', 5, 1, None)}
def light(name):
    shape, iota, child, ciota, n, hist = CIRCUIT[name]; c = Count(); c.call(header(iota)); rounds = {5: 54, 3: 42}[iota]
    if n:
        c.add(proof(child), n); c.call(header(ciota), n)
        c.call(5, out=64); c.bytes -= 32; c.message(11 * n + (19 if shape == 'Z' else 0)); c.call(10, rounds)
        if shape == 'Z': c.call(12); c.call(3 * rounds)        # the commitment to the pads
    if hist: c.add(history(hist))
    return c

if __name__ == '__main__':
    for s in SHAPE: p = proof(s); print('one proof of shape', s, ': cells with its header', p.cells + 1, 'pairs', p.pairs, 'bytes', p.bytes, 'blocks', p.blocks)
    print('circuit: pairs, bytes and blocks of its light gates')
    for k in CIRCUIT: print(k, *light(k).row())
    print('words in a step:', sorted(STEPS))
    a, b = light('pay'), light('rl'); print('payment (pay and rl): pairs', a.pairs + b.pairs, 'MB %.2f' % ((a.bytes + b.bytes) / 1e6))
