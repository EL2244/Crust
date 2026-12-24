# The size of one draw, from the measured proofs in wallet/sizes.out.
import pathlib, re

text = (pathlib.Path(__file__).parent / 'wallet/sizes.out').read_text()


def field(line, name):
    row = next(r for r in text.splitlines() if r.startswith(line))
    return re.search(name + r' (\S+)', row).group(1)


BLOCKS = 2**22            # ten years of 75 s blocks
PER_BLOCK = 7500          # transactions in a block
INDEX_HEIGHT = 22 + 13    # each block has 2^13 indices
HOST = int(field('host', 'bytes'))
DEVICE = int(field('device', 'bytes'))
AUX = int(field('lookups', 'aux_bytes'))
ITEM = HOST + DEVICE + AUX
DRAW = ITEM + 32 * INDEX_HEIGHT
LOOKUPS = int(field('lookups', 'lookups_per_slot'))


def prover_queries(shape):
    """Calls to G that make one proof: leaves, nodes and grinding. A leaf call takes 8 words."""
    a = list(map(int, shape.split(',')))
    total = 0
    for level, (k, d, t, g) in enumerate(zip(*[iter(a[7:])] * 4)):
        words = a[1] + 3 + a[4] if level == 0 else 3 << k
        total += (t << d) * (-(-words // 8) + 1) + 2**g
    return total


QUERIES = prover_queries(field('host', 'shape')) + prover_queries(field('device', 'shape'))
