"""Blocks that the recursive design's circuits fill on plain calls.

Inputs: the blocks of each circuit of the 81 kB variant on keyed calls (../../recursion/proof-cycle-twins-census/sizes.py),
its children, and 16 calls for a lift (2 to open an anchor, 14 for the path). The 128 kB variant has the same circuits
around other children, and 16 more blocks in a circuit with two children (as in ../proof-codecs-split-merge/pairs.py).
"""

from functools import lru_cache
from schedule import *

LIFT, ZONE = 16, 65  # calls in a lift; the mask zone and the public block
# circuit: blocks, own shape, children (shape or inner proof, number), variables of the fold
CIRCUITS = {
    'hs': (3899, 'Pool', 'history', 1, 0),
    'hv': (3894, 'Pool', 'service', 1, 0),
    'up': (3885, 'Pool', 'Pool', 2, 42),
    'bd': (3899, 'Pool', 'Pool', 1, 42),
    'null': (3371, 'Pool', None, 0, 0),
    'sgx': (3663, 'Pool', 'Pool', 1, 54),
    'pay': (3119, 'Pool', 'history', 1, 0),
    'val': (2389, 'Pool', 'Pool', 1, 54),
    'rl': (3894, 'Pool', 'Pool', 1, 54),
    'mg': (3843, 'Pool', 'Pool', 2, 54),
    'mv': (3901, 'Pool', 'Pool', 1, 54),
    'wr': (118111, 'Big', 'Pool', 64, 54),
    'wc': (89536, 'Big', 'Big', 8, 54),
    'dn': (8986, 'Mid', 'Big', 1, 54),
    'imp': (3045, 'Pool', 'Mid', 1, 54),
    'seal': (1957, 'Seal', 'Pool', 1, 54),
}
LIFTS = {'hs': 65, 'hv': 98}


def child_calls(variant, child):
    if child in INNER[variant]:
        return inner_calls(*INNER[variant][child])
    s = parse(SHAPES[variant][child])
    return proof_calls_keyed(s), proof_calls_plain(s)


@lru_cache(None)
def rest(circuit):
    """Blocks on plain calls besides the children's proofs and the lifts of hs and hv."""
    used, shape, child, n, variables = CIRCUITS[circuit]
    zk = int(shape == 'Pool')
    r = used - n * (child_calls('81 kB', child)[0] if n else 0) - LIFT * LIFTS.get(circuit, 0)
    if variables:
        keyed, plain = fold_calls(n, zk, variables)
        r += plain - keyed
    return r + zk  # the second call of the trapdoor


@lru_cache(None)
def fixed(variant, child):
    return child_calls(variant, child)[1]


def room_needed(variant, pool_calls, reach=None):
    """Blocks, zone included, that a Pool table needs when a Pool proof takes pool_calls to verify.
    With reach None, the 128 kB variant keeps 65 and 98 lifts and the 81 kB variant keeps its 3,968 blocks."""
    need = [3968] if variant == '81 kB' and not reach else []
    for c, (_, shape, child, n, _) in CIRCUITS.items():
        if shape != 'Pool' or c in LIFTS and need[:1] == [3968]:
            continue
        calls = (
            n * pool_calls + 16 * (n == 2 and variant == '128 kB')
            if child == 'Pool'
            else fixed(variant, child) if n else 0
        )
        need.append(ZONE + rest(c) + calls + LIFT * LIFTS.get(c, 0))
    return max(need)


def seal_blocks(pool_calls):
    return 1 + rest('seal') + pool_calls
