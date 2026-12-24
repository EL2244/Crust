"""Bytes of Glaze with proofs by vector OLE (proofs/glaze-vole.md), counted from the fields of each message: the set-up of a pair, starts, batches,
a call and kept strings. Values of F_P take 44 bits, as in the built proof. A message on a link adds a tag and a number. A name of positions takes
8 bytes: both ends hold the label of its chain, which tags cover, so it is not sent. Lengths, requests and the message to sign are not counted.
Base transfers and the trees of a run have the fields of specs/nunatak-ot.md, sections 4 and 5."""
from collections import namedtuple
from math import ceil, log2
from pathlib import Path

HERE = Path(__file__).resolve().parent
_text = (HERE / "glaze_proof_size.py").read_text()
_names = {}
exec(_text[:_text.index("\n\nfor lam")], _names)
P, nodes, proof_size = _names["P"], _names["nodes"], _names["size"]

EL, DIGEST, SEED, LINK, NAME = 5.5, 64, 32, 40, 8
KE, BITS = 5 * EL, 220
# Values of a leaf, of the call and of the masks, the degree of the check, values for kappa, and further bytes in a message.
Slice = namedtuple("Slice", "leaf call masks degree key extra", defaults=(786, 40, 90, 19, 385, 0))


class Code(namedtuple("Code", "trees length")):
    """Four polynomials of a prime length, with one tree for each block."""
    depth = property(lambda c: ceil(log2(ceil(4 * c.length / c.trees))))
    transfers = property(lambda c: c.trees * c.depth)
    outputs = property(lambda c: c.length - 1)
    under = property(lambda c: 6 * c.trees)


MAIN, PRIVATE = Code(136, 122849), Code(136, 31991)


def primitive(n):
    """Whether n is a prime with P as a primitive root."""
    factors = [p for p in range(2, n) if (n - 1) % p == 0 and all(p % d for d in range(2, int(p ** .5) + 1))]
    return all(n % d for d in range(2, int(n ** .5) + 1)) and all(pow(P, (n - 1) // p, n) != 1 for p in factors)


def length(depth):
    """The largest such prime whose products fit a transform of 15 * 2^(depth + 2) points, a length that divides P - 1."""
    return next(n for n in range(15 * 2 ** (depth + 1), 2, -1) if n % 2 and primitive(n))


def base(node=64, fresh=0):
    """A run of 256 base transfers: bytes from the receiver and from the sender."""
    return fresh + node + 256 * 8832 + 103000 + 200 * (1536 + 48) + 2 + node * nodes(200, 8192), 3 * 32 + 256 * 4800


# The part of a run that no slot takes: trees with their check, the seed, 33 times 20 sums, and corrections for the next run and the masks.
RUN = 32 * 640 + SEED + 33 * 20 + (256 + 160) * 31 / 8 + 3 * LINK
slot = lambda main: main.transfers * 31 / 8  # the corrections for one slot of a run, from its chooser


def start(main=MAIN, digit=1):
    """Bytes from the prover and from the verifier. With digits of several bits the prover grows a tree for each column."""
    columns = ceil(BITS / digit)
    trees = columns * (2 * SEED * digit + 2 * DIGEST) if digit > 1 else 0
    return columns * (main.under + 5) * EL + (columns + 1) * KE + trees + 2 * LINK, slot(main) + ceil(BITS / 8) + SEED + 2 * LINK


def sums(code, seed=SEED, ke=KE):
    """The sums of the levels of all trees of a batch."""
    return code.trees * (2 * seed * (code.depth - 1) + 2 * ke)


def batch(code=MAIN, main=None):
    """Bytes from the verifier and from the prover, with a slot of the size that the code main asks for and a sixteenth of a run."""
    verifier = sums(code) + code.trees * KE + DIGEST + SEED + 3 * LINK
    prover = NAME + code.trees * (EL + 2 * KE) + code.transfers / 8 + 2 * SEED + 3 * LINK + slot(main or code) + RUN / 16
    return verifier, prover


def setup(main=MAIN, digit=1):
    """Bytes sent to one partner: the mean, and the counts of the receiver and of the sender of the base transfers."""
    rest = SEED + RUN + sum(start(main, digit))
    receiver, sender = (x + 4 * LINK + rest for x in base())
    return (receiver + sender) / 2, receiver, sender


def setups(signers, verifiers, main=MAIN):
    """Bytes that a signer sends for its pairs. A pair needs a start only where one proves to the other."""
    return (signers - 1) * (setup(main)[0] - sum(start(main))) + verifiers * sum(start(main))


def slices(form, s=Slice(), main=MAIN):
    """Blocks that one batch serves."""
    return (main.outputs - main.under) // (s.leaf + s.call + s.masks) if form == "pairwise" else main.outputs // (s.leaf + s.call)


def batches(form, blocks, s=Slice(), main=MAIN):
    """Batches, as a fraction, that a pool of this many blocks takes from one store."""
    size = s.leaf + s.call + (s.masks if form == "pairwise" else 0)
    return (blocks + s.key / size) / slices(form, s, main)


def correlations(form, over, blocks, s=Slice(), main=MAIN, private=PRIVATE, new_set=False, one_way=0.0):
    """Bytes each way for a call and partner. over: blocks for a call; blocks: blocks of a pool; new_set: a pool drops what is left of its
    batches; one_way: the share of pairs in which one party alone proves, where the chain also needs the runs in the idle direction."""
    count = batches(form, blocks, s, main)
    count = (ceil(count) if new_set else count) * over / blocks
    idle = one_way * (slot(main) + RUN / 16)
    if form == "pairwise":
        return count * (sum(batch(main)) + idle)
    small = (s.masks + count * main.under) / (private.outputs - private.under)
    return count * (sum(batch(main)) + SEED + idle) + small * (sum(batch(private, main)) + idle)


def message(s=Slice()):
    """The message to one verifier with no path: differences, the check, and salt, tag, share of the link and further bytes."""
    return (s.leaf + s.call) * EL, s.degree * KE, 2 * SEED + 4 * EL + s.extra


def call(form, k, signers, verifiers, block, over, pool, proof=None, s=Slice(), **code):
    """Bytes sent and received for a call with its blocks, less the response, and for each attempt beside cells, score and coins.
    form: "sum" for a hash-based proof with one padded sum, where proof holds the bytes sent and those received from one prover;
    "pairwise" or "shared". k: rows of the matrix; pool: attempts of a pool."""
    path, roots, cells = DIGEST * ceil(log2(max(block, 2))), DIGEST * over, 352 * k
    listed = signers * 5 * EL if verifiers < signers - 1 else 0
    up = over * (DIGEST + SEED)
    down = over * (signers + 1) * DIGEST + cells + path + signers * SEED + (signers - 1) * EL + listed
    challenge = 8 * k
    if form == "sum":
        return up + proof[0] + path + roots, down + verifiers * (proof[1] + path + roots), 0, challenge
    one_way = (signers - 1 - verifiers) / verifiers
    stores = verifiers * correlations(form, over, pool / block, s, one_way=one_way, **code)
    differences, check, rest = message(s)
    whole, key, named = differences + check + rest + path + roots + NAME * over, s.key * EL / pool, (NAME + SEED) / pool
    if form == "pairwise":
        return up + verifiers * whole + stores, down + verifiers * whole + stores, verifiers * (key + named), challenge + verifiers * (key + named)
    own = check + SEED + NAME
    shared = whole - check - SEED
    return up + shared + verifiers * own + stores, down + verifiers * (shared + own) + stores, key + verifiers * named, challenge + verifiers * (key + named)


def kept(code):
    """The strings from which an ended batch expands again: roots at the verifier; places, values, paths and two leaves a tree at the prover; the seed of the map at both."""
    return (code.trees + 1) * SEED, code.trees * (code.depth / 8 + EL + (code.depth - 1) * SEED + 2 * KE) + SEED
