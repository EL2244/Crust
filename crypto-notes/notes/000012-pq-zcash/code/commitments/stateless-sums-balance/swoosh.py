"""A party's whole upload in Constructions 1 and 2, against the same job done with Swoosh (Section G.4).
Each key serves one session. Our sizes are read from the saved outputs."""
import os
import re
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'shared'))
from lattice_size import lwe_block

KEY = 8192 * 27      # a Swoosh key for one role: 8,192 coefficients modulo 2^214 - 255, of 27 bytes each
KEY_PROOF = 89000    # its authors' figure for a proof of knowledge of the secret


def read(path):
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), path)) as f:
        return f.read()


def edge(size, degree):
    """Bytes of a key and of one edge message of Construction 1, for 64-bit payloads."""
    pattern = r'%s-%d: .*?bytes: key (\d+), message (\d+)' % (size, degree)
    return map(int, re.search(pattern, read('edge/params.out'), re.S).groups())


def balance(size, degree):
    """Bytes of the advert and the answer of Construction 2, by number of parties."""
    rows = re.findall(r'^%s %d (\d+) (\d+) (\d+)$' % (size, degree), read('one-message-balance/sizes.out'), re.M)
    return {int(k): (int(advert), int(answer)) for k, advert, answer in rows}


# bytes per party of the late proof for committed pads, with binary trees
rows = [line.split() for line in read('committed-pads/sizes.out').splitlines()[1:]]
PADS = {int(r[0]): int(r[5]) for r in rows if r[1].split(',')[5] == '1'}


def last_win(ours, theirs, parties):
    """The largest k at which we upload less, with both uploads there and at the next k."""
    wins = [k for k in parties if ours(k) < theirs(k)]
    show = lambda k: 'k = %d: %.1f against %.1f kB' % (k, ours(k) / 1e3, theirs(k) / 1e3)
    if not wins:
        return 'never (%s)' % show(2)
    assert wins == list(range(2, wins[-1] + 1))
    return 'up to %s; %s' % (show(wins[-1]), show(wins[-1] + 1))


print('A Swoosh key: %d bytes for one role, %d for two' % (KEY, 2 * KEY))
# set, degree of the edge of Construction 1, degree of the inner edge of Construction 2, Swoosh keys
for size, degree, inner, keys in (('smaller', 256, 256, 2), ('smaller', 256, 256, 1), ('smaller', 2048, 2048, 1),
                                  ('larger', 2048, 4096, 1)):
    key, message = edge(size, degree)
    sizes = balance(size, inner)
    print('%s sets, edges of degree %d and %d, Swoosh keys: %d' % (size.capitalize(), degree, inner, keys))
    print('  Construction 1', last_win(lambda k: key + (k - 1) * message, lambda k: keys * KEY + KEY_PROOF + 8, range(2, 99)))
    print('  Construction 2', last_win(lambda k: sum(sizes[k]), lambda k: keys * KEY + 32 + PADS[k], range(2, 17)))
least = min(balance('smaller', d)[k][1] / PADS[k] for d in (256, 2048) for k in range(2, 17))
print('Least ratio of an answer of Construction 2 to the late proof, for k up to 16: %.2f' % least)
# Block sizes at Swoosh's modulus and binomial noise (eta = 1), and the last row against a key of twice the dimension
for n in (8192, 16384):
    print('Block size at dimension %d: %d' % (n, lwe_block(n, n, 2 ** 214 - 255, 0.5 ** 0.5)))
key, message = edge('larger', 2048)
sizes = balance('larger', 4096)
print('Larger sets against one key of twice the dimension')
print('  Construction 1', last_win(lambda k: key + (k - 1) * message, lambda k: 2 * KEY + KEY_PROOF + 8, range(2, 99)))
print('  Construction 2', last_win(lambda k: sum(sizes[k]), lambda k: 2 * KEY + 32 + PADS[k], range(2, 17)))
