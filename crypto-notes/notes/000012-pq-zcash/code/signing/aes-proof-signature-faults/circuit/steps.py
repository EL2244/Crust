# python3 steps.py > steps.out : how many checks fit in the steps of the recursive design, in one table with one appendix,
# and the steps after approval.
import os
import re

HERE = os.path.dirname(os.path.abspath(__file__))


def layout(name):
    """The design's circuits: the room for hash calls, and for each circuit the calls of its frame and of its relation,
    and its constraints (products, linear equations, dot products)."""
    rows = {}
    for line in open(HERE + '/../../../shared/recursive-proof/circuits-%s.out' % name):
        m = re.match(r' *(pay|null|sgx|rl) +\d+: \[(.*)\]', line)
        if m:
            rows[m[1]] = tuple(map(int, m[2].split(',')))
    return rows['rl'][0], {k: c[1:6] for k, c in rows.items()}


LAYOUT = {'81 kB': layout('seeded'), '128 kB': layout('cube-root')}
CHECKS = {'pay': 0, 'null': 2, 'sgx': 1, 'rl': 1}   # checks of the hash signer in each
HASH_SIGNER = 1663 + 1   # its verifier, and the hash of key and message, which our circuit counts among its own calls
SEAT = 6                 # opening that hash, the leaf and four steps up the tree of keys
KIND = 16384             # constraints of each kind; a linear equation can also be written as a product by 1

laid = {}                # laid[set][g] = calls, products, linear equations, dot products, for suite C and suite P
for suite, path in (('', '/run.out'), (', suite P', '/../../aes-proof-signature-blake3/circuit-p/run.out')):
    for line in open(HERE + path):
        m = re.match(r'(\w+) (\d+) ops .* calls (\d+) .* file rows mul (\d+) lin (\d+) dot (\d+)', line)
        if m:
            laid.setdefault(m[1] + suite, {})[int(m[2])] = tuple(map(int, m.groups()[2:]))


def table(name, g):
    """One table of g checks: laid out where run.out has it, else on the line through the smallest and the largest."""
    c, top = laid[name], max(laid[name])
    return c[g] if g in c else tuple(round(a + (g - 1) * (b - a) / (top - 1)) for a, b in zip(c[1], c[top]))


def fit(name, room):
    return max(g for g in range(64) if g == 0 or table(name, g)[0] + SEAT * g <= room)


def steps(signers, release, first, further):
    """Steps after approval: the release step, and if it is too small, counting steps and one merge."""
    rest = signers - release
    return 1 if rest <= 0 else 3 + max(0, -(-(rest - first) // further))


for variant, (total, circuits) in LAYOUT.items():
    room = {k: total - c[0] - c[1] + CHECKS[k] * (HASH_SIGNER + SEAT) for k, c in circuits.items()}
    signer = [x // 2 for x in circuits['null'][2:]]   # constraints of one check of the hash signer
    print(variant, 'variant: calls open to checks and their seats', room)
    for name in laid:
        row = []
        for k in ('null', 'sgx', 'rl'):
            g = fit(name, room[k])
            rows = [a - CHECKS[k] * s + t for a, s, t in zip(circuits[k][2:], signer, table(name, g)[1:])]
            assert rows[0] <= KIND and rows[2] <= KIND and sum(rows) <= 3 * KIND
            row.append('%s %d (%d calls%s)' % (k, g, table(name, g)[0] + SEAT * g, ', linear equations spill' * (rows[1] > KIND)))
        print('  %-15s' % name, ', '.join(row))
    signers = (1, 2, 3, 4, 5, 7, 8, 16)
    print('  signers        ', *signers)
    print('  hash signer    ', *(steps(n, 1, 2, 1) for n in signers))
    for name in ('short', 'fast'):
        print('  %-15s' % name, *(steps(n, *(fit(name, room[k]) for k in ('rl', 'null', 'sgx'))) for n in signers))
    print('  verifying one child takes %d calls; pay takes %d' % (circuits['rl'][0] - circuits['pay'][0], sum(circuits['pay'][:2])))
    # The calls that approve groups in a combined step are at most those of rl's relation less its check: a sixteenth of
    # them and 16 more for one group, or all of them for 16 groups.
    rest = circuits['rl'][1] - HASH_SIGNER - SEAT
    for groups, s in ((1, -(-rest // 16) + 16), (16, rest)):
        print('  pay with approvals for %d groups (at most %d calls): %d short, %d fast'
              % (groups, s, fit('short', room['pay'] - s), fit('fast', room['pay'] - s)))
