# honest_work.py: the honest work that counts in T, in steps. A step lasts as long as one call of the permutation of H.
# Times come from times.out and the design's scan.out, counts of calls from request_calls.out and the approval proof's
# test, the rest from the caps of rule V10.
# WORK holds the rounded values that the other scripts take. Those for scans are the nearest powers of two, and the
# others lie above the estimates.
import os, re, sys
from math import log2 as lg

HERE = os.path.dirname(os.path.abspath(__file__))
read = lambda name: open(os.path.join(HERE, name)).read()
number = lambda pattern, text: float(re.search(pattern, text).group(1))

WORK = dict(
    chain=68,
    queries=62,
    approval=18,
    approval_calls=12.3,
    reply=15,
    reply_calls=9.5,
    action=12,
    payment=25,
    payment_queries=21.4,
    scan_low=78,
    scan_high=83,
    trial=11,
)


def reader(levels):
    """Products in the field that reading one block proof takes, counted as in ../../short-proofs/flat-block-proof/reader.py.
    A level is (words in a column, dimension, columns, agreement, wrong columns allowed, samples if it is the last)."""
    product = lambda n: 3 * n * lg(2 * n)
    total = 0
    for w, k, n, A, J, p in levels:
        piece = 1
        while -(-n // piece) * (k + 2 * J - 1) >= A:
            piece *= 2
        # the test on all columns
        total += n * w * (2 * lg(p) + 32) if p else n * (16 * w + 70 + lg(k) / 2)
        total += (
            4 * w * (piece * lg(piece) + lg(J) * product(2 * J) + product(k))
            + piece * lg(piece) ** 2
            + 16 * lg(J) * product(2 * J)
        )
    return total


def shapes():
    sys.path.insert(1, HERE + '/../logged-design/seal-shapes')
    import rounds

    for line in read('../../shared/logged-design/seal_shapes.txt').split():
        a, levels = list(map(int, line.split(','))), []
        for i in range(a[3]):
            w, nco, t, gq, gf, p, t3, _, lk, lm, H, gz, D, aa, A, r = a[4 + 16 * i : 20 + 16 * i]
            if i + 1 == a[3]:
                levels.append((w, H << lm, nco << lk, A, rounds.JE, p))
            else:
                j1 = rounds.inner(133, w, lm, H, nco << lk, t, gq, gf, t3, gz)['j1']
                levels.append((w, H << lm, nco << lk, A, j1 + rounds.cl(w) * r, 0))
        yield a[0], levels


if __name__ == '__main__':
    times, calls, test = read('times.out'), read('request_calls.out'), read('../logged-design/chain/approval/test.out')
    own = number(r'8 at a time: ([\d.]+) ns', times) * 1e-9
    # the rate in ../../quantum-proofs/quantum-ledger-reductions-set/honest-work; a faster call counts more steps
    step = min(own, 2.0**-25.7)
    steps = lambda seconds: seconds / step

    def line(what, value, key=None):
        print('%-86s 2^%.1f' % (what, lg(value)) + (', taken as 2^%g' % WORK[key] if key else ''))
        assert not key or lg(value) < WORK[key] + (0.5 if key in ('trial', 'scan_low', 'scan_high') else 0.05), what

    print(
        'a step: %.1f ns, or 2^%.1f a core-second; a call in steps.cpp takes %.1f ns'
        % (step * 1e9, lg(1 / step), own * 1e9)
    )

    print('\nApprovals')
    # the count of Appendix B, above the counted calls
    tests = lambda n: 48 + 9 * n + 135 * (n - 1)
    for n, h, kem in re.findall(r'request of (\d+) actions:.* H (\d+), KEM (\d+)', calls):
        assert int(h) + int(kem) <= tests(int(n))
    prove, check = number(r'prove (\d+)', test), number(r'check (\d+)', test)
    action = steps(number(r'one more action of a request: ([\d.]+) us', times) * 1e-6)
    t_prove, t_reply = (
        steps(number(x + r': ([\d.]+) ms', times) * 1e-3) for x in ('approval proof', 'simulated reply')
    )
    line('testing one more action of a request, steps', action, 'action')
    line('approval of three actions, calls', prove + tests(3), 'approval_calls')
    line('approval of three actions, steps', t_prove + 2 * action, 'approval')
    line('simulated reply to three actions, calls', check + tests(3), 'reply_calls')
    line('simulated reply to three actions, steps', t_reply + 2 * action, 'reply')
    line('approval of 4,095 actions, calls', prove + tests(4095))
    line('approval of 4,095 actions, steps', t_prove + 4094 * action)
    run = 2.0**64 * (2.0 ** WORK['approval'] + 14 * 2.0 ** WORK['action'])  # as quantum.py charges them
    line('qubits kept on 2^64 approvals of 16 actions, at 1,600 a step', 1600 * run)

    print('\nA full chain: 2^25 blocks, each with two groups for every three of its 2^14 inputs, and 64 block proofs')
    blocks = 2.0**25
    groups, nodes, seals = blocks * 2**14 * 2 / 3, blocks * (2**14 * 2 / 3 + 256), blocks * 64
    # Seconds, above the times in Appendix B of the design: a group proof at K = 256 and 512, a merge proof, a group's
    # share of a block proof
    usual, group, merge, seal = map(steps, (0.5, 0.8, 0.3, 0.1))
    line('groups', groups)
    line('a whole payment: group proof at K = 256 and approval, steps', usual + t_prove + 2 * action, 'payment')
    made = groups * (group + t_prove + 2 * action + seal) + nodes * merge + blocks * steps(8)
    line('proving every group, as many merge proofs as V10 allows, block proofs, 8 s of checks a block', made)
    worst = max((reader(levels), sites) for sites, levels in shapes())
    line('reading one block proof, products, at the worst shape (%d sites)' % worst[1], worst[0])
    line('reading all block proofs, products', seals * worst[0])
    line('in all, a product counted as a step', made + seals * worst[0], 'chain')
    grind = lambda bits: sum(2.0**b for b in bits)  # grinding bits of S10
    q_group, q_node = grind((18,) * 6 + (20,)), grind((10, 20, 14, 14, 14, 9, 18, 17))
    line('queries for challenges, one group with its own stub and an approval proof', q_group + 3, 'payment_queries')
    line('queries for challenges, the whole chain', groups * (q_group + 3) + nodes * q_node, 'queries')

    print('\nScans by 2^30 accounts, eight keys on each part')
    part = steps(number(r'one part under eight keys: ([\d.]+) us', read('../logged-design/scan/scan.out')) * 1e-6)
    line('one trial, steps', part / 8, 'trial')
    forty = 40 * 365.25 * 86400 / 75 * 910
    line('forty years of full blocks of reference payments, payments', forty)
    line('their scans, one part a payment, steps', 2.0**30 * forty * part, 'scan_low')
    line('a full chain, 2^39 parts, steps', 2.0**30 * 2.0**39 * part, 'scan_high')
    line(
        'a full chain, 2^39 parts, calls',
        2.0**30 * 2.0**39 * (number(r'scan of.* H (\d+)', calls) + number(r'scan of.* KEM (\d+)', calls)),
    )
