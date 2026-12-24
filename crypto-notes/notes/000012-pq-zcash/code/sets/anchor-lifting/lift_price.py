# The price of the lift (Sections 6 and 7): changes in on-chain bytes per payment against the logged design, and extra
# work.
from inputs import *

FORM = 1  # bytes: d1 gains two, and the core loses one (15 bits of l out, e mod 2 and p in)
SHOWN = 2  # bytes: an unlifted octet shows l mod 2^15
LIFT_LOG = 426  # bytes: the lift proof's stub of seven 60-byte digests, and six for its window and type
# A thin class adds entries to the inner products of step 2 of S4. At each of four depths that is at most one more cross
# round (two field elements and a nonce, 34 bytes) and three more elements in the closing
THIN = 4 * (34 + 3 * 16)
# first stage: sl, rt, l and two paths of depth 40 join the encrypted witness
WITNESS = 32 + 64 + 4 + 2 * 40 * 64
# calls of a first-stage full item: af, the anchor check, and the longer ciphertext
FULL = 1819 + 1 + 1 + ceil(WITNESS / 136)
lines = lambda n: 512 if n <= 512 else 1024


def lifted2(n, pulled, p=None):  # second stage, the lift proof in a slot; pulled: beside one pulled top
    if p is None:
        return (1 - PI) * lifted2(n, pulled, 0) + PI * lifted2(n, pulled, 1)
    if pulled:
        T, nodes, batches = tree(n, 'all')
    else:
        T, nodes, batches = [(8, None)] * n, 0, 0
        while len(T) > 3:
            T, a, b = mg(T, 1)
            nodes, batches = nodes + a, batches + b
    T, a, b = mg(T + [(8, None)], 1)
    nodes, batches, k = nodes + a, batches + b, len(T)
    log = (
        nodes * N4
        + 513 * batches
        + nodes * max(0, 1 - 128 / max(batches, 1))
        + (batches > 127)
        + 6.5
        + k
        + (nodes > 12)
        + LIFT_LOG
    )
    heads = n * (HEAD_ITEM + 1 + 2 * p)
    four = log + 3 + size(heads + sum(TOP4 + 8 * cl(d) for w, d in T), [0, 0, 0, 0, 0, 1, lg(k), 0])
    one = log + 385 + k * N1 + 3 + size(heads + k * (TOP1 + 6 * cl(lg(k))), [0, 0, 0, 0, 1, 0, lg(k), 0])
    return min(four, one)


def lifted1(n):  # first stage, the lift proof as a thin full item
    calls = LIFT[lines(n), 1]['calls']
    groups = n * FULL if n < 3 else n * -(-FULL // 64) * 64
    return 10 + LIFT_LOG + THIN + size(groups + calls, [n == 1, n == 2, n > 2, (n > 2) * lg(n), 0, 0, 0, 1])


base2, base1 = lambda m: merged(m, S['N'], 'all'), lambda m: direct(m, S['Q'])
ROWS = {
    'second stage, lifted in own tree': lambda m: lifted2(m, 0) - base2(m) + FORM * m,
    'second stage, lifted on a pulled top': lambda m: lifted2(m, 1) - base2(m) + FORM * m,
    'second stage, unlifted': lambda m: merged(m, dict(S['N'], h=HEAD_ITEM + 2, c=1771), 'all')
    - base2(m)
    + (FORM + SHOWN) * m,
    'first stage, lifted': lambda m: lifted1(m) - base1(m) + FORM * m,
    'first stage, unlifted': lambda m: direct(m, dict(S['Q'], c=FULL)) - base1(m) + (FORM + SHOWN) * m,
}
ROWS = {name: lru_cache(None)(f) for name, f in ROWS.items()}
NS = ((910, 90), (300, 40), (75, 12), (16, 3), (5, 1), (2, 0), (1, 0))
print('bytes per payment without the lift, at payments per block', [n for n, w in NS])
for name, f in (('second stage', base2), ('first stage', base1)):
    print(' ' + name, [round(S['N']['f'] + f(n) / n) for n, w in NS])
print('change in bytes per payment')
for name, f in ROWS.items():
    print(' ' + name, [round(mean(f, n, w), 1) for n, w in NS])
for a, b in (
    ('second stage, lifted in own tree', 'second stage, unlifted'),
    ('second stage, lifted on a pulled top', 'second stage, unlifted'),
    ('first stage, lifted', 'first stage, unlifted'),
):
    d = [n for n in range(8, 901) if mean(ROWS[a], n, n // 8) > mean(ROWS[b], n, n // 8)]
    print(
        a + ': costs more than unlifted at all sizes up to',
        next(n for n in range(8, 902) if n not in d) - 1,
        'and at none above',
        d[-1],
    )
print(
    'second stage, block prover with a pulled top: seconds without the lift; lift proof, one more merge; extra work; extra calls from longer heads'
)
for n in (910, 75, 16):
    t, parts = block_s(TOP1 + HEAD_ITEM * n), (LIFT[lines(n), 0]['s'], MERGE4)
    print(
        ' %d payments: %.2f; %.2f, %.2f; %.0f%%; %.0f%%'
        % (n, t, *parts, 100 * sum(parts) / t, 100 * n / (TOP1 + HEAD_ITEM * n))
    )
L = LIFT[1024, 1]
print(
    'first stage: %d more bytes in a group witness, %d calls in a full item, thin class at most %d bytes'
    % (WITNESS, FULL, THIN)
)
print(
    'groups in one block proof: %d without the lift, %d with it'
    % (2**21 // (-(-1819 // 64) * 64), 1024 if 1024 * -(-FULL // 64) * 64 + L['calls'] <= 2**21 else 0)
)
# rows of a group proof at K = 256; a call that squeezes the stream takes six more
ROWS256 = 832 + 8 * 256 * 23
print(
    'a block at the caps of V10 (8,192 groups, 64 lift proofs): calls to check +%.1f%%, rows to prove +%.1f%%'
    % (
        100 * ((8192 * FULL + 64 * L['calls']) / (8192 * 1819) - 1),
        100 * (6 * ceil(WITNESS / 136) / ROWS256 + 64 * L['rows'] / (8192 * ROWS256)),
    )
)
