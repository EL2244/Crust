"""Bytes that the wallet with tags reads, on the fixed list of table shapes (Sections 6 and 8).
A library for daily.py.  All sizes are in bytes; N counts memo entries and W recorded words in a window."""

from math import ceil, log2, sqrt

n = 2048  # ring degree, and columns in a panel
HEADER, PAYMENT, BLOCK = 1500, 2272, 2**21
WINDOW, EPOCH, DAY = 512, 4096, 1152  # blocks
U_PANEL = 2 * 5 * n * n  # the matrix U of a panel, at 16 bits an entry

# The tie (keyless-window-tie.md): a proof for a range, a proof for an epoch tree,
# and what each further range adds when a send joins the ties that it needs into one proof.
TIE = dict(range=64100, tree=69200, joined=4700)


def keys(k):
    """A key set for groups of k panels: 5 + 2(2k - 1) ring elements at 38 bits."""
    return (5 + 2 * (2 * k - 1)) * n * 38 // 8


def layout(R, per_slot, L, G, clear, k=4, extra=0):
    """A pass over R rows of L bytes in G slots, with per_slot rows in a slot."""
    u = ceil(37 + extra + log2(max(per_slot, 2))) / 2
    panels = G * L // n
    return dict(
        up=ceil(R * u / 8),
        hint=-(-panels // k) * n * 31 // 8,
        reply=G * L * 9 // 8,
        clear=clear,
        panels=panels,
        R=R,
        L=L,
        per_slot=per_slot,
    )


first = lambda x: x['up'] + x['reply'] + x['hint'] + x['clear']  # the first pass over a table
again = lambda x: x['up'] + x['reply']  # a later pass
fits = lambda mean, room: mean + 3 * sqrt(mean) <= room  # a bucket; the rest goes in the surplus

# Windows.  Tags: lg rows, slots, row bytes, lg rows under a cap node, new entries a row.  Bodies: lg rows, row bytes, payments a row.
SHAPES = dict(
    A=((13, 64, 768, 4, 17), (15, 16384, 6)),
    B=((15, 128, 896, 8, 17), (15, 32768, 13)),
    C=((15, 128, 896, 8, 18), (16, 32768, 13)),
    D=((15, 128, 896, 8, 18), (17, 32768, 13)),
)
# lg buckets, entries a bucket, lg buckets a row, row bytes
WORDS = [(13, 96, 1, 2048), (15, 96, 1, 2048), (16, 96, 1, 2048), (18, 96, 3, 8192)]
# lg rows, leaves of 3 words a row, row bytes, k
FILES = [(17, 16, 2048, 4), (17, 32, 3584, 8), (18, 32, 3712, 8), (18, 256, 25344, 8)]
# bits of tag and mark in the filter
X, X0 = 27, 15


def tables(N, W, rows=None):
    """The smallest shape that holds a window.  rows(L, s) counts the rows of Bodies; past shape D it takes several tables."""
    rows = rows or (lambda L, s: ceil(N / s))
    name = next((c for c, (t, b) in SHAPES.items() if N <= t[4] << t[0] and rows(b[1], b[2]) <= 2 ** b[0]), 'D')
    (lg, G, L, d, e), (lb, Lb, s) = SHAPES[name]
    R = -(-ceil(max(N, 1) / e) >> d) << d
    tags = layout(R, 2**lg * 8 // G, L, G, 32 * (R >> d))
    # a sorted nonce, Rice-coded, and the bits of tag and mark
    bits = 64 + 1.6 - log2(max(N, 1)) + X + X0
    copies = 1
    if rows(Lb, s) > 2**lb:
        Lb, s = 16384, 6
        copies = ceil(rows(Lb, s) / 2**17)
    Rb = -(-max(1, rows(Lb, s) // copies) >> 5) << 5
    # the blocks' roots, the cap and the boundaries
    clear = (16736 + 32) / copies + 32 * (Rb >> 9) + 0.3 * Rb
    bodies = lambda g: layout(Rb, Rb, Lb, g, clear)
    j, room, h, Lw = next(r for r in WORDS if fits(W / 2 ** r[0], r[1]))
    j -= h
    words = layout(2**j, 2**j, Lw, 8, 32 * 2 ** max(0, j - (Lw - (9 * room << h)) // 32))
    E = 8 * W  # words in an epoch
    lf, leaves, Lf, k = next(r for r in FILES if E // 3 // r[1] + 1 <= 2 ** r[0])
    Rf = E // 3 // leaves + 1
    prefixes = Rf * (32.2 - log2(max(E, 9)) + log2(4.2 * sqrt(3 * leaves))) / 8
    files = layout(Rf, 2**lf // 16, Lf, 128, 8192 + Lf + prefixes, k, 1)
    return dict(
        name=name,
        tags=tags,
        filter=N * bits / 8,
        bits=bits,
        bodies=bodies,
        copies=copies,
        words=words,
        files=files,
        k=k,
    )


def wallet(N, W, rows=None, tie=TIE):
    """The parts of a window's sync, a pass over an epoch tree, and a send."""
    t = tables(N, W, rows)
    b4, b2, c = t['bodies'](4), t['bodies'](2), t['copies']
    window = {
        'filter': t['filter'],
        'headers': WINDOW * HEADER,
        'Bodies': c * (first(b4) + again(b4)),
        'Tags': first(t['tags']),
        # the filter comes separately, with a tie of its own
        'key sets': 2 * keys(4),
        'ties': 2 * tie['range'],
    }
    tree = first(t['files']) + keys(t['k']) + tie['tree']
    closed = 4.5  # closed windows since the last epoch tree: 1 to 8
    send = (
        keys(4)
        + tie['range']
        + closed * (tie['joined'] + HEADER)
        # one range in 8 spans two epochs, and is read twice
        + (closed + 1 + 1 / 8) * first(t['words'])
        + keys(4) / 8
        + c * first(b2)
        # half a window, the tip's depth, and in a window's first 64 blocks the window before
        + (256 + 14 + WINDOW / 8) * HEADER
        + tree * 64 / EPOCH
    )  # in those 64 blocks, also an epoch tree just published
    return dict(t, window=window, tree=tree, send=send)


def load(r):
    """r payments a second, each with one memo entry and four words."""
    return int(r * 75 * WINDOW), int(4 * r * 75 * WINDOW)


def day(w, windows=DAY / WINDOW):
    return windows * sum(w['window'].values()) + w['tree'] * DAY / EPOCH + w['send']


def year(w):
    """Restoring a year: every window and every epoch tree."""
    return 365 * DAY * (sum(w['window'].values()) / WINDOW + w['tree'] / EPOCH)


def archive(w):
    """What a server keeps for a year of restores, which read no Words: the matrices U, and the rows."""
    kept = [(w['tags'], 1 / WINDOW), (w['bodies'](4), w['copies'] / WINDOW), (w['files'], 1 / EPOCH)]
    return tuple(
        365 * DAY * sum(f(x) * m for x, m in kept) for f in (lambda x: x['panels'] * U_PANEL, lambda x: x['R'] * x['L'])
    )


# Ways to fill the rest of every block, J bytes a window: added entries, added words, added rows of Bodies
JUNK = {
    'memos of 1 MB': lambda J: (J // 1824, 0, lambda L: J / 8192),
    'bundles of 4,095 actions': lambda J: (0, J // 72, lambda L: J / 9216),
    'bundles of 156 bytes': lambda J: (0, J // 156, lambda L: J / 156 * 5 / (L / 32 - 50)),
    'memos of 174 words': lambda J: (J // 5750 * 3, J // 5750, lambda L: J / 5750),
    'wide bundles between small ones': lambda J: (0, J // 9504 * 130, lambda L: J / 9504 * 4),
}


def junk(r, kind):
    N, W = load(r)
    a, b, f = JUNK[kind](WINDOW * BLOCK - N * PAYMENT)
    return wallet(N + a, W + b, lambda L, s: ceil(N / s + f(L)))
