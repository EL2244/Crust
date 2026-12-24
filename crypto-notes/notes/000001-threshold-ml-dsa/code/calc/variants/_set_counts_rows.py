"""The rows of proofs/glaze-set-counts.md, Tables 2 and 3, on the cost model and key check of _block_keys_model.py.
Form A is the early form and form B the late one."""
from _block_keys_model import *
from _set_counts import *

POOL, LANES, ETA = 16384, 2, Fr(9, 10)  # attempts of a pool at most, lanes of a pool, and the share of a nonce that a slot may take
Entry = namedtuple("Entry", "line key form ledger")
# format, T, N, h, form, two deviations, B, the level, the chain, the centred row's deviation, the bound U of the ledger, alpha, a_d, weights for several signers
ROWS = [Entry(Line(gr.Row(*{87: (gr.F87, gr.NARROW), 65: (gr.F65, gr.WIDE)}[f], t, n, t, *x, 11), dev0, True), Counted(t, n, h, alpha, a, many), form, ledger)
        for f, t, n, h, form, *x, dev0, ledger, alpha, a, many in (
    (65, 17, 25, 2, "B", 125000, 26000, 1020, 3993, 17, 50000, 12500, "89.64 75.65 2421", (244, 57, 5), (123608,)),
    (65, 17, 25, 3, "B", 125000, 26000, 981, 3844, 17, 50000, 14300, "59.26 94.86 297.2", (270, 39, 13), (87258, 8228, 9056)),
    (65, 17, 25, 2, "A", 115000, 25000, 1249, 3187, 15, 50000, 25600, "45.85 152.2 718.7", (280, 30, 18), (67000,)),
    (65, 17, 25, 3, "A", 115000, 25000, 1154, 2952, 14, 50000, 31600, "50.49 173.5 204.8", (290, 23, 21), (52452, 13199, 14526)),
    (87, 17, 25, 2, "B", 100000, 22000, 589, 2339, 12, 50000, 68500, "56.84 105 1035", (265, 42, 12), (92032,)),
    (87, 17, 25, 3, "B", 100000, 22000, 553, 2200, 12, 50000, 80200, "51.9 128.3 222.4", (282, 29, 18), (67684, 11023, 12132)),
    (87, 17, 25, 2, "A", 100000, 22000, 647, 1685, 11, 50000, 139000, "44.18 183.6 674.3", (285, 26, 20), (57558,)),
    (87, 17, 25, 3, "A", 100000, 21500, 603, 1574, 10, 55000, 147100, "50.35 192.1 200.9", (293, 21, 22), (49265, 13654, 15027)),
    (65, 13, 19, 2, "B", 115000, 24000, 763, 2630, 13, 50000, 41700, "22.32 47.81", (63, 10), (133714,)),
    (65, 13, 19, 2, "A", 110000, 23000, 900, 1829, 11, 40000, 88700, "47.17 33.03", (54, 16), (210859,)),
    (65, 17, 25, 3, "A", 120000, 21000, 1297, 3305, 15, 0, 23000, "50.33 172.2 204", (290, 23, 21), (52889, 13136, 14458)),
    (87, 17, 25, 3, "A", 100000, 18500, 735, 1906, 11, 0, 105700, "50.28 191.6 200.6", (293, 21, 22), (49404, 13634, 15006)))]
peak = lambda fmt: ceil(fmt.tau + fmt.spread * sqrt(128))
attempts = lambda e: 2.0 ** 72 if e.form == "B" else float(POOL * comb(e.key.n, e.key.t))


def budget(e, lives=1):
    """For each of the two widths of the key: the precisions of the copies, less four squared steps in each variance, and of all releases and slots."""
    r, v = e.line.row, variances(e.line)[0]
    return [(e.key.budget(w / 1000), lives * e.key.leak()[0] * (e.ledger + LANES * peak(r.fmt) / ETA) * Fr(w, 1000) ** 2 / x) for w, x in zip(r.widths, v)]


def calls(e):
    """The mean numbers of calls and of signatures from one pool."""
    _, _, a, passes, block = price(e.line)
    n = POOL // block * (1 - (1 - 1 / (a * passes)) ** block)
    return n, n * passes
