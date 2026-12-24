# Sizes of cells, tapes and cell keys (Section 5), and wires of the predicates (Section 9), from the formulas of
# Definitions 40 and 43 of the fault-extraction page and of tool (E) of the LWE construction.
from math import log2


def width(lam):
    """The least w with 2^w > 4 B_out in dimension lam."""
    w = 1
    while not 2 ** w > 8 * (lam * w) * ((lam + 1) * w) * w * 2 * lam:
        w += 1
    return w


def wheel_width(lam, ns):
    """log2 of the modulus of the wheel keys."""
    k = 1
    while not 2 ** k >= 8 * ((lam + 1) * k * ns + 3) * (lam + 1) * k * 2 * lam:
        k += 1
    return k


for lam in 32, 128:
    w = width(lam)
    kappa, ns, L = (lam + 1) * w, lam * w, 2 * lam
    k = wheel_width(lam, ns)
    # Boot fills a table of q n_s entries. Each multiplies a matrix of (lam + 1) kappa entries of w bits by a bit vector,
    # with one AND gate for each bit of the matrix. The adders are not counted.
    boot = 2 ** w * ns * (lam + 1) * kappa * w
    print(f'lambda {lam}: q 2^{w}, wheel modulus 2^{k}')
    print(f'  wires of one Boot 2^{log2(boot):.1f}, and of one Boot evaluated with a Boot for each gate 2^{2 * log2(boot):.1f}')
    for delta in 1, 2 ** 20, 2 ** 60:               # bits in a pair of elements; 1 gives a lower bound
        la = L * delta * kappa
        lb = 25 * L * L * la
        wa, wb = width(la), width(lb)
        ka, kb = (la + 1) * wa, (lb + 1) * wb
        cell = lambda l: l + lb * wb + -(-l // (L * wb)) * wb
        tape, l = cell(delta + 1), 0                # l is the longest payload of a cell
        for j in range(lam):
            payload = 1 + cell(delta) + cell(tape)
            l, tape = max(l, payload), (lam + 1) * k + cell(payload)
        columns = l * ka + 3 * (lb + l) * wb
        B0 = 2 ** (wb - wa) * ns * ka * 2 * la + columns * 2 * lb
        assert tape < 9 * lam * kb and l <= 5 * L * kb          # a tape fits in a cell
        assert 2 ** wb > 4 * L * wb * B0                        # the rounding of a cell is correct
        assert wa <= wb <= 4 * wa <= wa * wa and columns <= 3 * kb + lb * wb * kb * wb
        print(f'  delta 2^{log2(delta):.0f}: tape {tape / (lam * kb):.2f} lambda kappa_b bits, payload {l / (5 * L * kb):.2f} of the capacity,'
              f' matrices W_j of one key 2^{log2(l * (l + lb) * ka * wb):.1f} bits')
