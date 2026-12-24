# Sizes of the Ligero instance (Lemma 8; Section 2 of notes/quantum-proofs/logged-pcd-quantum-lemmas.md).
# A slot has kb rows of bits, kh blocks of ten rows for the sponge, and km triples of rows for other products.
from math import ceil, log2

CELLS_PER_PERM = 12 * 320  # a block holds five state bits and five products in each column
S, NBAR, PORTS = 2, 1, 16  # slots, children in a slot, ports
GRIND = (10, 16, 10)  # grinding bits in the three rounds
LOG_EPS = 128  # 2^-b eps <= 2^-128 in every round


def rows(kb, kh, km, s=S):
    """Rows and triples of a proof."""
    return s * (kb + 10 * kh + 3 * km), s * (kb + 5 * kh + km)


def check_cost(k0, kb, kh, km, kappa, k2, w, s=S, ports=PORTS):
    """Bits of a body, and the permutations and other products of the circuit for Check."""
    k1, trp = rows(kb, kh, km, s)
    depth = (8 * k0).bit_length() - 1
    perms = lambda bits: ceil((bits + 2) / (1600 - w))
    msgs = (w + ports * kappa, k0 * kappa, 6 * s * k0 * kappa)
    bits = sum(msgs) + k2 * (depth + k1 * kappa + depth * w)
    nperm = sum(map(perms, msgs)) + k2 * (perms(k1 * kappa) + depth * perms(2 * w))
    column = (k0 - 1) + 2 * s * (3 * k0 - 1) + (k1 - 1) + k1 + 2 * trp + s * kb + depth * w
    return bits, nperm, k2 * column + s * ports


def fit(k0, w, hashed=True):
    """The least layout whose slots hold NBAR checks and k0 spare products, or None.
    With hashed=False the hash costs nothing, and the word holds field elements in place of bits."""
    k2 = ceil((LOG_EPS - GRIND[2]) / log2(8 / 5))
    kb = kh = km = 0
    while True:
        k1, trp = rows(kb, kh, km)
        if k1 > 2**40:
            return None
        kappa = LOG_EPS - GRIND[0] + ceil(log2(max(k1, 1) * 8 * k0))
        bits, nperm, prod = check_cost(k0, kb, kh, km, kappa, k2, w)
        entries = bits if hashed else ceil(bits / kappa)
        new = (
            ceil(NBAR * entries / k0),
            ceil(NBAR * nperm * CELLS_PER_PERM / k0) if hashed else 0,
            ceil(NBAR * prod / k0) + 1,
        )
        if new == (kb, kh, km):
            break
        kb, kh, km = new
    depth = (8 * k0).bit_length() - 1
    linear = S * NBAR * (19200 * nperm * hashed + 2 * prod + (3 + k2) * w + 2 * S + (1 + 2 * S + depth) * k2)
    return dict(
        k0=k0,
        k1=k1,
        k2=k2,
        kb=kb,
        kh=kh,
        km=km,
        kappa=kappa,
        w=w,
        depth=depth,
        bits=bits,
        perms=nperm,
        prod=prod,
        constraints=linear + trp * k0,
        # native values: one table of weights for each row, triple and row of bits, read at k2 points
        native=k2 * k0 * (k1 + trp + S * kb),
    )


def best(w, hashed=True):
    fits = [f for f in (fit(2**e, w, hashed) for e in range(8, 32)) if f]
    return min(fits, key=lambda f: f["bits"])


def show(f, d=64):
    print(
        "k0 2^%d k1 %d (kb %d kh %d km %d) k2 %d kappa %d w %d: body %.3g bytes, wires 2^%.1f, permutations 2^%.1f, "
        "products 2^%.1f, wires a slot per bit of a body %.1f; constraints 2^%.1f, native products 2^%.1f; "
        "path of %d proofs: 2^%.1f coefficients, 2^%.1f products"
        % (
            log2(f["k0"]),
            f["k1"],
            f["kb"],
            f["kh"],
            f["km"],
            f["k2"],
            f["kappa"],
            f["w"],
            f["bits"] / 8,
            log2(f["k0"] * f["k1"]),
            log2(f["perms"]),
            log2(f["prod"]),
            f["k0"] * f["k1"] / S / f["bits"],
            log2(f["constraints"]),
            log2(f["native"]),
            d + 1,
            log2((d + 1) * f["constraints"]),
            log2((d + 1) * f["native"]),
        )
    )


if __name__ == "__main__":
    W = 576  # digest and capacity; bound_digits.py shows that this is enough
    print("every row length that fits, sponge with digest and capacity %d:" % W)
    for e in range(8, 28):
        f = fit(2**e, W)
        if f:
            show(f)
    print("shortest body:")
    show(best(W))
    print("shortest body with 256-bit digest and capacity:")
    show(best(256))
    print("shortest body if hashing cost nothing:")
    show(best(W, hashed=False))
