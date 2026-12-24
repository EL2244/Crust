"""Parameters, error terms, byte counts and figures at scale for the gray-box pool.

The names are the page's. Exponents of error terms are rounded up, so that 2^x is an upper bound;
thresholds in queries are rounded to the nearest tenth of a bit.
"""

from dataclasses import dataclass
from math import ceil, comb, floor, log2

from prototype_bytes import log_binomial, shared_bytes

ROW_CELLS = 1128  # cells of a row, before the copies of the top bits
R_W = 2**20  # window of records
Z_Q = 24  # grinding bits of the query challenges of Sigma


@dataclass
class Profile:
    name: str
    bits: int  # epsilon = 2^-bits, and |L| = 2^bits
    nu: int  # bits of a digest
    w_a: int
    w_e: int
    w_n: int

    L = property(lambda p: p.bits // 8)  # bytes of an element of L
    digest = property(lambda p: p.nu // 8)
    note = property(lambda p: 8 * (p.w_e + 1))  # bytes of a note commitment
    nullifier = property(lambda p: 8 * p.w_n)
    # AES blocks of G_1 to G_4
    blocks = property(lambda p: (ceil(p.w_a / 2) + 2, ceil((p.w_e + 1) / 2), ceil(p.w_n / 2), 2))


@dataclass
class Shape:
    log_R: int
    folds: tuple
    D_e: int
    log_contraction: int  # log2 of the number of elements of the posted contraction


P1 = Profile("P1", 128, 256, 16, 14, 4)
P2 = Profile("P2", 256, 384, 16, 16, 7)
LARGE = Shape(32, (32, 32, 16), 18, 13)
SMALL = Shape(26, (16, 8, 8), 16, 9)


def up(x):
    return ceil(x * 10 - 1e-9) / 10


def log_sum(*exponents):
    top = max(exponents)
    return top + log2(sum(2.0 ** (e - top) for e in exponents))


class ParameterSet:
    """The least t, and for it the least tau, that keep every term of epsilon below 2^-target."""

    def __init__(s, p, shape, log_n, z_x, log_domain=15, target=None):
        s.p, s.shape, s.log_n, s.z_x, s.n = p, shape, log_n, z_x, 2**log_n
        target = target or p.bits
        s.z_chi = log_n + 16
        cells_L = p.L // 2
        pads = sum(A - 1 for A in shape.folds)
        s.D = max(17, shape.D_e + 1)
        # A row of the program rectangle holds a key, its schedule and two blocks.
        s.program_rows = 2 * sum(ceil(b / 2) for b in p.blocks[:3]) + 1
        # Other cells. An input: a, M, chi, V, the low index bits, the dummy bit and the pads.
        # An output: a'', M'', the bits and four partial products. Then 104 cells for copies.
        per_input = 4 * (p.w_a + p.w_e + 1 + p.w_e + 1) + shape.log_R - shape.D_e + 1 + pads * cells_L
        per_output = 4 * (p.w_a + p.w_e + 1) + 52 + 16
        s.other_cells = 2 * per_input + 2 * per_output + 104
        s.m = s.program_rows + ceil(s.other_cells / ROW_CELLS)
        s.cells = ROW_CELLS + 2 * shape.D_e
        s.t = 8
        while True:
            s.N = s.t * (2**log_domain // s.t)
            s.ell = s.cells + (s.D + 1) * cells_L + s.t + 1
            s.tau = 1
            while s.multiplier_term() > -target:
                s.tau += 1
            if s.query_term() <= -target:
                break
            s.t += 1
        grind = lambda count: max(0, ceil(log2(s.n * count) + target - p.bits))
        s.z_folds = [grind(A - 1) for A in shape.folds]
        s.z_beta, s.z_alpha = grind(2), grind((s.D + 1) * s.m)

        s.wallet_data = 2 * (p.note + p.nullifier) + 32 + 14 + 12
        s.slot = s.wallet_data + s.t * (2 * s.m + p.L + 8)
        s.long = 8 * (s.ell + s.tau) + p.L * (s.ell + (s.D + 1) * s.m + 1 + 2 * pads)
        s.paths = s.t * (log2(s.N / s.t) + 1) * p.digest
        s.F_J = 2**shape.D_e * p.L
        s.no_table = s.slot + s.long + s.paths / s.n
        s.clear = s.no_table + s.F_J / s.n
        s.two_contractions = s.no_table + 2 * 2**shape.log_contraction * p.L
        s.upload = s.N * p.digest + s.long + s.slot
        s.download = s.F_J + 8 * (s.m + p.L // 8) * (s.tau + 1)  # F_J and the multipliers
        s.wires = s.ell + s.tau + 2 * pads + (s.D + 1) * s.m + 1 + s.ell

    # The terms of epsilon in Section D, as exponents of 2.
    def multiplier_term(s):
        return s.log_n + log_binomial(s.N, s.ell + 2 * s.tau + 1) - 64 * (s.tau + 1)

    def query_term(s):
        return s.log_n - s.z_x + s.t * log2((s.ell + 3 * s.tau + s.t) / s.N)

    def terms(s):
        p, n = s.p, s.log_n
        return {
            "address": 767.1 - 64 * p.w_a,
            "multipliers": s.multiplier_term(),
            "record": n + 770 - s.z_chi - 64 * p.w_e,
            "lookup": n - s.z_chi - p.bits,
            "folds": max(n + log2(A - 1) - z - p.bits for A, z in zip(s.shape.folds, s.z_folds)),
            "beta": n + 1 - s.z_beta - p.bits,
            "alpha": n + log2((s.D + 1) * s.m) - s.z_alpha - p.bits,
            "query points": s.query_term(),
            "mixing": n + log_binomial(s.N, s.ell + 2 * s.tau) - p.bits * (s.tau - 1),
        }

    def compressed(s, unique=False):
        shared, choice = shared_bytes(
            log_n=s.log_n,
            bits=s.p.bits,
            L=s.p.L,
            digest=s.p.digest,
            m=s.m,
            ell=s.ell,
            tau=s.tau,
            t=s.t,
            N=s.N,
            D=s.D,
            cells=s.cells,
            folds=s.shape.folds,
            D_e=s.shape.D_e,
            contraction=2**s.shape.log_contraction,
            z_q=Z_Q,
            unique=unique,
        )
        return s.slot + shared / s.n, choice


def sketch_bytes(p, shape, log_posted):
    """One element of L for each word of the records that are combined into one posted element."""
    return 2 ** (shape.log_R - log_posted) * (2 * p.w_e + 2) * p.L


def item_counts(log_n=10, extra_bits=0, window=R_W):
    """log2 of C and of C-bar."""
    C = log2(2 * 2**log_n * (window + 1))
    return C, C - (log_n + 16 + extra_bits)


def quantum_supply(bits, nu):
    """log2 q at which 6 q^2 epsilon and 12 q^3 2^-nu reach 1."""
    return (bits - log2(6)) / 2, (nu - log2(12)) / 3


def bounds():
    print("== Bounds (What we prove; Theorems 2 to 5)")
    C, Cbar = item_counts()
    print(f"items: C = 2^{C:.6f}, C-bar = 2^{Cbar:.6f}")
    for p in (P1, P2):
        K = 64 * p.w_n
        square, linear, quantum = 2 * Cbar - K - 1, C + Cbar - K - 1, C + Cbar - K
        by_error, by_collision = quantum_supply(p.bits, p.nu)
        print(f"{p.name}: AES blocks of G_1..G_4 {p.blocks}, in the circuit {2 * sum(p.blocks[:3]) + p.blocks[3]}")
        print(f"  event 7: Q^2 2^{up(square)} + Q 2^{up(linear)}; quantum 6 q^2 (q+1) 2^{up(quantum)}")
        print(
            f"  event 7 alone reaches 1 at 2^{-square / 2:.1f} classical, 2^{(-quantum - log2(6)) / 3:.1f} quantum queries"
        )
        print(
            f"  quantum supply bound: error term reaches 1 at 2^{by_error:.1f}, collision term at 2^{by_collision:.1f}"
        )
        lo, hi = 0.0, 200.0
        for _ in range(60):  # 6 q^2 max(epsilon + (q+1) C C-bar / |K|^w_n, 2 q 2^-nu) = 1
            q = (lo + hi) / 2
            total = log2(6) + 2 * q + max(log_sum(-p.bits, q + quantum), q + 1 - p.nu)
            lo, hi = (q, hi) if total < 0 else (lo, q)
        print(f"  quantum bound with event 7 included reaches 1 at 2^{lo:.1f}")
        g1, g2, g3, _ = p.blocks
        per_call = ceil(log2(max(comb(g1, 2), 2 * comb(g2, 2)))) - 128
        print(
            f"  switching: address {comb(g1, 2)}, session 2*{comb(g2, 2)} (units of 2^-128), so q_w 2^{per_call};"
            f" nullifier keys rho^2 2^{log2(g3**2 / 2) - 128:.0f}"
        )
        print(
            f"  privacy: q_w 2^{up(log_sum(per_call, -64 * (p.w_e - 1)) + 1e-6)};"
            f" birthday term 2^{64 + log2(g3**2 / 2) - 128:.0f} at R = 2^32, 2^{80 + log2(g3**2 / 2) - 128:.0f} at 2^40"
        )
        print(
            f"  spend authority: Q 2^{up(log_sum(1 - p.bits, linear) + 1e-6)}"
            f" + Q^2 2^{up(log_sum(-p.nu, up(square)))}"
        )
    _, Cbar5 = item_counts(extra_bits=5)
    print(
        f"P1 with 5 more bits in z_chi: event 7 reaches 1 at 2^{(257 - 2 * Cbar5) / 2:.1f}, for 2^31 hashes per batch"
    )
    print(f"P1 with one word less in E: record term 2^{10 + 770 - 26 - 64 * (P1.w_e - 1)}")
    bits, nu = 256 + log2(6), 384 + log2(12)
    w_a = ceil((767.1 + bits) / 64)
    print(
        f"for 2^128 quantum queries: epsilon <= 2^{-ceil(bits * 10) / 10}, digests of {8 * ceil(nu / 8)} bits, w_a = {w_a}"
    )


def sets():
    print("\n== Parameter sets for 2^32 notes and n = 2^10 (Section I, Parameters)")
    for p in (P1, P2):
        s = ParameterSet(p, LARGE, 10, 26)
        print(
            f"{p.name}: m {s.m} (program rows {s.program_rows}, other cells {s.other_cells}), D {s.D}, ell {s.ell},"
            f" tau {s.tau}, t {s.t}, N {s.N}, ell + 3 tau {s.ell + 3 * s.tau}"
        )
        print(f"  grinding: z_chi {s.z_chi}, folds {s.z_folds}, z_beta {s.z_beta}, z_alpha {s.z_alpha}, z_x {s.z_x}")
        print("  terms: " + ", ".join(f"{k} 2^{up(x)}" for k, x in s.terms().items()))
        print(
            f"  bytes: note commitment {p.note}, nullifier {p.nullifier}, data for wallets {s.wallet_data},"
            f" slot {s.slot}, long messages {s.long}"
        )
        print(
            f"  wallet per session: {len(LARGE.folds) + 5} messages, upload {s.upload / 1e6:.2f} MB,"
            f" download {s.download / 1e6:.2f} MB"
        )
        print(
            f"  sketch: {sketch_bytes(p, LARGE, LARGE.D_e) / 1e6:.1f} MB for F_J,"
            f" {sketch_bytes(p, LARGE, LARGE.log_contraction) / 1e6:.0f} MB for a contraction of 2^13 elements;"
            f" secret vector for F_J {2**LARGE.D_e * p.L / 1e6:.1f} MB"
        )


def payments():
    print("\n== Bytes per payment (Section I, Bytes)")
    print(
        "profile notes batch domain   m   ell tau  t   clear Johnson  unique upload/MB worst term  wires  Sigma (Johnson)"
    )
    for p in (P1, P2):
        for shape in (LARGE, SMALL):
            for log_n in (10, 8, 6):
                for log_domain in (15, 16):
                    s = ParameterSet(p, shape, log_n, 26, log_domain)
                    (johnson, choice), (unique, _) = s.compressed(), s.compressed(True)
                    worst = max(s.terms().values())
                    assert worst <= -p.bits and s.wires <= 2**12 and s.D <= 19 and 16 * s.m >= 272
                    print(
                        f"{p.name:7} 2^{shape.log_R} {s.n:6}   2^{log_domain} {s.m:3} {s.ell:5} {s.tau:3} {s.t:2}"
                        f" {int(s.clear):7} {int(johnson):7} {int(unique):7} {s.upload / 1e6:9.2f}"
                        f"   2^{up(worst)} {s.wires:6}  {choice}"
                    )
    print("\n== Lone form, z_x = 20")
    print("profile notes   t  no table data  with F_J  two contractions")
    for p in (P1, P2):
        for shape in (LARGE, SMALL):
            s = ParameterSet(p, shape, 0, 20)
            assert max(s.terms().values()) <= -p.bits
            print(
                f"{p.name:7} 2^{shape.log_R} {s.t:4} {int(s.no_table):14} {int(s.clear):9} {int(s.two_contractions):17}"
            )


def compression_range():
    print("\n== Lemma (compression), at the edge of its range")
    L1, L2 = floor(10.25 * 2**4), floor(10.25 * 2**5)
    print(
        f"list sizes {L1} and {L2}; out-of-domain numerators 2^{log2(comb(L1, 2) * (10 + 2**12)**2):.1f}"
        f" and 2^{log2(comb(L2, 2) * 23**2):.1f}; sumcheck numerator {max(11, 20 * L1, 2 * L2)};"
        f" row numerator 2^{log2(8 / 3 * 10.5**3 * 2**44 + L2):.1f}"
    )


def scale():
    print("\n== At scale, P1 (Sections H and I)")
    s = ParameterSet(P1, LARGE, 10, 26)
    day, rate = 86400, 100
    record = P1.note + 7 + 16  # note commitment, ct, half of the salt
    compressed = s.compressed()[0]
    print(
        f"table: 2^26 records in {2**26 / (2 * rate) / day:.1f} days, 2^32 in {2**32 / (2 * rate) / day:.0f} days,"
        f" {2**32 * P1.note / 1e9:.0f} GB"
    )
    print(
        f"at 50,000 payments/s: 2^32 records in {2**32 / 1e5 / 3600:.0f} hours, 2^40 in {2**40 / 1e5 / day:.0f} days,"
        f" {2**40 * P1.note / 1e12:.0f} TB"
    )
    print(
        f"window of 2^20 records: {R_W / 2 / day:.0f} days at 1/s, {R_W / (2 * rate) / 60:.0f} minutes at 100/s,"
        f" {R_W / 1e5:.0f} seconds at 50,000/s; {R_W * P1.note / 1e6:.0f} MB"
    )
    log_w = ceil(log2(R_W * 50000 / rate))  # a window that lasts as long at 50,000/s
    reach = lambda extra: (64 * P1.w_n + 1 - 2 * item_counts(extra_bits=extra, window=2**log_w)[1]) / 2
    print(
        f"the same time at 50,000/s: 2^{log_w} records, {2**log_w * P1.note / 1e9:.0f} GB; event 7 reaches 1 at"
        f" 2^{reach(0):.1f} classical queries, or 2^{reach(log_w - 20):.1f} with {log_w - 20} more bits in z_chi"
    )
    print(
        f"posting: {compressed * s.n / 1e6:.1f} MB compressed, {s.clear * s.n / 1e6:.0f} MB clear, every"
        f" {s.n / rate:.0f} s; archive {compressed * rate * day / 1e9:.0f} or {s.clear * rate * day / 1e9:.0f} GB/day;"
        f" {s.n / 60:.0f} minutes to fill at 1/s"
    )
    print(
        f"wallet: {record} bytes per record, {(record + P1.nullifier) * 2 * rate * day / 1e9:.1f} GB/day with nullifiers;"
        f" neighbors {2**(LARGE.log_R - LARGE.D_e) * P1.note / 1e6:.1f} MB per note"
    )
    print(f"restore: {2**32 * record / 1e9:.0f} GB of records, {2**32 * P1.nullifier / 1e9:.0f} GB of nullifiers")
    # One hash per record and address, and a second for the one record in 16 that decrypts in range.
    print(f"scan with 10^4 addresses: {2 * rate * day * 1e4 * 17 / 16:.2e} hashes/day")
    print(f"validator: {2 * rate * day * P1.nullifier / 1e9:.2f} GB of nullifiers per day")
    print(f"aggregator per batch: receives {s.upload * s.n / 1e9:.1f} GB, sends {s.download * s.n / 1e9:.1f} GB")


if __name__ == "__main__":
    bounds()
    sets()
    payments()
    compression_range()
    scale()
