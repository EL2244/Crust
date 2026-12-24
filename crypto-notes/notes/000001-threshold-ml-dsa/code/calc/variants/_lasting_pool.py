"""Constants and byte counts of a session on a lasting engine key (proofs/glaze-lasting-pool.md, sections 1 to 4)."""
from math import ceil, log2, sqrt

q = 8380417
P = 240 * 2**13 * q + 1

# A chain (m, a) is Chain(m; a) of Moulin's signing layer. Caps: 16,384 slots and 32 signers in a session.
COMMON = dict(slots=16384, parties=32, dmax=6, L=60, m=48, s=128, gram=(6, 5), k=12, d=8, kb=11, zbits=72, tpar=4)
LATE = dict(COMMON, w=132, Q=2**132 - 10239, nz=(18, 185 * 2**42), y=(23, 185 * 2**56), zbits=73, Y=(39, 208 * 2**99), bW=2**114, lanes=5, groups=64,
            field={3: [-4, -1, 0], 5: [-4, -1, 0, 0, 0]})  # X^3 - X - 4 and X^5 - X - 4, by their lower coefficients
ROWS = {
    "final": dict(COMMON, w=160, Q=2**160 - 67583, deg=1024, rank=10, t=54, nz=(18, 132 * 2**41), y=(23, 165 * 2**56), b1=41 * 2**136, X0=61 * 2**61,
                  pm=(45, 204 * 2**117), radix=2015, digits=4, lanes=3, bdi=107000, res=(9, 8), mu=8 * 2**130, hL=5 * 2**147, lg=(51, 211 * 2**131)),
    "late 256": dict(LATE, deg=256, rank=32, t=57, b1=36 * 2**140, X0=113 * 2**62, pm=(44, 190 * 2**114)),
    "late 1024": dict(LATE, deg=1024, rank=8, t=56, b1=49 * 2**138, X0=66 * 2**62, pm=(44, 223 * 2**114)),
}
TAG, DIGEST, NONCE, COMMIT, OPENING = 32, 64, 64, 128, 64


def columns(r): return 2 * r["k"] - 1 + r["d"]
def bt(signers): return 40 + ceil(log2(15 * signers + 1))
def wide(signers): return min(signers, ceil(3.3 * sqrt(signers))) + 1  # the bound on a lane's sum, in units of hL
def pack(count, bits): return -(-count * bits // 8)


def fields(signers, slots, opened_squares, openings, form="final", masks=0, hashed=False):
    """Bytes of one party by field, as (name, sent, received). form names a row. masks counts further values in fresh rows, two for each lane of a later Check.
    With hashed, both tests of the engine take form H (section 2), which no theorem covers as a whole. Received hidden slots are a mean over the parties."""
    r, o = ROWS[form], signers - 1
    n, w, nC, k, final = -(-slots // r["deg"]) * r["deg"], r["w"], columns(r), r["k"], form == "final"
    assert n <= r["slots"] and signers <= r["parties"]
    claims, more, log = r["lanes"] * r["digits"] if final else 0, 2 if hashed else 1, ceil(log2(signers))
    rows, tests = -(-(more * (r["m"] + claims) + masks) // k), 1 + final
    tosses = tests * (1 if hashed else 2)
    test = lambda c: pack(c + 2 * (r["d"] + 1) + 2 * (2 * k - 2), w) if hashed else pack(2 * k - 1, w)
    out = [("nonces", NONCE, NONCE * signers), ("samples", pack(n, w - r["t"]), pack(n, w - r["t"] + log)),
           ("corrections", o * (pack(rows * nC + (0 if hashed else tests * (r["d"] + 1)), w) + TAG), None),
           ("tosses", tosses * (COMMIT + OPENING + o * TAG), tosses * ((COMMIT + OPENING) * signers + o * TAG)),
           ("projections", 0 if hashed else pack(r["m"], r["zbits"]), 0 if hashed else pack(r["m"], r["zbits"] + log)),
           ("early test", o * (test(r["m"]) + DIGEST + TAG), None),
           ("products", pack(n, bt(signers)), pack(opened_squares, 44) + pack(n - opened_squares, 44) / signers),
           ("openings", pack(openings, 44), pack(openings, 44))]
    if final:
        out += [("lanes", 0 if hashed else pack(claims, w), 0 if hashed else pack(claims, w)), ("final test", o * (test(claims) + DIGEST + TAG), None)]
    return [(a, b, b if c is None else c) for a, b, c in out]


def session(signers, slots, opened_squares, openings, form="final", masks=0, hashed=False):
    """Sent, received, the rounds up to and with Multiply (round 0 counts), and the rounds of the final check."""
    f = fields(signers, slots, opened_squares, openings, form, masks, hashed)
    return sum(x[1] for x in f), sum(x[2] for x in f), 5 if hashed else 7, (2 if hashed else 4) if form == "final" else 0


def check_call(signers, lanes, form="late 1024"):
    """One call of Check in form H: sent, received and rounds. Its 2 * lanes masks are counted by session()."""
    r = ROWS[form]
    b = (signers - 1) * (pack(lanes + 2 * (r["d"] + 1) + 2 * (2 * r["k"] - 2), r["w"]) + DIGEST + TAG)
    return b, b, 1


def leaves(signers, form="final"):
    """Seeds that a party expands in a session, as prover and as verifier."""
    r = ROWS[form]
    return 2 * (signers - 1) * columns(r) * 2 ** r["kb"]
