# Section S9: classical bits, uploads and on-chain bytes of each signer on set A of the joint parameter set,
# with 60-byte note commitments. Everything is computed from the flat design's size formulas, with ideal oracles.
import sys
sys.path[:0] = ['../../../shared/flat-counts', '../../../shared/ledger-readings']
from multiprocessing import Pool
from joint_set import *
from block_bytes import job

# ---- Bits: log2 of the work at which a bound reaches 1/2 and 2^-20, without the term for failed decryption.
SET_A = dict(ty=T, b=B7, d=[472] * 7, K=[1] * 7, om=480, nb=512, kap=133, nm=255, sh=1, late=(0,))
LOG_U = 30   # log2 of the number of accounts


def all_events(x, S, signer):
    """Second bound of Theorem 1 in flat-parameter-set at T = 2^x, with `signer` in place of U euf."""
    return pool(x, S) + signer + sum(P(10 + x - Wp(d)) for d in S['d']) + 2 * P(2 * x - 256)


def derived(x):
    """Cost of drawing the signature's seed from the ledger's oracle: U T 2^-256 + U^2 2^-257."""
    return P(LOG_U + x - 256) + P(2 * LOG_U - 257)


def signed(x):
    """log2 of the number of signatures: 2^64 a key, as far as the work allows at 2^15 calls each."""
    return min(x - 15, LOG_U + 64)


def oracle_terms(x):
    """delta_col + 3 delta_sim of Theorem 3 in aes-proof-signature, with n_S = 2^15."""
    q = signed(x)
    col = P(2 * x - 257) + P(15 + q + x - 256) + P(15 + 2 * q - 257)
    sim = P(x + LOG_U - 256) + P(x + q - 256) + P(2 * LOG_U - 256) + P(15 + 2 * q - 257)
    return col + 3 * sim


def corollary_b(x, eps):
    """Corollary (b) of Theorem 3 with Q = T and one-wayness at T 2^-253 a key."""
    return P(x - eps) + oracle_terms(x) + P(LOG_U + x - 253)


def on_chain(x):
    """Theorem S9.4: Theorem S in aes-proof-signature-quorums, which is Corollary (b) plus (Q + q) 2^-128 + 2^-129,
    and the terms that the bound with freezing adds for refusals: q 2^-250 and delta_col + 3 delta_sim once more."""
    q = signed(x)
    return corollary_b(x, 128) + P(x - 128) + P(q - 128) + P(-129) + P(q - 250) + oracle_terms(x)


def relayed(x, grind, log_u=LOG_U):
    """Theorem S9.2 for the approval proof of the logged design: 1,024 columns, digests of 60 bytes,
    collisions of the hash on 62 bytes, prf = 1.5 T^2 2^-256 and prp = T 2^-255."""
    errors = (133.2, 125.4, 125.8)   # systems/logged-ledger-theorems-soundness/approval_errors.out
    t, digest, wide = P(x), P(-Wp(480)), P(-Wp(496))
    rounds = [P(-grind) * (P(-e) + t * digest + (i == 0) * 1025 * t * wide) for i, e in enumerate(errors)]
    extractor = 2.25 * P(2 * x - 256) + t * max(rounds) + 3 * t * digest + 2 * t * wide + t * digest
    stop = 3 * t * digest
    return (extractor + stop + 3 * 1.5 * P(2 * x - 256) + P(2 * x + 2 - 480)
            + P(log_u) * (P(x - 255) + P(-119) + P(x - 256)) + P(2 * log_u - 257))


def print_bits():
    rows = [('supply alone', lambda x, S: pool(x, S)),
            ('hash signer S0 (126.9 bits)', lambda x, S: all_events(x, S, P(x - 126.9) + derived(x))),
            ('Corollary (b) alone, round error 2^-125.2', lambda x, S: corollary_b(x, 125.2)),
            ('I (round error 2^-125.2)', lambda x, S: all_events(x, S, corollary_b(x, 125.2) + derived(x))),
            ('II, no grinding', lambda x, S: all_events(x, S, relayed(x, 0))),
            ('II, 8 grinding bits a round', lambda x, S: all_events(x, S, relayed(x, 8))),
            ('II, no grinding, victim guessed', lambda x, S: all_events(x, S, P(LOG_U) * relayed(x, 0, 0))),
            ('II, 8 grinding bits, victim guessed', lambda x, S: all_events(x, S, P(LOG_U) * relayed(x, 8, 0))),
            ('III', lambda x, S: all_events(x, S, on_chain(x) + derived(x)))]
    for name, f in rows:
        print('bits at 1/2 and 2^-20 |', name, two(SET_A, f), flush=True)


# ---- Bytes. A wallet proof has 8 blocks for the reads of 256 epochs and whole blocks of 2,048 positions for the rest.
BODY = 654           # version and seven digests of 59 bytes, as in shorter-proofs-priced/flat-bytes/kept_bytes.py
PORTS = 1088         # ports other than the signer's, the encrypted witness included
PER_BLOCK = 910


def approval_places():
    """64-bit words that the block proof commits for Check of the approval proof, counted as for a wallet proof:
    92 calls on messages, and 37 columns of 386 bytes (three calls) with four nodes of 64 bytes each."""
    message_calls, columns, column_bytes, column_calls, levels = 92, 37, 32 + 2 * 177, 3, 4
    assert message_calls + columns * (column_calls + levels) == 351   # chain/approval/test.out
    return 25 * message_calls + columns * (ceil(column_bytes / 8) + 9 * (column_calls - 1) + 16 * levels)


# name: blocks, bytes of the signer's port, key bytes in the encrypted witness (ours as for S0), bytes sent beside the wallet proof,
#       extra words for the block proof, extra bytes on chain
SIGNERS = {
    'SLH-DSA-128f': (13, 17088, 64, 0, 0, 0),
    'S0': (2, 18384, 80, 0, 0, 0),
    'R13': (1, 17600, 80, 0, 0, 0),
    'P0': (2, 23808, 80, 0, 0, 0),
    'I': (1, 10528, 80, 0, 0, 0),
    'II': (1, 112, 80, 30410 - 112, approval_places(), 180),
    'III': (1, 0, 80, 8909 + 240, 0, 8909 + 240),
}


def print_bytes():
    opt.grid = whole
    rows = []
    for name, (blocks, port, key, beside, words, chain) in SIGNERS.items():
        w = lv(256, 23, blocks, port, 111.5, po=PORTS + key, E1=119.5, nx=32)
        rows.append((name, w['body'], w['body'] + beside, w['places'] + words, chain))
    with Pool(4) as p:
        sizes = p.map(job, [('J', 0, 32, 1, r[3], 1024, 133, 32, 1) for r in rows])
    for (name, proof, upload, places, chain), (_, block) in zip(rows, sizes):
        print('%s | wallet proof %.2f kB, upload %.2f kB, words %d, block proof %.1f kB, on chain %d bytes'
              % (name, proof / 1e3, upload / 1e3, places, block / 1e3, round(BODY + chain + block / PER_BLOCK)), flush=True)


if __name__ == '__main__':
    print_bits()
    print_bytes()
