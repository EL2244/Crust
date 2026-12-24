# Bytes of the edited ledger, line tags, and the bits that the bounds leave against quantum attackers.
import pathlib, re
from math import ceil, lgamma, log, log2

code = pathlib.Path(__file__).parent / '../..'


def text(path):
    return (code / path).read_text()


def read(path, pattern):
    return float(re.search(pattern, text(path), re.M).group(1))


# Figures that other programs compute.
HISTORY = read('short-proofs/recursive-inner-proofs/sizes.out', r'^H Johnson bytes (\d+)')
SIGNATURE = read('signing/recursive-hash-signer/figures.out', r'unrouted \d+ bytes (\d+)')
SIGNER_BITS = read('signing/recursive-hash-signer/figures.out', r'N=2\^30 \[\(64, \([\d.]+, ([\d.]+)')
WRAP = read('delivery/lossy-key-wrap/bounds.out', r'wrap (\d+) bytes')
SEALS = 'recursion/masked-wallet-aggregation/'
PROOF_V = read(SEALS + 'circuit/section2.out', r'P_V: .* records of (\d+) bytes')
PROOF_S = read(SEALS + 'circuit/section2.out', r'P_S: \d+, \d+, (\d+)')
KECCAK = read(SEALS + 'circuit/section2.out', r'^calls +(\d+)')
SEAL = read(SEALS + 'sizes.out', r'^ 1024 .* (\d+)$')          # 910 groups take the format with 1,024 slots
SEAL_4096 = read(SEALS + 'sizes.out', r'^ 4096 .* (\d+)$')
# The five ranks of the lattice digest's cost model: (groups covered, bytes of the object).
depth5 = text('recursion/local-merge-verifier/cost.out').split('Depth 5.')[1].split('at the top rank')[0]
RANKS = [(int(g), 1e3 * int(kB)) for g, kB in re.findall(r'^ +\d +(\d+) +(\d+) ', depth5, re.M)]
# One seal at 1,024 slots: queries to G under our compilation (a leaf and a node for each column, and grinding),
# and field products of the deterministic decoder.
levels = text(SEALS + 'levels.out').split('n1024 ')[1].split('\nn')[0]
SEAL_QUERIES = 2 * sum(map(int, re.findall(r' N(\d+) ', levels))) + 2 ** float(re.search(r'grind 2\^([\d.]+)', levels).group(1))
DECODE = 2 ** read(SEALS + 'extractor_cost.out', r'^ 1024 .* ([\d.]+)$') + 2 ** read(SEALS + 'summary.out', r' 1024: ([\d.]+)')
GROUPS, BODY, MEMO, WORD = 910, 352, 1920, 32

# The witnesses of Section 10 of recursive-design-specification.md, in bytes, for four actions, eight ports and two signature checks.
core = 4 * WORD + 4 * WORD + 8 + 1 + WORD + 8 + 8 + 4 * (1 + 8 + 5 * WORD)
rest = 8 + 3 * WORD + 4 * (57 * WORD + 8) + 8 * (WORD + 4) + 4 + HISTORY
witness_s = 3 * WORD + 6 * WORD + 16 + 2 * (SIGNATURE + 2 * WORD + 4 * WORD + 1) + 7 * WORD + 16
object_v = WRAP + core + rest + 5 * WORD + PROOF_V      # clear fields: anchor, Ai, Ai-, dr-, iv
object_s = WRAP + witness_s + 5 * WORD + PROOF_S
rider = WORD + WRAP + core
print('fixed part %d, varying part %d, witness of S %d, rider %d bytes' % (core, rest, witness_s, rider))
print('upload: %.0f kB before the edits; V %.0f + S %.0f = %.0f kB with proofs of the same length; %.0f MB for %d groups'
      % ((PROOF_V + PROOF_S) / 1e3, object_v / 1e3, object_s / 1e3, (object_v + object_s) / 1e3, GROUPS * (object_v + object_s) / 1e6, GROUPS))
print('stream, calls of 64 bytes: V %d, S %d' % (ceil((core + rest) / 64), ceil(witness_s / 64)))
added = (object_v + object_s - PROOF_V - PROOF_S) / 168
print('absorbing both instances: %d more calls of SHAKE128 per group, beside %d: factor %.1f' % (added, KECCAK, 1 + added / KECCAK))
print('on chain per group: %.0f bytes with a seal of %.0f kB, %.0f with %.0f kB'
      % (BODY + SEAL / GROUPS, SEAL / 1e3, BODY + SEAL_4096 / GROUPS, SEAL_4096 / 1e3))

# Merged objects and stamps.
counts, sizes = zip(*RANKS)
ARITY = [b // a for a, b in zip((1,) + counts, counts)]
covered = counts[-1]
print('merged objects, kB:', ' '.join('%.0f' % (s / 1e3) for s in sizes), '; arities', *ARITY)
tops = ceil(GROUPS / covered)
best = tops * sizes[-1] + GROUPS * rider
loose = (ARITY[0] - 1) * (object_v + object_s) + sum((a - 1) * s for a, s in zip(ARITY[1:], sizes))
print('stamp for %d groups: %.1f MB at best, of which riders %.1f; members left below the top add at most %.1f MB'
      % (GROUPS, best / 1e6, GROUPS * rider / 1e6, loose / 1e6))
print('no seal: %.0f bytes per group on chain, %.1f MB per block' % (BODY + best / GROUPS, (BODY * GROUPS + best) / 1e6))

# Line tags: th^(nl+1) = 2^-139, and each x and the counter lie below 32/th.
print('e_a: 2^%.1f; e_T: 2^%.1f per query' % (256 - lgamma(81) / log(2), log2(80) - 139))
for lines in (6, 7, 8):
    bits = 139 / (lines + 1)
    tag = WORD + 13 + WORD * lines + ceil((lines + 1) * ceil(bits + 5) / 8)
    payments = 2**21 // (BODY + MEMO + tag)
    print('%d lines: %d bytes, %.1f million queries; on chain %.0f bytes at %d groups; %d payments fit with memos'
          % (lines, tag, (lines + 1) * 2**bits / 1e6, BODY + tag + SEAL_4096 / GROUPS, GROUPS, payments))


# Quantum attackers. Each term is count * T^power / 2^bits for a reduction that runs in time T; we solve for 1/2.
def level(count, power, bits):
    return (bits - 1 - log2(count)) / power


print('kappa = 1/2 at Q = 2^%.1f' % level(8, 2, 132))
HONEST, SEALS_DECODED = 24 + log2(SEAL_QUERIES), 2**24 * DECODE      # over 2^24 blocks
print('one seal: 2^%.1f queries, 2^%.1f products to decode; 2^24 seals: 2^%.1f and 2^%.1f'
      % (log2(SEAL_QUERIES), log2(DECODE), HONEST, log2(SEALS_DECODED)))
for name, arity in (('A+0', []), ('A+5', ARITY)):
    W, above = 1, 0    # W_1, and the sum of the W_r
    for a in reversed(arity):
        W *= a
        above += W
    terms = {'collisions': level(2 + 2 * above + 2 * W, 3, 256), 'forgery': level(W, 2, 2 * SIGNER_BITS),
             'history': level(W, 2, 160), 'one-proof games': level(2 * W / 16 + 2 * above, 2, 132)}
    least = log2(2 ** min(terms.values()) - SEALS_DECODED - 2**55)     # less the decoding of seals and the hash calls of the replay
    print(name, 'W %d, sum %d;' % (W, above), 'log2 T:', ', '.join('%s %.1f' % kv for kv in terms.items()))
    print('    left for recording: 2^%.1f; at Q^2: %.1f bits; at Q_q Q beside 2^%.1f classical queries: %.1f bits' % (least, least / 2, HONEST, least - HONEST))
print('hash calls for spends and epochs in 2^24 blocks of at most 2^16 leaves: 2^%d' % (24 + 16 + 12))

# The same terms with the factor 8 of kappa on the games about proofs.
for name, W, above in (('A+0', 1, 0), ('A+5', covered, sum(covered // c for c in (1,) + counts[:-1]))):
    history, games = level(8 * W, 2, 160), level(8 * (2 * W / 16 + 2 * above), 2, 132)
    print(name, 'with the factor 8: history %.1f, one-proof games %.1f, less the classical work %.1f'
          % (history, games, log2(2 ** games - SEALS_DECODED - 2**55)))

# Theorem H with seven line tags: 2 sqrt(q n T^2 / 2^256) = 1/2, at T = q or at q times the queries of honest wallets.
objects, wallets = log2(2 * GROUPS) + 24, log2(GROUPS * 8 * 2 ** (139 / 8)) + 24
print('hiding over 2^24 blocks: 2^%.1f wallet proofs, 2^%.1f queries of wallets; 1/2 at q = 2^%.1f, or 2^%.1f at T = q times those'
      % (objects, wallets, (252 - objects) / 3, (252 - objects - 2 * wallets) / 3))
