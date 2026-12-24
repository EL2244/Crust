"""Recomputes the sizes, error terms and mean costs that the paper quotes."""

import collections
import random
from math import comb, e, expm1, factorial, log2

import adaptor
import aggregate
import contract
import taproot
import votes
from faest import MASKS, Faest

SESSIONS = 2**64

# What one call adds to each assumption's advantage, in units of 2^-128, for the best generic
# attack. The values are those of potluck/scripts/classical_bounds.py.
TREE, ONE_WAY, INJECTIVE, SECOND_PREIMAGE = 4.03, 7 / 3, 2, 1


def aggregate_bytes(parameters, signers, merkle_nodes):
    elements = sum(parameters.message_lengths(signers)) + parameters.opened * (signers + 6)
    return 16 * signers + 32 + 8 + 16 * elements + 32 * merkle_nodes


def mean_merkle_nodes(parameters):
    """A node is sent if no opened point lies below it but one lies below its sibling."""
    n, t = parameters.points, parameters.opened
    return sum((n >> h) * (comb(n - 2**h, t) - comb(n - 2 * 2**h, t))
               for h in range(parameters.log_points)) / comb(n, t)


def most_merkle_nodes(parameters):
    spread = [i * parameters.points // parameters.opened for i in range(parameters.opened)]
    return len(aggregate.merkle_paths(parameters, spread)[0])


def report_aggregate(parameters):
    n, t, k = parameters.points, parameters.opened, parameters.row_length
    mean = mean_merkle_nodes(parameters)
    each = aggregate_bytes(parameters, 1, 0) - aggregate_bytes(parameters, 0, 0)
    degree = 128 * aggregate.TEST_ROWS + parameters.first_work - log2(comb(n, k + 1))
    opening = parameters.last_work + log2(comb(n, t) / comb(k + aggregate.SLOTS - 2, t))
    folds = 128 - log2(max(aggregate.FOLD_LENGTHS))
    print(f"Aggregate, N = 2^{parameters.log_points} and t = {t}")
    print(f"  bytes: {aggregate_bytes(parameters, 0, mean):.0f} + {each} n on average, at most "
          f"{aggregate_bytes(parameters, 0, most_merkle_nodes(parameters))} + {each} n")
    print("  mean for n = 2, 3, 16, 100:",
          *(round(aggregate_bytes(parameters, signers, mean)) for signers in (2, 3, 16, 100)))
    print(f"  upload in round 1: {n * aggregate.UPLOAD_PER_POINT / 1e6:.1f} MB for each signer")
    print(f"  hashes for the proofs of work: "
          f"2^{log2(2**parameters.first_work + 2**parameters.last_work):.1f}")
    for signers in (2, 3, 16):
        saved = signers * Faest("EM-128s").signature_bytes - aggregate_bytes(parameters, signers, mean)
        print(f"  n = {signers}: {saved / 1e3:.1f} kB less than a list, "
              f"{signers * n * aggregate.UPLOAD_PER_POINT / 1e6:.0f} MB sent in round 1")
    print(f"  bits per query: degree test {degree:.1f}, folds {folds:.1f}, opening {opening:.1f}")


def sample_openings(count, seed=0):
    """The opened nodes of uniformly random admissible challenges of EM-128f."""
    scheme, generator, result = Faest("EM-128f"), random.Random(seed), []
    while len(result) < count:
        if challenge := scheme.challenge(generator.randbytes(15) + bytes(1)):
            result.append(challenge.opened)
    return result


def report_padding(openings):
    scheme, mean = Faest("EM-128f"), sum(map(len, openings)) / len(openings)
    padding = 16 * (scheme.most_opened - mean)
    print("Openings")
    print(f"  sampled: {mean:.1f} nodes on average, so padding is "
          f"{100 * padding / scheme.signature_bytes:.1f}% of a signature")


def bits(per_hash_call, per_cipher_call):
    """log2 of the number of calls at which a bound reaches 1, and the two rates."""
    return f"{128 - log2(max(per_hash_call, per_cipher_call)):.1f} ({per_hash_call:.2f}, {per_cipher_call:.2f})"


def report_bounds():
    inverting = 9 + 8 * ONE_WAY  # the inverter evaluates F eight times for each hash query
    print("Bits of security, with what a hash call and a cipher call add in units of 2^-128")
    print(f"  votes: extractability {bits(39, INJECTIVE)}, non-frameability "
          f"{bits(inverting, TREE + ONE_WAY + INJECTIVE + SECOND_PREIMAGE)}")
    print(f"  adaptor: buyer {bits(inverting, TREE + ONE_WAY + 3 * INJECTIVE)}, "
          f"seller {bits(inverting, 3 * TREE + ONE_WAY + INJECTIVE)}")
    print(f"  a key that makes joint and ordinary signatures: "
          f"{bits(15 + 8 * ONE_WAY, TREE + ONE_WAY + INJECTIVE + SECOND_PREIMAGE)}")

    # The slack of the tree assumption: a factor exp(2^-118) for each hidden key of n trees.
    scheme = Faest("EM-128f")
    hidden_keys = scheme.most_opened + 3 * len(scheme.starts)
    assert all(expm1(hidden_keys * n / 2**118) < n / 2**110 for n in (1, SESSIONS))
    print(f"  the slack eta: below n 2^-110 for n trees ({hidden_keys} hidden keys each, "
          f"2^{log2(hidden_keys) - 118:.1f}), so 2 eta is below n 2^-109")

    # A line with 32 points is rarer than q / 2^128 for every q up to 2^128 / 39.
    assert 2**256 < 39**31 * factorial(32)
    print("Rare events in the proofs, log2 of the probability")
    print(f"  adaptor: seven sessions on one IV {log2(comb(SESSIONS, 7)) - 6 * 128:.1f}, a session of "
          f"2^18 attempts of mean 1900 {log2(SESSIONS) + 2**18 * log2(1 - 1 / 1900):.1f}")
    print(f"  adaptor: an echo relative to a clash {log2(6 * 2**36) - 80:.1f}, a query at the input of "
          f"a discarded attempt {log2(6 * 2**18) - 80 - 116:.1f} for each query")
    print(f"  aggregate: four sessions on one salt {log2(comb(SESSIONS, 4)) - 3 * 128:.1f}")


def report_small_constructions():
    scheme = Faest("EM-128f")
    zeros, matched = 8 * len(taproot.ZEROS), 128 + 8 * taproot.PREFIX_BYTES
    nonce_found = 1 - e ** -(taproot.NONCE_LIMIT / 2**zeros)
    key_found = 1 - e ** -(taproot.KEYS_PER_SALT / 2 ** (8 * taproot.PREFIX_BYTES))
    print("Votes")
    print(f"  {scheme.signature_bytes + votes.EXTRA_BYTES} bytes, "
          f"{votes.EXTRA_BYTES} more than a signature")
    print("Commitments in public keys")
    print(f"  a salt succeeds with probability {nonce_found:.9f} * {key_found:.9f} = {nonce_found * key_found:.2f}")
    print(f"  hashes: 2^{zeros + matched} for a given key, 2^{zeros + matched // 2} for two openings, "
          f"2^{(zeros + matched) // 2 + 1} for a key that is the hash of a seed")
    print(f"  these count queries to a random oracle; the sponge term of SHAKE128 reaches 1 at 2^{257 / 2}")
    print("Sign-to-contract")
    print(f"  signing attempts: {len(contract.candidates(scheme))} on average; a hash in the message "
          f"is {100 * 32 / scheme.signature_bytes:.1f}% of a signature")

    # The proof's fixed challenge is admissible and hides no leaf in the candidates' half of the tree.
    fixed = scheme.challenge(sum(60 << start for start in scheme.starts).to_bytes(16, "little"))
    assert fixed and fixed.hidden == [60] * len(scheme.starts)
    assert 1 in fixed.opened and 1 in contract.candidates(scheme)
    print(f"  hiding leaf 60 of every repetition opens {len(fixed.opened)} nodes, one a child of the root")


def adaptor_rates(openings):
    """For each node, the chance that the signer draws it, and that an attempt is then kept."""
    drawn, kept = collections.Counter(), collections.Counter()
    for opened in openings:
        nodes = adaptor.weighted_nodes(opened)
        for node, weight in collections.Counter(nodes).items():
            drawn[node] += weight / len(nodes) / len(openings)
            kept[node] += adaptor.LEAST_WEIGHT / len(nodes) / len(openings)
    return drawn, kept


def report_adaptor(openings):
    # The ratio drawn / kept is a node's weight over 15, whatever the law of the challenges.
    mean = len(adaptor.weighted_nodes(adaptor.LOCKABLE)) / adaptor.LEAST_WEIGHT
    drawn, kept = adaptor_rates(openings)
    tail = max(n for n in range(0, 10_000, 10)
               if sum(drawn[node] * (1 - kept[node])**n for node in drawn) >= 0.001)
    print("Adaptor")
    proof = adaptor.Link()  # a leaf's key gives its commitment, then the witness and mask bits
    blocks = 2 + -(-(proof.witness_bits + MASKS * proof.depths[0]) // 128)
    assert blocks <= 32
    print(f"  blocks under the key of a leaf in the seller's proof: {blocks}")
    print(f"  signing attempts: {mean:.1f} on average")
    print(f"  sampled: over {tail} once in a thousand sessions, and about "
          f"{round(1 / min(kept.values()), -2):.0f} on average for the slowest node")


if __name__ == "__main__":
    report_aggregate(aggregate.FAST)
    report_aggregate(aggregate.SHORT)
    sample = sample_openings(100_000)
    report_adaptor(sample)
    report_small_constructions()
    report_padding(sample)
    report_bounds()
