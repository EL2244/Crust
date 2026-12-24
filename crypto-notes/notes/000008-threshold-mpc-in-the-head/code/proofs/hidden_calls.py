"""The hidden calls of the cipher in honest sessions of MQOM 3.0 and SDitH 3.0.

A hidden call is a call of AES that Pre makes and Rec does not make. The proofs
for the simulators write each of them as a closed expression in the key, in
what the signature shows and in a few free values. For every parameter set the
script records the calls of Pre, Rec and sel and checks:

  expressions  the hidden calls are exactly the triples (key, input, output)
               that the expressions give, and they are not for an altered key;
  blocks       their number plus the number of roots is the number of uniform
               blocks in a transcript of the ideal world, and it is within the bound of the proofs;
  distinct     the keys (MQOM) or labels (SDitH) of all roles differ, and no two hidden
               calls of a session share one;
  salt bits    each key (MQOM) or label (SDitH) has as many bits of the salt as the proofs say;
  grinding     the top bit separates the calls of sel from the calls on nodes;
  one seed     the specified signer for correlated trees adds one call for each tree,
               on its seed and under a key of no other role.

This tests the formulas; it is not part of a proof.

    python3 hidden_calls.py [SET ...]
"""
import pathlib
import random
import sys

import numpy as np

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent.parent))
import schemes
from schemes import cipher, field, mqom, sdith, tree
from schemes.mqom import COMMIT_FIRST, COMMIT_SECOND, EXPAND, psi, xor_sum

SESSIONS = 2         # sessions recorded for each set
KEY, INPUT = 0, 1    # positions in a recorded triple
SALT_BITS = {"ct": 112, "ot": 104, "fast": 103, "short": 103, "cipherpow": 102}  # lambda' of the proofs


def triple(key, block_in, block_out):
    return bytes(key), bytes(block_in), bytes(block_out)


# MQOM


def mqom_hidden_streams(s, key, ch, shown, dropped):
    """The streams of the hidden leaves, from the key and the arguments of Rec."""
    pk, salt, _, nodes, commitments, masked, alpha1 = shown
    trees = s.open_trees(salt, s.covers(ch), nodes)
    com1 = s.rec(*shown)[0]["com1"]
    A, b = s.expand_equations(pk[:32])
    w = s.lift(key)
    streams = []
    for e in range(s.tau):
        index, seeds = s.open_seeds(trees, ch, e)
        open_streams = s.expand_seeds(salt, e, seeds)
        open_sum = xor_sum(open_streams)
        aux = np.zeros(s.key_bytes, np.uint8)
        aux[-s.masked_bytes:] = masked[e]
        # The line through the key is P(X) = (X + point) w + p, where p is public.
        point = mqom.gray(ch.hidden[e])
        p = s.weighted_sums(open_streams, mqom.gray(index) ^ point)[0] ^ s.ext.mul(s.lift(aux), point)
        base = p ^ s.ext.mul(w, point)
        zeta = s.ext.dot(s.ext.dot(A, base), w) ^ s.ext.dot(s.ext.dot(A, w) ^ b, base)
        gamma_zeta = s.ext.dot(s.gamma(com1[32 * e:32 * e + 32]), zeta)
        key_share = key ^ aux ^ open_sum[:s.key_bytes]
        mask_share = alpha1[e] ^ gamma_zeta.view(np.uint8) ^ open_sum[s.key_bytes:]
        streams.append(np.concatenate([key_share, mask_share, dropped[e]]).reshape(-1, 16))
    return streams


def mqom_node_values(s, ch, z, key, leaf_seeds):
    """For each tree, the values of the hidden nodes and of the cover.

    With correlated trees, a hidden node is the first block of the key plus the
    opened nodes down to its depth. With one tree, it is the sum of the hidden
    leaves and the opened nodes below it, and the hidden leaves are free values.
    """
    result, rows = [], iter(z)
    for leaves, cover in zip(s.hidden_leaves(ch.hidden), s.covers(ch)):
        values = {node: next(rows) for node in cover}
        if s.one_tree:
            values.update(zip(leaves, leaf_seeds))
            for node in sorted(tree.hidden_nodes(leaves) - set(leaves), reverse=True):
                values[node] = values[2 * node] ^ values[2 * node + 1]
        else:
            value = key[:16]
            for node in cover:
                value = value ^ values[node]
                values[node ^ 1] = value
        result.append(values)
    return result


def mqom_expressions(s, sk, ch, shown, outputs):
    """The hidden calls by the closed expressions, and the number of uniform blocks.

    outputs maps (key, input) to the output of a call of Pre. It is read only
    for the free values: dropped bits and, for correlated trees, the offset of a stream.
    """
    salt, z, commitments = shown[1], shown[3], shown[4]
    key = np.frombuffer(sk[s.pk_bytes:], np.uint8)
    places = [(t, int(nodes[i])) for (t, nodes), i in zip(map(s.leaf_nodes, range(s.tau)), ch.hidden)]
    values = mqom_node_values(s, ch, z, key, [s.last_tree[t][node] for t, node in places])
    calls = []
    for t, leaves in enumerate(s.hidden_leaves(ch.hidden)):
        for node in tree.hidden_nodes(leaves) - set(leaves):
            if node > 1 or s.one_tree:  # the root of a correlated tree is not expanded
                h = values[t][node]
                calls.append(triple(s.node_key(salt, t, node), h, values[t][2 * node] ^ psi(h)))

    seeds = [values[t][node] for t, node in places]
    stream_keys = [[s.tweak_salt(salt, EXPAND, e + 64 * i) for i in range(s.stream_blocks)]
                   for e in range(s.tau)]

    def recorded(e, i):
        return np.frombuffer(outputs[stream_keys[e][i], bytes(seeds[e])], np.uint8)

    offsets = [psi(seeds[e]) if s.one_tree else recorded(e, 0) for e in range(s.tau)]
    used = s.key_bytes + 16 - 16 * (s.stream_blocks - 1)  # bytes read from the last block
    dropped = [(recorded(e, -1) ^ offsets[e])[used:] for e in range(s.tau)]
    streams = mqom_hidden_streams(s, key, ch, shown, dropped)
    for e, h in enumerate(seeds):
        for selector in (COMMIT_FIRST, COMMIT_SECOND):
            block = commitments[e][16 * selector:16 * selector + 16]
            calls.append(triple(s.tweak_salt(salt, selector, e), h, block ^ psi(h)))
        for i, block in enumerate(streams[e]):
            if i == 0 and not s.one_tree:
                assert np.array_equal(block, h)  # the stream starts with the seed
                calls.append(triple(stream_keys[e][0], h, offsets[e]))
            else:
                calls.append(triple(stream_keys[e][i], h, block ^ offsets[e]))
    # z, the commitments, the stream blocks (for ct: all but the seed, and the offset),
    # and for ot the seeds of the hidden leaves.
    blocks = len(z) + s.tau * (2 + s.stream_blocks + s.one_tree)
    return calls, blocks - s.tree_count


# SDitH


def sdith_hidden_streams(s, witness, ch, shown):
    """The streams of the hidden leaves, from the witness and the arguments of Rec."""
    pk, salt, _, nodes, _, (aux, alpha_plain, delta_wit), free = shown
    pub = s.rec(*shown)[0]
    _, streams, q = s.evaluate(salt, ch, nodes, aux)
    delta_inv = s.delta_inverse(ch)
    u_wit = witness ^ delta_wit
    v_wit = q[sdith.WITNESS] ^ sdith.bits(u_wit)[:, None] * sdith.element(delta_inv)
    g = sdith.Constraints(pk, pub["h_lines"]).on_line(witness, v_wit)
    # alpha_(d-k) = g_(d-k) + u_(k-1) + q_(k) + Delta_inv u_(k) gives u_(0), u_(1), ... in turn.
    alpha = dict(enumerate(field.to_ints(free), start=2))
    masks, previous = [], 0
    for k, q_k in enumerate(sdith.fold_masks(q)):
        degree = sdith.DEGREE - k
        previous = field.mul(alpha[degree] ^ g[degree] ^ previous ^ q_k, field.inverse(delta_inv))
        masks.append(previous)
    u = np.concatenate([np.zeros_like(alpha_plain), u_wit, field.from_ints(masks).reshape(-1)])
    h_aux = s.aux_digest(salt, pub["commitments"], aux)
    rest = sdith.pack(sdith.consistency(h_aux, sdith.bits(u)[:, None])[:, 0])
    u[:sdith.CHECK_BYTES] = alpha_plain ^ rest
    sums = np.concatenate([u[None], aux ^ u])
    return sums ^ xor_sum(streams, axis=1)


def sdith_expressions(s, sk, ch, shown, outputs):
    """As mqom_expressions. The free values are the hidden nodes and the dropped bits."""
    pk, salt, _, z, commitments = shown[:5]
    leaves = s.hidden_leaves(ch)
    hidden = tree.hidden_nodes(leaves)
    values = {node: s.last_tree[node] for node in hidden}
    values.update(zip(tree.cover(leaves), z))
    calls = []
    for node in hidden - set(leaves):
        for label, child in zip(s.tree_labels(salt, node), (2 * node, 2 * node + 1)):
            calls.append(triple(values[node], label, values[child]))
    streams = sdith_hidden_streams(s, sdith.as_array(sk[len(pk):]), ch, shown)
    for e, node in enumerate(leaves):
        stream = np.concatenate([streams[e], s.last_dropped[e, ch.hidden[e]]])
        labels = np.concatenate([s.tree_labels(salt, node), s.stream_labels(salt, e)])
        blocks = np.concatenate([commitments[e], stream]).reshape(-1, 16)
        calls += [triple(values[node], label, block) for label, block in zip(labels, blocks)]
    blocks = len(hidden) + len(z) + s.p.tau * (2 + sdith.STREAM_BLOCKS)
    return calls, blocks - 1


# The checks


def tweaked(s, salt):
    """One key (MQOM) or label (SDitH) of each role."""
    if isinstance(s, mqom.MQOM):
        return [s.tweak_salt(salt, selector, 1) for selector in range(4)]
    return [bytes(s.tree_labels(salt, 1)[0]), bytes(s.stream_labels(salt, 1)[0])]


def salt_bits(s):
    """The number of bits of the salt that each role copies; no role reads the others."""
    count = 0
    for bit in range(128):
        flip = (1 << bit).to_bytes(16, "little")
        changes = {bytes(a ^ b for a, b in zip(u, v))
                   for u, v in zip(tweaked(s, bytes(16)), tweaked(s, flip))}
        assert changes in ({flip}, {bytes(16)})
        count += changes == {flip}
    return count


def role_count(s):
    """The number of keys (MQOM) or labels (SDitH) of a session, if all differ."""
    if isinstance(s, sdith.SDitH):
        return 2 * (2 * s.leaf_count - 1) + s.p.tau * sdith.STREAM_BLOCKS
    on_trees = s.tree_leaves - 1 if s.one_tree else s.tau * (s.p.log_leaves - 1)
    return on_trees + s.tau * (2 + s.stream_blocks)


def hidden_bound(s):
    """The bound of the proofs on the number of hidden calls of a session."""
    if isinstance(s, sdith.SDitH):
        return s.p.tau * (2 * (s.leaf_count - 1).bit_length() + sdith.STREAM_BLOCKS + 2)
    inner = (s.tree_leaves - 1).bit_length() - (not s.one_tree)
    return s.tau * (inner + 2 + s.stream_blocks)


def top_bits(calls, place):
    return {call[place][15] >> 7 for call in calls}


def check_session(name, coins):
    """Returns the numbers of calls of Pre and Rec on nodes and of hidden calls."""
    s = schemes.load(name)
    place, expressions = (KEY, mqom_expressions) if isinstance(s, mqom.MQOM) else (INPUT, sdith_expressions)
    with cipher.record() as gen_calls:
        sk, pk = s.gen(coins.randbytes)
    with cipher.record() as pre_calls:
        pub, a, x = s.pre(sk, coins.randbytes)
    with cipher.record() as sel_calls:
        ch = s.sel(coins.randbytes(32))
    shown = s.rec_inputs(pub, a, ch, s.phi(ch, x))
    with cipher.record() as rec_calls:
        s.rec(*shown)
    pre, rec = set(pre_calls) - set(gen_calls), set(rec_calls) - set(gen_calls)
    assert rec <= pre
    hidden = pre - rec

    outputs = {(k, p): c for k, p, c in pre}
    calls, blocks = expressions(s, sk, ch, shown, outputs)
    assert len(calls) == len(set(calls)) and set(calls) == hidden, "expressions"
    altered = sk[:-1] + bytes([sk[-1] ^ 1])
    assert set(expressions(s, altered, ch, shown, outputs)[0]) != hidden, "expressions"
    assert len(hidden) == blocks <= hidden_bound(s), "blocks"
    assert len({call[place] for call in pre}) == role_count(s), "distinct"
    assert len({call[place] for call in hidden}) == len(hidden), "distinct"
    assert salt_bits(s) == SALT_BITS[name.rsplit("-", 1)[1]], "salt bits"
    if sel_calls:
        assert (top_bits(pre, place), top_bits(sel_calls, place)) == ({0}, {1}), "grinding"
    return len(pre), len(rec), len(hidden), bool(sel_calls)


def check_one_seed(name, coins):
    """Returns the number of calls by which the specified signer derives the roots from its seed."""
    s = schemes.load(name)
    sk, _ = s.gen(coins.randbytes)
    seed, salt = coins.randbytes(16), coins.randbytes(16)
    drawn = iter((seed, salt))
    with cipher.record() as calls:
        s.sign_reference(sk, b"message", lambda length: next(drawn))
    expected = {triple(s.node_key(salt, t, 1), seed, values[2] ^ psi(field.vector(seed)[0]))
                for t, values in enumerate(s.last_tree)}
    keys = {key for key, _, _ in expected}
    assert {call for call in calls if call[KEY] in keys} == expected and len(keys) == s.tau, "one seed"
    assert top_bits(expected, KEY) == {0}, "one seed"
    return len(expected)


def main():
    names = sys.argv[1:] or schemes.NAMES
    print(f"Calls on nodes in {SESSIONS} sessions of each set; the checks passed on every line.")
    print(f"{'set':22}      Pre      Rec  hidden  salt bits  separated by the top bit")
    for name in names:
        coins = random.Random(name)
        for _ in range(SESSIONS):
            pre, rec, hidden, grinds = check_session(name, coins)
            print(f"{name:22} {pre:8} {rec:8} {hidden:7} {salt_bits(schemes.load(name)):10}  "
                  + ("yes" if grinds else "sel calls no cipher"), flush=True)
    for name in names:
        if name.endswith("-ct"):
            print(f"{name}: roots from one seed by {check_one_seed(name, random.Random(name))} further calls")


if __name__ == "__main__":
    main()
