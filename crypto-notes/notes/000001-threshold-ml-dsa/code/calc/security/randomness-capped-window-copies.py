"""The capped window: a copied signer and a resumed dealer give the key with no release (proofs/capped-window.md, section 4).

Run: python3 randomness-capped-window-copies.py   (about two minutes)

It runs variants/rounding_toy.py among five holders with f = 2, three signers and one attempt in a batch, with the ideal parts that the head of that toy names.
The counter in the host's store that stops a copied or resumed process is left out. The toy has no notes, so they are formed here from the dealer's residues, as in
proofs/seed-engine.md, section 3: a dealer notes e_t = Z_t - nu_t for nine sums, under weights from the reply to an opened coin, and the coordinator picks the reply.
"""
import importlib
import sys
from pathlib import Path

from _mldsa65 import *

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "variants"))
toy = importlib.import_module("rounding_toy")
g = toy.Group(5, 2, 3, [1, 1], 1)  # holders 1 to 3 sign, and 4 and 5 deal


def low(a, message):
    """Top and Low on one message: the challenge and psi'."""
    c = sample_in_ball(toy.challenge(toy.message_rep(g.pk, message), toy.top(g, a, message)))
    pad, weight = g.pads(g.S, Q, (K, N), a["rid"], "low", message), g.lagq(g.S)
    return c, sum(weight[j] * ((a["x"][j - 1] - 16 * mul(c, g.sh2[j - 1])) % Q) % Q + pad[j] for j in g.S) % Q


def key_from(s2):
    w = ntt(g.t - s2)
    s1 = [solve(g.A[:5, :, k], w[:5, k])[0] for k in range(N)]
    return forges(g.pk, centre(intt(np.array(s1).T)), np.random.default_rng(0))


def copied_signer(copied):
    """Signers 2 and 3 are corrupt. Signer 1 and its copy open one attempt on two approved messages. With no copy the second message takes a new attempt."""
    a = toy.prepare(g, "first")
    (c, psi), (c2, psi2) = low(a, b"one"), low(a if copied else toy.prepare(g, "second"), b"two")
    return key_from(divide(psi2 - psi, 16 * (c - c2)))


# Signer 1 and dealer 4 are corrupt, and dealer 5 is honest.
residue = lambda rid, J: g.res((rid, "R", J), (1536,), J)[1]
weights = lambda reply: toy.R("coin", reply).integers(0, Q, (9, 1536))
note = lambda rid, reply, masked=True: ((weights(reply) * residue(rid, 5) % Q).sum(1) - masked * toy.R("nu", rid, 5).integers(0, Q, 9)) % Q


def resumed(count):
    """Dealer 5 is resumed after its first lists, each time on another reply to the coin. The masks nu cancel, and nine sums on its residues show."""
    replies = range(1, count + 1)
    return np.concatenate([weights(k) - weights(0) for k in replies]) % Q, np.concatenate([note("batch", k) - note("batch", 0) for k in replies]) % Q


def on_s1(rid, rows, sums):
    """A Low of this batch turns sums on the residues into sums on s1, by R_5 = psi' + 16 c (t - A s1) - R_4 - last."""
    a = toy.prepare(g, rid)
    last = (a["xv"].ravel() - residue(rid, 4) - residue(rid, 5)) % Q  # X_0 + 16 D + 8 G modulo q, from a seed of signer 1 and the reply D, which the toy does not return
    c, psi = low(a, b"one")
    known = ((psi + 16 * mul(c, g.t)).ravel() - residue(rid, 4) - last) % Q
    dual = rows.reshape(-1, K, N) @ intt(np.eye(N, dtype=np.int64)).T % Q * (16 * ntt(c) % Q) % Q
    return (dual[:, :, None, :] * g.A % Q).sum(1).reshape(-1, L * N) % Q, ((rows * known % Q).sum(1) - sums) % Q


def signs(rows, sums):
    s1 = solve(rows, sums)[0]
    return s1 is not None and forges(g.pk, centre(intt(s1.reshape(L, N))), np.random.default_rng(0))


def batches(masked):
    """No resumption: one note and one Low in each of 143 batches."""
    parts = [on_s1(k, weights(k), note(k, k, masked)) for k in range(143)]
    return signs(*map(np.concatenate, zip(*parts)))


report("event", "a copied signer beside two cheaters: two Lows on one attempt; key", copied_signer(True))
report("control", "two Lows on two attempts", copied_signer(False))
report("event", "a dealer resumed 171 times: its 1,536 residues from the notes alone", (solve(*resumed(171))[0] == residue("batch", 5)).all())
report("event", "a dealer resumed 143 times beside two cheaters, and one Low: 1,287 sums on s1; key", signs(*on_s1("batch", *resumed(143))))
report("control", "no resumption: one note and one Low in each of 143 batches", batches(True))
report("event", "the same with the masks nu left out; key", batches(False))
