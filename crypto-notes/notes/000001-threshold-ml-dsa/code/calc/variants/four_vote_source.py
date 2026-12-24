"""Votes on stored keys of another dealer under a copied kd (proofs/stateless-four-signing.md), on the toy of four_release_inputs.py.

Run:  python3 four_vote_source.py   (a few seconds)

The cheater hands honest hosts keys of its own making under the true kd, rho and t. Their callers add the same terms and the identity secret of the host,
and give the word to vote under these keys. The evaluators run on the true keys. By Table B a vote and its test also name the origin of the keys. The script plays votes without this field and with it.
"""
import sys

import _four_release
from _four_release_plays import *

bad, plain, form = [], Key.vote, Key.__init__


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def start(c, n, d, ver, options):
    form(c, n, d, ver, options)
    c.source = d.get("source", "the dealer")


def false_host(t, j):
    rng, z, others = t.n.rng, t.n.z, [x for x in FOUR if x != j]
    d = dict(rho=t.rho, t=t.t, kd=t.kd, seed={x: rng.bytes(32) for x in others}, piece={x: rng.integers(0, Q, z.w) for x in others},
             pair={x: rng.bytes(32) for x in others}, lack=set(), ck=rng.bytes(32), U={}, terms=dict(t.terms), source="the cheater")
    return Signer(t.n, j, d, t.ids[j][0], False)


def opened(seed, role, on_true, on_false):
    t, L, M = held(Place(seed), "votes", role)
    votes = t.votes(M, on_true + (t.J,))
    for j in on_false:
        host = false_host(t, j)
        host.ok.add(M)
        host.word.add(M)
        votes.append(host.vote(M=M))
    return true(t, M, again(t, L, M, "open", dict(sigs=votes)))


def count(on_true, on_false): return sum(opened(seed, role, on_true, on_false) for role in ("D", "E1", "E2", "out") for seed in range(3))


_four_release.Key.__init__ = start
for rule in (False, True):
    _four_release.Key.vote = (lambda c, mu, i, seeds: (plain(c, mu, i, seeds), c.source)) if rule else plain
    print("with the origin of the keys in the vote" if rule else "with no origin in the vote")
    for on_true, on_false in (((), (0, 1)), ((0,), (1,)), ((0,), ()), ((0, 1), ())):
        got, want = count(on_true, on_false), len(on_true) + (0 if rule else len(on_false)) >= 2
        check("honest votes on true keys %d, on false keys %d: opened in %d of 12" % (len(on_true), len(on_false), got), got == 12 * want)
sys.exit(1 if bad else 0)
