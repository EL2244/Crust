"""Pingo on ML-DSA-87's verifier, as parties that take messages and make the public tests on a description and its turns (proofs/pingo-87.md).

Run: python3 nearer_inputs_toy.py   (about five minutes, 3 GB)

Keys, nonces, masks, the relation, the folding, locks and identity keys of ML-DSA-87 have their true sizes. The KEM and the engine for the coins are ideal,
SHAKE256 stands for all hashes, and floats stand for the integer programs. Most tests that the base prints always run, and each named rule is dropped in turn.
Among the honest runs are seven controls: three lawful releases, a false score and three moves on free fields.
"""
import sys

from _inputs_kit import controls
from _nearer_plays import *

bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def blocks(net, key, S, names=None, corrupt=(), ctx=b"", msg=b"m", told={}, lie=0, count=12, second=(), **more):
    """A pool, and its blocks in turn."""
    who = loaded(net, key, S, corrupt, second)
    lead = Thief(net, key[0], *key[2:], [who[c] for c in corrupt if c in S])
    for c in corrupt[:1]:
        who[c].lie = lie
    if lead.pool(who, S, (5,) * count, names, told):
        yield from ((lead, lead.turns[b], lead.block(b, ctx, msg, **more)) for b in range(count))


def signed(net, key, S, names, **more): return next(((lead, out["signature"]) for lead, _, out in blocks(net, key, S, names, **more) if out.get("signature")), (None, None))
def answered(net, key, S, names, **more): return next((x for x in blocks(net, key, S, names, **more) if "keys" in x[2]), None)
def opened(lead, A, out): return bool((sum(out["z"].values()) % Q == sum(lead.who[i].bare for i in set(A)) % Q).all())


def honest(kind, t, n, sets, S, names=None):
    def run(net):
        key = made(kind, t, n, sets)
        lead, sig = signed(net, key, S, names, ctx=b"context")
        pk = Verifier(net, "v").take(description=key[0], kid=lead.kid, record=key[2], certificate=key[3])
        return pk and ml.stock_verify(PS, pk, b"context", b"m", sig) and not ml.stock_verify(PS, pk, b"context", b"n", sig) and not net.refused
    return run


def shares(n, sets, names):
    """Key generation on a printed row of teams. The shares of one member of each team sign with wide nonces and no test."""
    def run(net):
        key = born(net, "teams", 17, n, sets)
        who = loaded(net, (key[0], [r.string for r in key[1]], *key[2:]), names)
        return Thief(net, key[0], *key[2:], []).signs(ml.centred(sum(p.split([names])[0] for p in who.values())))
    return run


def fits(kind, t, n, sets, S, names, corrupt, want):
    """A release beside f cheaters, set against t - t' for the first piece whose holders they miss, as Game 9 draws it."""
    def play(net):
        key = made(kind, t, n, sets)
        got = answered(net, key, S, names, corrupt=corrupt)
        if not got or not opened(*got):
            return False
        lead, A, out = got
        every = {u: p for x in loaded(World(), key, lead.all).values() for u, p in zip(*x.derive())}
        hidden, good, w = next(u for u, _ in lead.pieces() if not set(u) & set(corrupt)), set(A) - set(corrupt), (Q - 1) >> lead.d["cell"]
        share = lambda u: len(good & set(u)) * pow(len(set(A) & set(u)), -1, Q) if good & set(u) else 0
        z = sum(out["z"].values()) - sum(lead.who[c].bare for c in set(A) - good) - ml.times(out["c"], sum(share(u) * p[:N1] for u, p in every.items() if u != hidden) % Q)
        gap = ml.mat_vec(lead.A, z % Q, ml.ZETAS) - sum(w * out["cells"][i] + w // 2 for i in good)
        known = image(lead.A, sum(p for u, p in every.items() if u != hidden))
        return (abs(ml.centred(gap - ml.times(out["c"], (lead.t - known) % Q))).max() < Q // 8) == want
    return play


def more_names(kind, t, n, sets, S, names, corrupt):
    """A release on a list that names an honest signer twice, or one signer too many."""
    def play(net):
        got = answered(net, made(kind, t, n, sets), S, names, corrupt=corrupt)
        return got and opened(*got) and (len(set(names)) < len(names) or lacks(got[0].d, len(names)))
    return play


def on_teams(names): return more_names("teams", 5, 7, TRIO, (1, 2, 4, 6, 7), names, (1, 4))
def stalls(kind, n, S): return lambda net: not signed(net, made(kind, 5, n), S, None, second=S[-2:])[1]


def no_keeper(net):
    """Block 6 has the active signers 7, 8, 9, 1, 2, 3, 4. Party 8 runs a build that sorts them by place, and the idle signers 5 and 6 are never asked."""
    key, S = made("narrow", 9, 13), tuple(range(1, 10))
    for _ in range(4):
        who = loaded(net, key, S, (7, 9, 1, 2), (8,))
        lead = Thief(net, key[0], *key[2:], [])
        sig = lead.pool(who, S, (6,) * 7) and lead.block(6, b"", b"m", skip=(5, 6)).get("signature")
        if sig or net.refused:
            return sig and ml.stock_verify(PS, lead.pk, b"", b"m", sig)


def bent(step_, **fields):
    """Another value of a free field at an idle signer. Gives True if nothing opens."""
    def run(net):
        got = answered(net, made("teams", 5, 7, TRIO), (1, 2, 4, 5, 6), (1, 4, 6), corrupt=(1, 4), count=4, bend={(step_, 5): fields})
        return not (got and opened(*got))
    return run


def two_seeds(net):
    net.fooled = 6
    return not born(net, "teams", 5, 6, DUO, (1,))


def released(S, names, corrupt, told={}): return lambda net: answered(net, made("teams", 5, 7, TRIO), S, names, corrupt=corrupt, told=told, count=4)


def cells_show(kind, t, n, sets, S, names):
    """Before the message, each cell lies within 1,024 below the value sent."""
    def play(net):
        lead, A, out = next(blocks(net, made(kind, t, n, sets), S, names, count=1, until="commit"))
        return all(((unpack(out["commits"][i][1], 11) - lead.who[i].state[0]["cells"]) % 2048 < 1024).all() for i in A)
    return play


def forged(ctx, msg, pair, by_mu=False, **more):
    """A signature verifies on a pair that no honest signer approved."""
    def play(net):
        key = made("teams", 5, 7, TRIO)
        pk = Lead(net, key[0], *key[2:]).pk
        lead, sig = signed(net, key, (1, 2, 4, 5, 6), (1, 4, 6), corrupt=(1, 4), ctx=ctx, msg=msg, mu=hashed(pk, *pair) if by_mu else None, **more)
        return sig and ml.stock_verify(PS, pk, *pair, sig) and (lead.kid, *pair) not in net.approved
    return play


def two_roles(net, **more):
    """A group's key stands as a party of another description. The adversary plays this place beside f cheaters, and the group approves an opaque string."""
    key = made("teams", 5, 7, TRIO)
    keys = [enrol(net, Lead(net, key[0], *key[2:]).pk if j == 5 else None) for j in range(1, 7)]
    d, runs, rec, cert = born(net, "teams", 5, 6, DUO, (1, 3, 5), keys=keys)
    cert[4] = signed(net, key, (1, 2, 4, 5, 6), (1, 4, 6), ctx=CERTIFY, msg=runs[0].kid + bytes([5]), **more)[1] or b"none"
    thief = Thief(net, d, rec, cert, [runs[c - 1] for c in (1, 3, 5)])
    return loaded(net, (d, [r.string for r in runs], rec, cert), (2, 4, 6)) and thief.signs(thief.key())


def response_shows(corrupt, lie):
    """The last 512 values of one honest response show, at a release or behind a false score."""
    def play(net):
        lead, A, out = answered(net, made("teams", 5, 7, TRIO), (1, 2, 4, 5, 6), (1, 4, 6), corrupt=corrupt, lie=lie)
        seen = (out["z"][6] + sum(lead.who[c].veil(out["vw"], 6) for c in set(A) & set(corrupt))) % Q
        return opened(lead, A, out) == (lie == 0) and (seen[1280:] == lead.who[6].bare[1280:]).all()
    return play


SIGN = (("size of S", "T signers; among T + 1 kappa shows", [lambda net: kappa_shows(net, made("teams", 5, 7, TRIO), (1, 2, 4, 5, 6, 7), (1, 4), (1, 4, 6))]),
        ("each team", "a name in each team; a release does not fit t - t'", [fits("teams", 5, 7, TRIO, (1, 2, 4, 6, 7), (1, 6, 7), (1, 2), False)]),
        ("names count", "f + 1 names; a release among f + 2 has a lack above 2^-65", [on_teams((1, 4, 6, 7))]),
        ("names once, names count", "distinct names, with their count; an honest score counts twice in a release", [on_teams((1, 4, 6, 6))]),
        ("names once, each team", "distinct names, with the teams; the same", [on_teams((1, 6, 6))]),
        ("no names", "no names on other keys; an honest score counts twice", [more_names("four sets", 5, 5, None, (1, 2, 3, 4, 5), (1, 3, 4, 4), (1, 3))]),
        ("no names", "no names on other keys; a release among T' + 1 has a lack above 2^-65", [more_names("narrow", 7, 10, None, (1, 2, 3, 4, 5, 6, 7), (1, 2, 3, 4, 5), (1, 2, 3))]),
        ("turns", "one list of turns; under two builds nothing signs", [stalls("four sets", 5, (1, 2, 3, 4, 5)), stalls("Fano plane", 7, (1, 2, 4, 6, 7)), stalls("affine plane", 9, (2, 3, 5, 8, 9))]),
        ("keepers", "one list of keepers; under two builds a forgery on three honest approvals of five", [no_keeper]),
        ("pad bits", "pads of b bits; under ten bits a bit of each cell shows", [cells_show("teams", 5, 7, TRIO, (1, 2, 4, 5, 6), (1, 4, 6)), cells_show("lift 61", 9, 13, None, tuple(range(1, 10)), None)]),
        ("context length", "a context of at most 255 bytes; a forgery", [forged(b"a" * 256, b"m", (b"", b"a" * 256 + b"m"))]),
        ("prefix", "no context under pingo/; a certificate, and the key behind it", [two_roles]),
        ("approved context", "the context of the approval; mu on a copy in the request gives a forgery", [forged(b"approved", b"m", (b"other", b"m"), context=b"other", read=b"other")]),
        ("approved context", "the same; tests on the copy let the certificate pass", [lambda net: two_roles(net, context=b"", second=(1, 2, 4, 5, 6))]),
        ("mu", "mu from the approval; a forgery", [forged(b"", b"m", (b"", b"other"), True), forged(b"", b"m", (CERTIFY, b"other"), True)]),
        ("response masks", "masks of 1,792 values; under 1,280 part of one response shows", [response_shows((1, 2), 0)]),
        ("lock", "locks of 1,792 values; under 1,280 the same behind a false score", [response_shows((1, 4), 40)]))
from _nearer_views import SENT, SPLIT, split      

IDLE = (("names once", "distinct names alone", [on_teams((1, 4, 6, 6)), on_teams((1, 6, 6))]),
        ("names in S", "names that lie in S", [released((1, 2, 4, 5, 6), (1, 4, 7), (1, 4)), released((1, 2, 4, 5, 6), (1, 4, 7), (1, 7))]),
        ("names in pid", "the names in pid", SPLIT))
HONEST = (honest("four sets", 5, 5, None, (1, 2, 3, 4, 5)), honest("Fano plane", 5, 7, None, (1, 2, 4, 6, 7)), honest("affine plane", 5, 9, None, (2, 3, 5, 8, 9)),
          honest("covering", 7, 10, None, (1, 2, 4, 5, 7, 9, 10)), honest("pairs", 9, 9, NINE, tuple(range(1, 10))), honest("narrow", 7, 10, None, (1, 3, 4, 6, 7, 8, 10)),
          honest("rebalanced", 7, 10, None, (2, 3, 4, 5, 6, 9, 10)), honest("lift 61", 9, 13, None, (1, 2, 4, 5, 7, 8, 10, 12, 13)),
          honest("teams", 5, 6, DUO, (1, 2, 3, 5, 6), (2, 3, 6)), honest("teams", 5, 7, TRIO, (1, 3, 5, 6, 7), (3, 5, 6)),
          fits("teams", 5, 7, TRIO, (1, 2, 4, 6, 7), (1, 4, 6), (1, 2), True), fits("four sets", 5, 5, None, (1, 2, 3, 4, 5), None, (1, 3), True),
          split((1, 2, 4, 5, 6), (1, 5), (1, 4, 6)), bent("answer", ctilde=b"z" * 64), bent("reveal", total=b"z" * 64), two_seeds,
          lambda net: not opened(*answered(net, made("covering", 7, 10), (1, 2, 3, 4, 5, 6, 7), None, corrupt=(1, 3), lie=40)),
          shares(18, tuple((j, j + 9) for j in range(1, 10)), (1, 2, 3, 4, 5, 15, 16, 17, 18)),
          shares(25, tuple((j, j + 9, j + 18)[:3 - (j > 7)] for j in range(1, 10)), (1, 2, 3, 8, 13, 14, 18, 24, 25)))

if __name__ == "__main__":
    controls(check, KEYS + SIGN, IDLE_KEYS + IDLE, HONEST, World)
    check("without the names in pid these signers sent responses in the four plays: %s" % SENT, SENT == [[], [7], [4, 6], [6]])
    sys.exit(1 if bad else 0)
